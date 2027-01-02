//! Run a verifier under a declared check-output contract. AuthorityEffect: None.
//!
//! Usage:
//!
//! ```text
//! woland_check_gate --contract CONTRACT.json -- VERIFIER [ARGS...]
//! woland_check_gate --contract CONTRACT.json --describe
//! ```
//!
//! The verifier runs once, as a direct child, with no shell: on Unix in its
//! own process group, on Windows in a Job Object it cannot leave. One deadline,
//! the contract's `timeout_ms`, covers the verifier's exit and the capture of
//! its output; at the deadline, and again after a normal finish, the gate kills
//! the whole group, so nothing the verifier started outlives the check. Stdout
//! is retained only up to `max_stdout_bytes` while it is drained. When the verifier exits, the gate
//! decides from its stdout receipt (see `omega_woland::check_output_gate`),
//! prints one JSON receipt plus LF on stdout, copies the verifier's stderr to
//! its own stderr, and exits 0 only on `CHECK_OUTPUT_CONFIRMED`. Every other
//! outcome exits 1. A usage or contract error exits 2 and runs nothing.
//!
//! `--describe` prints the contract's id, digest and declared allowance, so the
//! host can size its own allowance above the gate's before it runs anything.

// Origin: omega_engine/crates_rs/omega_woland/src/bin/woland_check_gate.rs
// Claim: urn:omega:crates_rs:omega-woland:woland-check-gate:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Decides declared receipt fields of one verifier run; claims no mathematical acceptance.

use omega_woland::check_output_gate::{
    self, decide, decide_with_descent_gate, evaluate, exit_status,
    refuse_receipt_for_descent_error, sha256_hex, Contract, GateRefusal, VerifierRecord,
};
use omega_woland::descent_gate::{parse_descent_gate_request_json, DiskReceiptReader};
use std::io::{Read, Write};
use std::path::Path;
use std::process::{Child, ExitCode};
#[cfg(unix)]
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

const POLL: Duration = Duration::from_millis(20);
const CHUNK: usize = 64 * 1024;
/// Verifier stderr kept for the gate's own stderr; the rest is counted only.
const STDERR_KEEP_BYTES: usize = 1 << 20;
/// After the kill, how long the gate waits for the pipes to close.
const PIPE_CLOSE_GRACE: Duration = Duration::from_secs(2);

struct Invocation {
    contract_path: String,
    descent_request_path: Option<String>,
    receipt_root: Option<String>,
    require_descent_gate: bool,
    describe: bool,
    argv: Vec<String>,
}

fn usage(detail: &str) -> ExitCode {
    let _ = writeln!(
        std::io::stderr(),
        "CHECK_GATE_USAGE: {detail}; usage: woland_check_gate --contract PATH [--descent-request PATH] [--receipt-root DIR] [--require-descent-gate] (--describe | -- VERIFIER [ARGS...])"
    );
    ExitCode::from(2)
}

fn parse_args(args: &[String]) -> Result<Invocation, String> {
    let mut contract_path = None;
    let mut descent_request_path = None;
    let mut receipt_root = None;
    let mut require_descent_gate = false;
    let mut describe = false;
    let mut index = 0;
    while index < args.len() {
        match args[index].as_str() {
            "--contract" => {
                index += 1;
                contract_path = Some(args.get(index).ok_or("--contract needs a path")?.clone());
            }
            "--descent-request" => {
                index += 1;
                descent_request_path = Some(
                    args.get(index)
                        .ok_or("--descent-request needs a path")?
                        .clone(),
                );
            }
            "--receipt-root" => {
                index += 1;
                receipt_root = Some(
                    args.get(index)
                        .ok_or("--receipt-root needs a directory path")?
                        .clone(),
                );
            }
            "--require-descent-gate" => require_descent_gate = true,
            "--describe" => describe = true,
            "--" => {
                let argv = args[index + 1..].to_vec();
                let contract_path = contract_path.ok_or("--contract is required")?;
                if describe {
                    return Err("--describe takes no verifier".into());
                }
                if argv.is_empty() || argv.iter().any(String::is_empty) {
                    return Err("the verifier argv must be non-empty".into());
                }
                return Ok(Invocation {
                    contract_path,
                    descent_request_path,
                    receipt_root,
                    require_descent_gate,
                    describe,
                    argv,
                });
            }
            other => return Err(format!("unknown argument {other}")),
        }
        index += 1;
    }
    let contract_path = contract_path.ok_or("--contract is required")?;
    if !describe {
        return Err("give -- VERIFIER [ARGS...] or --describe".into());
    }
    Ok(Invocation {
        contract_path,
        descent_request_path,
        receipt_root,
        require_descent_gate,
        describe,
        argv: Vec::new(),
    })
}

fn load_contract(path: &str) -> Result<Contract, GateRefusal> {
    let bytes = std::fs::read(path).map_err(|error| GateRefusal {
        code: "CONTRACT_UNREADABLE",
        detail: format!("{path}: {error}"),
    })?;
    check_output_gate::parse_contract(&bytes)
}

/// Bytes retained from one pipe while it is drained to EOF.
#[derive(Default)]
struct Captured {
    retained: Vec<u8>,
    seen: u64,
    closed: bool,
    /// When this reader saw EOF: never earlier than the stream actually closed.
    closed_at: Option<Instant>,
}

type SharedCapture = Arc<Mutex<Captured>>;

fn locked(shared: &SharedCapture) -> MutexGuard<'_, Captured> {
    shared.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Drain `stream` to EOF, keeping at most `keep` bytes and counting the rest,
/// so a verbose verifier cannot grow the gate's memory past its declared bound.
fn drain<R: Read + Send + 'static>(stream: Option<R>, keep: usize) -> SharedCapture {
    let shared = SharedCapture::default();
    let writer = Arc::clone(&shared);
    thread::spawn(move || {
        if let Some(mut stream) = stream {
            let mut buffer = vec![0u8; CHUNK];
            loop {
                match stream.read(&mut buffer) {
                    Ok(0) => break,
                    Ok(read) => {
                        let mut captured = locked(&writer);
                        captured.seen = captured.seen.saturating_add(read as u64);
                        let room = keep.saturating_sub(captured.retained.len());
                        captured
                            .retained
                            .extend_from_slice(&buffer[..read.min(room)]);
                    }
                    Err(error) if error.kind() == std::io::ErrorKind::Interrupted => {}
                    Err(_) => break,
                }
            }
        }
        let mut captured = locked(&writer);
        captured.closed = true;
        captured.closed_at = Some(Instant::now());
    });
    shared
}

/// The verifier and everything it starts.
///
/// Unix: the verifier leads its own process group. A waiter thread stamps its
/// exit with a blocking `waitid(WNOWAIT)`, so the leader stays unreaped (and
/// its pid, which is the group id, cannot be reused) until the group has been
/// killed. On Linux the gate is the subreaper of the verifier's tree, so a
/// descendant that calls `setsid` is re-parented to the gate and killed too;
/// anything still holding a pipe after that is reported as
/// `CONTAINMENT_ESCAPED`.
///
/// Windows: the verifier starts suspended, is assigned to a Job Object with
/// `KILL_ON_JOB_CLOSE` and no breakaway, and only then resumes, so every
/// descendant is in the job. If containment cannot be established the verifier
/// never runs.
struct Group {
    child: Child,
    /// When the verifier's exit was seen; never earlier than it happened.
    exited_at: Arc<Mutex<Option<std::io::Result<Instant>>>>,
    #[cfg(windows)]
    job: windows_job::Job,
}

fn exit_stamp(group: &Group) -> Option<Result<Instant, String>> {
    let stamp = group
        .exited_at
        .lock()
        .unwrap_or_else(PoisonError::into_inner);
    stamp
        .as_ref()
        .map(|seen| seen.as_ref().copied().map_err(ToString::to_string))
}

#[cfg(unix)]
impl Group {
    fn spawn(argv: &[String]) -> std::io::Result<Group> {
        use std::os::unix::process::CommandExt;
        Self::contain()?;
        let child = Command::new(&argv[0])
            .args(&argv[1..])
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .process_group(0)
            .spawn()?;
        let exited_at = Arc::new(Mutex::new(None));
        let stamp = Arc::clone(&exited_at);
        let pid = libc::id_t::from(child.id());
        // A blocking waitid stamps the exit as soon as it happens. WNOWAIT
        // leaves the leader unreaped, so its pid (the group id) stays ours
        // until `kill_all` has run and `child.wait()` reaps it.
        thread::spawn(move || loop {
            // SAFETY: an all-zero siginfo_t is valid; waitid only writes it.
            let mut info: libc::siginfo_t = unsafe { std::mem::zeroed() };
            // SAFETY: `info` is a live, writable siginfo_t for the call.
            let done =
                unsafe { libc::waitid(libc::P_PID, pid, &mut info, libc::WEXITED | libc::WNOWAIT) };
            let seen = if done == 0 {
                Ok(Instant::now())
            } else {
                let error = std::io::Error::last_os_error();
                if error.kind() == std::io::ErrorKind::Interrupted {
                    continue;
                }
                Err(error)
            };
            *stamp.lock().unwrap_or_else(PoisonError::into_inner) = Some(seen);
            break;
        });
        Ok(Group { child, exited_at })
    }

    fn observe_exit(&mut self) {}

    #[cfg(target_os = "linux")]
    fn contain() -> std::io::Result<()> {
        // Orphans anywhere below the gate (a descendant that called setsid,
        // then lost its parent) are re-parented to the gate, not to init, so
        // `kill_all` can still find and kill them.
        // SAFETY: plain prctl on the calling process.
        if unsafe { libc::prctl(libc::PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0) } != 0 {
            return Err(std::io::Error::other(format!(
                "CONTAINMENT_UNAVAILABLE: PR_SET_CHILD_SUBREAPER: {}",
                std::io::Error::last_os_error()
            )));
        }
        Ok(())
    }

    #[cfg(not(target_os = "linux"))]
    fn contain() -> std::io::Result<()> {
        Ok(())
    }

    /// Kill the group, then every process re-parented to the gate; returns how
    /// many live detached processes were killed.
    fn kill_all(&mut self) -> u32 {
        if let Ok(group) = libc::pid_t::try_from(self.child.id()) {
            // SAFETY: plain syscall; the unreaped leader keeps this group id ours.
            unsafe {
                libc::killpg(group, libc::SIGKILL);
            }
        }
        detached::kill_adopted(self.child.id())
    }
}

#[cfg(unix)]
mod detached {
    //! Processes that left the verifier's group but, through the subreaper,
    //! became the gate's own children. Only Linux re-parents them here.

    /// Live and exited children of the gate other than the verifier itself,
    /// as (pid, still running). A child's pid cannot be reused before the gate
    /// reaps it, so killing these never reaches an unrelated process.
    #[cfg(target_os = "linux")]
    fn adopted(leader: u32) -> Vec<(libc::pid_t, bool)> {
        let me = std::process::id();
        let Ok(entries) = std::fs::read_dir("/proc") else {
            return Vec::new();
        };
        let mut found = Vec::new();
        for entry in entries.flatten() {
            let Some(pid) = entry
                .file_name()
                .to_str()
                .and_then(|name| name.parse::<u32>().ok())
            else {
                continue;
            };
            if pid == leader || pid == me {
                continue;
            }
            let Ok(stat) = std::fs::read_to_string(format!("/proc/{pid}/stat")) else {
                continue;
            };
            // Fields after the parenthesised command: state, ppid, ...
            let Some(rest) = stat.rfind(')').map(|at| &stat[at + 1..]) else {
                continue;
            };
            let mut fields = rest.split_whitespace();
            let state = fields.next().unwrap_or("");
            if fields.next().and_then(|ppid| ppid.parse::<u32>().ok()) == Some(me) {
                if let Ok(pid) = libc::pid_t::try_from(pid) {
                    found.push((pid, state != "Z"));
                }
            }
        }
        found
    }

    #[cfg(not(target_os = "linux"))]
    fn adopted(_leader: u32) -> Vec<(libc::pid_t, bool)> {
        Vec::new()
    }

    pub fn kill_adopted(leader: u32) -> u32 {
        let mut killed = 0u32;
        // Each round may adopt the children of the processes it killed.
        for _ in 0..1000 {
            let found = adopted(leader);
            if found.is_empty() {
                break;
            }
            for (pid, running) in found {
                // SAFETY: `pid` is an unreaped child of the gate.
                unsafe {
                    libc::kill(pid, libc::SIGKILL);
                    libc::waitpid(pid, std::ptr::null_mut(), 0);
                }
                killed = killed.saturating_add(u32::from(running));
            }
        }
        killed
    }
}

#[cfg(windows)]
impl Group {
    fn spawn(argv: &[String]) -> std::io::Result<Group> {
        let job = windows_job::Job::new()?;
        let child = windows_job::spawn_contained(argv, &job)?;
        Ok(Group {
            child,
            exited_at: Arc::default(),
            job,
        })
    }

    /// Polled: the stamp is when the exit was first seen, never earlier.
    fn observe_exit(&mut self) {
        let seen = match self.child.try_wait() {
            Ok(None) => return,
            Ok(Some(_)) => Ok(Instant::now()),
            Err(error) => Err(error),
        };
        let mut stamp = self
            .exited_at
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        stamp.get_or_insert(seen);
    }

    fn kill_all(&mut self) -> u32 {
        // Every descendant is in the job; none can be detached from it.
        self.job.terminate();
        let _ = self.child.kill();
        0
    }
}

#[cfg(not(any(unix, windows)))]
impl Group {
    fn spawn(_argv: &[String]) -> std::io::Result<Group> {
        Err(std::io::Error::other(
            "CONTAINMENT_UNAVAILABLE: no process-tree containment on this platform",
        ))
    }

    fn observe_exit(&mut self) {}

    fn kill_all(&mut self) -> u32 {
        let _ = self.child.kill();
        0
    }
}

#[cfg(windows)]
mod windows_job {
    //! Job Object containment; the same sequence `omega_sandbox` uses.
    use std::os::windows::io::AsRawHandle;
    use std::os::windows::process::CommandExt;
    use std::process::{Child, Command, Stdio};

    type Handle = *mut std::ffi::c_void;
    type Dword = u32;

    const JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE: Dword = 0x0000_2000;
    const JOB_OBJECT_EXTENDED_LIMIT_INFORMATION: i32 = 9;
    const CREATE_SUSPENDED: Dword = 0x0000_0004;
    const CREATE_NO_WINDOW: Dword = 0x0800_0000;
    const TH32CS_SNAPTHREAD: Dword = 0x0000_0004;
    const THREAD_SUSPEND_RESUME: Dword = 0x0002;
    const ERROR_NO_MORE_FILES: i32 = 18;

    #[repr(C)]
    #[derive(Default)]
    struct ThreadEntry32 {
        size: Dword,
        usage: Dword,
        thread_id: Dword,
        owner_process_id: Dword,
        base_priority: i32,
        delta_priority: i32,
        flags: Dword,
    }

    #[repr(C)]
    #[derive(Default)]
    struct IoCounters {
        read_operation_count: u64,
        write_operation_count: u64,
        other_operation_count: u64,
        read_transfer_count: u64,
        write_transfer_count: u64,
        other_transfer_count: u64,
    }

    #[repr(C)]
    #[derive(Default)]
    struct BasicLimitInformation {
        per_process_user_time_limit: i64,
        per_job_user_time_limit: i64,
        limit_flags: Dword,
        minimum_working_set_size: usize,
        maximum_working_set_size: usize,
        active_process_limit: Dword,
        affinity: usize,
        priority_class: Dword,
        scheduling_class: Dword,
    }

    #[repr(C)]
    #[derive(Default)]
    struct ExtendedLimitInformation {
        basic_limit_information: BasicLimitInformation,
        io_info: IoCounters,
        process_memory_limit: usize,
        job_memory_limit: usize,
        peak_process_memory_limit: usize,
        peak_job_memory_limit: usize,
    }

    extern "system" {
        fn CreateJobObjectW(attributes: *mut std::ffi::c_void, name: *const u16) -> Handle;
        fn SetInformationJobObject(
            job: Handle,
            class: i32,
            information: *const std::ffi::c_void,
            length: Dword,
        ) -> i32;
        fn AssignProcessToJobObject(job: Handle, process: Handle) -> i32;
        fn TerminateJobObject(job: Handle, exit_code: u32) -> i32;
        fn CloseHandle(handle: Handle) -> i32;
        fn CreateToolhelp32Snapshot(flags: Dword, process_id: Dword) -> Handle;
        fn Thread32First(snapshot: Handle, entry: *mut ThreadEntry32) -> i32;
        fn Thread32Next(snapshot: Handle, entry: *mut ThreadEntry32) -> i32;
        fn OpenThread(access: Dword, inherit: i32, thread_id: Dword) -> Handle;
        fn ResumeThread(thread: Handle) -> Dword;
    }

    struct Owned(Handle);

    impl Drop for Owned {
        fn drop(&mut self) {
            if !self.0.is_null() {
                // SAFETY: the handle is owned here and closed exactly once.
                unsafe {
                    CloseHandle(self.0);
                }
            }
        }
    }

    /// A job whose processes all die when it is terminated or closed.
    pub struct Job(Owned);

    impl Job {
        pub fn new() -> std::io::Result<Job> {
            // SAFETY: anonymous job, default security; the handle is owned below.
            let handle = unsafe { CreateJobObjectW(std::ptr::null_mut(), std::ptr::null()) };
            if handle.is_null() {
                return Err(std::io::Error::last_os_error());
            }
            let job = Job(Owned(handle));
            let mut limits = ExtendedLimitInformation::default();
            limits.basic_limit_information.limit_flags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE;
            // SAFETY: `limits` is a live, correctly sized extended-limit record.
            let set = unsafe {
                SetInformationJobObject(
                    job.0 .0,
                    JOB_OBJECT_EXTENDED_LIMIT_INFORMATION,
                    std::ptr::addr_of!(limits).cast(),
                    std::mem::size_of::<ExtendedLimitInformation>() as Dword,
                )
            };
            if set == 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(job)
        }

        pub fn terminate(&self) {
            // SAFETY: the job handle is owned and live.
            unsafe {
                TerminateJobObject(self.0 .0, 1);
            }
        }
    }

    fn sole_thread(process_id: u32) -> std::io::Result<Dword> {
        // SAFETY: the snapshot handle is owned by the guard below.
        let snapshot = unsafe { CreateToolhelp32Snapshot(TH32CS_SNAPTHREAD, 0) };
        if snapshot == -1isize as Handle {
            return Err(std::io::Error::last_os_error());
        }
        let _guard = Owned(snapshot);
        let mut entry = ThreadEntry32 {
            size: std::mem::size_of::<ThreadEntry32>() as Dword,
            ..Default::default()
        };
        // SAFETY: `entry` is initialised, correctly sized and writable.
        if unsafe { Thread32First(snapshot, &mut entry) } == 0 {
            return Err(std::io::Error::last_os_error());
        }
        let mut found = None;
        loop {
            if entry.owner_process_id == process_id && found.replace(entry.thread_id).is_some() {
                return Err(std::io::Error::other(
                    "ambiguous suspended verifier threads",
                ));
            }
            entry.size = std::mem::size_of::<ThreadEntry32>() as Dword;
            // SAFETY: the snapshot and the sized entry remain live.
            if unsafe { Thread32Next(snapshot, &mut entry) } == 0 {
                let error = std::io::Error::last_os_error();
                if error.raw_os_error() != Some(ERROR_NO_MORE_FILES) {
                    return Err(error);
                }
                break;
            }
        }
        found.ok_or_else(|| std::io::Error::other("suspended verifier thread not found"))
    }

    fn assign_and_resume(child: &Child, job: &Job) -> std::io::Result<()> {
        // SAFETY: both handles are owned and live through the assignment.
        if unsafe { AssignProcessToJobObject(job.0 .0, child.as_raw_handle().cast()) } == 0 {
            return Err(std::io::Error::last_os_error());
        }
        let thread_id = sole_thread(child.id())?;
        // SAFETY: the target is the still-suspended verifier's sole thread.
        let thread = unsafe { OpenThread(THREAD_SUSPEND_RESUME, 0, thread_id) };
        if thread.is_null() {
            return Err(std::io::Error::last_os_error());
        }
        let _guard = Owned(thread);
        // SAFETY: an owned live thread handle with THREAD_SUSPEND_RESUME access.
        if unsafe { ResumeThread(thread) } != 1 {
            return Err(std::io::Error::other(
                "verifier did not resume exactly once",
            ));
        }
        Ok(())
    }

    /// Start `argv` suspended, put it in `job`, then let it run. Never resumes
    /// a verifier that is not in the job.
    pub fn spawn_contained(argv: &[String], job: &Job) -> std::io::Result<Child> {
        let mut child = Command::new(&argv[0])
            .args(&argv[1..])
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .creation_flags(CREATE_SUSPENDED | CREATE_NO_WINDOW)
            .spawn()?;
        if let Err(error) = assign_and_resume(&child, job) {
            let _ = child.kill();
            let _ = child.wait();
            return Err(std::io::Error::other(format!(
                "CONTAINMENT_UNAVAILABLE: {error}"
            )));
        }
        Ok(child)
    }
}

struct Ran {
    exit_code: Option<i32>,
    timed_out: bool,
    capture_complete: bool,
    detached_killed: u32,
    elapsed_ms: u64,
    stdout: Captured,
    stderr: Captured,
}

fn take(shared: &SharedCapture) -> Captured {
    std::mem::take(&mut *locked(shared))
}

/// Run the verifier under one deadline that covers its exit *and* the capture
/// of its output: a leader that exits while a descendant still writes does not
/// end the check early. The group is killed at the deadline, and again after a
/// normal finish, so nothing the verifier started outlives the check.
fn run_verifier(argv: &[String], timeout_ms: u64, keep_stdout: usize) -> std::io::Result<Ran> {
    let started = Instant::now();
    let deadline = Duration::from_millis(timeout_ms);
    let mut group = Group::spawn(argv)?;
    let out = drain(group.child.stdout.take(), keep_stdout);
    let err = drain(group.child.stderr.take(), STDERR_KEEP_BYTES);
    let closed = || locked(&out).closed && locked(&err).closed;
    let timed_out;
    let mut finished_at = None;
    loop {
        group.observe_exit();
        let exited_at = match exit_stamp(&group) {
            None => None,
            Some(Ok(at)) => Some(at),
            Some(Err(error)) => {
                let _ = group.kill_all();
                let _ = group.child.wait();
                return Err(std::io::Error::other(error));
            }
        };
        let (out_at, err_at) = (locked(&out).closed_at, locked(&err).closed_at);
        if let (Some(exit), Some(out_at), Some(err_at)) = (exited_at, out_at, err_at) {
            // The run is done when the last of the three happened. Each stamp
            // is taken by the thread that saw the event, never before it, so a
            // late poll or a stalled gate can turn an on-time run into a
            // timeout but never a late run into a pass.
            let done = exit.max(out_at).max(err_at);
            timed_out = done.duration_since(started) > deadline;
            finished_at = Some(done);
            break;
        }
        if started.elapsed() > deadline {
            timed_out = true;
            break;
        }
        thread::sleep(POLL);
    }
    let elapsed = finished_at.map_or_else(|| started.elapsed(), |at| at.duration_since(started));
    let elapsed_ms = u64::try_from(elapsed.as_millis()).unwrap_or(u64::MAX);
    let detached_killed = group.kill_all();
    let pipes_closed_by = Instant::now() + PIPE_CLOSE_GRACE;
    while !closed() && Instant::now() < pipes_closed_by {
        thread::sleep(POLL);
    }
    let capture_complete = closed();
    let status = group.child.wait()?;
    Ok(Ran {
        exit_code: status.code(),
        // A clock fact only: the deadline passed before the verifier and its
        // output were done. A pipe still open after the kill is reported
        // separately, as `capture_complete: false`.
        timed_out,
        capture_complete,
        detached_killed,
        elapsed_ms,
        stdout: take(&out),
        stderr: take(&err),
    })
}

fn file_digest(path: &str) -> Result<String, GateRefusal> {
    let metadata = std::fs::symlink_metadata(path).map_err(|error| GateRefusal {
        code: "RECEIPT_FILE_UNREADABLE",
        detail: format!("{path}: {error}"),
    })?;
    if !metadata.is_file() {
        return Err(GateRefusal {
            code: "RECEIPT_FILE_UNREADABLE",
            detail: format!("{path} is not a regular file"),
        });
    }
    std::fs::read(Path::new(path))
        .map(|bytes| sha256_hex(&bytes))
        .map_err(|error| GateRefusal {
            code: "RECEIPT_FILE_UNREADABLE",
            detail: format!("{path}: {error}"),
        })
}

fn print_json<T: serde::Serialize>(value: &T) -> bool {
    match serde_json::to_string(value) {
        Ok(text) => writeln!(std::io::stdout(), "{text}").is_ok(),
        Err(_) => false,
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let invocation = match parse_args(&args) {
        Ok(invocation) => invocation,
        Err(detail) => return usage(&detail),
    };
    let contract = match load_contract(&invocation.contract_path) {
        Ok(contract) => contract,
        Err(refusal) => return usage(&refusal.text()),
    };
    if invocation.describe {
        let described = serde_json::json!({
            "schema_version": "omega.woland.check-output-contract-description.v1",
            "contract_id": contract.contract_id,
            "contract_sha256": contract.sha256,
            "timeout_ms": contract.timeout_ms,
            "authority_effect": "None",
        });
        return if print_json(&described) {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(2)
        };
    }
    // Retain at most the declared bound; a longer receipt is refused by count.
    let keep_stdout = usize::try_from(contract.max_stdout_bytes).unwrap_or(usize::MAX);
    let ran = match run_verifier(&invocation.argv, contract.timeout_ms, keep_stdout) {
        Ok(ran) => ran,
        Err(error) => {
            let message = format!("VERIFIER_UNAVAILABLE: {error}").into_bytes();
            Ran {
                exit_code: None,
                timed_out: false,
                capture_complete: true,
                detached_killed: 0,
                elapsed_ms: 0,
                stdout: Captured::default(),
                stderr: Captured {
                    seen: message.len() as u64,
                    retained: message,
                    closed: true,
                    closed_at: None,
                },
            }
        }
    };
    let _ = std::io::stderr().write_all(&ran.stderr.retained);
    let stdout = &ran.stdout.retained;
    let verifier = VerifierRecord {
        argv: invocation.argv.clone(),
        exit_code: ran.exit_code,
        timed_out: ran.timed_out,
        elapsed_ms: ran.elapsed_ms,
        stdout_bytes_seen: ran.stdout.seen,
        stderr_bytes_seen: ran.stderr.seen,
        capture_complete: ran.capture_complete,
        detached_processes_killed: ran.detached_killed,
        deadline_ms: contract.timeout_ms,
        stdout_sha256: sha256_hex(stdout),
        stderr_sha256: sha256_hex(&ran.stderr.retained),
        stdout_hex: hex::encode(stdout),
    };
    let overflowed = ran.stdout.seen > contract.max_stdout_bytes;
    let evaluation =
        (ran.exit_code == Some(0) && !ran.timed_out && ran.capture_complete && !overflowed)
            .then(|| evaluate(&contract, stdout, &file_digest));
    let receipt = if let Some(ref req_path) = invocation.descent_request_path {
        let raw_bytes = match std::fs::read(req_path) {
            Ok(bytes) => bytes,
            Err(err) => {
                let base = decide(&contract, verifier, stdout, evaluation);
                let refused = refuse_receipt_for_descent_error(
                    base,
                    "DESCENT_REQUEST_UNREADABLE",
                    &format!("{req_path}: {err}"),
                );
                if !print_json(&refused) {
                    return ExitCode::from(2);
                }
                return ExitCode::from(exit_status(&refused));
            }
        };
        match parse_descent_gate_request_json(&raw_bytes) {
            Ok((descent_req, snapshot, mem_reader, _)) => match invocation.receipt_root.as_deref() {
                Some(root) => {
                    let disk = DiskReceiptReader::new(Path::new(root));
                    decide_with_descent_gate(
                        &contract,
                        verifier,
                        stdout,
                        evaluation,
                        &descent_req,
                        &snapshot,
                        &disk,
                    )
                    .check_output
                }
                None => decide_with_descent_gate(
                    &contract,
                    verifier,
                    stdout,
                    evaluation,
                    &descent_req,
                    &snapshot,
                    &mem_reader,
                )
                .check_output,
            },
            Err(err) => {
                let base = decide(&contract, verifier, stdout, evaluation);
                refuse_receipt_for_descent_error(base, "DESCENT_GATE_REQUEST_INVALID", &err)
            }
        }
    } else if let Some(ref embedded) = contract.descent_gate_request {
        match serde_json::to_vec(embedded)
            .map_err(|e| e.to_string())
            .and_then(|bytes| parse_descent_gate_request_json(&bytes))
        {
            Ok((descent_req, snapshot, mem_reader, _)) => match invocation.receipt_root.as_deref() {
                Some(root) => {
                    let disk = DiskReceiptReader::new(Path::new(root));
                    decide_with_descent_gate(
                        &contract,
                        verifier,
                        stdout,
                        evaluation,
                        &descent_req,
                        &snapshot,
                        &disk,
                    )
                    .check_output
                }
                None => decide_with_descent_gate(
                    &contract,
                    verifier,
                    stdout,
                    evaluation,
                    &descent_req,
                    &snapshot,
                    &mem_reader,
                )
                .check_output,
            },
            Err(err) => {
                let base = decide(&contract, verifier, stdout, evaluation);
                refuse_receipt_for_descent_error(base, "DESCENT_GATE_REQUEST_INVALID", &err)
            }
        }
    } else if invocation.require_descent_gate {
        let base = decide(&contract, verifier, stdout, evaluation);
        refuse_receipt_for_descent_error(
            base,
            "DESCENT_GATE_REQUIRED",
            "--require-descent-gate set without --descent-request or contract.descent_gate_request",
        )
    } else {
        decide(&contract, verifier, stdout, evaluation)
    };
    if !print_json(&receipt) {
        return ExitCode::from(2);
    }
    ExitCode::from(exit_status(&receipt))
}
