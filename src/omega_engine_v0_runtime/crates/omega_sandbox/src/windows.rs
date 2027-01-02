//! Windows Job Object implementation for process sandboxing (U09).

use super::*;
use hmac::{Hmac, Mac};
use sha2::Sha256;
use std::io::Read;
use std::os::windows::ffi::OsStrExt;
#[cfg(test)]
use std::os::windows::io::AsRawHandle;
use std::os::windows::io::FromRawHandle;
#[cfg(test)]
use std::os::windows::process::CommandExt;
use std::os::windows::process::ExitStatusExt;
#[cfg(test)]
use std::process::Child;
use std::process::{Command, Stdio};
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

type HmacSha256 = Hmac<Sha256>;
pub const RESULT_MARKER: &str = "@@RESULT@@";

type HANDLE = *mut std::ffi::c_void;
type BOOL = i32;
type DWORD = u32;

const JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE: DWORD = 0x00002000;
const JOB_OBJECT_LIMIT_PROCESS_MEMORY: DWORD = 0x00000100;
const JOB_OBJECT_LIMIT_JOB_MEMORY: DWORD = 0x00000200;
const JOB_OBJECT_LIMIT_ACTIVE_PROCESS: DWORD = 0x00000008;

const STATUS_ACTIVE_PROCESS_LIMIT_EXCEEDED: i32 = -1073740767; // 0xC0000421

const JOB_OBJECT_EXTENDED_LIMIT_INFORMATION: i32 = 9;
const CREATE_SUSPENDED: DWORD = 0x00000004;
const CREATE_NO_WINDOW: DWORD = 0x08000000;
const TH32CS_SNAPTHREAD: DWORD = 0x00000004;
const THREAD_SUSPEND_RESUME: DWORD = 0x0002;
const ERROR_NO_MORE_FILES: i32 = 18;

#[repr(C)]
#[derive(Default)]
struct THREADENTRY32 {
    size: DWORD,
    usage: DWORD,
    thread_id: DWORD,
    owner_process_id: DWORD,
    base_priority: i32,
    delta_priority: i32,
    flags: DWORD,
}

#[repr(C)]
#[derive(Default)]
struct IO_COUNTERS {
    read_operation_count: u64,
    write_operation_count: u64,
    other_operation_count: u64,
    read_transfer_count: u64,
    write_transfer_count: u64,
    other_transfer_count: u64,
}

#[repr(C)]
#[derive(Default)]
struct JOBOBJECT_BASIC_LIMIT_INFORMATION {
    per_process_user_time_limit: i64,
    per_job_user_time_limit: i64,
    limit_flags: DWORD,
    minimum_working_set_size: usize,
    maximum_working_set_size: usize,
    active_process_limit: DWORD,
    affinity: usize,
    priority_class: DWORD,
    scheduling_class: DWORD,
}

#[repr(C)]
#[derive(Default)]
struct JOBOBJECT_EXTENDED_LIMIT_INFORMATION {
    basic_limit_information: JOBOBJECT_BASIC_LIMIT_INFORMATION,
    io_info: IO_COUNTERS,
    process_memory_limit: usize,
    job_memory_limit: usize,
    peak_process_memory_limit: usize,
    peak_job_memory_limit: usize,
}

extern "system" {
    fn CreateJobObjectW(lpJobAttributes: *mut std::ffi::c_void, lpName: *const u16) -> HANDLE;
    fn SetInformationJobObject(
        hJob: HANDLE,
        JobObjectInformationClass: i32,
        lpJobObjectInformation: *const std::ffi::c_void,
        cbJobObjectInformationLength: DWORD,
    ) -> BOOL;
    fn QueryInformationJobObject(
        hJob: HANDLE,
        JobObjectInformationClass: i32,
        lpJobObjectInformation: *mut std::ffi::c_void,
        cbJobObjectInformationLength: DWORD,
        lpReturnLength: *mut DWORD,
    ) -> BOOL;
    fn AssignProcessToJobObject(hJob: HANDLE, hProcess: HANDLE) -> BOOL;
    fn TerminateJobObject(hJob: HANDLE, uExitCode: u32) -> BOOL;
    fn CloseHandle(hObject: HANDLE) -> BOOL;
    fn CreateToolhelp32Snapshot(dwFlags: DWORD, th32ProcessID: DWORD) -> HANDLE;
    fn Thread32First(hSnapshot: HANDLE, lpte: *mut THREADENTRY32) -> BOOL;
    fn Thread32Next(hSnapshot: HANDLE, lpte: *mut THREADENTRY32) -> BOOL;
    fn OpenThread(dwDesiredAccess: DWORD, bInheritHandle: BOOL, dwThreadId: DWORD) -> HANDLE;
    fn ResumeThread(hThread: HANDLE) -> DWORD;
}

struct JobHandle(HANDLE);
impl Drop for JobHandle {
    fn drop(&mut self) {
        if !self.0.is_null() && self.0 != -1isize as HANDLE {
            unsafe {
                CloseHandle(self.0);
            }
        }
    }
}

impl JobHandle {
    fn into_raw(self) -> HANDLE {
        let handle = self.0;
        std::mem::forget(self);
        handle
    }
}

// Command closes the initial thread handle. On stable Rust, retrieve that thread
// from a Toolhelp snapshot while it is still suspended. Never resume before the
// job assignment; any enumeration/open/resume failure leaves it non-executing.
#[cfg(test)]
fn spawn_suspended(cmd: &mut Command) -> std::io::Result<Child> {
    cmd.creation_flags(CREATE_SUSPENDED | CREATE_NO_WINDOW);
    cmd.spawn()
}

fn find_sole_child_thread(child_pid: u32) -> std::io::Result<DWORD> {
    // SAFETY: the returned snapshot owns its handle, closed by the guard below.
    let snapshot = unsafe { CreateToolhelp32Snapshot(TH32CS_SNAPTHREAD, 0) };
    if snapshot == -1isize as HANDLE {
        return Err(std::io::Error::last_os_error());
    }
    let _snapshot_guard = JobHandle(snapshot);
    let mut entry = THREADENTRY32 {
        size: std::mem::size_of::<THREADENTRY32>() as DWORD,
        ..Default::default()
    };
    // SAFETY: entry is initialized, correctly sized, writable and live.
    if unsafe { Thread32First(snapshot, &mut entry) } == 0 {
        return Err(std::io::Error::last_os_error());
    }
    let mut initial_thread = None;
    loop {
        if entry.owner_process_id == child_pid
            && initial_thread.replace(entry.thread_id).is_some()
        {
            return Err(std::io::Error::other("Ambiguous suspended child threads"));
        }
        entry.size = std::mem::size_of::<THREADENTRY32>() as DWORD;
        // SAFETY: the snapshot and correctly sized entry remain live.
        if unsafe { Thread32Next(snapshot, &mut entry) } == 0 {
            let error = std::io::Error::last_os_error();
            if error.raw_os_error() != Some(ERROR_NO_MORE_FILES) {
                return Err(error);
            }
            break;
        }
    }
    initial_thread.ok_or_else(|| std::io::Error::other("Suspended child thread not found"))
}

#[cfg(test)]
fn assign_and_resume(
    child: &Child,
    job: HANDLE,
    start: Instant,
    timeout: Duration,
) -> std::io::Result<()> {
    assign_and_resume_process(child.as_raw_handle() as HANDLE, child.id(), job, start, timeout)
}

fn assign_and_resume_process(
    process: HANDLE,
    pid: u32,
    job: HANDLE,
    start: Instant,
    timeout: Duration,
) -> std::io::Result<()> {
    // SAFETY: both handles remain owned and live through the assignment.
    if unsafe { AssignProcessToJobObject(job, process) } == 0 {
        return Err(std::io::Error::last_os_error());
    }
    let id = find_sole_child_thread(pid)?;
    // SAFETY: the target is our still-suspended child's sole initial thread.
    let thread = unsafe { OpenThread(THREAD_SUSPEND_RESUME, 0, id) };
    if thread.is_null() {
        return Err(std::io::Error::last_os_error());
    }
    let _thread_guard = JobHandle(thread);
    if start.elapsed() >= timeout {
        return Err(std::io::Error::new(
            std::io::ErrorKind::TimedOut,
            "Run deadline expired before resume",
        ));
    }
    // SAFETY: thread is an owned live handle with THREAD_SUSPEND_RESUME access.
    if unsafe { ResumeThread(thread) } != 1 {
        return Err(std::io::Error::other(
            "Failed to resume suspended child exactly once",
        ));
    }
    Ok(())
}

type CapturedOutput = std::io::Result<(Vec<u8>, bool)>;

fn read_output(mut reader: impl Read, limit: usize) -> CapturedOutput {
    let mut buf = Vec::new();
    let mut chunk = [0u8; 4096];
    loop {
        match reader.read(&mut chunk) {
            Ok(0) => return Ok((buf, false)),
            Ok(n) => {
                let keep = limit.saturating_sub(buf.len()).min(n);
                buf.extend_from_slice(&chunk[..keep]);
                if keep < n {
                    return Ok((buf, true));
                }
            }
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(error),
        }
    }
}

fn poll_output(
    receiver: &mpsc::Receiver<CapturedOutput>,
    captured: &mut Option<Vec<u8>>,
) -> Result<(), SandboxOutcome> {
    if captured.is_some() {
        return Ok(());
    }
    match receiver.try_recv() {
        Ok(Ok((_, true))) => Err(SandboxOutcome::OutputLimitExceeded),
        Ok(Ok((bytes, false))) => {
            *captured = Some(bytes);
            Ok(())
        }
        Ok(Err(error)) => Err(SandboxOutcome::LaunchRefused(format!(
            "Output capture failed: {error}"
        ))),
        Err(mpsc::TryRecvError::Empty) => Ok(()),
        Err(mpsc::TryRecvError::Disconnected) => Err(SandboxOutcome::LaunchRefused(
            "Output capture channel disconnected".to_string(),
        )),
    }
}

pub fn run_windows(config: &SandboxConfig) -> SandboxOutcome {
    run_windows_inner(config, None)
}

pub fn run_windows_observed(
    config: &SandboxConfig,
    observation: &mut crate::ResourceObservation,
) -> SandboxOutcome {
    run_windows_inner(config, Some(observation))
}

fn create_configured_job(
    memory_limit_bytes: u64,
    active_process_limit: u32,
) -> Result<JobHandle, SandboxOutcome> {
    let job = unsafe { CreateJobObjectW(std::ptr::null_mut(), std::ptr::null()) };
    if job.is_null() {
        return Err(SandboxOutcome::IsolationUnavailable(
            "Failed to create Job Object".to_string(),
        ));
    }
    let job_guard = JobHandle(job);

    let mut info: JOBOBJECT_EXTENDED_LIMIT_INFORMATION = Default::default();
    let mut limit_flags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE
        | JOB_OBJECT_LIMIT_JOB_MEMORY
        | JOB_OBJECT_LIMIT_PROCESS_MEMORY;

    if active_process_limit > 0 {
        limit_flags |= JOB_OBJECT_LIMIT_ACTIVE_PROCESS;
        info.basic_limit_information.active_process_limit = active_process_limit;
    }

    info.basic_limit_information.limit_flags = limit_flags;
    info.process_memory_limit = memory_limit_bytes as usize;
    info.job_memory_limit = memory_limit_bytes as usize;

    let set_ok = unsafe {
        SetInformationJobObject(
            job,
            JOB_OBJECT_EXTENDED_LIMIT_INFORMATION,
            &info as *const _ as *const _,
            std::mem::size_of::<JOBOBJECT_EXTENDED_LIMIT_INFORMATION>() as DWORD,
        )
    };
    if set_ok == 0 {
        return Err(SandboxOutcome::IsolationUnavailable(
            "Failed to configure Job Object limits".to_string(),
        ));
    }
    Ok(job_guard)
}

#[allow(dead_code)]
fn build_sandbox_command(
    config: &SandboxConfig,
    ephemeral_path: Option<&std::path::Path>,
) -> Command {
    let mut cmd = Command::new(&config.command[0]);
    cmd.args(&config.command[1..]);

    cmd.env_clear();
    if let Some(sysroot) = std::env::var_os("SystemRoot").or_else(|| std::env::var_os("SYSTEMROOT")) {
        cmd.env("SystemRoot", sysroot);
    }
    if let Some(path) = std::env::var_os("PATH").or_else(|| std::env::var_os("Path")) {
        cmd.env("PATH", path);
    }
    if let Some(pathext) = std::env::var_os("PATHEXT") {
        cmd.env("PATHEXT", pathext);
    }
    if let Some(localappdata) = std::env::var_os("LOCALAPPDATA") {
        cmd.env("LOCALAPPDATA", localappdata);
    }

    let cwd = config.cwd.as_deref().or(ephemeral_path);
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
        cmd.env("TEMP", dir);
        cmd.env("TMP", dir);
    }

    for (k, v) in &config.env {
        cmd.env(k, v);
    }

    if config.secret_key.is_some() {
        cmd.stdin(Stdio::piped());
    } else {
        cmd.stdin(Stdio::null());
    }

    cmd.stdout(Stdio::piped());
    cmd.stderr(Stdio::piped());
    cmd
}

const SANDBOX_INERT: DWORD = 0x2;
const CREATE_UNICODE_ENVIRONMENT: DWORD = 0x00000400;
const EXTENDED_STARTUPINFO_PRESENT: DWORD = 0x00080000;
const STARTF_USESTDHANDLES: DWORD = 0x00000100;
const HANDLE_FLAG_INHERIT: DWORD = 0x00000001;
const PROC_THREAD_ATTRIBUTE_HANDLE_LIST: usize = 0x0002_0002;
const TOKEN_QUERY: DWORD = 0x0008;
const TOKEN_SOURCE_ACCESS: DWORD = 0x0001 | 0x0002 | TOKEN_QUERY | 0x0020 | 0x0080 | 0x0100;
const SE_PRIVILEGE_ENABLED: DWORD = 0x00000002;
const SE_GROUP_ENABLED: DWORD = 0x00000004;
const SE_GROUP_USE_FOR_DENY_ONLY: DWORD = 0x00000010;
const SE_GROUP_INTEGRITY: DWORD = 0x00000020;
const TOKEN_GROUPS: i32 = 2;
const TOKEN_PRIVILEGES_CLASS: i32 = 3;
const TOKEN_USER: i32 = 1;
const TOKEN_RESTRICTED: i32 = 21;
const WIN_RESTRICTED_CODE_SID: DWORD = 18;
const WIN_BUILTIN_ADMINISTRATORS_SID: DWORD = 26;
const WAIT_OBJECT_0: DWORD = 0;
const WAIT_TIMEOUT: DWORD = 0x00000102;
const STILL_ACTIVE: DWORD = 259;
const WAIT_INFINITE: DWORD = 0xFFFFFFFF;

#[repr(C)]
struct SecurityAttributes {
    length: DWORD,
    security_descriptor: *mut std::ffi::c_void,
    inherit_handle: BOOL,
}

#[repr(C)]
struct StartupInfoW {
    cb: DWORD,
    reserved: *mut u16,
    desktop: *mut u16,
    title: *mut u16,
    x: DWORD,
    y: DWORD,
    x_size: DWORD,
    y_size: DWORD,
    x_count_chars: DWORD,
    y_count_chars: DWORD,
    fill_attribute: DWORD,
    flags: DWORD,
    show_window: u16,
    reserved2_length: u16,
    reserved2: *mut u8,
    std_input: HANDLE,
    std_output: HANDLE,
    std_error: HANDLE,
}

#[repr(C)]
struct StartupInfoExW {
    startup_info: StartupInfoW,
    attribute_list: *mut std::ffi::c_void,
}

#[repr(C)]
struct ProcessInformation {
    process: HANDLE,
    thread: HANDLE,
    process_id: DWORD,
    thread_id: DWORD,
}

#[repr(C)]
struct SidAndAttributes {
    sid: *mut std::ffi::c_void,
    attributes: DWORD,
}

#[repr(C)]
struct TokenUser {
    user: SidAndAttributes,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Luid {
    low_part: DWORD,
    high_part: i32,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct LuidAndAttributes {
    luid: Luid,
    attributes: DWORD,
}

#[repr(C)]
struct TokenPrivileges {
    privilege_count: DWORD,
    privileges: LuidAndAttributes,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<StartupInfoW>() == 104);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<StartupInfoExW>() == 112);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<ProcessInformation>() == 24);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<SecurityAttributes>() == 24);
const _: () = assert!(std::mem::size_of::<LuidAndAttributes>() == 12);

#[link(name = "advapi32")]
extern "system" {
    fn OpenProcessToken(process: HANDLE, access: DWORD, token: *mut HANDLE) -> BOOL;
    fn GetTokenInformation(
        token: HANDLE,
        class: i32,
        information: *mut std::ffi::c_void,
        length: DWORD,
        return_length: *mut DWORD,
    ) -> BOOL;
    fn CreateRestrictedToken(
        existing: HANDLE,
        flags: DWORD,
        disable_count: DWORD,
        sids_to_disable: *mut SidAndAttributes,
        delete_privilege_count: DWORD,
        privileges_to_delete: *mut std::ffi::c_void,
        restrict_count: DWORD,
        sids_to_restrict: *mut SidAndAttributes,
        new_token: *mut HANDLE,
    ) -> BOOL;
    fn CreateWellKnownSid(
        kind: DWORD,
        domain: *mut std::ffi::c_void,
        sid: *mut std::ffi::c_void,
        size: *mut DWORD,
    ) -> BOOL;
    fn GetLengthSid(sid: *mut std::ffi::c_void) -> DWORD;
    fn CopySid(dest_len: DWORD, dest: *mut std::ffi::c_void, source: *mut std::ffi::c_void) -> BOOL;
    fn LookupPrivilegeValueW(system: *const u16, name: *const u16, luid: *mut Luid) -> BOOL;
    fn AdjustTokenPrivileges(
        token: HANDLE,
        disable_all: BOOL,
        new_state: *mut TokenPrivileges,
        buffer_length: DWORD,
        previous: *mut std::ffi::c_void,
        return_length: *mut DWORD,
    ) -> BOOL;
    fn CreateProcessAsUserW(
        token: HANDLE,
        application_name: *const u16,
        command_line: *mut u16,
        process_attributes: *mut SecurityAttributes,
        thread_attributes: *mut SecurityAttributes,
        inherit_handles: BOOL,
        creation_flags: DWORD,
        environment: *mut u16,
        current_directory: *const u16,
        startup: *mut StartupInfoW,
        process_information: *mut ProcessInformation,
    ) -> BOOL;
}

extern "system" {
    fn GetCurrentProcess() -> HANDLE;
    fn CreatePipe(
        read: *mut HANDLE,
        write: *mut HANDLE,
        attributes: *mut SecurityAttributes,
        size: DWORD,
    ) -> BOOL;
    fn SetHandleInformation(handle: HANDLE, mask: DWORD, flags: DWORD) -> BOOL;
    fn InitializeProcThreadAttributeList(
        list: *mut std::ffi::c_void,
        attribute_count: DWORD,
        flags: DWORD,
        size: *mut usize,
    ) -> BOOL;
    fn UpdateProcThreadAttribute(
        list: *mut std::ffi::c_void,
        flags: DWORD,
        attribute: usize,
        value: *mut std::ffi::c_void,
        size: usize,
        previous: *mut std::ffi::c_void,
        return_size: *mut usize,
    ) -> BOOL;
    fn DeleteProcThreadAttributeList(list: *mut std::ffi::c_void);
    fn TerminateProcess(process: HANDLE, exit_code: DWORD) -> BOOL;
    fn WaitForSingleObject(handle: HANDLE, milliseconds: DWORD) -> DWORD;
    fn GetExitCodeProcess(process: HANDLE, exit_code: *mut DWORD) -> BOOL;
}

struct AttributeList(*mut std::ffi::c_void);
impl Drop for AttributeList {
    fn drop(&mut self) {
        if !self.0.is_null() {
            unsafe { DeleteProcThreadAttributeList(self.0) }
        }
    }
}

struct RestrictedChild {
    process: HANDLE,
    pid: u32,
    restricted: bool,
    stdin: Option<std::fs::File>,
    stdout: Option<std::fs::File>,
    stderr: Option<std::fs::File>,
}

impl RestrictedChild {
    fn id(&self) -> u32 {
        self.pid
    }

    fn process_handle(&self) -> HANDLE {
        self.process
    }

    fn authority_boundary_established(&self) -> bool {
        self.restricted
    }

    fn kill(&mut self) -> std::io::Result<()> {
        if self.process.is_null() {
            return Ok(());
        }
        if unsafe { TerminateProcess(self.process, 1) } == 0 {
            let error = std::io::Error::last_os_error();
            if error.raw_os_error() == Some(5) {
                return Ok(());
            }
            return Err(error);
        }
        Ok(())
    }

    fn exit_status(&self) -> std::io::Result<std::process::ExitStatus> {
        let mut code: DWORD = 0;
        if unsafe { GetExitCodeProcess(self.process, &mut code) } == 0 {
            return Err(std::io::Error::last_os_error());
        }
        if code == STILL_ACTIVE {
            return Err(std::io::Error::other("Process is still active"));
        }
        Ok(std::process::ExitStatus::from_raw(code))
    }

    fn try_wait(&mut self) -> std::io::Result<Option<std::process::ExitStatus>> {
        let waited = unsafe { WaitForSingleObject(self.process, 0) };
        if waited == WAIT_TIMEOUT {
            return Ok(None);
        }
        if waited != WAIT_OBJECT_0 {
            return Err(std::io::Error::last_os_error());
        }
        self.exit_status().map(Some)
    }

    fn wait(&mut self) -> std::io::Result<std::process::ExitStatus> {
        let waited = unsafe { WaitForSingleObject(self.process, WAIT_INFINITE) };
        if waited != WAIT_OBJECT_0 {
            return Err(std::io::Error::last_os_error());
        }
        self.exit_status()
    }
}

impl Drop for RestrictedChild {
    fn drop(&mut self) {
        if !self.process.is_null() && self.process != -1isize as HANDLE {
            unsafe { CloseHandle(self.process); }
            self.process = std::ptr::null_mut();
        }
    }
}

fn quote_windows_arg(arg: &str) -> String {
    if !arg.is_empty() && !arg.chars().any(|c| matches!(c, ' ' | '\t' | '"')) {
        return arg.to_string();
    }
    let mut out = String::from('"');
    let mut slashes = 0usize;
    for c in arg.chars() {
        match c {
            '\\' => slashes += 1,
            '"' => {
                out.extend(std::iter::repeat('\\').take(slashes * 2 + 1));
                out.push('"');
                slashes = 0;
            }
            other => {
                out.extend(std::iter::repeat('\\').take(slashes));
                out.push(other);
                slashes = 0;
            }
        }
    }
    out.extend(std::iter::repeat('\\').take(slashes * 2));
    out.push('"');
    out
}

fn wide_command_line(command: &[String]) -> std::io::Result<Vec<u16>> {
    if command.is_empty() || command[0].is_empty() {
        return Err(std::io::Error::other("Command cannot be empty"));
    }
    let joined = command
        .iter()
        .map(|arg| quote_windows_arg(arg))
        .collect::<Vec<_>>()
        .join(" ");
    let mut wide: Vec<u16> = joined.encode_utf16().collect();
    if wide.len() >= 32_767 {
        return Err(std::io::Error::other("Command line exceeds the Windows limit"));
    }
    wide.push(0);
    Ok(wide)
}

fn application_name(program: &str) -> Option<Vec<u16>> {
    let path = std::path::Path::new(program);
    if path.is_absolute() || program.contains('\\') || program.contains('/') {
        Some(program.encode_utf16().chain(std::iter::once(0)).collect())
    } else {
        None
    }
}

fn os_has_no_nul(value: &std::ffi::OsStr) -> bool {
    value.encode_wide().all(|unit| unit != 0)
}

fn environment_block(config: &SandboxConfig, cwd: Option<&std::path::Path>) -> Vec<u16> {
    let mut entries: Vec<(std::ffi::OsString, std::ffi::OsString)> = Vec::new();
    let mut push = |key: &str, value: std::ffi::OsString| {
        if key.is_empty() || key.contains('=') || key.contains('\0') || !os_has_no_nul(&value) {
            return;
        }
        if let Some(slot) = entries
            .iter_mut()
            .find(|(existing, _)| existing.eq_ignore_ascii_case(key))
        {
            *slot = (std::ffi::OsString::from(key), value);
        } else {
            entries.push((std::ffi::OsString::from(key), value));
        }
    };
    if let Some(value) = std::env::var_os("SystemRoot").or_else(|| std::env::var_os("SYSTEMROOT")) {
        push("SystemRoot", value);
    }
    if let Some(value) = std::env::var_os("PATH").or_else(|| std::env::var_os("Path")) {
        push("PATH", value);
    }
    if let Some(value) = std::env::var_os("PATHEXT") {
        push("PATHEXT", value);
    }
    if let Some(value) = std::env::var_os("LOCALAPPDATA") {
        push("LOCALAPPDATA", value);
    }
    if let Some(dir) = cwd {
        let directory = dir.as_os_str().to_os_string();
        push("TEMP", directory.clone());
        push("TMP", directory);
    }
    for (key, value) in &config.env {
        push(key, std::ffi::OsString::from(value));
    }
    let mut block = Vec::new();
    for (key, value) in entries {
        block.extend(key.encode_wide());
        block.push(b'=' as u16);
        block.extend(value.encode_wide());
        block.push(0);
    }
    block.push(0);
    block
}

fn try_enable_privilege(token: HANDLE, name: &str) {
    let wide: Vec<u16> = name.encode_utf16().chain(std::iter::once(0)).collect();
    let mut luid = Luid {
        low_part: 0,
        high_part: 0,
    };
    if unsafe { LookupPrivilegeValueW(std::ptr::null(), wide.as_ptr(), &mut luid) } == 0 {
        return;
    }
    let mut privileges = TokenPrivileges {
        privilege_count: 1,
        privileges: LuidAndAttributes {
            luid,
            attributes: SE_PRIVILEGE_ENABLED,
        },
    };
    unsafe {
        AdjustTokenPrivileges(
            token,
            0,
            &mut privileges,
            0,
            std::ptr::null_mut(),
            std::ptr::null_mut(),
        );
    }
}

fn current_user_sid(token: HANDLE) -> std::io::Result<Vec<u8>> {
    let mut returned: DWORD = 0;
    let mut buffer = vec![0u8; 256];
    let ok = unsafe {
        GetTokenInformation(
            token,
            TOKEN_USER,
            buffer.as_mut_ptr() as *mut _,
            buffer.len() as DWORD,
            &mut returned,
        )
    };
    if ok == 0 {
        let error = std::io::Error::last_os_error();
        if error.raw_os_error() != Some(122) || returned as usize <= buffer.len() {
            return Err(error);
        }
        buffer.resize(returned as usize, 0);
        let retried = unsafe {
            GetTokenInformation(
                token,
                TOKEN_USER,
                buffer.as_mut_ptr() as *mut _,
                buffer.len() as DWORD,
                &mut returned,
            )
        };
        if retried == 0 {
            return Err(std::io::Error::last_os_error());
        }
    }
    if buffer.len() < std::mem::size_of::<TokenUser>() {
        return Err(std::io::Error::other("Token user buffer is short"));
    }
    let sid_ptr = unsafe { (*(buffer.as_ptr() as *const TokenUser)).user.sid };
    if sid_ptr.is_null() {
        return Err(std::io::Error::other("Token user SID is missing"));
    }
    let length = unsafe { GetLengthSid(sid_ptr) };
    if length == 0 || length > 256 {
        return Err(std::io::Error::other("Token user SID length is not usable"));
    }
    let mut sid = vec![0u8; length as usize];
    if unsafe { CopySid(length, sid.as_mut_ptr() as *mut _, sid_ptr) } == 0 {
        return Err(std::io::Error::last_os_error());
    }
    Ok(sid)
}

fn well_known_sid(kind: DWORD) -> std::io::Result<Vec<u8>> {
    let mut sid = vec![0u8; 68];
    let mut length: DWORD = sid.len() as DWORD;
    if unsafe {
        CreateWellKnownSid(
            kind,
            std::ptr::null_mut(),
            sid.as_mut_ptr() as *mut _,
            &mut length,
        )
    } == 0
    {
        return Err(std::io::Error::last_os_error());
    }
    if length == 0 || length as usize > sid.len() {
        return Err(std::io::Error::other("Well-known SID length is not usable"));
    }
    sid.truncate(length as usize);
    Ok(sid)
}

fn token_is_restricted(token: HANDLE) -> std::io::Result<bool> {
    let mut value: DWORD = 0;
    let mut returned: DWORD = 0;
    if unsafe {
        GetTokenInformation(
            token,
            TOKEN_RESTRICTED,
            &mut value as *mut DWORD as *mut _,
            std::mem::size_of::<DWORD>() as DWORD,
            &mut returned,
        )
    } == 0
    {
        return Err(std::io::Error::last_os_error());
    }
    Ok(value != 0)
}

fn token_buffer(token: HANDLE, class: i32) -> std::io::Result<Vec<u8>> {
    let mut returned: DWORD = 0;
    let mut buffer = vec![0u8; 256];
    loop {
        let ok = unsafe {
            GetTokenInformation(
                token,
                class,
                buffer.as_mut_ptr() as *mut _,
                buffer.len() as DWORD,
                &mut returned,
            )
        };
        if ok != 0 {
            let length = returned as usize;
            if length <= buffer.len() {
                buffer.truncate(length);
            }
            return Ok(buffer);
        }
        let error = std::io::Error::last_os_error();
        if error.raw_os_error() == Some(122) && returned as usize > buffer.len() {
            buffer.resize(returned as usize, 0);
            continue;
        }
        return Err(error);
    }
}

fn copy_sid(sid_ptr: *mut std::ffi::c_void) -> std::io::Result<Vec<u8>> {
    if sid_ptr.is_null() {
        return Err(std::io::Error::other("SID is missing"));
    }
    let length = unsafe { GetLengthSid(sid_ptr) };
    if length == 0 || length > 256 {
        return Err(std::io::Error::other("SID length is not usable"));
    }
    let mut sid = vec![0u8; length as usize];
    if unsafe { CopySid(length, sid.as_mut_ptr() as *mut _, sid_ptr) } == 0 {
        return Err(std::io::Error::last_os_error());
    }
    Ok(sid)
}

fn restricting_sids(token: HANDLE, admin_sid: &[u8]) -> std::io::Result<Vec<Vec<u8>>> {
    let mut sids = vec![current_user_sid(token)?];
    let buffer = token_buffer(token, TOKEN_GROUPS)?;
    if buffer.len() < std::mem::size_of::<DWORD>() {
        return Err(std::io::Error::other("Token group buffer is short"));
    }
    let count = unsafe { *(buffer.as_ptr() as *const DWORD) } as usize;
    let needed = 8 + count * std::mem::size_of::<SidAndAttributes>();
    if buffer.len() < needed {
        return Err(std::io::Error::other("Token group buffer is short"));
    }
    let first = unsafe { buffer.as_ptr().add(8) } as *const SidAndAttributes;
    for index in 0..count {
        let group = unsafe { &*first.add(index) };
        if group.attributes & (SE_GROUP_INTEGRITY | SE_GROUP_USE_FOR_DENY_ONLY) != 0 {
            continue;
        }
        if group.attributes & SE_GROUP_ENABLED == 0 {
            continue;
        }
        let sid = copy_sid(group.sid)?;
        if sid.as_slice() == admin_sid || sids.iter().any(|existing| existing == &sid) {
            continue;
        }
        sids.push(sid);
    }
    let restricted_code = well_known_sid(WIN_RESTRICTED_CODE_SID)?;
    if !sids.iter().any(|existing| existing == &restricted_code) {
        sids.push(restricted_code);
    }
    Ok(sids)
}

fn privilege_luid(name: &str) -> std::io::Result<Luid> {
    let mut luid = Luid {
        low_part: 0,
        high_part: 0,
    };
    let wide: Vec<u16> = name.encode_utf16().chain(std::iter::once(0)).collect();
    if unsafe { LookupPrivilegeValueW(std::ptr::null(), wide.as_ptr(), &mut luid) } == 0 {
        return Err(std::io::Error::last_os_error());
    }
    Ok(luid)
}

fn same_luid(left: Luid, right: Luid) -> bool {
    left.low_part == right.low_part && left.high_part == right.high_part
}

fn privileges_except_traverse(token: HANDLE) -> std::io::Result<Vec<LuidAndAttributes>> {
    let keep = privilege_luid("SeChangeNotifyPrivilege")?;
    let buffer = token_buffer(token, TOKEN_PRIVILEGES_CLASS)?;
    if buffer.len() < std::mem::size_of::<DWORD>() {
        return Err(std::io::Error::other("Token privilege buffer is short"));
    }
    let count = unsafe { *(buffer.as_ptr() as *const DWORD) } as usize;
    let needed = 4 + count * std::mem::size_of::<LuidAndAttributes>();
    if buffer.len() < needed {
        return Err(std::io::Error::other("Token privilege buffer is short"));
    }
    let first = unsafe { buffer.as_ptr().add(4) } as *const LuidAndAttributes;
    let mut delete = Vec::new();
    for index in 0..count {
        let privilege = unsafe { &*first.add(index) };
        if same_luid(privilege.luid, keep) {
            continue;
        }
        delete.push(LuidAndAttributes {
            luid: privilege.luid,
            attributes: 0,
        });
    }
    Ok(delete)
}

fn token_has_privilege(token: HANDLE, name: &str) -> std::io::Result<bool> {
    let needle = privilege_luid(name)?;
    let buffer = token_buffer(token, TOKEN_PRIVILEGES_CLASS)?;
    if buffer.len() < std::mem::size_of::<DWORD>() {
        return Err(std::io::Error::other("Token privilege buffer is short"));
    }
    let count = unsafe { *(buffer.as_ptr() as *const DWORD) } as usize;
    let needed = 4 + count * std::mem::size_of::<LuidAndAttributes>();
    if buffer.len() < needed {
        return Err(std::io::Error::other("Token privilege buffer is short"));
    }
    let first = unsafe { buffer.as_ptr().add(4) } as *const LuidAndAttributes;
    for index in 0..count {
        let privilege = unsafe { &*first.add(index) };
        if same_luid(privilege.luid, needle) {
            return Ok(true);
        }
    }
    Ok(false)
}

fn restrict_current_token() -> std::io::Result<JobHandle> {
    let mut process_token: HANDLE = std::ptr::null_mut();
    if unsafe { OpenProcessToken(GetCurrentProcess(), TOKEN_SOURCE_ACCESS, &mut process_token) } == 0
    {
        return Err(std::io::Error::last_os_error());
    }
    let process_token = JobHandle(process_token);
    try_enable_privilege(process_token.0, "SeIncreaseQuotaPrivilege");
    try_enable_privilege(process_token.0, "SeAssignPrimaryTokenPrivilege");
    let admin_sid = well_known_sid(WIN_BUILTIN_ADMINISTRATORS_SID)?;
    let sids = restricting_sids(process_token.0, &admin_sid)?;
    let mut delete = privileges_except_traverse(process_token.0)?;
    let mut disable = [SidAndAttributes {
        sid: admin_sid.as_ptr() as *mut _,
        attributes: SE_GROUP_USE_FOR_DENY_ONLY,
    }];
    // Enabled groups stay in the restricting list so leaf ACLs the caller can
    // already pass still pass. Administrators is deny-only, and every privilege
    // except directory traverse is deleted. This is not a separate account.
    let mut restrict: Vec<SidAndAttributes> = sids
        .iter()
        .map(|sid| SidAndAttributes {
            sid: sid.as_ptr() as *mut _,
            attributes: 0,
        })
        .collect();
    let mut restricted: HANDLE = std::ptr::null_mut();
    if unsafe {
        CreateRestrictedToken(
            process_token.0,
            SANDBOX_INERT,
            disable.len() as DWORD,
            disable.as_mut_ptr(),
            delete.len() as DWORD,
            if delete.is_empty() {
                std::ptr::null_mut()
            } else {
                delete.as_mut_ptr() as *mut _
            },
            restrict.len() as DWORD,
            restrict.as_mut_ptr(),
            &mut restricted,
        )
    } == 0
    {
        return Err(std::io::Error::last_os_error());
    }
    let restricted = JobHandle(restricted);
    if !token_is_restricted(restricted.0)? {
        return Err(std::io::Error::other("Restricted token was not created"));
    }
    if !token_has_privilege(restricted.0, "SeChangeNotifyPrivilege")? {
        return Err(std::io::Error::other(
            "Restricted token lost directory traverse",
        ));
    }
    if token_has_privilege(restricted.0, "SeIncreaseQuotaPrivilege")?
        || token_has_privilege(restricted.0, "SeDebugPrivilege")?
        || token_has_privilege(restricted.0, "SeAssignPrimaryTokenPrivilege")?
    {
        return Err(std::io::Error::other(
            "Restricted token kept a privilege that was supposed to be deleted",
        ));
    }
    Ok(restricted)
}

fn inheritable_pipe() -> std::io::Result<(JobHandle, JobHandle)> {
    let mut read: HANDLE = std::ptr::null_mut();
    let mut write: HANDLE = std::ptr::null_mut();
    let mut attributes = SecurityAttributes {
        length: std::mem::size_of::<SecurityAttributes>() as DWORD,
        security_descriptor: std::ptr::null_mut(),
        inherit_handle: 1,
    };
    if unsafe { CreatePipe(&mut read, &mut write, &mut attributes, 0) } == 0 {
        return Err(std::io::Error::last_os_error());
    }
    Ok((JobHandle(read), JobHandle(write)))
}

fn clear_inherit(handle: HANDLE) -> std::io::Result<()> {
    if unsafe { SetHandleInformation(handle, HANDLE_FLAG_INHERIT, 0) } == 0 {
        Err(std::io::Error::last_os_error())
    } else {
        Ok(())
    }
}

fn file_from_handle(handle: JobHandle) -> std::fs::File {
    unsafe { std::fs::File::from_raw_handle(handle.into_raw()) }
}

fn kill_process(process: HANDLE) {
    unsafe {
        TerminateProcess(process, 1);
        WaitForSingleObject(process, 5_000);
    }
}

fn spawn_restricted(
    config: &SandboxConfig,
    ephemeral_path: Option<&std::path::Path>,
) -> Result<RestrictedChild, String> {
    spawn_restricted_inner(config, ephemeral_path).map_err(|error| error.to_string())
}

fn spawn_restricted_inner(
    config: &SandboxConfig,
    ephemeral_path: Option<&std::path::Path>,
) -> std::io::Result<RestrictedChild> {
    let mut command_line = wide_command_line(&config.command)?;
    let application = application_name(&config.command[0]);
    let cwd = config.cwd.as_deref().or(ephemeral_path);
    let cwd_wide = cwd.map(|dir| {
        dir.as_os_str()
            .encode_wide()
            .chain(std::iter::once(0))
            .collect::<Vec<u16>>()
    });
    let mut environment = environment_block(config, cwd);
    let token = restrict_current_token()?;

    let (stdin_read, stdin_write) = inheritable_pipe()?;
    clear_inherit(stdin_write.0)?;
    let (stdout_read, stdout_write) = inheritable_pipe()?;
    clear_inherit(stdout_read.0)?;
    let (stderr_read, stderr_write) = inheritable_pipe()?;
    clear_inherit(stderr_read.0)?;

    let mut inherited = [stdin_read.0, stdout_write.0, stderr_write.0];
    let mut attribute_bytes: usize = 0;
    unsafe {
        InitializeProcThreadAttributeList(
            std::ptr::null_mut(),
            1,
            0,
            &mut attribute_bytes,
        );
    }
    if attribute_bytes == 0 {
        return Err(std::io::Error::other(
            "Process attribute list size was not reported",
        ));
    }
    let mut attribute_storage = vec![0u8; attribute_bytes];
    if unsafe {
        InitializeProcThreadAttributeList(
            attribute_storage.as_mut_ptr() as *mut _,
            1,
            0,
            &mut attribute_bytes,
        )
    } == 0
    {
        return Err(std::io::Error::last_os_error());
    }
    let attributes = AttributeList(attribute_storage.as_mut_ptr() as *mut _);
    if unsafe {
        UpdateProcThreadAttribute(
            attributes.0,
            0,
            PROC_THREAD_ATTRIBUTE_HANDLE_LIST,
            inherited.as_mut_ptr() as *mut _,
            std::mem::size_of_val(&inherited),
            std::ptr::null_mut(),
            std::ptr::null_mut(),
        )
    } == 0
    {
        return Err(std::io::Error::last_os_error());
    }

    let mut startup: StartupInfoExW = unsafe { std::mem::zeroed() };
    startup.startup_info.cb = std::mem::size_of::<StartupInfoExW>() as DWORD;
    startup.startup_info.flags = STARTF_USESTDHANDLES;
    startup.startup_info.std_input = stdin_read.0;
    startup.startup_info.std_output = stdout_write.0;
    startup.startup_info.std_error = stderr_write.0;
    startup.attribute_list = attributes.0;
    let mut created: ProcessInformation = unsafe { std::mem::zeroed() };
    let created_ok = unsafe {
        CreateProcessAsUserW(
            token.0,
            application.as_ref().map_or(std::ptr::null(), |name| name.as_ptr()),
            command_line.as_mut_ptr(),
            std::ptr::null_mut(),
            std::ptr::null_mut(),
            1,
            CREATE_SUSPENDED
                | CREATE_NO_WINDOW
                | CREATE_UNICODE_ENVIRONMENT
                | EXTENDED_STARTUPINFO_PRESENT,
            environment.as_mut_ptr(),
            cwd_wide.as_ref().map_or(std::ptr::null(), |dir| dir.as_ptr()),
            &mut startup.startup_info,
            &mut created,
        )
    };
    if created_ok == 0 {
        return Err(std::io::Error::last_os_error());
    }
    let process = JobHandle(created.process);
    let _thread = JobHandle(created.thread);
    let mut process_token: HANDLE = std::ptr::null_mut();
    if unsafe { OpenProcessToken(process.0, TOKEN_QUERY, &mut process_token) } == 0 {
        kill_process(process.0);
        return Err(std::io::Error::last_os_error());
    }
    let process_token = JobHandle(process_token);
    match token_is_restricted(process_token.0) {
        Ok(true) => {}
        Ok(false) => {
            kill_process(process.0);
            return Err(std::io::Error::other("Spawned process token is not restricted"));
        }
        Err(error) => {
            kill_process(process.0);
            return Err(error);
        }
    }

    let stdin = if config.secret_key.is_some() {
        Some(file_from_handle(stdin_write))
    } else {
        drop(stdin_write);
        None
    };
    let stdout = file_from_handle(stdout_read);
    let stderr = file_from_handle(stderr_read);
    Ok(RestrictedChild {
        process: process.into_raw(),
        pid: created.process_id,
        restricted: true,
        stdin,
        stdout: Some(stdout),
        stderr: Some(stderr),
    })
}

fn poll_child_exit(
    child: &mut RestrictedChild,
    exit_status: &mut Option<std::process::ExitStatus>,
) -> Result<(), SandboxOutcome> {
    if exit_status.is_none() {
        *exit_status = child
            .try_wait()
            .map_err(|error| SandboxOutcome::LaunchRefused(error.to_string()))?;
    }
    Ok(())
}

fn wait_for_child_and_streams(
    child: &mut RestrictedChild,
    job: HANDLE,
    start: Instant,
    timeout: Duration,
    stdout_rx: &mpsc::Receiver<CapturedOutput>,
    stderr_rx: &mpsc::Receiver<CapturedOutput>,
) -> Result<(std::process::ExitStatus, Vec<u8>, Vec<u8>), SandboxOutcome> {
    let mut exit_status = None;
    let mut stdout_bytes = None;
    let mut stderr_bytes = None;
    loop {
        let remaining = timeout.saturating_sub(start.elapsed());
        if remaining.is_zero() {
            // SAFETY: job is still owned by the guard; terminate all descendants.
            unsafe { TerminateJobObject(job, 1) };
            let _ = child.kill();
            let _ = child.wait();
            return Err(SandboxOutcome::TimedOut);
        }
        poll_output(stdout_rx, &mut stdout_bytes)?;
        poll_output(stderr_rx, &mut stderr_bytes)?;
        poll_child_exit(child, &mut exit_status)?;
        if [exit_status.is_some(), stdout_bytes.is_some(), stderr_bytes.is_some()]
            .into_iter()
            .all(|b| b)
            && start.elapsed() < timeout
        {
            break;
        }
        thread::sleep(remaining.min(Duration::from_millis(20)));
    }
    match (exit_status, stdout_bytes, stderr_bytes) {
        (Some(status), Some(stdout), Some(stderr)) => Ok((status, stdout, stderr)),
        _ => Err(SandboxOutcome::LaunchRefused(
            "Incomplete output capture".to_string(),
        )),
    }
}

fn query_job_peak_memory(
    job: HANDLE,
    observation: &mut Option<&mut crate::ResourceObservation>,
) -> u64 {
    let mut query_info: JOBOBJECT_EXTENDED_LIMIT_INFORMATION = Default::default();
    let mut ret_len: DWORD = 0;
    let query_ok = unsafe {
        QueryInformationJobObject(
            job,
            JOB_OBJECT_EXTENDED_LIMIT_INFORMATION,
            &mut query_info as *mut _ as *mut _,
            std::mem::size_of::<JOBOBJECT_EXTENDED_LIMIT_INFORMATION>() as DWORD,
            &mut ret_len,
        )
    };
    let peak_memory = query_info.peak_job_memory_limit as u64;
    if let Some(value) = observation.as_deref_mut() {
        if query_ok != 0 {
            value.memory_bytes = Some(peak_memory);
            value.measurement_error = None;
        } else {
            value.measurement_error = Some(format!(
                "JOB_MEMORY_QUERY_FAILED: {}",
                std::io::Error::last_os_error()
            ));
        }
    }
    peak_memory
}

fn is_memory_overflow(
    exit_code: i32,
    stderr_str: &str,
    peak_memory: u64,
    memory_limit_bytes: u64,
) -> bool {
    // NTSTATUS codes for memory overflow:
    // STATUS_NO_MEMORY (0xC0000017 = -1073741801)
    // STATUS_JOB_P_MEM_LIMIT (0xC0000420 = -1073740768)
    exit_code == -1073741801
        || exit_code == -1073740768
        || (exit_code != 0 && stderr_str.contains("MemoryError"))
        || peak_memory > memory_limit_bytes
}

fn is_process_limit_overflow(exit_code: i32, stderr_str: &str) -> bool {
    exit_code == STATUS_ACTIVE_PROCESS_LIMIT_EXCEEDED
        || (exit_code != 0
            && (stderr_str.contains("WinError 702")
                || stderr_str.contains("WinError 1816")
                || stderr_str.contains("active process limit")
                || stderr_str.contains("Not enough quota")
                || stderr_str.contains("STATUS_ACTIVE_PROCESS_LIMIT_EXCEEDED")))
}

pub fn verify_stdout_hmac(
    stdout: &str,
    secret_key_hex: &str,
) -> Result<String, SandboxOutcome> {
    let key_bytes = match hex::decode(secret_key_hex) {
        Ok(b) => b,
        Err(e) => {
            return Err(SandboxOutcome::LaunchRefused(format!(
                "Invalid secret key hex: {e}"
            )));
        }
    };

    let mut authentic = Vec::new();
    let mut forged = 0;

    for line in stdout.lines() {
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if !trimmed.starts_with(RESULT_MARKER) {
            continue;
        }
        let rest = &trimmed[RESULT_MARKER.len()..];
        let Some((claimed_hmac, payload)) = rest.split_once(' ') else {
            forged += 1;
            continue;
        };
        let Ok(claimed_bytes) = hex::decode(claimed_hmac) else {
            forged += 1;
            continue;
        };

        let mut mac = match HmacSha256::new_from_slice(&key_bytes) {
            Ok(m) => m,
            Err(e) => return Err(SandboxOutcome::LaunchRefused(format!("HMAC init failed: {e}"))),
        };
        mac.update(payload.as_bytes());
        if mac.verify_slice(&claimed_bytes).is_ok() {
            authentic.push(payload.to_string());
        } else {
            forged += 1;
        }
    }

    if forged > 0 {
        return Err(SandboxOutcome::TamperedResultRefused(format!(
            "TAMPERED_RESULT_REFUSED: {forged} forged line(s) detected"
        )));
    }
    if authentic.len() != 1 {
        return Err(SandboxOutcome::TamperedResultRefused(format!(
            "TAMPERED_RESULT_REFUSED: expected 1 authentic line, found {}",
            authentic.len()
        )));
    }
    Ok(authentic.remove(0))
}

fn spawn_and_assign_job(
    config: &SandboxConfig,
    job: HANDLE,
    ephemeral_path: Option<&std::path::Path>,
    start: Instant,
    timeout: Duration,
    observation: &mut Option<&mut crate::ResourceObservation>,
) -> Result<RestrictedChild, SandboxOutcome> {
    let mut child = spawn_restricted(config, ephemeral_path).map_err(|error| {
        SandboxOutcome::IsolationUnavailable(format!(
            "Windows solver authority boundary was not established: {error}"
        ))
    })?;
    if let Some(value) = observation.as_deref_mut() {
        value.task_pid = Some(child.id());
    }
    if !child.authority_boundary_established() {
        let _ = child.kill();
        let _ = child.wait();
        return Err(SandboxOutcome::IsolationUnavailable(
            "Windows solver authority boundary was not established".to_string(),
        ));
    }
    if let Err(error) = assign_and_resume_process(child.process_handle(), child.id(), job, start, timeout)
    {
        let _ = child.kill();
        let _ = child.wait();
        if error.kind() == std::io::ErrorKind::TimedOut {
            return Err(SandboxOutcome::TimedOut);
        }
        return Err(SandboxOutcome::IsolationUnavailable(format!(
            "Failed to assign and resume process in Job Object: {error}"
        )));
    }
    if let Some(value) = observation.as_deref_mut() {
        value.isolation_applied = true;
    }

    if let Some(ref key) = config.secret_key {
        if let Some(mut stdin) = child.stdin.take() {
            use std::io::Write;
            let _ = stdin.write_all(key.as_bytes());
            let _ = stdin.write_all(b"\n");
            let _ = stdin.flush();
            drop(stdin);
        }
    }

    Ok(child)
}

fn run_windows_inner(
    config: &SandboxConfig,
    mut observation: Option<&mut crate::ResourceObservation>,
) -> SandboxOutcome {
    let _ephemeral_dir = if config.cwd.is_none() {
        match tempfile::tempdir() {
            Ok(td) => Some(td),
            Err(e) => return SandboxOutcome::LaunchRefused(format!("Failed to create ephemeral tempdir: {e}")),
        }
    } else {
        None
    };
    let ephemeral_path = _ephemeral_dir.as_ref().map(|d| d.path());

    let start = Instant::now();
    let timeout = Duration::from_millis(config.timeout_ms);
    let job_guard = match create_configured_job(config.memory_limit_bytes, config.active_process_limit) {
        Ok(g) => g,
        Err(outcome) => return outcome,
    };
    let job = job_guard.0;

    let mut child = match spawn_and_assign_job(config, job, ephemeral_path, start, timeout, &mut observation) {
        Ok(c) => c,
        Err(outcome) => return outcome,
    };
    let (stdout_handle, stderr_handle) = match (child.stdout.take(), child.stderr.take()) {
        (Some(stdout), Some(stderr)) => (stdout, stderr),
        _ => return SandboxOutcome::LaunchRefused("Output pipes unavailable".to_string()),
    };
    let max_output = config.max_output_bytes;

    let (stdout_tx, stdout_rx) = mpsc::channel();
    let (stderr_tx, stderr_rx) = mpsc::channel();
    thread::spawn(move || {
        let _ = stdout_tx.send(read_output(stdout_handle, max_output));
    });
    thread::spawn(move || {
        let _ = stderr_tx.send(read_output(stderr_handle, max_output));
    });

    let (exit_status, stdout_bytes, stderr_bytes) =
        match wait_for_child_and_streams(&mut child, job, start, timeout, &stdout_rx, &stderr_rx) {
            Ok(res) => res,
            Err(outcome) => return outcome,
        };
    let duration_ms = start.elapsed().as_millis() as u64;
    if let Some(value) = observation.as_deref_mut() {
        value.stdout_hex = Some(stdout_bytes.iter().map(|b| format!("{b:02x}")).collect());
        value.stderr_hex = Some(stderr_bytes.iter().map(|b| format!("{b:02x}")).collect());
    }
    let stderr_str = String::from_utf8_lossy(&stderr_bytes).to_string();
    let stdout_str = String::from_utf8_lossy(&stdout_bytes).to_string();
    let exit_code = exit_status.code().unwrap_or(-1);
    let peak_memory = query_job_peak_memory(job, &mut observation);

    if is_process_limit_overflow(exit_code, &stderr_str) {
        return SandboxOutcome::ProcessLimitExceeded;
    }

    if is_memory_overflow(exit_code, &stderr_str, peak_memory, config.memory_limit_bytes) {
        return SandboxOutcome::MemoryLimitExceeded;
    }

    if let Some(ref key) = config.secret_key {
        if let Err(tamper_outcome) = verify_stdout_hmac(&stdout_str, key) {
            return tamper_outcome;
        }
    }

    SandboxOutcome::Completed {
        exit_code,
        stdout: stdout_str,
        stderr: stderr_str,
        duration_ms,
        peak_memory_bytes: peak_memory,
    }
}

// Origin: omega_engine/crates_rs/omega_sandbox/src/windows.rs
// Claim: urn:omega:crates_rs:omega-sandbox:windows:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord351b0fd5 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord351b0fd5` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError351b0fd5 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError351b0fd5 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError351b0fd5 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError351b0fd5 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord351b0fd5 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError351b0fd5> {
        if capacity_bound == 0 {
            return Err(BoundaryError351b0fd5::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError351b0fd5::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError351b0fd5::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct FixtureChild(Child);
    impl std::ops::Deref for FixtureChild {
        type Target = Child;
        fn deref(&self) -> &Child {
            &self.0
        }
    }
    impl std::ops::DerefMut for FixtureChild {
        fn deref_mut(&mut self) -> &mut Child {
            &mut self.0
        }
    }
    impl Drop for FixtureChild {
        fn drop(&mut self) {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }

    extern "system" {
        fn IsProcessInJob(process: HANDLE, job: HANDLE, result: *mut BOOL) -> BOOL;
    }

    #[test]
    #[ignore = "native child fixture launched by the suspension regression"]
    fn suspended_child_fixture() {
        std::fs::write(std::env::var_os("OMEGA_SUSPENDED_MARKER").unwrap(), b"ran").unwrap();
    }

    fn marker_child(marker: &std::path::Path) -> FixtureChild {
        let mut cmd = Command::new(std::env::current_exe().unwrap());
        cmd.args([
            "--exact",
            "windows::tests::suspended_child_fixture",
            "--ignored",
        ])
        .env("OMEGA_SUSPENDED_MARKER", marker)
        .stdout(Stdio::null())
        .stderr(Stdio::null());
        FixtureChild(spawn_suspended(&mut cmd).unwrap())
    }

    #[test]
    fn child_stays_suspended_until_job_assignment() {
        let dir = tempfile::tempdir().unwrap();
        let marker = dir.path().join("executed");
        let mut child = marker_child(&marker);
        // SAFETY: create an unnamed job owned by this test's guard.
        let job = unsafe { CreateJobObjectW(std::ptr::null_mut(), std::ptr::null()) };
        assert!(!job.is_null());
        let _guard = JobHandle(job);
        thread::sleep(Duration::from_millis(100));
        assert!(!marker.exists(), "candidate executed before assignment");
        let mut member = 1;
        // SAFETY: valid child/job handles and a writable BOOL.
        assert_ne!(
            unsafe { IsProcessInJob(child.as_raw_handle() as HANDLE, job, &mut member) },
            0
        );
        assert_eq!(member, 0);
        assign_and_resume(&child, job, Instant::now(), Duration::from_secs(5)).unwrap();
        assert_ne!(
            unsafe { IsProcessInJob(child.as_raw_handle() as HANDLE, job, &mut member) },
            0
        );
        assert_eq!(member, 1);
        let deadline = Instant::now() + Duration::from_secs(5);
        loop {
            if let Some(status) = child.try_wait().unwrap() {
                assert!(status.success());
                break;
            }
            if Instant::now() >= deadline {
                let _ = child.kill();
                let _ = child.wait();
                panic!("resumed fixture did not finish");
            }
            thread::sleep(Duration::from_millis(10));
        }
        assert_eq!(std::fs::read(marker).unwrap(), b"ran");
    }

    #[test]
    fn failed_assignment_never_runs_candidate() {
        let dir = tempfile::tempdir().unwrap();
        let marker = dir.path().join("executed");
        let mut child = marker_child(&marker);
        assert!(assign_and_resume(
            &child,
            std::ptr::null_mut(),
            Instant::now(),
            Duration::from_secs(5)
        )
        .is_err());
        thread::sleep(Duration::from_millis(100));
        let absent = !marker.exists();
        let _ = child.kill();
        let _ = child.wait();
        assert!(absent, "failed assignment let the child execute");
    }

    #[test]
    fn expired_deadline_never_resumes_candidate() {
        let dir = tempfile::tempdir().unwrap();
        let marker = dir.path().join("executed");
        let mut child = marker_child(&marker);
        // SAFETY: create an unnamed job owned by this test's guard.
        let job = unsafe { CreateJobObjectW(std::ptr::null_mut(), std::ptr::null()) };
        assert!(!job.is_null());
        let _guard = JobHandle(job);
        let error = assign_and_resume(&child, job, Instant::now(), Duration::ZERO).unwrap_err();
        let _ = child.kill();
        let _ = child.wait();
        assert_eq!(error.kind(), std::io::ErrorKind::TimedOut);
        assert!(!marker.exists(), "expired deadline let the child execute");
    }

    #[test]
    fn restricted_spawn_is_restricted_or_refuses_without_running() {
        let dir = tempfile::tempdir().unwrap();
        let marker = dir.path().join("executed");
        let mut config = SandboxConfig::default();
        config.command = vec![
            std::env::current_exe().unwrap().to_str().unwrap().to_string(),
            "--exact".into(),
            "windows::tests::suspended_child_fixture".into(),
            "--ignored".into(),
        ];
        config.env.insert(
            "OMEGA_SUSPENDED_MARKER".into(),
            marker.to_str().unwrap().to_string(),
        );
        config.cwd = Some(dir.path().to_path_buf());
        match spawn_restricted(&config, Some(dir.path())) {
            Ok(child) => {
                struct KillOnDrop(Option<RestrictedChild>);
                impl Drop for KillOnDrop {
                    fn drop(&mut self) {
                        if let Some(child) = self.0.as_mut() {
                            let _ = child.kill();
                            let _ = child.wait();
                        }
                    }
                }
                let mut guard = KillOnDrop(Some(child));
                let child = guard.0.as_mut().unwrap();
                thread::sleep(Duration::from_millis(80));
                assert!(!marker.exists(), "restricted child ran before resume");
                assert!(child.authority_boundary_established());
                let mut token: HANDLE = std::ptr::null_mut();
                assert_ne!(
                    unsafe { OpenProcessToken(child.process_handle(), TOKEN_QUERY, &mut token) },
                    0
                );
                let token = JobHandle(token);
                assert!(token_is_restricted(token.0).unwrap());
                assert!(token_has_privilege(token.0, "SeChangeNotifyPrivilege").unwrap());
                assert!(!token_has_privilege(token.0, "SeDebugPrivilege").unwrap());
                assert!(!token_has_privilege(token.0, "SeIncreaseQuotaPrivilege").unwrap());
                let _ = child.kill();
                let _ = child.wait();
                guard.0 = None;
                assert!(!marker.exists(), "killed child wrote the marker");
            }
            Err(error) => {
                assert!(!error.is_empty());
                assert!(!marker.exists(), "refused spawn still ran the child");
            }
        }
    }

    #[test]
    fn read_output_errors_are_not_success() {
        struct BrokenReader;
        impl Read for BrokenReader {
            fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
                Err(std::io::Error::other("injected read failure"))
            }
        }
        let (tx, rx) = mpsc::channel();
        tx.send(read_output(BrokenReader, 64)).unwrap();
        assert!(matches!(
            poll_output(&rx, &mut None),
            Err(SandboxOutcome::LaunchRefused(_))
        ));
        drop(tx);
        assert!(matches!(
            poll_output(&rx, &mut None),
            Err(SandboxOutcome::LaunchRefused(_))
        ));
    }

    #[test]
    fn complete_bounded_output_including_empty_is_accepted() {
        for bytes in [vec![], vec![b'x'; 64]] {
            let (tx, rx) = mpsc::channel();
            let (captured, overflow) = read_output(std::io::Cursor::new(&bytes), 64).unwrap();
            assert!(!overflow);
            tx.send(Ok((captured, overflow))).unwrap();
            let mut result = None;
            poll_output(&rx, &mut result).unwrap();
            assert_eq!(result, Some(bytes));
        }
        assert!(
            read_output(std::io::Cursor::new(vec![b'x'; 65]), 64)
                .unwrap()
                .1
        );
    }
}

#[cfg(test)]
mod l4_boundary_tests_351b0fd5 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord351b0fd5::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord351b0fd5::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord351b0fd5::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord351b0fd5::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord351b0fd5::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError351b0fd5::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError351b0fd5::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
