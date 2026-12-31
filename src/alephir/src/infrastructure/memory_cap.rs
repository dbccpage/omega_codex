//! Process memory cap for `aleph-ir` ("max memory"), modelled on SQL
//! Server's `max server memory` setting.
//!
//! AuthorityEffect: None.
//!
//! One number bounds the run. It comes from, in order: `--max-memory SIZE`
//! anywhere on the command line, the `ALEPH_IR_MAX_MEMORY` environment
//! variable, or the default of 2 GiB. `SIZE` needs a unit (`512M`, `2G`,
//! `1.5G`, `64GiB`, `1T`; units are binary) or the word `unlimited`.
//!
//! The cap is split three ways:
//!
//! - **Rust heap.** A counting global allocator ([`CountingAlloc`], installed
//!   by the `aleph-ir` binary) keeps the live heap below `rust_hard_bytes`.
//!   Commands check [`over_soft`] at their batch boundaries and spill
//!   (commit and stop with a resumable partial receipt) or refuse with
//!   `memory-cap-exceeded`. If an allocation would still cross the hard
//!   line, the allocator calls the binary's trip handler, which prints one
//!   `memory-cap-exceeded` refusal envelope and exits with code 11. Nothing
//!   aborts, and SQLite rolls back the open transaction on the next open.
//! - **SQLite.** Every connection gets `PRAGMA hard_heap_limit` and a page
//!   cache bound from `sqlite_bytes`, and sorts spill to temp files. SQLite
//!   reports `SQLITE_NOMEM`, which surfaces as `memory-cap-exceeded`.
//! - **Child processes** (the Lean exporter, the replay verifier). Their
//!   resident set is sampled while they run; [`ChildWatch`] kills a child
//!   whose group pushes parent heap plus all children over the cap, and the
//!   job fails with `*-memory-cap`. New children wait for headroom first.
//!   Sampling works on Linux (`/proc`, whole process group) and Windows
//!   (working set of the direct child); elsewhere children are not bounded.
//!
//! Before [`install`] runs (library use, unit tests) every limit is off and
//! behaviour is exactly as before this module existed.

#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};

pub const ENV_VAR: &str = "ALEPH_IR_MAX_MEMORY";
pub const FLAG: &str = "--max-memory";
pub const DEFAULT_MAX_MEMORY_BYTES: u64 = 2 << 30;
/// Below this the process cannot even load its tables; refuse at parse time.
pub const MIN_MAX_MEMORY_BYTES: u64 = 64 << 20;
pub const REFUSAL_CODE: &str = "memory-cap-exceeded";

const KIB: u64 = 1 << 10;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CapSetting {
    Bytes(u64),
    Unlimited,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CapSource {
    Flag,
    Env,
    Default,
}

impl CapSource {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Flag => "flag",
            Self::Env => "env",
            Self::Default => "default",
        }
    }
}

/// How a cap of `total` bytes is shared out.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CapPlan {
    pub total_bytes: u64,
    pub sqlite_bytes: u64,
    pub rust_hard_bytes: u64,
    pub rust_soft_bytes: u64,
}

impl CapPlan {
    /// SQLite gets a quarter, at most 1 GiB; the Rust heap gets the rest,
    /// with a soft line at 80 % of its share for batch-boundary checks.
    pub fn for_total(total: u64) -> Self {
        let sqlite = (total / 4).min(1 << 30);
        let rust_hard = total - sqlite;
        Self {
            total_bytes: total,
            sqlite_bytes: sqlite,
            rust_hard_bytes: rust_hard,
            rust_soft_bytes: rust_hard / 5 * 4,
        }
    }
}

/// Parse `SIZE`: a decimal number with a binary unit (K, M, G, T, with an
/// optional `B` or `iB`), or `unlimited`. A bare number is refused, so a
/// value meant as megabytes is never read as bytes.
pub fn parse_size(raw: &str) -> Result<CapSetting, String> {
    let s = raw.trim();
    if s.eq_ignore_ascii_case("unlimited") {
        return Ok(CapSetting::Unlimited);
    }
    let split = s
        .find(|c: char| !(c.is_ascii_digit() || c == '.'))
        .ok_or_else(|| format!("{FLAG} {raw:?}: a unit is required (for example 512M, 2G, 1T, or unlimited)"))?;
    let (num, unit) = s.split_at(split);
    let unit = unit.trim().to_ascii_uppercase();
    let shift = match unit.trim_end_matches("IB").trim_end_matches('B') {
        "K" => 10,
        "M" => 20,
        "G" => 30,
        "T" => 40,
        _ => return Err(format!("{FLAG} {raw:?}: unknown unit {unit:?} (use K, M, G or T)")),
    };
    // Exact decimal: integer part and up to 6 fraction digits, no floats.
    let (int_part, frac_part) = match num.split_once('.') {
        Some((i, f)) => (i, f),
        None => (num, ""),
    };
    if int_part.is_empty() && frac_part.is_empty() || frac_part.contains('.') || frac_part.len() > 6 {
        return Err(format!("{FLAG} {raw:?}: malformed number"));
    }
    let int: u64 = if int_part.is_empty() { 0 } else { int_part.parse().map_err(|_| format!("{FLAG} {raw:?}: malformed number"))? };
    let frac_digits = frac_part.len() as u32;
    let frac: u64 = if frac_part.is_empty() { 0 } else { frac_part.parse().map_err(|_| format!("{FLAG} {raw:?}: malformed number"))? };
    let unit_bytes: u128 = 1u128 << shift;
    let scale = 10u128.pow(frac_digits);
    let bytes = (int as u128) * unit_bytes + (frac as u128) * unit_bytes / scale;
    let bytes = u64::try_from(bytes).map_err(|_| format!("{FLAG} {raw:?}: too large"))?;
    if bytes < MIN_MAX_MEMORY_BYTES {
        return Err(format!(
            "{FLAG} {raw:?}: below the minimum of {} MiB",
            MIN_MAX_MEMORY_BYTES >> 20
        ));
    }
    Ok(CapSetting::Bytes(bytes))
}

/// Take `--max-memory SIZE` / `--max-memory=SIZE` out of `args` (wherever
/// it is, so every subcommand accepts it) and resolve the setting.
pub fn resolve(args: &mut Vec<String>, env: Option<&str>) -> Result<(CapSetting, CapSource), String> {
    let mut flag_val: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        if args[i] == FLAG {
            if i + 1 >= args.len() {
                return Err(format!("missing value for {FLAG}"));
            }
            if flag_val.is_some() {
                return Err(format!("{FLAG} given twice"));
            }
            flag_val = Some(args.remove(i + 1));
            args.remove(i);
        } else if let Some(v) = args[i].strip_prefix("--max-memory=") {
            if flag_val.is_some() {
                return Err(format!("{FLAG} given twice"));
            }
            flag_val = Some(v.to_owned());
            args.remove(i);
        } else {
            i += 1;
        }
    }
    if let Some(v) = flag_val {
        return parse_size(&v).map(|c| (c, CapSource::Flag));
    }
    match env.map(str::trim).filter(|v| !v.is_empty()) {
        Some(v) => parse_size(v).map(|c| (c, CapSource::Env)).map_err(|e| format!("{ENV_VAR}: {e}")),
        None => Ok((CapSetting::Bytes(DEFAULT_MAX_MEMORY_BYTES), CapSource::Default)),
    }
}

// ---------------------------------------------------------------------------
// Counting allocator
// ---------------------------------------------------------------------------

static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);
static HARD: AtomicUsize = AtomicUsize::new(usize::MAX);
static SOFT: AtomicUsize = AtomicUsize::new(usize::MAX);
static TOTAL: AtomicU64 = AtomicU64::new(0);
static SQLITE: AtomicU64 = AtomicU64::new(0);
static TRIPPED: AtomicBool = AtomicBool::new(false);
static TRIP_HANDLER: OnceLock<fn(usize, usize)> = OnceLock::new();

/// Global allocator that counts live bytes and enforces the hard line.
pub struct CountingAlloc;

#[inline]
fn account(size: usize) -> bool {
    let now = LIVE.fetch_add(size, Ordering::Relaxed).saturating_add(size);
    if now > HARD.load(Ordering::Relaxed) && !TRIPPED.load(Ordering::Relaxed) {
        // Once tripped, allocation passes through so the handler can
        // format and print its refusal before exiting.
        if !TRIPPED.swap(true, Ordering::SeqCst) {
            LIVE.fetch_sub(size, Ordering::Relaxed);
            return false;
        }
    }
    let mut peak = PEAK.load(Ordering::Relaxed);
    while now > peak {
        match PEAK.compare_exchange_weak(peak, now, Ordering::Relaxed, Ordering::Relaxed) {
            Ok(_) => break,
            Err(p) => peak = p,
        }
    }
    true
}

#[cold]
fn trip(requested: usize) -> ! {
    let live = LIVE.load(Ordering::Relaxed);
    if let Some(h) = TRIP_HANDLER.get() {
        h(requested, live);
    }
    // The handler is meant to exit; if none is set, still exit cleanly.
    std::process::exit(11)
}

// SAFETY: every method forwards to `System` with the caller's layout, and
// only adds atomic bookkeeping; `trip` never returns.
unsafe impl GlobalAlloc for CountingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if !account(layout.size()) {
            trip(layout.size());
        }
        System.alloc(layout)
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        if !account(layout.size()) {
            trip(layout.size());
        }
        System.alloc_zeroed(layout)
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        System.dealloc(ptr, layout);
        LIVE.fetch_sub(layout.size(), Ordering::Relaxed);
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        if new_size > layout.size() {
            if !account(new_size - layout.size()) {
                trip(new_size - layout.size());
            }
        } else {
            LIVE.fetch_sub(layout.size() - new_size, Ordering::Relaxed);
        }
        System.realloc(ptr, layout, new_size)
    }
}

/// Turn the limits on. `handler(requested, live)` must print the refusal
/// and exit; it runs at most once.
pub fn install(setting: CapSetting, handler: fn(usize, usize)) {
    let _ = TRIP_HANDLER.set(handler);
    if let CapSetting::Bytes(total) = setting {
        let plan = CapPlan::for_total(total);
        TOTAL.store(total, Ordering::SeqCst);
        SQLITE.store(plan.sqlite_bytes, Ordering::SeqCst);
        SOFT.store(usize::try_from(plan.rust_soft_bytes).unwrap_or(usize::MAX), Ordering::SeqCst);
        HARD.store(usize::try_from(plan.rust_hard_bytes).unwrap_or(usize::MAX), Ordering::SeqCst);
    }
}

/// Total cap in bytes, or `None` when unlimited or not installed.
pub fn cap_bytes() -> Option<u64> {
    Some(TOTAL.load(Ordering::Relaxed)).filter(|&t| t > 0)
}

/// SQLite's share in bytes, or `None` when unlimited or not installed.
pub fn sqlite_bytes() -> Option<u64> {
    Some(SQLITE.load(Ordering::Relaxed)).filter(|&t| t > 0)
}

pub fn heap_in_use() -> usize {
    LIVE.load(Ordering::Relaxed)
}

pub fn peak_heap() -> usize {
    PEAK.load(Ordering::Relaxed)
}

pub fn soft_limit() -> Option<usize> {
    Some(SOFT.load(Ordering::Relaxed)).filter(|&s| s != usize::MAX)
}

/// This process's resident set now: `/proc/self/statm` on Linux, the
/// working set on Windows, `None` elsewhere.
#[cfg(target_os = "linux")]
pub fn self_rss_bytes() -> Option<u64> {
    let s = std::fs::read_to_string("/proc/self/statm").ok()?;
    s.split_whitespace().nth(1)?.parse::<u64>().ok().map(|p| p * 4096)
}

#[cfg(windows)]
pub fn self_rss_bytes() -> Option<u64> {
    #[link(name = "kernel32")]
    extern "system" {
        fn GetCurrentProcess() -> *mut std::ffi::c_void;
    }
    // SAFETY: GetCurrentProcess returns a pseudo-handle that needs no close.
    let h = unsafe { GetCurrentProcess() };
    win_working_set(h)
}

#[cfg(not(any(target_os = "linux", windows)))]
pub fn self_rss_bytes() -> Option<u64> {
    None
}

static RSS_LAST: AtomicU64 = AtomicU64::new(0);
static RSS_AT_MS: AtomicU64 = AtomicU64::new(u64::MAX);
static EPOCH: OnceLock<Instant> = OnceLock::new();

/// Resident set, sampled at most every 20 ms (a soft check per record must
/// stay cheap).
fn rss_sampled() -> u64 {
    let now = EPOCH.get_or_init(Instant::now).elapsed().as_millis() as u64;
    let at = RSS_AT_MS.load(Ordering::Relaxed);
    if at == u64::MAX || now.saturating_sub(at) >= 20 {
        if let Some(r) = self_rss_bytes() {
            RSS_LAST.store(r, Ordering::Relaxed);
        }
        RSS_AT_MS.store(now, Ordering::Relaxed);
    }
    RSS_LAST.load(Ordering::Relaxed)
}

/// Resident line: 90 % of the whole cap. The Rust heap count misses
/// allocator overhead, freed-but-retained pages and SQLite, so the soft
/// checks also watch the real resident set where the platform reports it.
fn rss_soft_bytes() -> Option<u64> {
    cap_bytes().map(|t| t / 10 * 9)
}

/// True once the live Rust heap is past its soft line, or the resident set
/// is past 90 % of the cap: spill or stop now.
pub fn over_soft() -> bool {
    if heap_in_use() > SOFT.load(Ordering::Relaxed) {
        return true;
    }
    rss_soft_bytes().is_some_and(|line| rss_sampled() > line)
}

/// Would holding `extra` more bytes cross either soft line? Used before
/// reading a whole file or parsing one large record.
pub fn would_exceed_soft(extra: u64) -> bool {
    let soft = SOFT.load(Ordering::Relaxed);
    if soft == usize::MAX {
        return false;
    }
    if (heap_in_use() as u64).saturating_add(extra) > soft as u64 {
        return true;
    }
    rss_soft_bytes().is_some_and(|line| rss_sampled().saturating_add(extra) > line)
}

/// Would `extra` more bytes cross the hard heap line, or 95 % of the cap in
/// resident memory? Used to admit one large unit of work (a record) that
/// cannot be split: the soft line is for starting to spill, the hard line
/// is what one unit may use. An estimate that runs over still ends in the
/// allocator's clean refusal, never an abort.
pub fn would_exceed_hard(extra: u64) -> bool {
    let hard = HARD.load(Ordering::Relaxed);
    if hard == usize::MAX {
        return false;
    }
    if (heap_in_use() as u64).saturating_add(extra) > hard as u64 {
        return true;
    }
    cap_bytes().is_some_and(|t| rss_sampled().saturating_add(extra) > t / 20 * 19)
}

/// Hand freed heap pages back to the OS (glibc keeps them otherwise, so
/// the resident set stays high after one large record). Part of a spill.
pub fn release_free_memory() {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    {
        extern "C" {
            fn malloc_trim(pad: usize) -> i32;
        }
        // SAFETY: glibc's malloc_trim takes a padding size and only
        // returns unused heap memory to the OS.
        unsafe {
            malloc_trim(0);
        }
    }
    RSS_AT_MS.store(u64::MAX, Ordering::Relaxed);
}

/// Batch-boundary check for commands that hold their working set in memory
/// and cannot spill: `Err(memory-cap-exceeded)` once past the soft line.
/// The binary turns that error code into a refusal envelope (exit 11).
pub fn guard(stage: &str) -> Result<(), crate::outcome::EngineError> {
    if over_soft() {
        Err(crate::outcome::EngineError::new(REFUSAL_CODE, refusal_detail(stage)))
    } else {
        Ok(())
    }
}

/// Before reading a whole file of `len` bytes that will be held about
/// `factor` times over (parsed JSON, copies): refuse up front if it cannot fit.
pub fn admit_bytes(stage: &str, len: u64, factor: u64) -> Result<(), crate::outcome::EngineError> {
    if would_exceed_soft(len.saturating_mul(factor.max(1))) {
        Err(crate::outcome::EngineError::new(
            REFUSAL_CODE,
            format!(
                "{stage}: input of {} MiB (held about {factor}x) does not fit under the soft line of {} MiB; raise the cap with {FLAG} or {ENV_VAR}",
                len >> 20,
                soft_limit().map(|s| s >> 20).unwrap_or(0)
            ),
        ))
    } else {
        Ok(())
    }
}

/// `fs::read` that first admits the file against the soft line (held about
/// 4x: bytes, text, parsed form). A refusal comes back as an `io::Error` of
/// kind `OutOfMemory` carrying the refusal text, so it slots into callers
/// that already map read errors.
pub fn read_capped(stage: &str, path: impl AsRef<std::path::Path>) -> std::io::Result<Vec<u8>> {
    let path = path.as_ref();
    let len = std::fs::metadata(path)?.len();
    admit_bytes(stage, len, 4)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::OutOfMemory, format!("{}: {}", e.code, e.detail)))?;
    std::fs::read(path)
}

/// Refusal text for a command that cannot spill.
pub fn refusal_detail(stage: &str) -> String {
    format!(
        "{stage}: Rust heap at {} MiB passed the soft line of {} MiB under a {} cap; raise it with {FLAG} or {ENV_VAR}",
        heap_in_use() >> 20,
        soft_limit().map(|s| s >> 20).unwrap_or(0),
        cap_bytes().map(|b| format!("{} MiB", b >> 20)).unwrap_or_else(|| "unlimited".into()),
    )
}

/// The envelope fragment every command can carry about its memory use.
pub fn report_json() -> serde_json::Value {
    serde_json::json!({
        "max_memory_bytes": cap_bytes(),
        "rust_heap_peak_bytes": peak_heap(),
        "self_rss_now_bytes": self_rss_bytes(),
        "rust_soft_bytes": soft_limit(),
        "sqlite_heap_limit_bytes": sqlite_bytes(),
        "children_peak_rss_bytes": CHILD_PEAK.load(Ordering::Relaxed),
    })
}

// ---------------------------------------------------------------------------
// SQLite
// ---------------------------------------------------------------------------

/// Pragmas for a new connection, or `None` when no cap is installed.
pub fn sqlite_pragmas() -> Option<String> {
    let share = sqlite_bytes()?;
    // Half of the share for this connection's page cache (in KiB, negative
    // means KiB to SQLite); the hard limit covers all connections together.
    let cache_kib = (share / 2 / KIB).max(1024);
    Some(format!(
        "PRAGMA hard_heap_limit={share}; PRAGMA cache_size=-{cache_kib}; PRAGMA temp_store=FILE;"
    ))
}

// ---------------------------------------------------------------------------
// Child processes
// ---------------------------------------------------------------------------

static CHILDREN: Mutex<BTreeMap<u32, u64>> = Mutex::new(BTreeMap::new());
static CHILD_PEAK: AtomicU64 = AtomicU64::new(0);
const SAMPLE_EVERY: Duration = Duration::from_millis(100);

/// Resident bytes of a child: its whole process group on Linux, the direct
/// child's working set on Windows, `None` elsewhere.
#[cfg(target_os = "linux")]
pub fn child_rss_bytes(child: &std::process::Child) -> Option<u64> {
    let pid = child.id();
    let page = 4096u64;
    let mut total = 0u64;
    let mut found = false;
    let dir = std::fs::read_dir("/proc").ok()?;
    for ent in dir.flatten() {
        let name = ent.file_name();
        let Some(n) = name.to_str() else { continue };
        if !n.bytes().all(|b| b.is_ascii_digit()) {
            continue;
        }
        let Ok(stat) = std::fs::read_to_string(format!("/proc/{n}/stat")) else { continue };
        // Fields after the `(comm)`: state ppid pgrp ... ; rss is field 24.
        let Some(rest) = stat.rfind(')').map(|i| &stat[i + 1..]) else { continue };
        let f: Vec<&str> = rest.split_whitespace().collect();
        if f.len() < 22 {
            continue;
        }
        let pgrp: u32 = f[2].parse().unwrap_or(0);
        let this: u32 = n.parse().unwrap_or(0);
        if pgrp == pid || this == pid {
            found = true;
            total = total.saturating_add(f[21].parse::<u64>().unwrap_or(0) * page);
        }
    }
    found.then_some(total)
}

#[cfg(windows)]
pub fn child_rss_bytes(child: &std::process::Child) -> Option<u64> {
    use std::os::windows::io::AsRawHandle;
    win_working_set(child.as_raw_handle() as *mut _)
}

#[cfg(windows)]
fn win_working_set(handle: *mut std::ffi::c_void) -> Option<u64> {
    #[repr(C)]
    #[allow(non_snake_case)]
    struct ProcessMemoryCounters {
        cb: u32,
        PageFaultCount: u32,
        PeakWorkingSetSize: usize,
        WorkingSetSize: usize,
        QuotaPeakPagedPoolUsage: usize,
        QuotaPagedPoolUsage: usize,
        QuotaPeakNonPagedPoolUsage: usize,
        QuotaNonPagedPoolUsage: usize,
        PagefileUsage: usize,
        PeakPagefileUsage: usize,
    }
    #[link(name = "kernel32")]
    extern "system" {
        fn K32GetProcessMemoryInfo(h: *mut std::ffi::c_void, c: *mut ProcessMemoryCounters, cb: u32) -> i32;
    }
    let mut c: ProcessMemoryCounters = unsafe { std::mem::zeroed() };
    c.cb = std::mem::size_of::<ProcessMemoryCounters>() as u32;
    // SAFETY: the handle is a live process handle (a `Child`'s, or the
    // current-process pseudo-handle); `c` is a correctly sized, writable
    // struct whose `cb` field states its size.
    let ok = unsafe { K32GetProcessMemoryInfo(handle, &mut c, c.cb) };
    (ok != 0).then_some(c.WorkingSetSize as u64)
}

#[cfg(not(any(target_os = "linux", windows)))]
pub fn child_rss_bytes(_child: &std::process::Child) -> Option<u64> {
    None
}

fn children_total() -> u64 {
    CHILDREN.lock().map(|m| m.values().sum()).unwrap_or(0)
}

/// Before spawning: wait (up to `max_wait`) while parent heap plus running
/// children are past 75 % of the cap. A spawn with no other child running
/// never waits, so a pool cannot deadlock on its own first job.
pub fn wait_for_child_headroom(max_wait: Duration) {
    let Some(cap) = cap_bytes() else { return };
    let start = Instant::now();
    loop {
        let running = CHILDREN.lock().map(|m| m.len()).unwrap_or(0);
        let used = heap_in_use() as u64 + children_total();
        if running == 0 || used < cap / 4 * 3 || start.elapsed() >= max_wait {
            return;
        }
        std::thread::sleep(Duration::from_millis(50));
    }
}

/// Watches one running child against the shared cap. Drop removes it.
pub struct ChildWatch {
    pid: u32,
    last: Option<Instant>,
}

impl ChildWatch {
    pub fn new(child: &std::process::Child) -> Self {
        let pid = child.id();
        if let Ok(mut m) = CHILDREN.lock() {
            m.insert(pid, 0);
        }
        Self { pid, last: None }
    }

    /// Sample (at most every 100 ms). Returns `Some(rss)` when parent heap
    /// plus all children exceed the cap and this child is the largest one,
    /// so the caller kills it; otherwise `None`.
    pub fn check(&mut self, child: &std::process::Child) -> Option<u64> {
        let cap = cap_bytes()?;
        if self.last.is_some_and(|t| t.elapsed() < SAMPLE_EVERY) {
            return None;
        }
        self.last = Some(Instant::now());
        let rss = child_rss_bytes(child)?;
        CHILD_PEAK.fetch_max(rss, Ordering::Relaxed);
        let mut m = CHILDREN.lock().ok()?;
        m.insert(self.pid, rss);
        let total: u64 = m.values().sum::<u64>() + heap_in_use() as u64;
        let largest = m.iter().max_by_key(|(_, v)| **v).map(|(k, _)| *k);
        (total > cap && largest == Some(self.pid)).then_some(rss)
    }
}

impl Drop for ChildWatch {
    fn drop(&mut self) {
        if let Ok(mut m) = CHILDREN.lock() {
            m.remove(&self.pid);
        }
    }
}

/// Detail line for a child killed by the cap.
pub fn child_kill_detail(what: &str, rss: u64) -> String {
    format!(
        "{what} group reached {} MiB resident and pushed the run past its {} MiB cap; it was killed. Raise the cap with {FLAG} or {ENV_VAR}, or lower --jobs",
        rss >> 20,
        cap_bytes().unwrap_or(0) >> 20
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(v: &[&str]) -> Vec<String> {
        v.iter().map(|x| x.to_string()).collect()
    }

    #[test]
    fn parse_units_exact() {
        assert_eq!(parse_size("2G"), Ok(CapSetting::Bytes(2 << 30)));
        assert_eq!(parse_size("2GB"), Ok(CapSetting::Bytes(2 << 30)));
        assert_eq!(parse_size("2gib"), Ok(CapSetting::Bytes(2 << 30)));
        assert_eq!(parse_size("512M"), Ok(CapSetting::Bytes(512 << 20)));
        assert_eq!(parse_size("1.5G"), Ok(CapSetting::Bytes(3 << 29)));
        assert_eq!(parse_size("1T"), Ok(CapSetting::Bytes(1 << 40)));
        assert_eq!(parse_size("unlimited"), Ok(CapSetting::Unlimited));
    }

    #[test]
    fn parse_refuses_bare_and_tiny_and_junk() {
        assert!(parse_size("2048").is_err(), "bare number must need a unit");
        assert!(parse_size("1M").is_err(), "below minimum");
        assert!(parse_size("2X").is_err());
        assert!(parse_size("G").is_err());
        assert!(parse_size("1.2.3G").is_err());
        assert!(parse_size("99999999999T").is_err());
    }

    #[test]
    fn resolve_flag_env_default_and_strip() {
        let mut a = s(&["ingest", "--db", "x", "--max-memory", "4G", "--input", "y"]);
        assert_eq!(resolve(&mut a, Some("1G")), Ok((CapSetting::Bytes(4 << 30), CapSource::Flag)));
        assert_eq!(a, s(&["ingest", "--db", "x", "--input", "y"]));
        let mut b = s(&["audit", "--max-memory=unlimited"]);
        assert_eq!(resolve(&mut b, None), Ok((CapSetting::Unlimited, CapSource::Flag)));
        assert_eq!(b, s(&["audit"]));
        let mut c = s(&["sync"]);
        assert_eq!(resolve(&mut c, Some("3G")), Ok((CapSetting::Bytes(3 << 30), CapSource::Env)));
        let mut d = s(&["sync"]);
        assert_eq!(resolve(&mut d, None), Ok((CapSetting::Bytes(DEFAULT_MAX_MEMORY_BYTES), CapSource::Default)));
        let mut e = s(&["sync", "--max-memory"]);
        assert!(resolve(&mut e, None).is_err());
        let mut f = s(&["sync", "--max-memory", "1G", "--max-memory=2G"]);
        assert!(resolve(&mut f, None).is_err());
        let mut g = s(&["sync"]);
        assert!(resolve(&mut g, Some("12")).is_err(), "bad env value is refused, not ignored");
    }

    #[test]
    fn plan_splits_cap() {
        let p = CapPlan::for_total(2 << 30);
        assert_eq!(p.sqlite_bytes, 512 << 20);
        assert_eq!(p.rust_hard_bytes, 1536 << 20);
        assert_eq!(p.sqlite_bytes + p.rust_hard_bytes, p.total_bytes);
        assert!(p.rust_soft_bytes < p.rust_hard_bytes);
        let big = CapPlan::for_total(1 << 40);
        assert_eq!(big.sqlite_bytes, 1 << 30);
    }
}
