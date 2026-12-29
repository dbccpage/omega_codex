//! Immutable tree inventory and persistent, framed Git and Lean processes.
use super::{git, lean, output, scan, text, Result};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

pub(super) const SCANNER: &str =
    include_str!("../../../../../governance/lean/math_ownership/Scan.lean");

pub(super) struct Entry {
    pub path: String,
    pub oid: String,
    pub mode: String,
}

pub(super) struct Inventory {
    pub tree: String,
    pub files: Vec<Entry>,
    pins: BTreeMap<String, Value>,
}

fn at(dir: &str, name: &str) -> String {
    if dir.is_empty() {
        name.to_owned()
    } else {
        format!("{dir}/{name}")
    }
}

fn parent(path: &str) -> &str {
    path.rsplit_once('/').map_or("", |(dir, _)| dir)
}

impl Inventory {
    pub fn load(rev: &str, root: &str) -> Result<Self> {
        let dir = if root == "." { "" } else { root };
        if dir.contains('\\')
            || (!dir.is_empty() && dir.split('/').any(|p| matches!(p, "" | "." | "..")))
            || root.is_empty()
        {
            return Err("expected a repository-relative directory or .".into());
        }
        let tree = text(git(&["rev-parse", "--verify", &format!("{rev}:{dir}")])?)?;
        if text(git(&["cat-file", "-t", &tree])?)? != "tree" {
            return Err(format!("{root} is not a directory at {rev}").into());
        }
        let listing = git(&["ls-tree", "-rz", "--full-tree", &tree])?;
        let mut files = Vec::new();
        let mut pin_ids = BTreeMap::new();
        for entry in listing.split(|&c| c == 0).filter(|e| !e.is_empty()) {
            let tab = entry
                .iter()
                .position(|&c| c == b'\t')
                .ok_or("invalid Git tree entry")?;
            let name = &entry[tab + 1..];
            let is_pin = name.rsplit(|&b| b == b'/').next() == Some(b"lean-toolchain");
            if !is_pin && !name.ends_with(b".lean") {
                continue;
            }
            let path = at(dir, std::str::from_utf8(name)?);
            let header: Vec<_> = std::str::from_utf8(&entry[..tab])?.split(' ').collect();
            match header.as_slice() {
                [mode @ ("100644" | "100755"), "blob", oid] => {
                    if is_pin {
                        pin_ids.insert(path, (*oid).to_owned());
                    } else {
                        files.push(Entry {
                            path,
                            mode: (*mode).to_owned(),
                            oid: (*oid).to_owned(),
                        });
                    }
                }
                _ => return Err(format!("expected a regular Git source or pin at {path}").into()),
            }
        }
        files.sort_unstable_by(|a, b| a.path.cmp(&b.path));
        let mut ancestor = dir;
        while !ancestor.is_empty() {
            ancestor = parent(ancestor);
            let path = at(ancestor, "lean-toolchain");
            if let Some(oid) = scan::blob_at(rev, &path)? {
                pin_ids.insert(path, oid);
            }
        }
        let mut pins = BTreeMap::new();
        for (path, oid) in pin_ids {
            let pin = text(git(&["cat-file", "blob", &oid])?)?;
            pins.insert(parent(&path).to_owned(), json!({"path":path, "pin":pin}));
        }
        Ok(Self { tree, files, pins })
    }

    pub fn pin(&self, path: &str) -> Result<&Value> {
        let mut dir = parent(path);
        loop {
            if let Some(pin) = self.pins.get(dir) {
                return Ok(pin);
            }
            if dir.is_empty() {
                return Err("missing root lean-toolchain".into());
            }
            dir = parent(dir);
        }
    }
}

// Both protocols send one bounded request at a time. Close, drain and reap on
// normal completion. A failed consumer also releases its children and pipes.
struct Pipe {
    process: Child,
    input: Option<ChildStdin>,
    output: BufReader<ChildStdout>,
}

impl Pipe {
    fn start(cmd: &mut Command) -> Result<Self> {
        let mut process = cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).spawn()?;
        let input = process.stdin.take();
        let output = BufReader::new(process.stdout.take().ok_or("missing child stdout")?);
        Ok(Self {
            process,
            input,
            output,
        })
    }

    fn request(&mut self, request: &[u8]) -> Result<()> {
        let input = self.input.as_mut().ok_or("child stdin closed")?;
        input.write_all(request)?;
        input.write_all(b"\n")?;
        input.flush()?;
        Ok(())
    }

    fn finish(&mut self) -> Result<()> {
        drop(self.input.take());
        if !self.output.fill_buf()?.is_empty() {
            return Err("unexpected trailing subprocess output".into());
        }
        let status = self.process.wait()?;
        if !status.success() {
            return Err(format!("subprocess exited with {status}").into());
        }
        Ok(())
    }
}

impl Drop for Pipe {
    fn drop(&mut self) {
        let _ = self.process.kill();
        let _ = self.process.wait();
    }
}

pub(super) enum Parser {
    Interpreted(PathBuf),
    Native {
        executable: PathBuf,
        sysroot: PathBuf,
    },
}

impl Parser {
    pub fn prepare(dir: &Path, files: usize) -> Result<Self> {
        let helper = dir.join("Scan.lean");
        fs::write(&helper, SCANNER)?;
        // Amortize native compilation on large Unix catalogs. Each worker then
        // loads only the parser environment, without a second frontend for Scan.lean.
        if cfg!(unix) && files >= 256 {
            let sysroot = PathBuf::from(text(output(lean(dir).arg("--print-prefix"))?)?);
            output(lean(dir).args(["-c", "Scan.c", "Scan.lean"]))?;
            let executable = dir.join("catalog-parser");
            output(
                Command::new(sysroot.join("bin/leanc"))
                    .current_dir(dir)
                    .args(["-O1", "Scan.c", "-o"])
                    .arg(&executable)
                    .args(["-lleanshared", "-Xlinker", "-rpath", "-Xlinker"])
                    .arg(sysroot.join("lib/lean")),
            )?;
            return Ok(Self::Native {
                executable,
                sysroot,
            });
        }
        Ok(Self::Interpreted(helper))
    }

    fn command(&self, dir: &Path) -> Command {
        let mut cmd = match self {
            Self::Interpreted(helper) => {
                let mut cmd = lean(dir);
                cmd.arg("--run").arg(helper);
                cmd
            }
            Self::Native {
                executable,
                sysroot,
            } => {
                let mut cmd = Command::new(executable);
                cmd.current_dir(dir)
                    .env("LEAN_SYSROOT", sysroot)
                    .env("LEAN_PATH", dir);
                cmd
            }
        };
        cmd.arg("index-stdin");
        cmd
    }
}

pub(super) struct Worker {
    pub dir: PathBuf,
    git: Pipe,
    parser: Pipe,
}

impl Worker {
    pub fn new(dir: PathBuf, helper: &Parser) -> Result<Self> {
        fs::create_dir(&dir)?;
        let git = Pipe::start(Command::new("git").args(["cat-file", "--batch"]))?;
        let parser = Pipe::start(&mut helper.command(&dir))?;
        Ok(Self { dir, git, parser })
    }

    pub fn source(&mut self, oid: &str) -> Result<Vec<u8>> {
        self.git.request(oid.as_bytes())?;
        let mut header = String::new();
        self.git.output.read_line(&mut header)?;
        let prefix = format!("{oid} blob ");
        let size = header
            .trim_end()
            .strip_prefix(&prefix)
            .ok_or("unexpected Git batch response")?
            .parse()?;
        let mut bytes = vec![0; size];
        self.git.output.read_exact(&mut bytes)?;
        let mut lf = [0];
        self.git.output.read_exact(&mut lf)?;
        if lf != [b'\n'] {
            return Err("invalid Git batch terminator".into());
        }
        std::str::from_utf8(&bytes)?;
        Ok(bytes)
    }

    pub fn parse(&mut self, bytes: &[u8]) -> Result<Value> {
        fs::write(self.dir.join("Source.lean"), bytes)?;
        self.parser.request(br#""Source.lean""#)?;
        let mut line = Vec::new();
        if self.parser.output.read_until(b'\n', &mut line)? == 0 {
            return Err("Lean index worker ended before returning its source".into());
        }
        Ok(serde_json::from_slice(&line)?)
    }

    pub fn finish(&mut self) -> Result<()> {
        self.parser.finish()?;
        self.git.finish()
    }
}
