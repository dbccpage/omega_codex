//! Sign a production capability registry with the operator's held Ed25519
//! key (ENV-02 deviation 1 of #1580; decision DX1).
//!
//! Usage:
//!   sign_capability_registry public-key (--key-file PATH | --key-env VAR)
//!   sign_capability_registry sign --registry PATH --policy PATH --key-id ID
//!                            (--key-file PATH | --key-env VAR) --out PATH
//!                            [--now SECONDS]
//!   sign_capability_registry verify --envelope PATH --policy PATH [--now SECONDS]
//!
//! The key stays the operator's. It is read once from the file or the
//! environment variable the operator names, held only in this process, wiped
//! from the read buffers, and never written, logged or echoed; an error about
//! the key says what is wrong with it, never what it contains. Two formats
//! are read: 64 hex digits (the 32-byte seed), or a PEM `PRIVATE KEY` block
//! holding the 48-byte PKCS#8 v1 Ed25519 structure that
//! `openssl genpkey -algorithm ed25519` writes. Anything else is refused.
//!
//! `sign` refuses before writing anything unless (a) the key id is not a
//! `test-only/` id, (b) the trust policy names that key id with the public
//! key derived from the held key, and (c) the sealed envelope verifies under
//! the same policy at `--now` through `verify_registry`, the verifier every
//! run uses, and decodes to the registry that was given. The output is
//! written to a temp file, fsynced and renamed; an existing output is
//! refused, never overwritten.
//!
//! This binary is the only production signer of the registry. It is a
//! separate target: the library stays verifier-only, and no seat, model or
//! step process links it (C20). AuthorityEffect: None. A signed registry is
//! configuration evidence; signing it authorizes nothing.

use ed25519_dalek::{Signer, SigningKey};
use omega_epistemic_immune_system::authenticated::TrustPolicy;
use omega_epistemic_immune_system::capability_registry::{
    seal_registry, verify_registry, Registry,
};
use engine_kernel::receipt_envelope::DsseSigner;
use serde_json::json;
use sha2::{Digest, Sha256};
use std::fs::File;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

/// The key-id namespace of the ENV-03 test signer; never a production key.
const TEST_ONLY_PREFIX: &str = "test-only/";
/// DER prefix of a PKCS#8 v1 Ed25519 private key (RFC 8410 section 7):
/// SEQUENCE, version 0, AlgorithmIdentifier id-Ed25519, OCTET STRING
/// wrapping the 32-byte CurvePrivateKey.
const PKCS8_ED25519_PREFIX: [u8; 16] = [
    0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x04, 0x22, 0x04, 0x20,
];
const PEM_BEGIN: &str = "-----BEGIN PRIVATE KEY-----";
const PEM_END: &str = "-----END PRIVATE KEY-----";
/// A key file larger than this is not a key.
const MAX_KEY_BYTES: u64 = 4096;

fn main() -> ExitCode {
    match run(std::env::args().skip(1).collect()) {
        Ok(line) => {
            println!("{line}");
            ExitCode::SUCCESS
        }
        Err(message) => {
            eprintln!("sign_capability_registry: {message}");
            ExitCode::from(2)
        }
    }
}

/// Overwrite a buffer that held key material. Volatile writes, so the wipe
/// is not optimised away.
fn wipe(bytes: &mut [u8]) {
    for b in bytes.iter_mut() {
        // SAFETY: `b` is a valid, aligned, exclusive reference.
        unsafe { std::ptr::write_volatile(b, 0) };
    }
    std::sync::atomic::compiler_fence(std::sync::atomic::Ordering::SeqCst);
}

/// The held key and the id it signs under.
struct HeldSigner {
    key_id: String,
    key: SigningKey,
}

impl DsseSigner for HeldSigner {
    fn keyid(&self) -> &str {
        &self.key_id
    }
    fn sign(&self, pae: &[u8]) -> Vec<u8> {
        self.key.sign(pae).to_bytes().to_vec()
    }
}

#[derive(Default)]
struct Flags {
    registry: Option<PathBuf>,
    policy: Option<PathBuf>,
    envelope: Option<PathBuf>,
    out: Option<PathBuf>,
    key_id: Option<String>,
    key_file: Option<PathBuf>,
    key_env: Option<String>,
    now: Option<u64>,
}

fn parse_flags(args: &[String], allowed: &[&str]) -> Result<Flags, String> {
    let mut flags = Flags::default();
    let mut it = args.iter();
    while let Some(flag) = it.next() {
        if !allowed.contains(&flag.as_str()) {
            return Err(format!("unknown flag {flag}"));
        }
        let value = it
            .next()
            .ok_or_else(|| format!("{flag} needs a value"))?
            .clone();
        let seen = match flag.as_str() {
            "--registry" => flags.registry.replace(value.into()).is_some(),
            "--policy" => flags.policy.replace(value.into()).is_some(),
            "--envelope" => flags.envelope.replace(value.into()).is_some(),
            "--out" => flags.out.replace(value.into()).is_some(),
            "--key-id" => flags.key_id.replace(value).is_some(),
            "--key-file" => flags.key_file.replace(value.into()).is_some(),
            "--key-env" => flags.key_env.replace(value).is_some(),
            "--now" => {
                let now = value
                    .parse::<u64>()
                    .ok()
                    .filter(|_| value.bytes().all(|b| b.is_ascii_digit()))
                    .ok_or("--now is a whole number of seconds")?;
                flags.now.replace(now).is_some()
            }
            _ => unreachable!("flag checked against the allowed list"),
        };
        if seen {
            return Err(format!("{flag} given twice"));
        }
    }
    Ok(flags)
}

fn run(args: Vec<String>) -> Result<String, String> {
    let (command, rest) = args
        .split_first()
        .ok_or("give a command: public-key, sign or verify")?;
    match command.as_str() {
        "public-key" => {
            let flags = parse_flags(rest, &["--key-file", "--key-env"])?;
            let key = read_key(&flags)?;
            Ok(hex::encode(key.verifying_key().to_bytes()))
        }
        "sign" => sign(&parse_flags(
            rest,
            &[
                "--registry",
                "--policy",
                "--key-id",
                "--key-file",
                "--key-env",
                "--out",
                "--now",
            ],
        )?),
        "verify" => verify(&parse_flags(rest, &["--envelope", "--policy", "--now"])?),
        other => Err(format!(
            "unknown command {other}; give public-key, sign or verify"
        )),
    }
}

fn now(flags: &Flags) -> Result<u64, String> {
    match flags.now {
        Some(now) => Ok(now),
        None => std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_secs())
            .map_err(|_| "the system clock is before 1970; pass --now".into()),
    }
}

fn read_json<T: serde::de::DeserializeOwned>(path: &Path, what: &str) -> Result<T, String> {
    let bytes = std::fs::read(path).map_err(|e| format!("{what} {}: {e}", path.display()))?;
    serde_json::from_slice(&bytes).map_err(|e| format!("{what} {}: {e}", path.display()))
}

fn read_policy(flags: &Flags) -> Result<TrustPolicy, String> {
    let path = flags.policy.as_deref().ok_or("--policy is required")?;
    read_json(path, "trust policy")
}

/// Read the held key from exactly one of `--key-file` and `--key-env`.
fn read_key(flags: &Flags) -> Result<SigningKey, String> {
    let mut raw: Vec<u8> = match (&flags.key_file, &flags.key_env) {
        (Some(path), None) => read_key_file(path)?,
        (None, Some(var)) => std::env::var_os(var)
            .ok_or_else(|| format!("environment variable {var} is not set"))?
            .into_encoded_bytes(),
        _ => return Err("give exactly one of --key-file and --key-env".into()),
    };
    let parsed = parse_key(&raw);
    wipe(&mut raw);
    let mut seed = parsed?;
    let key = SigningKey::from_bytes(&seed);
    wipe(&mut seed);
    Ok(key)
}

fn read_key_file(path: &Path) -> Result<Vec<u8>, String> {
    let meta = std::fs::metadata(path).map_err(|e| format!("key file {}: {e}", path.display()))?;
    if !meta.is_file() || meta.len() > MAX_KEY_BYTES {
        return Err(format!("key file {} is not a key file", path.display()));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if meta.permissions().mode() & 0o077 != 0 {
            return Err(format!(
                "key file {} is readable by group or others; chmod 600 it",
                path.display()
            ));
        }
    }
    std::fs::read(path).map_err(|e| format!("key file {}: {e}", path.display()))
}

/// The 32-byte seed from hex or PKCS#8 PEM text. Error messages never quote
/// the input.
fn parse_key(raw: &[u8]) -> Result<[u8; 32], String> {
    let text = std::str::from_utf8(raw)
        .map_err(|_| "the key is not UTF-8 text")?
        .trim();
    if text.starts_with(PEM_BEGIN) {
        let body = text
            .strip_prefix(PEM_BEGIN)
            .and_then(|t| t.strip_suffix(PEM_END))
            .ok_or("the key is not one PEM PRIVATE KEY block")?;
        let mut der = base64_decode(body)?;
        let seed = (der.len() == 48 && der[..16] == PKCS8_ED25519_PREFIX)
            .then(|| <[u8; 32]>::try_from(&der[16..]).ok())
            .flatten();
        wipe(&mut der);
        return seed.ok_or_else(|| "the PEM key is not a PKCS#8 v1 Ed25519 private key".into());
    }
    if text.len() != 64 || !text.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err("the key is neither 64 hex digits nor a PEM PRIVATE KEY block".into());
    }
    let mut bytes = hex::decode(text).map_err(|_| "the key is not hex")?;
    let seed = <[u8; 32]>::try_from(bytes.as_slice()).map_err(|_| "the key is not 32 bytes");
    wipe(&mut bytes);
    Ok(seed?)
}

/// Strict standard base64 (RFC 4648 section 4) over PEM body text: line
/// breaks are skipped, any other character outside the alphabet is refused,
/// and padding may appear only at the end.
fn base64_decode(text: &str) -> Result<Vec<u8>, String> {
    let mut out = Vec::with_capacity(48);
    match base64_into(text, &mut out) {
        Ok(()) => Ok(out),
        Err(e) => {
            wipe(&mut out);
            Err(e)
        }
    }
}

fn base64_into(text: &str, out: &mut Vec<u8>) -> Result<(), String> {
    let (mut acc, mut bits, mut pad, mut chars) = (0u32, 0u32, 0usize, 0usize);
    for b in text.bytes() {
        if !matches!(b, b'\r' | b'\n') {
            chars += 1;
        }
        let v = match b {
            b'\r' | b'\n' => continue,
            b'=' => {
                pad += 1;
                continue;
            }
            _ if pad > 0 => return Err("the PEM body has data after padding".into()),
            b'A'..=b'Z' => b - b'A',
            b'a'..=b'z' => b - b'a' + 26,
            b'0'..=b'9' => b - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            _ => return Err("the PEM body is not base64".into()),
        };
        acc = (acc << 6) | u32::from(v);
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            out.push((acc >> bits) as u8);
            acc &= (1 << bits) - 1;
        }
    }
    if pad > 2 || acc != 0 || chars % 4 != 0 {
        return Err("the PEM body has bad padding".into());
    }
    Ok(())
}

fn sign(flags: &Flags) -> Result<String, String> {
    let registry_path = flags.registry.as_deref().ok_or("--registry is required")?;
    let out = flags.out.as_deref().ok_or("--out is required")?;
    let key_id = flags.key_id.clone().ok_or("--key-id is required")?;
    if key_id.starts_with(TEST_ONLY_PREFIX) {
        return Err(format!(
            "{key_id} is a test-only key id; a production registry needs the held key"
        ));
    }
    if out.exists() {
        return Err(format!(
            "{} exists; a signed registry is never overwritten",
            out.display()
        ));
    }
    let registry: Registry = read_json(registry_path, "registry")?;
    let policy = read_policy(flags)?;
    let now = now(flags)?;
    let key = read_key(flags)?;
    let public = hex::encode(key.verifying_key().to_bytes());
    let named: Vec<_> = policy.keys.iter().filter(|k| k.key_id == key_id).collect();
    match named.as_slice() {
        [] => return Err(format!("the trust policy has no key {key_id}")),
        [k] if k.public_key_hex.eq_ignore_ascii_case(&public) => {}
        [_] => {
            return Err(format!(
                "the trust policy's key {key_id} is not the held key's public key"
            ))
        }
        _ => return Err(format!("the trust policy names {key_id} more than once")),
    }
    let signer = HeldSigner {
        key_id: key_id.clone(),
        key,
    };
    let envelope = seal_registry(&registry, &signer)
        .map_err(|r| format!("{}: {}", r.code, r.message))?
        .to_bytes()
        .map_err(|r| r.to_string())?;
    drop(signer);
    // Fail closed: the bytes must pass the verifier every run uses, under
    // this policy at this time, and decode to the registry given.
    let verified = verify_registry(&envelope, &policy, now)
        .map_err(|r| format!("self-check refused: {}: {}", r.code, r.message))?;
    if verified.registry != registry {
        return Err("self-check refused: the envelope decodes to another registry".into());
    }
    write_new(out, &envelope)?;
    Ok(json!({
        "out": out.display().to_string(),
        "envelope_sha256": format!("sha256:{}", hex::encode(Sha256::digest(&envelope))),
        "set_digest": verified.set_digest,
        "version": registry.version,
        "entries": registry.entries.len(),
        "key_id": key_id,
        "public_key_hex": public,
        "authority_effect": "None",
    })
    .to_string())
}

/// Write `bytes` to a path that must not exist: temp file, fsync, rename.
fn write_new(path: &Path, bytes: &[u8]) -> Result<(), String> {
    let name = path
        .file_name()
        .ok_or("--out names no file")?
        .to_string_lossy()
        .into_owned();
    let tmp = path.with_file_name(format!(".{name}.tmp"));
    let result = (|| {
        let mut file = File::options()
            .write(true)
            .create_new(true)
            .open(&tmp)
            .map_err(|e| format!("{}: {e}", tmp.display()))?;
        file.write_all(bytes)
            .map_err(|e| format!("{}: {e}", tmp.display()))?;
        file.sync_all()
            .map_err(|e| format!("{}: {e}", tmp.display()))?;
        if path.exists() {
            return Err(format!(
                "{} appeared while signing; not overwritten",
                path.display()
            ));
        }
        std::fs::rename(&tmp, path).map_err(|e| format!("{}: {e}", path.display()))
    })();
    if result.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    result
}

fn verify(flags: &Flags) -> Result<String, String> {
    let path = flags.envelope.as_deref().ok_or("--envelope is required")?;
    let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let policy = read_policy(flags)?;
    let verified = verify_registry(&bytes, &policy, now(flags)?)
        .map_err(|r| format!("{}: {}", r.code, r.message))?;
    Ok(json!({
        "envelope_sha256": format!("sha256:{}", hex::encode(Sha256::digest(&bytes))),
        "set_digest": verified.set_digest,
        "version": verified.registry.version,
        "entries": verified.registry.entries.len(),
        "authority_effect": "None",
    })
    .to_string())
}
