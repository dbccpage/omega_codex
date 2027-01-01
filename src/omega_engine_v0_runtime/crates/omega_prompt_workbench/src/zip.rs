//! Deterministic stored (uncompressed) ZIP writer and a strict reader for tests.
//!
//! Fixed timestamps (1980-01-01 00:00:00), entries sorted by name, stored
//! method, CRC32 from a table built at compile time, and a fixed allow-list of
//! entry names. Nothing here reads the clock, the environment or the file
//! system. AuthorityEffect: None.

use crate::refuse;
use omega_symbol_game_runtime::refusal::Refusal;

/// The only names an entry may have. No paths, no case variants, no extras.
pub const ALLOWED_NAMES: [&str; 16] = [
    "START_HERE.md",
    "assumptions.json",
    "checks.json",
    "edited_prompt.txt",
    "evaluator_prompts.md",
    "manifest.json",
    "operators.json",
    "original_prompt.txt",
    "portable_prompt.md",
    "quantum.json",
    "receipt.json",
    "revision_prompt.txt",
    "response.json",
    "system_prompt.txt",
    "user_prompt.txt",
    "workflow.json",
];

const DOS_TIME: u16 = 0;
/// 1980-01-01: day 1, month 1, year offset 0.
const DOS_DATE: u16 = 0x0021;

const CRC_TABLE: [u32; 256] = {
    let mut table = [0u32; 256];
    let mut i = 0;
    while i < 256 {
        let mut c = i as u32;
        let mut k = 0;
        while k < 8 {
            c = if c & 1 != 0 {
                0xEDB8_8320 ^ (c >> 1)
            } else {
                c >> 1
            };
            k += 1;
        }
        table[i] = c;
        i += 1;
    }
    table
};

pub fn crc32(bytes: &[u8]) -> u32 {
    let mut c = 0xFFFF_FFFFu32;
    for b in bytes {
        c = CRC_TABLE[((c ^ u32::from(*b)) & 0xFF) as usize] ^ (c >> 8);
    }
    c ^ 0xFFFF_FFFF
}

pub fn name_allowed(name: &str) -> bool {
    ALLOWED_NAMES.contains(&name)
}

fn put16(out: &mut Vec<u8>, v: u16) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn put32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

/// Build the archive. Names outside the allow-list, duplicates, and entries
/// over 4 GiB are refused. Input order does not matter: entries are sorted.
pub fn build(entries: &[(String, Vec<u8>)]) -> Result<Vec<u8>, Refusal> {
    let mut sorted: Vec<&(String, Vec<u8>)> = entries.iter().collect();
    sorted.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
    for (i, (name, data)) in sorted.iter().map(|e| (&e.0, &e.1)).enumerate() {
        if !name_allowed(name) {
            return Err(refuse(
                "PACKAGE_NAME_REFUSED",
                format!(
                    "{} is not a file name the package may contain",
                    name.chars().take(60).collect::<String>()
                ),
            ));
        }
        if i > 0 && sorted[i - 1].0 == *name {
            return Err(refuse(
                "PACKAGE_NAME_REFUSED",
                format!("{name} appears twice"),
            ));
        }
        if u32::try_from(data.len()).is_err() {
            return Err(refuse(
                "PACKAGE_NAME_REFUSED",
                format!("{name} is too large"),
            ));
        }
    }
    let mut out: Vec<u8> = Vec::new();
    let mut central: Vec<u8> = Vec::new();
    for (name, data) in sorted.iter().map(|e| (&e.0, &e.1)) {
        let offset = u32::try_from(out.len())
            .map_err(|_| refuse("PACKAGE_NAME_REFUSED", "the archive is too large"))?;
        let crc = crc32(data);
        let size = data.len() as u32;
        let name_len = name.len() as u16;
        // Local file header.
        put32(&mut out, 0x0403_4b50);
        put16(&mut out, 20);
        put16(&mut out, 0);
        put16(&mut out, 0);
        put16(&mut out, DOS_TIME);
        put16(&mut out, DOS_DATE);
        put32(&mut out, crc);
        put32(&mut out, size);
        put32(&mut out, size);
        put16(&mut out, name_len);
        put16(&mut out, 0);
        out.extend_from_slice(name.as_bytes());
        out.extend_from_slice(data);
        // Central directory header.
        put32(&mut central, 0x0201_4b50);
        put16(&mut central, 0x0314);
        put16(&mut central, 20);
        put16(&mut central, 0);
        put16(&mut central, 0);
        put16(&mut central, DOS_TIME);
        put16(&mut central, DOS_DATE);
        put32(&mut central, crc);
        put32(&mut central, size);
        put32(&mut central, size);
        put16(&mut central, name_len);
        put16(&mut central, 0);
        put16(&mut central, 0);
        put16(&mut central, 0);
        put16(&mut central, 0);
        put32(&mut central, 0o100_644 << 16);
        put32(&mut central, offset);
        central.extend_from_slice(name.as_bytes());
    }
    let cd_offset = u32::try_from(out.len())
        .map_err(|_| refuse("PACKAGE_NAME_REFUSED", "the archive is too large"))?;
    let cd_size = central.len() as u32;
    out.extend_from_slice(&central);
    put32(&mut out, 0x0605_4b50);
    put16(&mut out, 0);
    put16(&mut out, 0);
    put16(&mut out, sorted.len() as u16);
    put16(&mut out, sorted.len() as u16);
    put32(&mut out, cd_size);
    put32(&mut out, cd_offset);
    put16(&mut out, 0);
    Ok(out)
}

fn rd16(b: &[u8], at: usize) -> Result<u16, String> {
    b.get(at..at + 2)
        .map(|s| u16::from_le_bytes([s[0], s[1]]))
        .ok_or_else(|| "truncated archive".to_owned())
}

fn rd32(b: &[u8], at: usize) -> Result<u32, String> {
    b.get(at..at + 4)
        .map(|s| u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
        .ok_or_else(|| "truncated archive".to_owned())
}

/// Read a stored archive written by [`build`]: checks the end record, the
/// central directory against the local headers, the CRC32 of every entry, the
/// fixed timestamps and the name allow-list. Used by tests and by callers that
/// want to verify a package before sending it.
pub fn read(bytes: &[u8]) -> Result<Vec<(String, Vec<u8>)>, String> {
    if bytes.len() < 22 {
        return Err("too short".to_owned());
    }
    let eocd = bytes.len() - 22;
    if rd32(bytes, eocd)? != 0x0605_4b50 {
        return Err("no end record".to_owned());
    }
    let count = usize::from(rd16(bytes, eocd + 10)?);
    let cd_size = rd32(bytes, eocd + 12)? as usize;
    let cd_off = rd32(bytes, eocd + 16)? as usize;
    if cd_off + cd_size != eocd {
        return Err("central directory does not end at the end record".to_owned());
    }
    let mut out = Vec::new();
    let mut at = cd_off;
    let mut previous: Option<String> = None;
    for _ in 0..count {
        if rd32(bytes, at)? != 0x0201_4b50 {
            return Err("bad central header".to_owned());
        }
        if rd16(bytes, at + 10)? != 0 {
            return Err("entry is not stored".to_owned());
        }
        if rd16(bytes, at + 12)? != DOS_TIME || rd16(bytes, at + 14)? != DOS_DATE {
            return Err("timestamp is not the fixed one".to_owned());
        }
        let crc = rd32(bytes, at + 16)?;
        let size = rd32(bytes, at + 24)? as usize;
        let name_len = usize::from(rd16(bytes, at + 28)?);
        let local = rd32(bytes, at + 42)? as usize;
        let name = std::str::from_utf8(
            bytes
                .get(at + 46..at + 46 + name_len)
                .ok_or("truncated name")?,
        )
        .map_err(|_| "name is not UTF-8".to_owned())?
        .to_owned();
        if !name_allowed(&name) {
            return Err(format!("name {name} is not allowed"));
        }
        if previous
            .as_ref()
            .is_some_and(|p| p.as_bytes() >= name.as_bytes())
        {
            return Err("entries are not sorted".to_owned());
        }
        if rd32(bytes, local)? != 0x0403_4b50 {
            return Err("bad local header".to_owned());
        }
        let l_name_len = usize::from(rd16(bytes, local + 26)?);
        let l_extra = usize::from(rd16(bytes, local + 28)?);
        if bytes.get(local + 30..local + 30 + l_name_len) != Some(name.as_bytes()) {
            return Err("local name differs from central name".to_owned());
        }
        let start = local + 30 + l_name_len + l_extra;
        let data = bytes
            .get(start..start + size)
            .ok_or("truncated data")?
            .to_vec();
        if crc32(&data) != crc {
            return Err(format!("crc mismatch in {name}"));
        }
        previous = Some(name.clone());
        out.push((name, data));
        at += 46 + name_len;
    }
    if at != eocd {
        return Err("extra bytes in the central directory".to_owned());
    }
    Ok(out)
}
