// SPDX-License-Identifier: Apache-2.0
//! Set membership and scope of the deposited Jaswal and CWT classification indices.
use crate::archive_io::{sha256_hex, ZipBytesArchive};
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::path::Path;

const SOURCES: [(&str, &str); 4] = [
    (
        "jaswal-assembly-lists.zip",
        "731c5efb409c9d7869b4493f0e35240eda480b22731f08239bd4c5020fc313cb",
    ),
    (
        "balls.tsv",
        "280e0beb1ae927215bb58887992de416a165d97be242d4b0e7940a63801d0757",
    ),
    (
        "seed-summary.json",
        "d0b1e054a6290babe0e212c4b37ffa5bb548fe049f8be1b699a0a5b9465b543e",
    ),
    (
        "fourier-shell.json",
        "1becc6559bdfd5c13e7c863e7679af49b95a2721add7402f882d51f741b9b93e",
    ),
];

fn jaswal(bytes: &[u8]) -> Result<Value, String> {
    let zip = ZipBytesArchive::from_bytes(bytes)?;
    let mut survivors = BTreeSet::new();
    let mut terminal = BTreeSet::new();
    let mut counts = Vec::new();
    let cases = [
        ("assembly/lists/L_g13.txt", 1194, 0..5934),
        ("assembly/lists/L016.txt", 371, 5934..8630),
        ("two-circulant/lists/final_2c.txt", 714, 0..5934),
        ("two-circulant/lists/new016_2c.txt", 264, 5934..8630),
        ("assembly/lists/S1.txt", 3, 0..8630),
        ("assembly/lists/S2.txt", 26, 0..8630),
        ("assembly/lists/S3.txt", 1, 0..8630),
        ("assembly/lists/k5_records.txt", 483, 0..8630),
        ("assembly/lists/k6_records.txt", 74, 0..8630),
    ];
    if zip.entries().len() != cases.len() {
        return Err("assembly archive member count differs".into());
    }
    for (i, (name, expected, range)) in cases.into_iter().enumerate() {
        let raw = zip.read_member(name)?;
        let ids = std::str::from_utf8(&raw).map_err(|e| e.to_string())?;
        let target = if i < 2 { &mut survivors } else { &mut terminal };
        let mut count = 0;
        for token in ids.split_ascii_whitespace() {
            let id = token.parse::<usize>().map_err(|_| "invalid assembly ID")?;
            if !range.contains(&id) || !target.insert(id) {
                return Err("overlapping or out-of-range assembly ID".into());
            }
            count += 1;
        }
        if count != expected {
            return Err("assembly list count differs".into());
        }
        counts.push(count);
    }
    if survivors != terminal {
        return Err("terminal partition differs from survivor IDs".into());
    }
    Ok(
        json!({"survivors": survivors.len(), "two_circulant": counts[2]+counts[3],
              "sink_layers": &counts[4..7], "k5": counts[7], "k6": counts[8]}),
    )
}

fn topology(tsv: &[u8], summary: &Value, shell: &Value) -> Result<Value, String> {
    let mut rows = std::str::from_utf8(tsv).map_err(|e| e.to_string())?.lines();
    let header: Vec<_> = rows
        .next()
        .ok_or("missing seed header")?
        .split('\t')
        .collect();
    let column = |key| {
        header
            .iter()
            .position(|&h| h == key)
            .ok_or("missing seed column")
    };
    let (id, verdict, scope, size, hash) = (
        column("ball")?,
        column("verdict")?,
        column("scope")?,
        column("certificate_bytes")?,
        column("certificate_sha256")?,
    );
    let mut seeds = BTreeSet::new();
    let mut restricted = BTreeSet::new();
    let mut trees = 0usize;
    for line in rows {
        let fields: Vec<_> = line.split('\t').collect();
        if fields.len() != header.len() {
            return Err("seed column count differs".into());
        }
        let ball = fields[id].parse::<usize>().map_err(|_| "invalid seed ID")?;
        if ball >= 2775 || !seeds.insert(ball) || fields[verdict] != "CLOSED" {
            return Err("seed partition differs".into());
        }
        if fields[scope] == "minimum-transition" {
            restricted.insert(ball);
        } else if fields[scope] != "all" {
            return Err("unknown seed scope".into());
        }
        let digest = fields[hash].as_bytes();
        if digest.len() != 64
            || !digest
                .iter()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(b))
        {
            return Err("invalid seed digest".into());
        }
        trees += usize::from(
            fields[size]
                .parse::<u64>()
                .map_err(|_| "invalid certificate size")?
                > 0,
        );
    }
    if seeds.len() != 2775
        || trees != 402
        || restricted != BTreeSet::from([1035, 1217, 1622, 2705])
        || json!(restricted) != summary["minimum_transition"]
        || summary["trees"]["balls"] != trees
        || summary["whole_ball_native"]["balls"] != seeds.len() - trees
        || summary["balls"] != seeds.len()
        || summary["closed"] != seeds.len()
    {
        return Err("seed counts or restricted scopes differ".into());
    }
    let account = &shell["account"];
    let required = account["shell_required"]
        .as_u64()
        .ok_or("missing shell count")?;
    if required != 383829
        || account["core_status"] != "CERTIFIED"
        || account["status"] != "CERTIFIED"
        || account["shell_tested"] != required
        || account["shell_closed"] != required
        || account["shell_unresolved"] != json!([])
        || account["shell_untested"] != json!([])
    {
        return Err("Fourier shell account differs".into());
    }
    Ok(
        json!({"seed_ids":seeds.len(),"tree_roots":trees,"direct_roots":seeds.len()-trees,
              "minimum_transition":restricted,"reported_closed_shell_cells":required}),
    )
}

pub fn replay(directory: &Path) -> Result<Value, String> {
    let mut data = Vec::new();
    for (name, _) in SOURCES {
        data.push(std::fs::read(directory.join(name)).map_err(|e| format!("{name}: {e}"))?);
    }
    let partition = jaswal(&data[0])?;
    let json_doc = |i: usize| serde_json::from_slice::<Value>(&data[i]).map_err(|e| e.to_string());
    let topology = topology(&data[1], &json_doc(2)?, &json_doc(3)?)?;
    let mut digests = serde_json::Map::new();
    for ((name, expected), raw) in SOURCES.iter().zip(&data) {
        let actual = sha256_hex(raw);
        if actual != *expected {
            return Err(format!("digest differs for {name}"));
        }
        digests.insert(name.to_string(), json!(actual));
    }
    Ok(
        json!({"authority_effect":"None","scope":"published_record_accounting","jaswal":partition,
              "cwt":topology,"source_sha256":digests}),
    )
}
