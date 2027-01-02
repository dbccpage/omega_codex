//! Checks declared teamwork constants in a replayable ledger. AuthorityEffect: None.

use crate::gluing_wal::{GluingConflict, GluingStatus, WalGluingLedger};
use omega_symbol_game_runtime::refusal::Refusal;
use serde::Deserialize;
use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions, TryLockError};
use std::io;
use std::path::Path;

#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TeamworkConstantClaim {
    pub layer: String,
    pub constant_name: String,
    pub canonical_value: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TeamworkGluingError {
    Obstruction(Vec<GluingConflict>),
    Refused(Refusal),
}

fn refused(code: &str, message: &str) -> TeamworkGluingError {
    TeamworkGluingError::Refused(Refusal::new(code, message))
}

fn checkpoint_writer_lock(wal: &Path) -> Result<File, TeamworkGluingError> {
    fn resolved_wal(path: &Path) -> io::Result<std::path::PathBuf> {
        match fs::canonicalize(path) {
            Ok(path) => Ok(path),
            Err(error) if error.kind() == io::ErrorKind::NotFound => {
                let name = path.file_name().ok_or(error)?;
                let parent = path.parent().filter(|p| !p.as_os_str().is_empty());
                Ok(fs::canonicalize(parent.unwrap_or_else(|| Path::new(".")))?.join(name))
            }
            Err(error) => Err(error),
        }
    }

    let mut lock_path = resolved_wal(wal)
        .map_err(|error| refused("TEAMWORK_GLUING_WAL_LOCK_FAILED", &error.to_string()))?
        .into_os_string();
    // The stable sidecar keeps the WAL absent until its first append.
    // Keep the sidecar in place so another call can never lock a replacement inode.
    lock_path.push(".writer.lock");
    let lock = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(lock_path)
        .map_err(|error| refused("TEAMWORK_GLUING_WAL_LOCK_FAILED", &error.to_string()))?;
    match lock.try_lock() {
        Ok(()) => Ok(lock),
        Err(TryLockError::WouldBlock) => Err(refused(
            "TEAMWORK_GLUING_WAL_BUSY",
            "another checkpoint owns this WAL",
        )),
        Err(TryLockError::Error(error)) => Err(refused(
            "TEAMWORK_GLUING_WAL_LOCK_FAILED",
            &error.to_string(),
        )),
    }
}

/// Checkpoint calls serialize on the resolved WAL path. Success reports only
/// that the declared constants agree in this log.
pub fn teamwork_gluing_checkpoint(
    wal: &Path,
    declared: &[&str],
    claims: &[TeamworkConstantClaim],
) -> Result<BTreeMap<String, String>, TeamworkGluingError> {
    let _writer = checkpoint_writer_lock(wal)?;
    let mut ledger = WalGluingLedger::open_or_replay(wal).map_err(TeamworkGluingError::Refused)?;
    if !ledger.unreadable_tail_lines().is_empty() {
        return Err(refused(
            "TEAMWORK_GLUING_WAL_TORN",
            "WAL has an unreadable tail",
        ));
    }
    if claims
        .iter()
        .any(|claim| !declared.contains(&claim.constant_name.as_str()))
        || ledger
            .constant_claims()
            .iter()
            .any(|claim| !declared.contains(&claim.constant_name.as_str()))
    {
        return Err(refused(
            "TEAMWORK_GLUING_CONSTANT_UNDECLARED",
            "claim names an undeclared constant",
        ));
    }
    if claims
        .iter()
        .any(|claim| claim.layer.trim().is_empty() || claim.constant_name.trim().is_empty())
    {
        return Err(refused(
            "GLUING_WAL_INVALID_CLAIM",
            "layer and constant_name must be non-empty",
        ));
    }
    for claim in claims {
        ledger
            .append_constant_claim(
                &claim.layer,
                &claim.constant_name,
                &claim.canonical_value,
                &claim.layer,
            )
            .map_err(TeamworkGluingError::Refused)?;
    }
    let outcome = ledger.check_presheaf_gluing();
    match outcome.status {
        GluingStatus::Compatible => Ok(outcome.glued_constants),
        GluingStatus::Obstruction => Err(TeamworkGluingError::Obstruction(outcome.conflicts)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gluing_wal::{GluingConflict, WalGluingLedger};
    use std::collections::BTreeMap;
    use std::io::Write;

    fn claim(layer: &str, name: &str, value: &str) -> TeamworkConstantClaim {
        TeamworkConstantClaim {
            layer: layer.into(),
            constant_name: name.into(),
            canonical_value: value.into(),
        }
    }

    #[test]
    fn teamwork_gluing_checkpoint_conflict_and_replay() {
        let dir = tempfile::tempdir().unwrap();
        let wal = dir.path().join("gluing.wal");
        let claims = [claim("a", "k", "1"), claim("b", "k", "2")];
        let expected = Err(TeamworkGluingError::Obstruction(vec![GluingConflict {
            constant_name: "k".into(),
            first_layer: "a".into(),
            first_value: "1".into(),
            conflicting_layer: "b".into(),
            conflicting_value: "2".into(),
        }]));
        assert_eq!(teamwork_gluing_checkpoint(&wal, &["k"], &claims), expected);
        assert_eq!(teamwork_gluing_checkpoint(&wal, &["k"], &[]), expected);
    }

    #[test]
    fn teamwork_gluing_checkpoint_refuses_a_second_writer_and_replays_after_release() {
        let dir = tempfile::tempdir().unwrap();
        let wal = dir.path().join("wal");
        let expected = BTreeMap::from([("k".to_string(), "1".to_string())]);
        assert_eq!(
            teamwork_gluing_checkpoint(&wal, &["k"], &[claim("a", "k", "1")]),
            Ok(expected.clone())
        );
        let original = fs::read(&wal).unwrap();
        let owner = checkpoint_writer_lock(&wal).unwrap();
        let contender = std::thread::scope(|scope| {
            scope
                .spawn(|| teamwork_gluing_checkpoint(&wal, &["k"], &[claim("b", "k", "2")]))
                .join()
                .unwrap()
        });
        assert!(matches!(
            contender,
            Err(TeamworkGluingError::Refused(error)) if error.code == "TEAMWORK_GLUING_WAL_BUSY"
        ));
        assert_eq!(fs::read(&wal).unwrap(), original);
        drop(owner);
        assert_eq!(teamwork_gluing_checkpoint(&wal, &["k"], &[]), Ok(expected));
        assert_eq!(fs::read(&wal).unwrap(), original);
    }

    #[test]
    fn teamwork_gluing_checkpoint_agreement() {
        let dir = tempfile::tempdir().unwrap();
        let claims = [claim("a", "k", "1"), claim("b", "k", "1")];
        assert_eq!(
            teamwork_gluing_checkpoint(&dir.path().join("wal"), &["k"], &claims),
            Ok(BTreeMap::from([("k".to_string(), "1".to_string())]))
        );
    }

    #[test]
    fn teamwork_gluing_checkpoint_undeclared_is_atomic_and_replayed_claims_are_checked() {
        let dir = tempfile::tempdir().unwrap();
        let wal = dir.path().join("wal");
        let result = teamwork_gluing_checkpoint(
            &wal,
            &["k"],
            &[claim("a", "k", "1"), claim("b", "other", "2")],
        );
        assert!(
            matches!(result, Err(TeamworkGluingError::Refused(ref r)) if r.code == "TEAMWORK_GLUING_CONSTANT_UNDECLARED")
        );
        assert!(!wal.exists());
        let mut ledger = WalGluingLedger::open_or_replay(&wal).unwrap();
        ledger
            .append_constant_claim("a", "other", "2", "a")
            .unwrap();
        let result = teamwork_gluing_checkpoint(&wal, &["k"], &[]);
        assert!(
            matches!(result, Err(TeamworkGluingError::Refused(ref r)) if r.code == "TEAMWORK_GLUING_CONSTANT_UNDECLARED")
        );
    }

    #[test]
    fn teamwork_gluing_checkpoint_refuses_torn_tail() {
        let dir = tempfile::tempdir().unwrap();
        let wal = dir.path().join("wal");
        let mut ledger = WalGluingLedger::open_or_replay(&wal).unwrap();
        ledger.append_constant_claim("a", "k", "1", "a").unwrap();
        std::fs::OpenOptions::new()
            .append(true)
            .open(&wal)
            .unwrap()
            .write_all(b"{\"torn\":")
            .unwrap();
        let result = teamwork_gluing_checkpoint(&wal, &["k"], &[]);
        assert!(
            matches!(result, Err(TeamworkGluingError::Refused(ref r)) if r.code == "TEAMWORK_GLUING_WAL_TORN")
        );
    }

    #[test]
    fn teamwork_gluing_checkpoint_refuses_broken_hash_chain() {
        let dir = tempfile::tempdir().unwrap();
        let wal = dir.path().join("wal");
        let mut ledger = WalGluingLedger::open_or_replay(&wal).unwrap();
        ledger.append_constant_claim("a", "k", "1", "a").unwrap();
        let text = std::fs::read_to_string(&wal).unwrap();
        let mut record: serde_json::Value = serde_json::from_str(&text).unwrap();
        assert_eq!(record["payload"]["canonical_value"], "1");
        record["payload"]["canonical_value"] = "2".into();
        std::fs::write(&wal, format!("{}\n", record)).unwrap();
        let result = teamwork_gluing_checkpoint(&wal, &["k"], &[]);
        assert!(
            matches!(result, Err(TeamworkGluingError::Refused(ref r)) if r.code == "GLUING_WAL_CHAIN_BROKEN")
        );
    }
}
