//! Condition indexing policy (ALEPHIR_REFACTOR_006: moved out of
//! `infrastructure/store.rs`).
//!
//! AuthorityEffect: None.
//!
//! Per active declaration: one `context/v1` condition per Pi binder plus
//! the conclusion; for theorems a canonical-condition normal (bucket +
//! key + mapping, or a residual reason) and, on a match with an earlier
//! declaration of the same normal, a transport pair; per
//! `(universe_count, skeleton_key)` an LGG pair against the bucket's first
//! declaration when anti-unification completes. Storage is behind
//! `ConditionRepository`; the policy reads no table and opens no file.

use crate::domain::expr::{canonical_json, sha256_hex};
use crate::domain::generalize::{
    anti_unify, canonical_condition, peel_pi_binders, transport_certificate_with_universes,
    AntiUnifyOutcome,
};
use crate::outcome::EngineError;
use serde_json::{json, Value};
use std::collections::HashMap;

/// Transport certificates generated per run; pairs past the cap are
/// recorded with `status: budget`, never as unsupported.
pub const TRANSPORT_CERT_CAP: usize = 12;

/// One active declaration, in ascending id order.
pub struct ConditionInput {
    pub decl_id: i64,
    pub kind: String,
    pub universe_count: i64,
    pub skeleton_key: String,
    pub type_tree: Value,
}

/// An earlier declaration that shares a canonical-condition normal.
pub struct NormalMatch {
    pub decl_id: i64,
    pub type_tree: Value,
    pub universe_count: i64,
}

/// The storage the policy writes to and the one lookup it needs.
pub trait ConditionRepository {
    fn insert_condition(
        &mut self,
        decl_id: i64,
        position: i64,
        role: &str,
        key: &str,
        canonical: &str,
    ) -> Result<(), EngineError>;
    /// `bucket`/`normal` None with `residual` Some records a refusal.
    fn insert_normal(
        &mut self,
        decl_id: i64,
        bucket: Option<&str>,
        normal: Option<&str>,
        mapping: &str,
        residual: Option<&str>,
    ) -> Result<(), EngineError>;
    /// Lowest-id earlier active declaration (id < `decl_id`) with this
    /// normal already recorded; None when none (or its record is unusable).
    fn earlier_normal_match(
        &mut self,
        bucket: &str,
        normal: &str,
        decl_id: i64,
    ) -> Result<Option<NormalMatch>, EngineError>;
    fn insert_pair(
        &mut self,
        lhs: i64,
        rhs: i64,
        kind: &str,
        evidence: &str,
    ) -> Result<(), EngineError>;
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct ConditionCounts {
    pub declarations_indexed: usize,
    pub conditions_inserted: usize,
    pub normals_inserted: usize,
    pub lgg_pairs_inserted: usize,
    pub transport_pairs_inserted: usize,
}

/// Index conditions, normals, LGG and transport pairs for `decls`.
pub fn index_conditions<R, I>(repo: &mut R, decls: I) -> Result<ConditionCounts, EngineError>
where
    R: ConditionRepository + ?Sized,
    I: IntoIterator<Item = ConditionInput>,
{
    let mut counts = ConditionCounts::default();
    let mut skeletons: HashMap<(i64, String), (i64, Value)> = HashMap::new();
    let mut transport_pairs: Vec<(i64, i64, Value, Value, i64, i64)> = Vec::new();

    for d in decls {
        let ConditionInput {
            decl_id,
            kind,
            universe_count: uc,
            skeleton_key,
            type_tree,
        } = d;
        counts.declarations_indexed += 1;
        let (binders, goal) = peel_pi_binders(&type_tree);
        let mut ctx: Vec<Value> = Vec::new();
        let total_pos = binders.len() + 1;
        for pos in 0..total_pos {
            let (role, b_kind, expr): (&str, Value, &Value) = if pos < binders.len() {
                let (ref bk, ref dom) = binders[pos];
                let r = if bk.as_i64() == Some(3) {
                    "instance"
                } else {
                    "domain"
                };
                (r, bk.clone(), dom)
            } else {
                ("conclusion", Value::Null, goal)
            };
            let val = json!(["context/v1", uc, ctx, b_kind, expr]);
            let encoded = canonical_json(&val)?;
            let digest = sha256_hex(encoded.as_bytes());
            repo.insert_condition(decl_id, pos as i64, role, &digest, &encoded)?;
            counts.conditions_inserted += 1;
            if pos < binders.len() {
                ctx.push(json!([b_kind, expr]));
            }
        }

        if kind != "theorem" && kind != "thm" {
            continue;
        }
        let u_usize = usize::try_from(uc.max(0)).unwrap_or(0);
        match canonical_condition(&type_tree, u_usize) {
            Ok(cond) => {
                let bucket =
                    sha256_hex(canonical_json(&Value::String(cond.key.clone()))?.as_bytes());
                let mapping_json = canonical_json(&json!(cond.mapping))?;
                if let Some(m) = repo.earlier_normal_match(&bucket, &cond.key, decl_id)? {
                    transport_pairs.push((
                        m.decl_id,
                        decl_id,
                        m.type_tree,
                        type_tree.clone(),
                        m.universe_count,
                        uc,
                    ));
                }
                repo.insert_normal(decl_id, Some(&bucket), Some(&cond.key), &mapping_json, None)?;
                counts.normals_inserted += 1;
            }
            Err(reason) => {
                repo.insert_normal(decl_id, None, None, "null", Some(&reason.detail))?;
                counts.normals_inserted += 1;
            }
        }

        let skel_bucket = (uc, skeleton_key);
        if let Some((first_id, first_tree)) = skeletons.get(&skel_bucket) {
            if *first_id != decl_id {
                if let AntiUnifyOutcome::Complete(proposal) =
                    anti_unify(first_tree, &type_tree, false, None)?
                {
                    let ev = serde_json::to_string(&proposal)
                        .map_err(|e| EngineError::new("serialization-error", e.to_string()))?;
                    repo.insert_pair(*first_id, decl_id, "LGG", &ev)?;
                    counts.lgg_pairs_inserted += 1;
                }
            }
        } else {
            skeletons.insert(skel_bucket, (decl_id, type_tree));
        }
    }

    for (n, (lhs, rhs, left, right, lhs_uc, rhs_uc)) in transport_pairs.into_iter().enumerate() {
        let evidence = if lhs_uc != rhs_uc {
            json!({
                "status": "unsupported",
                "reason": format!("universe parameter counts differ: {lhs_uc} vs {rhs_uc}"),
            })
        } else if n < TRANSPORT_CERT_CAP {
            match transport_certificate_with_universes(
                &left,
                &right,
                usize::try_from(lhs_uc.max(0)).unwrap_or(0),
            ) {
                Ok(cert) => json!({
                    "status": "SUPPORTED",
                    "canonical_key": cert.canonical_key,
                    "source": cert.source,
                }),
                Err(reason) => json!({ "status": "unsupported", "reason": reason.detail }),
            }
        } else {
            json!({ "status": "budget" })
        };
        repo.insert_pair(lhs, rhs, "transport", &canonical_json(&evidence)?)?;
        counts.transport_pairs_inserted += 1;
    }
    Ok(counts)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Default)]
    struct MemRepo {
        conditions: Vec<(i64, i64, String)>,
        normals: Vec<(i64, Option<String>, Option<String>)>,
        pairs: Vec<(i64, i64, String)>,
        evidence: Vec<String>,
    }

    impl ConditionRepository for MemRepo {
        fn insert_condition(
            &mut self,
            d: i64,
            p: i64,
            role: &str,
            _k: &str,
            _c: &str,
        ) -> Result<(), EngineError> {
            self.conditions.push((d, p, role.to_owned()));
            Ok(())
        }
        fn insert_normal(
            &mut self,
            d: i64,
            b: Option<&str>,
            n: Option<&str>,
            _m: &str,
            _r: Option<&str>,
        ) -> Result<(), EngineError> {
            self.normals
                .push((d, b.map(str::to_owned), n.map(str::to_owned)));
            Ok(())
        }
        fn earlier_normal_match(
            &mut self,
            b: &str,
            n: &str,
            d: i64,
        ) -> Result<Option<NormalMatch>, EngineError> {
            Ok(self
                .normals
                .iter()
                .filter(|(id, bb, nn)| {
                    *id < d && bb.as_deref() == Some(b) && nn.as_deref() == Some(n)
                })
                .map(|(id, _, _)| *id)
                .min()
                .map(|id| NormalMatch {
                    decl_id: id,
                    type_tree: nat_eq(),
                    universe_count: 0,
                }))
        }
        fn insert_pair(&mut self, l: i64, r: i64, k: &str, e: &str) -> Result<(), EngineError> {
            self.pairs.push((l, r, k.to_owned()));
            self.evidence.push(e.to_owned());
            Ok(())
        }
    }

    fn nat_eq() -> Value {
        json!(["c", [null, "Nat"], []])
    }

    fn decl(id: i64, kind: &str) -> ConditionInput {
        ConditionInput {
            decl_id: id,
            kind: kind.to_owned(),
            universe_count: 0,
            skeleton_key: "s".to_owned(),
            type_tree: nat_eq(),
        }
    }

    #[test]
    fn policy_runs_against_an_in_memory_repository() {
        let mut repo = MemRepo::default();
        let counts = index_conditions(
            &mut repo,
            vec![decl(1, "theorem"), decl(2, "theorem"), decl(3, "def")],
        )
        .expect("index");
        assert_eq!(counts.declarations_indexed, 3);
        // One conclusion condition per declaration (no binders).
        assert_eq!(counts.conditions_inserted, 3);
        assert!(repo
            .conditions
            .iter()
            .all(|(_, p, r)| *p == 0 && r == "conclusion"));
        // Defs get no normal; the two theorems do.
        assert_eq!(counts.normals_inserted, 2);
        // Same normal: one transport pair 1 -> 2; same skeleton: LGG pairs.
        assert!(repo.pairs.contains(&(1, 2, "transport".to_owned())));
        assert_eq!(counts.transport_pairs_inserted, 1);
        // Defs skip the skeleton buckets, so the only LGG pair is 1 -> 2.
        assert_eq!(counts.lgg_pairs_inserted, 1);
        assert!(repo.pairs.contains(&(1, 2, "LGG".to_owned())));
        assert_eq!(repo.pairs.len(), 2);
        // Identical types: the transport certificate is SUPPORTED.
        let t = repo.pairs.iter().position(|p| p.2 == "transport").unwrap();
        let ev: Value = serde_json::from_str(&repo.evidence[t]).unwrap();
        assert_eq!(ev["status"], "SUPPORTED", "{ev}");
    }

    #[test]
    fn transport_certificates_stop_at_the_cap_with_budget_status() {
        let mut repo = MemRepo::default();
        let n = TRANSPORT_CERT_CAP as i64 + 3;
        let counts =
            index_conditions(&mut repo, (1..=n + 1).map(|i| decl(i, "theorem"))).expect("index");
        // Every later theorem matches decl 1: n transport pairs.
        assert_eq!(counts.transport_pairs_inserted, n as usize);
        let statuses: Vec<String> = repo
            .pairs
            .iter()
            .zip(&repo.evidence)
            .filter(|(p, _)| p.2 == "transport")
            .map(|(_, e)| {
                serde_json::from_str::<Value>(e).unwrap()["status"]
                    .as_str()
                    .unwrap()
                    .to_owned()
            })
            .collect();
        assert!(statuses[..TRANSPORT_CERT_CAP]
            .iter()
            .all(|s| s == "SUPPORTED"));
        assert!(statuses[TRANSPORT_CERT_CAP..].iter().all(|s| s == "budget"));
    }
}
