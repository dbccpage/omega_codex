//! JSON requests and answers for the normal-form and DPO functions.
//! AuthorityEffect: None.
//!
//! Every entry point answers `{"ok": value}` or `{"error": {"code",
//! "message"}}`; the error is a decided refusal, not a transport failure.

use super::chase::{self, ChaseOptions, ChaseResult};
use super::micnf::fraction_text;
use super::relational::{self, Attrs, Fd, Schema};
use super::{bqnf, finite_dpo, micnf, tsnf, Outcome, Refusal};
use serde_json::{json, Map, Value};
use std::collections::BTreeMap;

fn answer(outcome: Outcome<Value>) -> Value {
    match outcome {
        Ok(v) => json!({ "ok": v }),
        Err(r) => json!({ "error": { "code": r.code, "message": r.message } }),
    }
}

fn bad(message: impl Into<String>) -> Refusal {
    Refusal::new("REQUEST_SHAPE", message)
}

fn get<'a>(v: &'a Value, name: &str) -> &'a Value {
    v.get(name).unwrap_or(&Value::Null)
}

fn strings(v: &Value, what: &str) -> Outcome<Vec<String>> {
    let items = v
        .as_array()
        .ok_or_else(|| bad(format!("{what} must be a list of strings")))?;
    items
        .iter()
        .map(|i| {
            i.as_str()
                .map(str::to_owned)
                .ok_or_else(|| bad(format!("{what} must be a list of strings")))
        })
        .collect()
}

fn attr_set(v: &Value, what: &str) -> Outcome<Attrs> {
    Ok(strings(v, what)?.into_iter().collect())
}

fn attr_sets(v: &Value, what: &str) -> Outcome<Vec<Attrs>> {
    let items = v
        .as_array()
        .ok_or_else(|| bad(format!("{what} must be a list")))?;
    items.iter().map(|i| attr_set(i, what)).collect()
}

fn fds(v: &Value) -> Outcome<Vec<Fd>> {
    let items = v
        .as_array()
        .ok_or_else(|| bad("dependencies must be a list"))?;
    items
        .iter()
        .map(|i| {
            Fd::new(
                attr_set(get(i, "determinant"), "determinant")?,
                attr_set(get(i, "dependent"), "dependent")?,
            )
        })
        .collect()
}

fn schema(v: &Value) -> Outcome<Schema> {
    let domains = v.get("attribute_domains").filter(|d| !d.is_null()).cloned();
    Ok(Schema {
        attributes: attr_set(get(v, "attributes"), "attributes")?,
        dependencies: fds(get(v, "dependencies"))?,
        domains,
    })
}

fn set_json(s: &Attrs) -> Value {
    json!(s.iter().collect::<Vec<_>>())
}

fn fd_json(fd: &Fd) -> Value {
    json!({ "determinant": set_json(&fd.determinant), "dependent": set_json(&fd.dependent) })
}

fn schema_json(s: &Schema) -> Value {
    json!({ "attributes": set_json(&s.attributes), "dependencies": s.dependencies.iter().map(fd_json).collect::<Vec<_>>() })
}

fn verdict_json((ok, msg): relational::Verdict) -> Value {
    json!([ok, msg])
}

fn chase_json(r: &ChaseResult) -> Value {
    let steps: Vec<Value> = r
        .steps
        .iter()
        .map(|s| {
            json!({
                "step_number": s.step_number,
                "fd_applied": fd_json(&s.fd_applied),
                "rows_matched": [s.rows_matched.0, s.rows_matched.1],
                "attribute_equated": s.attribute_equated,
                "old_symbol": s.old_symbol,
                "new_symbol": s.new_symbol,
            })
        })
        .collect();
    json!({
        "is_implied": r.is_implied,
        "status": r.status,
        "heading": r.heading,
        "components": r.components,
        "steps": steps,
        "initial_tableau": r.initial_tableau,
        "final_tableau": r.final_tableau,
        "distinguished_row_index": r.distinguished_row_index,
        "spurious_tuple_witness": r.spurious_tuple_witness,
    })
}

fn chase_options(v: &Value) -> Outcome<ChaseOptions> {
    let keys = match v.get("candidate_keys").filter(|k| !k.is_null()) {
        Some(k) => Some(attr_sets(k, "candidate_keys")?),
        None => None,
    };
    let max_iterations = match v.get("max_iterations").filter(|k| !k.is_null()) {
        Some(m) => m
            .as_i64()
            .ok_or_else(|| bad("max_iterations must be an integer"))?,
        None => 1000,
    };
    let early_exit = v.get("early_exit").and_then(Value::as_bool).unwrap_or(true);
    Ok(ChaseOptions {
        candidate_keys: keys,
        max_iterations,
        early_exit,
    })
}

fn relational_op(v: &Value) -> Outcome<Value> {
    let op = get(v, "op")
        .as_str()
        .ok_or_else(|| bad("op must be a string"))?;
    match op {
        "closure" => Ok(set_json(&relational::closure(
            &attr_set(get(v, "attributes"), "attributes")?,
            &fds(get(v, "dependencies"))?,
        ))),
        "candidate_keys" => Ok(json!(schema(get(v, "schema"))?
            .candidate_keys()?
            .iter()
            .map(set_json)
            .collect::<Vec<_>>())),
        "prime_attributes" => Ok(set_json(&schema(get(v, "schema"))?.prime_attributes()?)),
        "is_superkey" => Ok(json!(
            schema(get(v, "schema"))?.is_superkey(&attr_set(get(v, "attributes"), "attributes")?)
        )),
        "check_1nf" => {
            let s = schema(get(v, "schema"))?;
            Ok(verdict_json(relational::check_1nf(
                &s,
                v.get("attribute_domains"),
            )))
        }
        "check_2nf" => Ok(verdict_json(relational::check_2nf(&schema(get(
            v, "schema",
        ))?)?)),
        "check_3nf" => Ok(verdict_json(relational::check_3nf(&schema(get(
            v, "schema",
        ))?)?)),
        "check_bcnf" => Ok(verdict_json(relational::check_bcnf(&schema(get(
            v, "schema",
        ))?))),
        "lossless" => Ok(verdict_json(chase::check_lossless_decomposition(
            &schema(get(v, "schema"))?,
            &attr_sets(get(v, "sub_schemas"), "sub_schemas")?,
        )?)),
        "dependency_preservation" => Ok(verdict_json(relational::check_dependency_preservation(
            &schema(get(v, "schema"))?,
            &attr_sets(get(v, "sub_schemas"), "sub_schemas")?,
        ))),
        "chase" => {
            let res = chase::chase_join_dependency(
                &attr_set(get(v, "heading"), "heading")?,
                &fds(get(v, "dependencies"))?,
                &attr_sets(get(v, "components"), "components")?,
                &chase_options(v)?,
            )?;
            Ok(chase_json(&res))
        }
        "confluence" => {
            let keys = chase_options(v)?.candidate_keys;
            let perms = match v.get("permutations").filter(|p| !p.is_null()) {
                Some(p) => {
                    let rows = p
                        .as_array()
                        .ok_or_else(|| bad("permutations must be a list"))?;
                    let parsed: Outcome<Vec<Vec<usize>>> = rows
                        .iter()
                        .map(|r| {
                            r.as_array()
                                .ok_or_else(|| bad("a permutation must be a list"))?
                                .iter()
                                .map(|i| {
                                    i.as_u64()
                                        .map(|i| i as usize)
                                        .ok_or_else(|| bad("permutation entries are indices"))
                                })
                                .collect()
                        })
                        .collect();
                    Some(parsed?)
                }
                None => None,
            };
            let res = chase::chase_confluence(
                &attr_set(get(v, "heading"), "heading")?,
                &fds(get(v, "dependencies"))?,
                &attr_sets(get(v, "components"), "components")?,
                keys,
                perms,
            )?;
            let partitions: Vec<Value> = res
                .partitions
                .iter()
                .map(|p| {
                    json!(p
                        .iter()
                        .map(|cells| cells.iter().map(|(r, c)| json!([r, c])).collect::<Vec<_>>())
                        .collect::<Vec<_>>())
                })
                .collect();
            Ok(
                json!({ "confluent": res.confluent, "orders": res.orders, "partitions": partitions }),
            )
        }
        "minimal_cover" => Ok(json!(relational::minimal_cover(&fds(get(
            v,
            "dependencies"
        ))?)
        .iter()
        .map(fd_json)
        .collect::<Vec<_>>())),
        "project_dependencies" => Ok(json!(relational::project_dependencies(
            &fds(get(v, "dependencies"))?,
            &attr_set(get(v, "subset"), "subset")?
        )
        .iter()
        .map(fd_json)
        .collect::<Vec<_>>())),
        "bernstein" => Ok(json!(relational::synthesize_3nf_bernstein(&schema(get(
            v, "schema"
        ))?)?
        .iter()
        .map(set_json)
        .collect::<Vec<_>>())),
        "bcnf_tree" => Ok(json!(relational::decompose_bcnf_tree(&schema(get(
            v, "schema"
        ))?)
        .iter()
        .map(schema_json)
        .collect::<Vec<_>>())),
        other => Err(bad(format!("unknown relational op {other:?}"))),
    }
}

/// `relational_normal_form_evaluate`.
pub fn evaluate_relational(v: &Value) -> Value {
    answer(relational_op(v))
}

fn cells(v: &Value, what: &str) -> Outcome<Vec<Vec<i64>>> {
    let Some(rows) = v.as_array() else {
        return if v.is_null() {
            Ok(Vec::new())
        } else {
            Err(bad(format!("{what} must be a list")))
        };
    };
    rows.iter()
        .map(|r| {
            r.as_array()
                .ok_or_else(|| bad(format!("{what} entries must be lists of integers")))?
                .iter()
                .map(|i| {
                    i.as_i64()
                        .ok_or_else(|| bad(format!("{what} entries must be lists of integers")))
                })
                .collect()
        })
        .collect()
}

/// `tsnf_verify`; with `matrix`, the Smith normal form invariants of that matrix.
pub fn evaluate_tsnf(v: &Value) -> Value {
    answer((|| {
        if let Some(rows) = v.get("matrix") {
            let matrix = cells(rows, "matrix")?;
            let wide: Vec<Vec<i128>> = matrix
                .iter()
                .map(|r| r.iter().map(|&x| i128::from(x)).collect())
                .collect();
            let diag = tsnf::smith_normal_form(&wide)?;
            return Ok(json!(diag
                .iter()
                .map(|d| d.to_string())
                .collect::<Vec<_>>()));
        }
        let vertices: Vec<i64> = get(v, "vertices")
            .as_array()
            .ok_or_else(|| bad("vertices must be a list of integers"))?
            .iter()
            .map(|i| {
                i.as_i64()
                    .ok_or_else(|| bad("vertices must be a list of integers"))
            })
            .collect::<Outcome<_>>()?;
        let res = tsnf::verify_tsnf(
            &vertices,
            &cells(get(v, "edges"), "edges")?,
            &cells(get(v, "faces"), "faces")?,
            &cells(get(v, "tetrahedra"), "tetrahedra")?,
        )?;
        Ok(json!({
            "is_tsnf": res.is_tsnf,
            "status": res.status,
            "canonical_vertex_order": res.canonical_vertex_order,
            "stokes_nilpotent": res.stokes_nilpotent,
            "smith_invariant_divisibility": res.smith_invariant_divisibility,
            "euler_poincare_consistent": res.euler_poincare_consistent,
            "betti_numbers": res.betti_numbers,
            "torsion_coefficients": res.torsion_coefficients,
            "euler_characteristic": res.euler_characteristic,
            "defects": res.defects,
        }))
    })())
}

/// `micnf_verify`.
pub fn evaluate_micnf(v: &Value) -> Value {
    answer((|| {
        let sectors = get(v, "sectors")
            .as_array()
            .ok_or_else(|| bad("sectors must be a list"))?;
        let ids = strings(get(v, "cancellation_ids"), "cancellation_ids")?;
        let map = get(v, "involution_map")
            .as_object()
            .ok_or_else(|| bad("involution_map must be an object"))?;
        let involution: BTreeMap<String, String> = map
            .iter()
            .map(|(k, val)| {
                Ok((
                    k.clone(),
                    val.as_str()
                        .ok_or_else(|| bad("involution targets are strings"))?
                        .to_owned(),
                ))
            })
            .collect::<Outcome<_>>()?;
        let res = micnf::verify_micnf(sectors, &ids, &involution)?;
        Ok(json!({
            "terminal": res.terminal,
            "pairs": res.pairs.iter().map(|(a, b)| json!([a, b])).collect::<Vec<_>>(),
            "survivors": res.survivors,
            "signed_sum": fraction_text(&res.signed_sum),
            "survivor_sum": fraction_text(&res.survivor_sum),
        }))
    })())
}

fn image(v: &Value) -> Outcome<Map<String, Value>> {
    match v {
        Value::Null => Ok(Map::new()),
        Value::Object(m) => Ok(m.clone()),
        _ => Err(bad("event images must be objects")),
    }
}

/// `bqnf_evaluate`.
pub fn evaluate_bqnf(v: &Value) -> Value {
    answer((|| {
        let b = get(v, "boundary");
        let list = |name: &str| -> Outcome<Vec<String>> {
            match b.get(name) {
                None | Some(Value::Null) => Ok(Vec::new()),
                Some(x) => strings(x, name),
            }
        };
        let boundary = bqnf::Boundary {
            relations: list("relations")?,
            attributes: list("attributes")?,
            predicates: list("predicates")?,
            groups: list("groups")?,
            aggregates: list("aggregates")?,
            retained_structure: list("retained_structure")?,
        };
        let e = get(v, "event");
        let event = bqnf::Event {
            op: get(e, "op").as_str().unwrap_or_default().to_owned(),
            relation: get(e, "relation").as_str().unwrap_or_default().to_owned(),
            old: image(get(e, "old"))?,
            new: image(get(e, "new"))?,
        };
        let initial = match get(v, "initial_state") {
            Value::Null => None,
            Value::Object(m) => Some(m.clone()),
            _ => return Err(bad("initial_state must be an object")),
        };
        bqnf::evaluate(&boundary, &event, initial.as_ref())
    })())
}

fn attrs_json(attrs: &finite_dpo::Attrs) -> Value {
    json!(attrs.iter().map(|(k, v)| json!([k, v])).collect::<Vec<_>>())
}

/// The checked graph in request form (sorted by id) with its digest.
fn graph_answer(g: &finite_dpo::Graph) -> Value {
    let parts: Vec<Value> = g
        .parts
        .iter()
        .map(|p| json!({"id": p.id, "kind": p.kind, "attrs": attrs_json(&p.attrs)}))
        .collect();
    let links: Vec<Value> = g
        .links
        .iter()
        .map(|l| json!({"id": l.id, "kind": l.kind, "source": l.source, "target": l.target, "attrs": attrs_json(&l.attrs)}))
        .collect();
    json!({ "graph": {"parts": parts, "links": links}, "digest": finite_dpo::graph_digest(g) })
}

/// `finite_dpo_evaluate` with `op` in `graph`, `rule`, `apply`.
pub fn evaluate_finite_dpo(v: &Value) -> Value {
    answer((|| match get(v, "op").as_str() {
        Some("graph") => Ok(graph_answer(&finite_dpo::decode_graph(get(v, "graph"))?)),
        Some("rule") => {
            let rule = finite_dpo::decode_rule(get(v, "rule"))?;
            Ok(json!({
                "rule_id": rule.rule_id,
                "left": graph_answer(&rule.left),
                "interface": graph_answer(&rule.interface),
                "right": graph_answer(&rule.right),
                "digest": finite_dpo::rule_digest(&rule),
            }))
        }
        Some("apply") => {
            let r = finite_dpo::apply_registered_rule(v)?;
            Ok(json!({
                "state": graph_answer(&r.state),
                "fuel_remaining": r.fuel_remaining,
                "before_digest": r.before_digest,
                "after_digest": r.after_digest,
                "rule_id": r.rule_id,
                "part_match": r.part_match.iter().map(|(a, b)| json!([a, b])).collect::<Vec<_>>(),
                "link_match": r.link_match.iter().map(|(a, b)| json!([a, b])).collect::<Vec<_>>(),
            }))
        }
        _ => Err(bad("op must be graph, rule or apply")),
    })())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn relational_round_trip() {
        let req = json!({"op": "check_bcnf", "schema": {"attributes": ["S", "J", "T"], "dependencies": [
            {"determinant": ["S", "J"], "dependent": ["T"]}, {"determinant": ["T"], "dependent": ["J"]}]}});
        let out = evaluate_relational(&req);
        assert_eq!(out["ok"][0], false);
        let refused = evaluate_relational(
            &json!({"op": "check_bcnf", "schema": {"attributes": ["A"], "dependencies": [{"determinant": [], "dependent": ["A"]}]}}),
        );
        assert_eq!(refused["error"]["code"], "FD_EMPTY_DETERMINANT");
    }

    #[test]
    fn tsnf_round_trip() {
        let out = evaluate_tsnf(&json!({"vertices": [0, 1], "edges": [[0, 1]]}));
        assert_eq!(out["ok"]["betti_numbers"]["b0"], 1);
    }
}
