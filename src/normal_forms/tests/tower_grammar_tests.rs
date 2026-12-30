//! Replays the Python tower outputs pinned in `data/tower_python_reference.json`
//! (rewritten or checked by the script beside it) through the Rust port, and
//! checks the corpus relationships and the individual validators.

use normal_forms::tower::golden_corpus as gc;
use normal_forms::tower::{grammar, parser};
use serde_json::Value;

fn check_active(
    got: Result<bool, normal_forms::tower::support::DomainError>,
    want: &Value,
    label: &str,
) {
    match (got, want) {
        (Ok(b), Value::Bool(w)) => assert_eq!(b, *w, "{label}"),
        (Err(e), Value::Object(w)) => {
            assert_eq!(e.class_name(), w["class"], "{label}");
            assert_eq!(e.message, w["text"], "{label}");
        }
        (g, w) => panic!("{label}: got {g:?}, want {w}"),
    }
}

#[test]
fn golden_corpus_replays_python_outcomes() {
    let cases: Vec<Value> = serde_json::from_str(PINNED).expect("pinned JSON");
    assert_eq!(cases.len(), 125);
    for case in &cases {
        let text = case["text"].as_str().unwrap();
        // grammar.py
        match (grammar::parse(text), &case["grammar"]) {
            (Ok(p), w) if w.get("ok").is_some() => {
                assert_eq!(
                    grammar::serialize(&p),
                    w["ok"],
                    "grammar serialize {text:?}"
                );
                let act = case["grammar_active"].as_array().unwrap();
                for (lvl, want) in act.iter().enumerate() {
                    check_active(
                        grammar::is_active_at_level(&p, lvl as i64),
                        want,
                        &format!("grammar level {lvl} {text:?}"),
                    );
                }
            }
            (Err(e), w) if w.get("err").is_some() => {
                let w = &w["err"];
                assert_eq!(w["class"], "GrammarError");
                assert_eq!(e.to_string(), w["text"], "grammar error {text:?}");
                assert_eq!(e.reason, w["reason"], "grammar reason {text:?}");
                assert_eq!(
                    e.position as u64,
                    w["position"].as_u64().unwrap(),
                    "grammar position {text:?}"
                );
            }
            (g, w) => panic!("grammar {text:?}: got {g:?}, want {w}"),
        }
        // parser.py
        match (parser::parse_packet(text), &case["parser"]) {
            (Ok(p), w) if w.get("ok").is_some() => {
                assert_eq!(
                    parser::serialize_packet(&p),
                    w["ok"],
                    "parser serialize {text:?}"
                );
                assert_eq!(
                    parser::serialize_packet(&p),
                    text,
                    "serialize . parse is the identity"
                );
                let act = case["parser_active"].as_array().unwrap();
                for (lvl, want) in act.iter().enumerate() {
                    check_active(
                        parser::is_active_at_level(&p, lvl as i64),
                        want,
                        &format!("parser level {lvl} {text:?}"),
                    );
                }
                match (parser::validate_packet_semantics(&p), &case["semantics"]) {
                    (Ok(()), Value::String(s)) => assert_eq!(s, "ok", "{text:?}"),
                    (Err(e), Value::Object(w)) => {
                        assert_eq!(e.class_name(), w["class"], "semantic class {text:?}");
                        assert_eq!(e.to_string(), w["text"], "semantic text {text:?}");
                        assert!(e.is_validation_error());
                    }
                    (g, w) => panic!("semantics {text:?}: got {g:?}, want {w}"),
                }
            }
            (Err(e), w) if w.get("err").is_some() => {
                let w = &w["err"];
                assert_eq!(e.class_name(), w["class"], "parser class {text:?}");
                assert_eq!(e.to_string(), w["text"], "parser text {text:?}");
                let pos = e.positioned().expect("grammar errors carry a position");
                assert_eq!(pos.reason, w["reason"], "parser reason {text:?}");
                assert_eq!(
                    pos.position as u64,
                    w["position"].as_u64().unwrap(),
                    "parser position {text:?}"
                );
                assert!(e.is_grammar_error());
            }
            (g, w) => panic!("parser {text:?}: got {g:?}, want {w}"),
        }
    }
}

#[test]
fn corpus_sets_have_the_documented_relationships() {
    // Section 3.3: every MSS-0 forbidden packet is a verbatim VALID member, legal syntax, inactive at level 0.
    for t in gc::MSS0_FORBIDDEN {
        assert!(gc::VALID.contains(&t));
        let p = grammar::parse(t).unwrap();
        assert!(!grammar::is_active_at_level(&p, 0).unwrap());
        assert!(grammar::is_active_at_level(&p, 1).unwrap());
    }
    // Section 17: the sixth INVALID entry parses but is inactive at level 1.
    let (text, why) = gc::INVALID[5];
    assert!(why.contains("inactive"));
    let p = grammar::parse(text).unwrap();
    assert!(!grammar::is_active_at_level(&p, 1).unwrap());
    for (text, _) in &gc::INVALID[..5] {
        assert!(grammar::parse(text).is_err(), "{text}");
    }
    // Section 11: the deficit fixture balances 6 = 5 + 1 and validates.
    assert_eq!(
        gc::DEFICIT_2D_FULL_TURN_SIXTHS,
        gc::DEFICIT_2D_ANGLE_SUM_SIXTHS + gc::DEFICIT_2D_DEFICIT_SIXTHS
    );
    let p = parser::parse_packet(gc::DEFICIT_RECEIPT_2D).unwrap();
    parser::validate_packet_semantics(&p).unwrap();
    // Section 19: the canonical sequence validates end to end.
    for t in gc::CANONICAL_SEQUENCE {
        parser::validate_packet_semantics(&parser::parse_packet(t).unwrap()).unwrap();
    }
    assert_eq!(gc::SIGMA_36.chars().count(), 36);
    assert_eq!(parser::GAMMA_38.chars().count(), 38);
    assert!(parser::GAMMA_38.chars().all(gc::in_gamma_38));
}

#[test]
fn ast_accessors_and_atom_rules() {
    let p = grammar::parse("op<<101><10><0><1><10>>").unwrap();
    let grammar::Packet::App(app) = &p else {
        panic!("app expected")
    };
    assert_eq!(app.opcode(), Some("101"));
    assert_eq!(app.arity(), 4);
    assert_eq!(app.arguments().len(), 4);
    assert_eq!(app.opcode_node().unwrap().serialize(), "<101>");
    assert_eq!(p.to_string(), "op<<101><10><0><1><10>>");
    assert_eq!(p.type_name(), "App");
    let empty = grammar::App::new(vec![]);
    assert_eq!(empty.opcode(), None);
    assert_eq!(empty.arity(), 0);
    assert_eq!(
        empty.opcode_node().unwrap_err().message,
        "untyped application has no opcode"
    );
    let untyped = grammar::App::new(vec![grammar::Packet::Diff]);
    assert_eq!(untyped.opcode(), None);

    let a = grammar::Atom::new("101").unwrap();
    assert!(a.is_binary());
    assert_eq!(a.as_binary_int().unwrap(), 5u32.into());
    assert_eq!(a.value(), "101");
    let z = grammar::Atom::new("z9").unwrap();
    assert!(!z.is_binary());
    assert_eq!(z.as_binary_int().unwrap_err().message, "atom is not binary");
    assert_eq!(
        grammar::Atom::new("").unwrap_err().message,
        "Atom.word must be nonempty (use Diff() for <>)"
    );
    assert_eq!(
        grammar::Atom::new("aB,").unwrap_err().message,
        "Atom.word contains glyphs outside Sigma36: [',', 'B']"
    );
    assert_eq!(grammar::active_alphabet_by_level(1), Some("01"));
    assert_eq!(grammar::active_alphabet_by_level(3), None);
}

#[test]
fn rational_and_parse_round_trip_over_small_box() {
    // Property loop: every reduced rational sign/num/den with num, den < 16 validates to its value;
    // every unreduced one is refused; serialize . parse is the identity on all of them.
    use num_bigint::BigInt;
    use num_rational::BigRational;
    fn gcd(a: u32, b: u32) -> u32 {
        if b == 0 {
            a
        } else {
            gcd(b, a % b)
        }
    }
    for sign in 0..2u32 {
        for num in 0..16u32 {
            for den in 0..16u32 {
                let text = format!("op<<10010><{sign:b}><{num:b}><{den:b}>>");
                let p = parser::parse_packet(&text).unwrap();
                assert_eq!(parser::serialize_packet(&p), text);
                let grammar::Packet::App(app) = &p else {
                    unreachable!()
                };
                let res = parser::validate_rational(app);
                let legal = den > 0 && gcd(num, den) == 1 && (num != 0 || (sign == 0 && den == 1));
                assert_eq!(res.is_ok(), legal, "{text}");
                if legal {
                    let n = if sign == 1 { -(num as i64) } else { num as i64 };
                    assert_eq!(
                        res.unwrap(),
                        BigRational::new(BigInt::from(n), BigInt::from(den))
                    );
                }
            }
        }
    }
}

#[test]
fn simplex_ordering_property_over_small_box() {
    // Every 2-subset/sequence of vertices 0..6 as a 1-simplex: valid iff strictly ascending.
    for u in 0..6u32 {
        for v in 0..6u32 {
            let text = format!("op<<101><1><{u:b}><{v:b}>>");
            let p = parser::parse_packet(&text).unwrap();
            let grammar::Packet::App(app) = &p else {
                unreachable!()
            };
            assert_eq!(
                parser::validate_level3_simplex(app).is_ok(),
                u < v,
                "{text}"
            );
        }
    }
    // Orbit aperiodicity: a period-4 word over {0,1} is aperiodic iff no proper rotation fixes it.
    for bits in 0..16u32 {
        let seq: Vec<u32> = (0..4).map(|i| (bits >> i) & 1).collect();
        let aperiodic = (1..4).all(|k| (0..4).any(|i| seq[(i + k) % 4] != seq[i]));
        let body: String = seq.iter().map(|b| format!("<{b}>")).collect();
        let text = format!("op<<1110><100><1>{body}>");
        let p = parser::parse_packet(&text).unwrap();
        let grammar::Packet::App(app) = &p else {
            unreachable!()
        };
        assert_eq!(
            parser::validate_level7_orbit(app).is_ok(),
            aperiodic,
            "{text}"
        );
    }
}

#[test]
fn individual_validators_refuse_wrong_opcodes() {
    let app = |t: &str| match parser::parse_packet(t).unwrap() {
        grammar::Packet::App(a) => a,
        _ => unreachable!(),
    };
    assert_eq!(
        parser::validate_rational(&app("op<<1><0>>"))
            .unwrap_err()
            .to_string(),
        "Expected opcode <10010> for RationalValue, got <1>"
    );
    assert_eq!(
        parser::validate_rational(&app("op<>"))
            .unwrap_err()
            .to_string(),
        "Expected opcode <10010> for RationalValue, got <None>"
    );
    assert_eq!(
        parser::validate_dual_cert(&app("op<<1><0>>"))
            .unwrap_err()
            .to_string(),
        "Expected opcode <10001> for DualCertReceipt, got <1>"
    );
    // Validators ignore opcodes outside their own family.
    parser::validate_level1_uplift(&app("op<<0><><0><1>>")).unwrap();
    parser::validate_level2_graph_element(&app("op<<101>>")).unwrap();
    parser::validate_level5_regge(&app("op<<1>>")).unwrap();
    parser::validate_level7_orbit(&app("op<<1>>")).unwrap();
    parser::validate_level8_harmonic(&app("op<<1>>")).unwrap();
}

/// Validation visits each node once. Two visits per container level would need
/// 2^60 steps here.
#[test]
fn nested_graph_containers_validate_in_linear_time() {
    let cert = "op<<10001>op<<10010><0><1><1>>op<<10010><0><1><1>>op<<11>op<<10011><0><1>op<<10010><0><1><1>>>op<<10011><1><0>op<<10010><0><1><1>>>>>";
    let mut graph = "op<<1><0>>".to_string();
    let mut harmonic = graph.clone();
    let mut deficit = graph.clone();
    for _ in 0..60 {
        graph = format!("op<<11>{graph}>");
        harmonic = format!("op<<10000><1>op<<11>{harmonic}>{cert}>");
        deficit = format!("op<<1010><10>op<<11>{deficit}><110><101><1>>");
    }
    for text in [graph, harmonic, deficit] {
        let packet = parser::parse_packet(&text).unwrap();
        parser::validate_packet_semantics(&packet).unwrap();
        // The innermost vertex is still reached.
        let broken = text.replace("op<<1><0>>", "op<<1>>");
        let packet = parser::parse_packet(&broken).unwrap();
        assert!(parser::validate_packet_semantics(&packet).is_err());
    }
}

const PINNED: &str = include_str!("data/tower_python_reference.json");

#[test]
fn nesting_beyond_the_limit_is_refused_and_does_not_abort() {
    let nested = |n: usize| format!("{}{}", "op<".repeat(n), ">".repeat(n));
    let deepest = nested(grammar::MAX_NESTING);
    assert_eq!(grammar::parse(&deepest).unwrap().serialize(), deepest);
    let packet = parser::parse_packet(&deepest).unwrap();
    parser::validate_packet_semantics(&packet).unwrap();
    for n in [grammar::MAX_NESTING + 1, 100_000] {
        let text = nested(n);
        assert_eq!(
            grammar::parse(&text).unwrap_err().reason,
            "nesting limit exceeded"
        );
        let error = parser::parse_packet(&text).unwrap_err();
        assert_eq!(error.class_name(), "SyntaxError");
        assert_eq!(error.positioned().unwrap().position, 3 * grammar::MAX_NESTING);
    }
    // Containers use the deepest validator recursion.
    let n = grammar::MAX_NESTING;
    let graph = format!("{}{}", "op<<11>".repeat(n), ">".repeat(n));
    parser::validate_packet_semantics(&parser::parse_packet(&graph).unwrap()).unwrap();
}
