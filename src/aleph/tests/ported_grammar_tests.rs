//! Ported MSS-N 22-start AST codec, Gamma_38 <-> Gamma_100 retraction codec,
//! pre-genesis grammar conformance, and EBNF recognizer tests.
//!
//! `AuthorityEffect: None`.

use aleph::grammar_codec::{
    deserialize_mssn, entropy_gamma100, entropy_gamma38, inclusion_38_to_100, is_in_gamma100,
    is_in_gamma38_str, retraction_100_to_38, serialize_mssn,
    theoretical_compression_ratio_100_over_38, tokenize_gamma100, validate_pre_genesis_cases,
    EbnfGrammar, HeadTerm, IncidenceItem, MssnGlyph, MssnNode, MssnScalar, MssnWord, NestedTree,
    PostfixTree, PrefixTree, ScalarVertex, SuffixVertex, VectorVertex, GAMMA_38,
    PRE_GENESIS_PUBLIC_STARTS, RETRACTION_TABLE, SIGMA_EMOJI, SIGMA_GREEK, SIGMA_PUNCT,
};
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::path::PathBuf;

const PRE_GENESIS_EBNF: &str = r#"
ground_token = "<>" ;
payload_glyph = "a" | "b" ;
payload = payload_glyph, { payload_glyph } ;
occupied_token = "<", payload, ">" ;
inscription = ground_token | occupied_token ;
pre_genesis_regime = "{", [ inscription, { ",", inscription } ], "}" ;
"#;

const MSSN_EBNF: &str = r#"
digit = "0" | "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9" ;
lower_latin = "a" | "b" | "c" | "d" | "e" | "f" | "g" | "h" | "i" | "j"
            | "k" | "l" | "m" | "n" | "o" | "p" | "q" | "r" | "s" | "t"
            | "u" | "v" | "w" | "x" | "y" | "z" ;
glyph = lower_latin | digit ;
dir = ">" | "<" ;
arrow = "→" | "←" ;
word = glyph, { glyph } ;
raw_glyphs = { glyph | dir } ;
glyph_path = glyph, { dir, glyph } ;
label_path = word, { dir, word } ;
suffix_vertex = lower_latin, digit, { digit } ;
suffix_path = suffix_vertex, { dir, suffix_vertex } ;
path_list = glyph_path, { ";", glyph_path } ;
suffix_list = suffix_path, { ";", suffix_path } ;
digits = digit, { digit } ;
scalar = [ "+" | "-" ], digits, [ ( "." | "/" ), digits ] ;
scalar_vertex = lower_latin, ":", scalar ;
scalar_path = scalar_vertex, { dir, scalar_vertex } ;
vector_vertex = lower_latin, "[", scalar, { ",", scalar }, "]" ;
vector_path = vector_vertex, { dir, vector_vertex } ;
edge_weight_step = ">", scalar, ">", lower_latin | "<", scalar, "<", lower_latin ;
edge_weight_path = lower_latin, { edge_weight_step } ;
labelled_path = lower_latin, { "-", word, ">", lower_latin } ;
prefix_tree = glyph | dir, prefix_tree, prefix_tree ;
postfix_tree = glyph, { postfix_tree, dir } ;
sequence = glyph, { ",", glyph } ;
nested_tree = glyph | "(", [ nested_tree, { ",", nested_tree } ], ")" ;
head_term = word, [ "(", [ head_term, { ",", head_term } ], ")" ] ;
glyph_list = glyph, { ",", glyph } ;
incidence_item = "[", glyph_list, "]", ">", "[", glyph_list, "]" ;
incidence = incidence_item, { ";", incidence_item } ;
unicode_glyph = "α" | "β" | "γ" | "□" | "●" | "𓀀" | "𓂀" | "👩‍💻" ;
unicode_path = unicode_glyph, { arrow, unicode_glyph } ;
arrow_path = glyph, { arrow, glyph } ;
bit = "0" | "1" ;
bitstream = bit, { bit } ;
hex_digit = digit | "a" | "b" | "c" | "d" | "e" | "f" ;
octet = hex_digit, hex_digit ;
octets = octet, { octet } ;
rewrite_rule = { glyph }, "=>", { glyph } ;
"#;

fn rewriting_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../atlas/ANA-053-SYMBOLGAME/rewriting")
}

#[test]
fn test_mssn_conformance_cases_roundtrip() {
    let grammar = EbnfGrammar::parse(MSSN_EBNF).expect("parse mssn ebnf");
    let raw = std::fs::read_to_string(rewriting_dir().join("mssn_conformance_cases.json"))
        .expect("read mssn_conformance_cases.json");
    let cases: Vec<Value> = serde_json::from_str(&raw).unwrap();
    assert_eq!(cases.len(), 39);

    for c in &cases {
        let start = c["start"].as_str().unwrap();
        let text = c["text"].as_str().unwrap();
        let accept = c["accept"].as_bool().unwrap();
        assert_eq!(
            grammar.accepts(start, text).unwrap(),
            accept,
            "EBNF mismatch for case {}",
            c["id"]
        );
        if accept {
            let ast = deserialize_mssn(start, text).unwrap();
            let wire = serialize_mssn(&ast).unwrap();
            assert_eq!(wire, text);
        } else {
            assert!(
                deserialize_mssn(start, text).is_err(),
                "expected refusal for case {}",
                c["id"]
            );
        }
    }
}

#[test]
fn test_detailed_mssn_ast_profiles_roundtrip() {
    let g = |c| MssnGlyph::try_new(c).unwrap();
    let w = |s| MssnWord::parse(s).unwrap();

    let ast_word = MssnNode::Word(w("hello"));
    assert_eq!(serialize_mssn(&ast_word).unwrap(), "hello");
    assert_eq!(deserialize_mssn("word", "hello").unwrap(), ast_word);

    let ast_gp = MssnNode::GlyphPath {
        head: g('a'),
        steps: vec![('>', g('b')), ('<', g('c'))],
    };
    assert_eq!(serialize_mssn(&ast_gp).unwrap(), "a>b<c");
    assert_eq!(deserialize_mssn("glyph_path", "a>b<c").unwrap(), ast_gp);

    let ast_sp = MssnNode::SuffixPath {
        head: SuffixVertex::try_new('a', "0".into()).unwrap(),
        steps: vec![
            ('>', SuffixVertex::try_new('b', "12".into()).unwrap()),
            ('<', SuffixVertex::try_new('c', "3".into()).unwrap()),
        ],
    };
    assert_eq!(serialize_mssn(&ast_sp).unwrap(), "a0>b12<c3");
    assert_eq!(deserialize_mssn("suffix_path", "a0>b12<c3").unwrap(), ast_sp);

    let ast_scp = MssnNode::ScalarPath {
        head: ScalarVertex::try_new(
            'a',
            MssnScalar::try_new(Some('+'), "1".into(), Some(('.', "5".into()))).unwrap(),
        )
        .unwrap(),
        steps: vec![(
            '>',
            ScalarVertex::try_new(
                'b',
                MssnScalar::try_new(Some('-'), "2".into(), Some(('/', "3".into()))).unwrap(),
            )
            .unwrap(),
        )],
    };
    assert_eq!(serialize_mssn(&ast_scp).unwrap(), "a:+1.5>b:-2/3");
    assert_eq!(
        deserialize_mssn("scalar_path", "a:+1.5>b:-2/3").unwrap(),
        ast_scp
    );

    let ast_vp = MssnNode::VectorPath {
        head: VectorVertex::try_new(
            'a',
            vec![
                MssnScalar::try_new(None, "1".into(), None).unwrap(),
                MssnScalar::try_new(None, "2".into(), None).unwrap(),
            ],
        )
        .unwrap(),
        steps: vec![(
            '>',
            VectorVertex::try_new(
                'b',
                vec![
                    MssnScalar::try_new(None, "3".into(), None).unwrap(),
                    MssnScalar::try_new(None, "4".into(), None).unwrap(),
                ],
            )
            .unwrap(),
        )],
    };
    assert_eq!(serialize_mssn(&ast_vp).unwrap(), "a[1,2]>b[3,4]");
    assert_eq!(
        deserialize_mssn("vector_path", "a[1,2]>b[3,4]").unwrap(),
        ast_vp
    );

    let ast_ew = MssnNode::EdgeWeightPath {
        head: 'a',
        steps: vec![
            (
                '>',
                MssnScalar::try_new(None, "2".into(), Some(('.', "5".into()))).unwrap(),
                'b',
            ),
            ('<', MssnScalar::try_new(None, "1".into(), None).unwrap(), 'c'),
        ],
    };
    assert_eq!(serialize_mssn(&ast_ew).unwrap(), "a>2.5>b<1<c");
    assert_eq!(
        deserialize_mssn("edge_weight_path", "a>2.5>b<1<c").unwrap(),
        ast_ew
    );

    let ast_pt = MssnNode::PrefixTree(PrefixTree::Branch {
        dir: '>',
        left: Box::new(PrefixTree::Leaf(g('a'))),
        right: Box::new(PrefixTree::Leaf(g('b'))),
    });
    assert_eq!(serialize_mssn(&ast_pt).unwrap(), ">ab");
    assert_eq!(deserialize_mssn("prefix_tree", ">ab").unwrap(), ast_pt);

    for wire in ["ab>c>", "abc>>", "ab>cd><", "abcd><>"] {
        let ast = deserialize_mssn("postfix_tree", wire).unwrap();
        assert_eq!(serialize_mssn(&ast).unwrap(), wire);
    }

    let ast_nt = MssnNode::NestedTree(NestedTree::Group(vec![
        NestedTree::Leaf(g('a')),
        NestedTree::Group(vec![NestedTree::Leaf(g('b')), NestedTree::Leaf(g('c'))]),
    ]));
    assert_eq!(serialize_mssn(&ast_nt).unwrap(), "(a,(b,c))");

    let ast_ht = MssnNode::HeadTerm(HeadTerm::App {
        word: w("f"),
        args: vec![
            HeadTerm::Atom(w("x")),
            HeadTerm::App {
                word: w("g"),
                args: vec![HeadTerm::Atom(w("y"))],
            },
        ],
    });
    assert_eq!(serialize_mssn(&ast_ht).unwrap(), "f(x,g(y))");

    let ast_inc = MssnNode::Incidence(vec![IncidenceItem {
        src: vec![g('a'), g('b')],
        tgt: vec![g('c'), g('d')],
    }]);
    assert_eq!(serialize_mssn(&ast_inc).unwrap(), "[a,b]>[c,d]");

    assert_eq!(
        serialize_mssn(&MssnNode::Bitstream("10011010".into())).unwrap(),
        "10011010"
    );
    assert_eq!(
        serialize_mssn(&MssnNode::Octets("deadbeef".into())).unwrap(),
        "deadbeef"
    );
    assert_eq!(
        serialize_mssn(&MssnNode::RewriteRule {
            lhs: vec![g('a')],
            rhs: vec![g('b')]
        })
        .unwrap(),
        "a=>b"
    );

    // Unicode digits and undeclared unicode tokens are refused
    for bad_digit in ["²", "٢", "９"] {
        assert!(deserialize_mssn("word", &format!("a{bad_digit}")).is_err());
    }
    for bad_uni in ["", "a", "αβ", "α→", "👩💻", "α→🙂", "α\n"] {
        assert!(deserialize_mssn("unicode_path", bad_uni).is_err());
    }
    for good_uni in ["α", "α→β←👩‍💻", "𓀀→𓂀", "□←●"] {
        let ast = deserialize_mssn("unicode_path", good_uni).unwrap();
        assert_eq!(serialize_mssn(&ast).unwrap(), good_uni);
    }

    // Malformed AST direction is refused by serializer
    let malformed = MssnNode::GlyphPath {
        head: g('a'),
        steps: vec![('=', g('b'))],
    };
    assert!(serialize_mssn(&malformed).is_err());

    let _unused_post = PostfixTree {
        head: g('a'),
        steps: vec![],
    };
}

#[test]
fn test_retraction_codec_gamma38_gamma100() {
    assert_eq!(GAMMA_38.len(), 38);
    assert_eq!(
        SIGMA_PUNCT.len() + SIGMA_GREEK.len() + SIGMA_EMOJI.len(),
        62
    );
    assert_eq!(RETRACTION_TABLE.len(), 62);
    let unique_g38: BTreeSet<&str> = GAMMA_38.iter().copied().collect();
    assert_eq!(unique_g38.len(), 38);
    for &(glyph, rep) in &RETRACTION_TABLE {
        assert!(!rep.is_empty(), "empty retraction for {glyph}");
        assert!(is_in_gamma38_str(rep), "non-Gamma38 retraction {rep}");
    }

    for wire38 in [
        "",
        "a",
        "z",
        "0",
        "9",
        "<>",
        "<ab>",
        "a>b>c>a",
        "a0>b2>c1>a0",
        "op<<10010><1><11><10>>",
        "node1<step>node2",
        "10011010",
        "deadbeef",
        "<packet<nested<value42>>>",
    ] {
        assert!(is_in_gamma38_str(wire38));
        let lifted = inclusion_38_to_100(wire38).unwrap();
        assert_eq!(lifted, wire38);
        assert_eq!(retraction_100_to_38(&lifted).unwrap(), wire38);
    }

    let sample = "a=b!+α>β🎯📦⚖️";
    assert_eq!(
        tokenize_gamma100(sample),
        vec!["a", "=", "b", "!", "+", "α", ">", "β", "🎯", "📦", "⚖️"]
    );
    assert!(is_in_gamma100(sample));

    assert_eq!(retraction_100_to_38("a=b!").unwrap(), "aeqbbang");
    assert_eq!(
        retraction_100_to_38("x[1]+y[2]").unwrap(),
        "x<lbrak>1<rbrak>addy<lbrak>2<rbrak>"
    );
    assert_eq!(retraction_100_to_38("α>β").unwrap(), "alpha>beta");
    assert_eq!(retraction_100_to_38("∂Ω=0").unwrap(), "<del><omega>eq0");
    assert_eq!(
        retraction_100_to_38("🎯<goal>📦").unwrap(),
        "<goal><goal><pack>"
    );
    assert_eq!(retraction_100_to_38("🔒<lock>").unwrap(), "<lock><lock>");

    assert!(inclusion_38_to_100("a=b").is_err());
    assert!(retraction_100_to_38("hello @ world").is_err());
    assert!(retraction_100_to_38("price $100").is_err());
    for bad_ws in ["\n", "a\nb", "α\r\nβ", "a\t", "a\u{2028}b"] {
        assert!(!is_in_gamma100(bad_ws));
        assert!(retraction_100_to_38(bad_ws).is_err());
    }

    assert_eq!(
        retraction_100_to_38("α").unwrap(),
        retraction_100_to_38("alpha").unwrap()
    );

    let h38 = entropy_gamma38();
    let h100 = entropy_gamma100();
    let ratio = theoretical_compression_ratio_100_over_38();
    assert!(5.24 < h38 && h38 < 5.25);
    assert!(6.64 < h100 && h100 < 6.65);
    assert!(1.26 < ratio && ratio < 1.27);
}

#[test]
fn test_pre_genesis_grammar_and_validation() {
    let grammar = EbnfGrammar::parse(PRE_GENESIS_EBNF).expect("parse pre_genesis ebnf");
    let raw = std::fs::read_to_string(rewriting_dir().join("pre_genesis_conformance_cases.json"))
        .expect("read pre_genesis_conformance_cases.json");
    let payload: Value = serde_json::from_str(&raw).unwrap();
    let cases = validate_pre_genesis_cases(&payload).unwrap();
    assert_eq!(cases.len(), 40);

    for c in &cases {
        assert_eq!(
            grammar.accepts(&c.start, &c.text).unwrap(),
            c.accept,
            "pre_genesis mismatch for {}",
            c.id
        );
    }

    // Four-state separation
    for start in PRE_GENESIS_PUBLIC_STARTS {
        assert!(!grammar.accepts(start, "").unwrap());
    }
    assert!(grammar.accepts("ground_token", "<>").unwrap());
    assert!(grammar.accepts("pre_genesis_regime", "{}").unwrap());
    assert!(!grammar.accepts("ground_token", "{}").unwrap());
    assert!(!grammar.accepts("pre_genesis_regime", "<>").unwrap());

    // Refuses non-boolean accept, empty list, duplicates, and missing controls
    for bad in [json!("false"), json!(0), json!(1), json!(null)] {
        let mut mutated = payload.clone();
        mutated[0]["accept"] = bad;
        assert!(validate_pre_genesis_cases(&mutated).is_err());
    }
    assert!(validate_pre_genesis_cases(&json!([])).is_err());
    let mut dup = payload.as_array().unwrap().clone();
    dup.push(dup[0].clone());
    assert!(validate_pre_genesis_cases(&Value::Array(dup)).is_err());
    let only_accept: Vec<Value> = payload
        .as_array()
        .unwrap()
        .iter()
        .filter(|v| v["accept"] == json!(true))
        .cloned()
        .collect();
    assert!(validate_pre_genesis_cases(&Value::Array(only_accept)).is_err());
}

#[test]
fn test_genesis_ebnf_file_parses_and_checks_tokens() {
    let ebnf_src = std::fs::read_to_string(rewriting_dir().join("genesis.ebnf"))
        .expect("read genesis.ebnf");
    let grammar = EbnfGrammar::parse(&ebnf_src).expect("parse genesis.ebnf");
    assert!(grammar
        .accepts("genesis_statement", "supply(<>)")
        .unwrap());
    assert!(grammar
        .accepts("genesis_statement", "admit_datum(<a>)")
        .unwrap());
    assert!(grammar
        .accepts("genesis_statement", "delta<NewDatum;NewForm(2)>")
        .unwrap());
    assert!(grammar
        .accepts(
            "genesis_statement",
            "regime<data:2,forms:1,insts:1,rules:0>"
        )
        .unwrap());
    assert!(!grammar
        .accepts("genesis_statement", "admit_datum()")
        .unwrap());
}
