//! Python value semantics, the contract model helpers and the golden schema
//! models, replayed against outputs pinned from Python (`python3 -I`).

use normal_forms::contracts::golden::{NormalFormContractMetaSchema, NormalFormDefinitions, NormalFormStandard, QuadrilateralCriterion};
use normal_forms::contracts::model::{
    as_text, check_index_status, check_schema_ref, check_verified_claim, declared_routes, document_label,
    json_counterpart, lookup, quadrilateral_of, reject_unknown_fields, resolve_schema_ref, route_image,
    canonical_default_set, Finding, FindingSink,
};
use normal_forms::contracts::pyvalue::{float_repr, py_eq, py_is, py_repr, py_set, py_str, py_strip, PyDict, PyValue};
use normal_forms::contracts::{self, catalog, paths, ContractError};

const FLOATS: &str = r####"[[0.1, "0.1"], [1.0, "1.0"], [-2.5, "-2.5"], [1e+16, "1e+16"], [1000000000000000.0, "1000000000000000.0"], [123456789012345.6, "123456789012345.6"], [0.0001, "0.0001"], [1e-05, "1e-05"], [0.0001234, "0.0001234"], [5e-324, "5e-324"], [1.7976931348623157e+308, "1.7976931348623157e+308"], [-0.0, "-0.0"], [9007199254740992.0, "9007199254740992.0"], [0.3333333333333333, "0.3333333333333333"], [100.0, "100.0"], [1e+22, "1e+22"], [12345678.9, "12345678.9"], [-1.996150245444706e-194, "-1.996150245444706e-194"], [7.581454333883296e-148, "7.581454333883296e-148"], [-8.57789382212775e+204, "-8.57789382212775e+204"], [3.818526826307957e+276, "3.818526826307957e+276"], [-5.694946403451123e-209, "-5.694946403451123e-209"], [-1.8948713508859093e-178, "-1.8948713508859093e-178"], [-1.4204294611674214e+196, "-1.4204294611674214e+196"], [4.1749440189827914e+270, "4.1749440189827914e+270"], [-4.64031489464657e-246, "-4.64031489464657e-246"], [3.132872124271458e-72, "3.132872124271458e-72"], [-6.604630556388117e-41, "-6.604630556388117e-41"], [-3.80666497140512e-258, "-3.80666497140512e-258"], [-1.8439403708362157e-247, "-1.8439403708362157e-247"], [5.521213857875556e+181, "5.521213857875556e+181"], [-1.6249118851359539e+137, "-1.6249118851359539e+137"], [1.0336557535322433e-22, "1.0336557535322433e-22"], [1.0119387358662577e-121, "1.0119387358662577e-121"], [-1.3481316636868863e+217, "-1.3481316636868863e+217"], [7.301205141223863e+172, "7.301205141223863e+172"], [5.341205273155281e-290, "5.341205273155281e-290"], [-8.06510345245033e+33, "-8.06510345245033e+33"], [3.954692477478851e-112, "3.954692477478851e-112"], [-1.4324283043268515e+256, "-1.4324283043268515e+256"], [6.733905439805261e-256, "6.733905439805261e-256"], [-2.5379162140977794e+37, "-2.5379162140977794e+37"], [-1.0957546420825773e+91, "-1.0957546420825773e+91"], [1.924748109593872e+24, "1.924748109593872e+24"], [-7.673202078781141e-192, "-7.673202078781141e-192"], [-1.2897207595236137e+210, "-1.2897207595236137e+210"], [9.931614240149944e+169, "9.931614240149944e+169"], [-1.9983431454978598e+47, "-1.9983431454978598e+47"], [3.0451825941228403e+218, "3.0451825941228403e+218"], [-2.268251504215921e-27, "-2.268251504215921e-27"], [-7.589344929434837e-214, "-7.589344929434837e-214"], [-1.942721878376759e+264, "-1.942721878376759e+264"], [3.023458173271888e-143, "3.023458173271888e-143"], [5.699736137058683e+142, "5.699736137058683e+142"], [1.976563237333621e-264, "1.976563237333621e-264"], [1.7872234745421953e+302, "1.7872234745421953e+302"], [14526433009.55706, "14526433009.55706"], [-1.573867711162789e-96, "-1.573867711162789e-96"], [-1.1110320111951554e+36, "-1.1110320111951554e+36"], [-1.113497086593788e+130, "-1.113497086593788e+130"], [2.1551887091521683e+211, "2.1551887091521683e+211"], [-1.722163904151809e+103, "-1.722163904151809e+103"], [-2.1704398631421118e-217, "-2.1704398631421118e-217"], [-1.3073860545454742e-266, "-1.3073860545454742e-266"], [4.177739726803098e+194, "4.177739726803098e+194"], [3.928083191683965e-22, "3.928083191683965e-22"], [2.039528226210439e+107, "2.039528226210439e+107"], [-4.5983858131229513e+204, "-4.5983858131229513e+204"], [2.5747464975731073e-273, "2.5747464975731073e-273"], [8.467884998979344e+36, "8.467884998979344e+36"], [-3.542605714869616e-178, "-3.542605714869616e-178"], [-1.5369407077258606e-67, "-1.5369407077258606e-67"], [-9.301751078382974e-64, "-9.301751078382974e-64"], [3.161605336799069e+94, "3.161605336799069e+94"], [-3.5740538970339076e-257, "-3.5740538970339076e-257"], [-6.126556914513662e-220, "-6.126556914513662e-220"], [2.4957037035502445e-180, "2.4957037035502445e-180"], [-6.26185924197815e-117, "-6.26185924197815e-117"], [-1.0694698071795295e-144, "-1.0694698071795295e-144"], [-7.300335516718843e+293, "-7.300335516718843e+293"], [2.3373080537503446e+21, "2.3373080537503446e+21"], [3.1420015864284838e-155, "3.1420015864284838e-155"], [2.4321476899373873e+286, "2.4321476899373873e+286"], [-1.455967468025534e-137, "-1.455967468025534e-137"], [1.7685138443377912e+288, "1.7685138443377912e+288"], [2.1316456020163972e+116, "2.1316456020163972e+116"], [1.5557997441206718e-226, "1.5557997441206718e-226"], [-4.998956313725085e+181, "-4.998956313725085e+181"], [7.711850788015019e-284, "7.711850788015019e-284"], [5.5514592079703255e+218, "5.5514592079703255e+218"], [1.033487229852226e+204, "1.033487229852226e+204"], [4.823263168851803e-162, "4.823263168851803e-162"], [-3.185421734894888e-179, "-3.185421734894888e-179"], [-465857819254798.94, "-465857819254798.94"], [8.173625158738e+157, "8.173625158738e+157"], [-3.6588262883408095e-202, "-3.6588262883408095e-202"], [-5.892532299757612e-246, "-5.892532299757612e-246"], [-1.733834863196077e+212, "-1.733834863196077e+212"], [1.442249163452968e+36, "1.442249163452968e+36"], [1.0113993633836558e-17, "1.0113993633836558e-17"], [2.9943240092006923e-264, "2.9943240092006923e-264"], [9.707703518797716e-300, "9.707703518797716e-300"], [2.3458992316731146e-175, "2.3458992316731146e-175"], [-8.57543232497259e-265, "-8.57543232497259e-265"], [-3.6618902215242544e+245, "-3.6618902215242544e+245"], [-2.1333783712484837e+273, "-2.1333783712484837e+273"], [4.3232828594182103e+51, "4.3232828594182103e+51"], [6.401063300710984e+16, "6.401063300710984e+16"], [-1.014060055524646e-74, "-1.014060055524646e-74"], [-6.0007633617845714e+283, "-6.0007633617845714e+283"], [1.1287636160362931e+111, "1.1287636160362931e+111"], [1.5876676141528898e+136, "1.5876676141528898e+136"], [4.2550306199168003e-138, "4.2550306199168003e-138"], [-1.1561355803192133e+138, "-1.1561355803192133e+138"], [4.026163662473946e+156, "4.026163662473946e+156"], [-1.3754356561097744e+148, "-1.3754356561097744e+148"], [1.7419654926756863e+168, "1.7419654926756863e+168"], [-2.4132294462272156e+144, "-2.4132294462272156e+144"], [-1.6170438457610826e-85, "-1.6170438457610826e-85"], [3.428961575942657e-182, "3.428961575942657e-182"], [-1.3365340645680014e+275, "-1.3365340645680014e+275"], [-1.413605293148416e+76, "-1.413605293148416e+76"], [3.860444600374353e+26, "3.860444600374353e+26"], [-4.319730583066583e-143, "-4.319730583066583e-143"], [-8.503396017953786e-43, "-8.503396017953786e-43"], [-1.592747418171827e+230, "-1.592747418171827e+230"], [2.760075382669891e+231, "2.760075382669891e+231"], [29581278868.23129, "29581278868.23129"], [4.464787050584254e+65, "4.464787050584254e+65"], [8.773553536310034e+109, "8.773553536310034e+109"], [-4.6472697543024845e+47, "-4.6472697543024845e+47"], [-1.2929103646612753e+293, "-1.2929103646612753e+293"], [2.0556867902231013e+80, "2.0556867902231013e+80"], [2.0797471188519834e+156, "2.0797471188519834e+156"], [-1.150546496626879e-198, "-1.150546496626879e-198"], [2.3928248922777696e-144, "2.3928248922777696e-144"], [-4.998604334348121e-144, "-4.998604334348121e-144"], [9.623377882235061e+101, "9.623377882235061e+101"], [1.671551768772829e+127, "1.671551768772829e+127"], [-4.5554093725619994e+206, "-4.5554093725619994e+206"], [-1.9271679495022234e-174, "-1.9271679495022234e-174"], [9.798968973605746e+35, "9.798968973605746e+35"], [4.102936000773934e+295, "4.102936000773934e+295"], [-1.8194261545095977e-198, "-1.8194261545095977e-198"], [-7.543345080508433e+252, "-7.543345080508433e+252"], [1.8085421152881957e-282, "1.8085421152881957e-282"], [1.7567974751655968e+147, "1.7567974751655968e+147"], [-7.102387056221476e-151, "-7.102387056221476e-151"], [1.9512766991279957e+60, "1.9512766991279957e+60"], [-1.4669693693618232e-183, "-1.4669693693618232e-183"], [6.741236869911545e-90, "6.741236869911545e-90"], [2.9818616597720115e-80, "2.9818616597720115e-80"], [-20732793858.796055, "-20732793858.796055"], [-1.0815969512018479e+116, "-1.0815969512018479e+116"], [5.4941540388449056e+17, "5.4941540388449056e+17"], [-2.0422792698559067e+46, "-2.0422792698559067e+46"], [2.397703138129414e-179, "2.397703138129414e-179"], [-1.1864844242668739e+78, "-1.1864844242668739e+78"], [-1.8933642907074463e+273, "-1.8933642907074463e+273"], [-4.1371598206948575e-82, "-4.1371598206948575e-82"], [1.300882344179838e-146, "1.300882344179838e-146"], [-9.7699466065953e-310, "-9.7699466065953e-310"], [-4.0908062825062115e-119, "-4.0908062825062115e-119"], [1.659660255646325e+24, "1.659660255646325e+24"], [1.7229273089350147e+96, "1.7229273089350147e+96"], [-4.236934141981781e-89, "-4.236934141981781e-89"], [-2.8584840787119853e-124, "-2.8584840787119853e-124"], [5.0408488207949045e-189, "5.0408488207949045e-189"], [-1.842797666002562e-184, "-1.842797666002562e-184"], [-7.492640784572185e+245, "-7.492640784572185e+245"], [-5.762870496376058e-93, "-5.762870496376058e-93"], [6.851551418190057e-32, "6.851551418190057e-32"], [-1.0162441028420246e+74, "-1.0162441028420246e+74"], [-1.2234559435016964e+260, "-1.2234559435016964e+260"], [4.4665155694011684e-210, "4.4665155694011684e-210"], [-3.5349264331468586e-10, "-3.5349264331468586e-10"], [7.411528185600686e-40, "7.411528185600686e-40"], [-2.534759788752423e-224, "-2.534759788752423e-224"], [5.3274397995047135e+25, "5.3274397995047135e+25"], [-9.022618128925068e+45, "-9.022618128925068e+45"], [7.330365553322532e-267, "7.330365553322532e-267"], [-1.8797395601551676e+256, "-1.8797395601551676e+256"], [4.309101262090857e+80, "4.309101262090857e+80"], [-4.0208625765793275e+106, "-4.0208625765793275e+106"], [-2.2123981008600585e-216, "-2.2123981008600585e-216"], [-3.4835166533320327e+140, "-3.4835166533320327e+140"], [2.6193870602840287e+111, "2.6193870602840287e+111"], [-2.7097850481560097e+96, "-2.7097850481560097e+96"], [3.437931900480685e-203, "3.437931900480685e-203"], [-1.586187965373862e-161, "-1.586187965373862e-161"], [-2.5303316667199008e-198, "-2.5303316667199008e-198"], [3.222854850475807e+211, "3.222854850475807e+211"], [-5.7020926379606865e-286, "-5.7020926379606865e-286"], [-3.929518058327339e+123, "-3.929518058327339e+123"], [1.2062614058586088e+265, "1.2062614058586088e+265"], [-3.277903404129216e-143, "-3.277903404129216e-143"], [1.3780811656441645e+50, "1.3780811656441645e+50"], [-2.0412715879771278e-224, "-2.0412715879771278e-224"], [7.886076380252046e-265, "7.886076380252046e-265"], [4.2523287884286106e+201, "4.2523287884286106e+201"], [1.4031705762252028e-62, "1.4031705762252028e-62"], [4.487037594084945e+280, "4.487037594084945e+280"], [-1.2118393683179254e+102, "-1.2118393683179254e+102"], [-2.064620411515842e-157, "-2.064620411515842e-157"], [-3.758992172597601e-296, "-3.758992172597601e-296"], [-4.472483699458298e-236, "-4.472483699458298e-236"], [-1.0416749433674006e+291, "-1.0416749433674006e+291"], [-8.686110238232949e-41, "-8.686110238232949e-41"], [8.32946274089672e-269, "8.32946274089672e-269"], [1.4315109097880444e+255, "1.4315109097880444e+255"], [-30250.88807341683, "-30250.88807341683"], [-0.0072933720908582135, "-0.0072933720908582135"], [-2.4529430083431225e+263, "-2.4529430083431225e+263"], [-1.4107298945627338e-254, "-1.4107298945627338e-254"], [-3.796627843837236e+172, "-3.796627843837236e+172"], [-6.815764140555178e+137, "-6.815764140555178e+137"], [-2.931383520071798e+133, "-2.931383520071798e+133"]]"####;
const TEXTS: &str = r####"[[null, "", "None", "None"], ["  a b 　", "a b", "  a b 　", "'  a b \\u3000'"], [["x", " ", ["y", null], 3], "x  y 3", "['x', ' ', ['y', None], 3]", "['x', ' ', ['y', None], 3]"], [{"k": [1, 2.5, true, null, "q's"]}, "{'k': [1, 2.5, True, None, \"q's\"]}", "{'k': [1, 2.5, True, None, \"q's\"]}", "{'k': [1, 2.5, True, None, \"q's\"]}"], [{"a": {"b": "it\"s"}}, "{'a': {'b': 'it\"s'}}", "{'a': {'b': 'it\"s'}}", "{'a': {'b': 'it\"s'}}"], [0, "0", "0", "0"], [false, "False", "False", "False"], [1.5e-07, "1.5e-07", "1.5e-07", "1.5e-07"], [{}, "{}", "{}", "{}"], [[], "", "[]", "[]"], ["tab\there\n", "tab\there", "tab\there\n", "'tab\\there\\n'"], ["\u001c pad ", "pad", "\u001c pad ", "'\\x1c pad \\x85'"]]"####;
const GOLDEN: &str = r####"[["std_ok", null], ["std_extra", ["extra_key"]], ["std_pillar_dup", [""]], ["std_pillar_bad", ["pillars.0.id"]], ["std_terminal", ["canonical_terminals"]], ["std_authority", ["authority_effect"]], ["std_auth_true", ["document.authorization.certified_implies_authorized"]], ["std_spectrum_year", ["spectrum.0.year"]], ["std_spectrum_year_str", null], ["std_kcs", null], ["std_kcs_bad", ["spectrum.0.key_component_screen.note"]], ["std_missing", ["profile", "uniqueness"]], ["std_uniq", null], ["std_lint", ["documentation_lints.9.fields"]], ["std_checks_null", null], ["meta_ok", null], ["meta_terminal", ["canonical_terminals"]], ["meta_version", ["schema_version"]], ["meta_registry", ["loss_ledger_trigger_registry.t9.extra"]], ["meta_checklist", ["protected_nf_checklist.rule"]], ["meta_extra_allowed", null], ["defs_ok", null], ["defs_extra", ["ddc_alphabet.0.glyph"]], ["defs_pillars", ["quadrilateral_criterion.pillars"]], ["defs_pillar_index", ["quadrilateral_criterion.pillars.0.pillar_index"]], ["defs_classical", ["classical_spectrum.0.qualifies_as_true_normal_form"]], ["defs_status", ["status"]], ["defs_runes", ["ddc_operational_normal_forms.0.runes"]], ["defs_theorems", ["dependency_algebra.reconstruction_theorems.t"]], ["defs_fsp_missing", ["fsp_normal_forms.0.domain"]], ["defs_substrate", ["relational_substrate.z.description", "relational_substrate.z.formal_definition"]]]"####;

fn j(text: &str) -> PyValue {
    PyValue::from_json_str(text).unwrap()
}

#[test]
fn float_repr_matches_python_repr() {
    let rows = j(FLOATS);
    let rows = rows.as_list().unwrap();
    assert!(rows.len() > 200);
    for row in rows {
        let row = row.as_list().unwrap();
        let f = match &row[0] {
            PyValue::Float(f) => *f,
            PyValue::Int(i) => *i as f64,
            other => panic!("{other:?}"),
        };
        assert_eq!(float_repr(f), row[1].as_str().unwrap(), "{f:e}");
        // The repr reads back to the same float.
        assert_eq!(float_repr(f).parse::<f64>().unwrap().to_bits(), f.to_bits());
    }
    assert_eq!(float_repr(f64::NAN), "nan");
    assert_eq!(float_repr(f64::NEG_INFINITY), "-inf");
}

#[test]
fn as_text_str_and_repr_match_python() {
    let rows = j(TEXTS);
    for row in rows.as_list().unwrap() {
        let row = row.as_list().unwrap();
        let v = &row[0];
        assert_eq!(as_text(v), row[1].as_str().unwrap(), "as_text {v:?}");
        assert_eq!(py_str(v), row[2].as_str().unwrap(), "str {v:?}");
        assert_eq!(py_repr(v), row[3].as_str().unwrap(), "repr {v:?}");
    }
}

#[test]
fn python_equality_truthiness_and_identity() {
    let values = [
        PyValue::None,
        PyValue::Bool(true),
        PyValue::Bool(false),
        PyValue::Int(0),
        PyValue::Int(1),
        PyValue::Int(2),
        PyValue::Float(0.0),
        PyValue::Float(-0.0),
        PyValue::Float(1.0),
        PyValue::Float(0.5),
        PyValue::from(""),
        PyValue::from("1"),
        PyValue::List(vec![]),
        PyValue::List(vec![PyValue::Int(1)]),
        PyValue::List(vec![PyValue::Float(1.0)]),
        PyValue::Dict(PyDict::new()),
        j(r#"{"a": 1, "b": [true]}"#),
        j(r#"{"b": [1.0], "a": true}"#),
    ];
    let num = |v: &PyValue| match v {
        PyValue::Bool(b) => Some(*b as i64 as f64),
        PyValue::Int(i) => Some(*i as f64),
        PyValue::Float(f) => Some(*f),
        _ => None,
    };
    for a in &values {
        assert!(py_eq(a, a));
        for b in &values {
            assert_eq!(py_eq(a, b), py_eq(b, a), "symmetry {a:?} {b:?}");
            if let (Some(x), Some(y)) = (num(a), num(b)) {
                assert_eq!(py_eq(a, b), x == y, "{a:?} == {b:?}");
            }
            if py_eq(a, b) {
                assert_eq!(a.truthy(), b.truthy(), "equal values share truthiness: {a:?} {b:?}");
            }
        }
    }
    // Dict equality ignores order; ints equal floats; True == 1.
    assert!(py_eq(&values[16], &values[17]));
    assert!(py_eq(&PyValue::Int(1 << 60), &PyValue::Float((1u64 << 60) as f64)));
    assert!(!py_eq(&PyValue::Int((1 << 60) + 1), &PyValue::Float((1u64 << 60) as f64)));
    assert!(!py_eq(&PyValue::Float(f64::NAN), &PyValue::Float(f64::NAN)));
    let truthy: Vec<bool> = values.iter().map(PyValue::truthy).collect();
    assert_eq!(
        truthy,
        [false, true, false, false, true, true, false, false, true, true, false, true, false, true, true, false, true, true]
    );
    assert!(py_is(&PyValue::Bool(false), &PyValue::Bool(false)));
    assert!(!py_is(&PyValue::Int(0), &PyValue::Bool(false)));
    assert!(py_is(&PyValue::None, &PyValue::None));
    assert!(!py_is(&PyValue::from("a"), &PyValue::from("a")));
}

#[test]
fn containment_iteration_and_sets() {
    let list = j(r#"["a", 1, [2]]"#);
    assert!(list.py_contains(&PyValue::Float(1.0)).unwrap());
    assert!(list.py_contains(&j("[2]")).unwrap());
    let s = PyValue::from("Repair");
    assert!(s.py_contains(&PyValue::from("pai")).unwrap());
    assert!(matches!(s.py_contains(&PyValue::Int(1)), Err(ContractError::Type(_))));
    let d = j(r#"{"k": 1}"#);
    assert!(d.py_contains(&PyValue::from("k")).unwrap());
    assert!(!d.py_contains(&PyValue::Int(1)).unwrap());
    assert!(matches!(d.py_contains(&j("[]")), Err(ContractError::Type(_))));
    assert!(matches!(PyValue::Int(3).py_contains(&PyValue::Int(3)), Err(ContractError::Type(_))));
    assert_eq!(PyValue::from("ab").py_iter().unwrap(), vec![PyValue::from("a"), PyValue::from("b")]);
    assert_eq!(j(r#"{"z": 1, "a": 2}"#).py_iter().unwrap(), vec![PyValue::from("z"), PyValue::from("a")]);
    assert!(matches!(PyValue::None.py_iter(), Err(ContractError::Type(_))));
    assert!(matches!(py_set(&j("[[1]]")), Err(ContractError::Type(_))));
    assert_eq!(py_strip("\u{1c}\u{85} x \u{3000}"), "x");
}

#[test]
fn dict_keeps_insertion_order() {
    let doc = j(r#"{"z": 1, "a": {"y": 2, "b": 3}, "m": null, "z": 9}"#);
    let d = doc.as_dict().unwrap();
    assert_eq!(d.keys().collect::<Vec<_>>(), ["z", "a", "m"]);
    assert!(py_eq(d.get("z").unwrap(), &PyValue::Int(9)));
    assert_eq!(py_str(&doc), "{'z': 9, 'a': {'y': 2, 'b': 3}, 'm': None}");
    let mut e = d.clone();
    e.setdefault("a", PyValue::Int(0));
    e.setdefault("q", PyValue::Int(0));
    e.insert("m", PyValue::Bool(true));
    assert!(e.remove("z").is_some());
    assert_eq!(e.keys().collect::<Vec<_>>(), ["a", "m", "q"]);
    assert_eq!(e.len(), 3);
    assert!(!e.is_empty());
    let back = PyValue::from(&doc.to_json());
    assert!(py_eq(&back, &doc));
}

#[test]
fn lookup_and_quadrilateral() {
    let doc = j(r#"{"definition": {"quadrilateral": {"lossless_join": {"status": "heath"}}}, "quadrilateral": {"x": 1}}"#);
    assert_eq!(lookup(&doc, "definition.quadrilateral.lossless_join.status").as_str(), Some("heath"));
    assert!(lookup(&doc, "definition.nothing.here").is_none());
    assert!(lookup(&doc, "quadrilateral.x.deeper").is_none());
    let q = quadrilateral_of(doc.as_dict().unwrap()).unwrap();
    assert!(q.contains_key("lossless_join"));
    let top = j(r#"{"definition": {"quadrilateral": "no"}, "quadrilateral": {"x": 1}}"#);
    assert!(quadrilateral_of(top.as_dict().unwrap()).unwrap().contains_key("x"));
    assert!(quadrilateral_of(&PyDict::new()).is_none());
}

#[test]
fn route_images_and_declared_routes() {
    let doc = j(r#"{"terminal_routes": ["Accept", 3, "Repair"], "local_terminal_routes": ["Odd"],
                   "terminal_route_map": {"Accept": "Preserve", "Odd": "Nowhere"},
                   "canonical_terminal_map": {"Odd": "Escalate"}}"#);
    let d = doc.as_dict().unwrap();
    assert_eq!(declared_routes(d), ["Accept", "Repair", "Odd"]);
    let canon = canonical_default_set();
    assert_eq!(route_image(d, &PyValue::from("Accept"), &canon).unwrap().as_deref(), Some("Preserve"));
    assert_eq!(route_image(d, &PyValue::from("Repair"), &canon).unwrap().as_deref(), Some("Repair"));
    assert_eq!(route_image(d, &PyValue::from("Odd"), &canon).unwrap().as_deref(), Some("Escalate"));
    assert_eq!(route_image(d, &PyValue::Int(3), &canon).unwrap(), None);
    assert!(matches!(route_image(d, &j("[1]"), &canon), Err(ContractError::Type(_))));
}

#[test]
fn labels_findings_and_sinks() {
    let doc = j(r#"{"identity": {"id": "nf.x.y"}}"#);
    assert_eq!(document_label(&doc, None, "fallback"), "nf.x.y");
    assert_eq!(document_label(&j(r#"{"identity": {"id": ""}}"#), None, "fallback"), "fallback");
    assert_eq!(document_label(&j(r#"{"identity": {"id": 7}}"#), None, "fallback"), "7");
    assert_eq!(document_label(&doc, Some(std::path::Path::new("/a/b/nf.q.r.json")), "f"), "nf.q.r.json");
    let f = Finding::new("p", "code", "msg");
    assert_eq!(f.format(), "p: code: msg");
    assert_eq!(f.to_string(), "p: code: msg");
    let mut sink = FindingSink::new("lab");
    reject_unknown_fields(j(r#"{"identity": 1, "zz": 2, "aa": 3}"#).as_dict().unwrap(), &mut sink);
    assert_eq!(
        sink.into_findings().iter().map(Finding::format).collect::<Vec<_>>(),
        [
            "lab: unknown_field: unknown top-level field 'zz'; must be in extensions",
            "lab: unknown_field: unknown top-level field 'aa'; must be in extensions"
        ]
    );
}

#[test]
fn schema_refs_resolve_to_json_copies() {
    let top = catalog::contract_path("nf.classical.3nf");
    assert_eq!(json_counterpart("./x/normal_form_contract_schema.yaml"), "./x/normal_form_contract_schema.json");
    assert_eq!(json_counterpart("notes.md"), "notes.md");
    let hit = resolve_schema_ref(&top, "./normal_form_contract_schema.yaml").unwrap();
    assert!(hit.ends_with("_golden_nfs/normal_form_contract_schema.json"));
    assert!(resolve_schema_ref(&top, "./_golden_nfs/standard.yaml").is_some());
    assert!(resolve_schema_ref(&top, "./missing.yaml").is_none());
    let nested = paths::contracts_dir().join("bqnf").join("nf.virtual.case.json");
    assert!(resolve_schema_ref(&nested, "normal_form_contract_schema.yaml").is_some(), "one level up");
    let mut sink = FindingSink::new("x");
    let doc = j(r#"{"schema_ref": "./nope.yaml"}"#);
    check_schema_ref(doc.as_dict().unwrap(), Some(&top), &mut sink, false);
    check_schema_ref(doc.as_dict().unwrap(), None, &mut sink, true);
    check_schema_ref(j(r#"{"schema_ref": ""}"#).as_dict().unwrap(), None, &mut sink, false);
    let codes: Vec<String> = sink.into_findings().iter().map(|f| f.message.clone()).collect();
    assert_eq!(codes, ["schema_ref './nope.yaml' does not exist on disk", "schema_ref must be a non-empty string path"]);
}

#[test]
fn index_status_and_verified_claims() {
    let index = j(r#"{"contracts": {"draft": ["nf.a.b"]}}"#);
    let run = |identity: &str, idx: Option<&PyValue>| {
        let mut sink = FindingSink::new("l");
        let r = check_index_status(j(identity).as_dict().unwrap(), idx, &mut sink);
        r.map(|_| sink.into_findings().len())
    };
    assert_eq!(run(r#"{"id": "nf.a.b", "contract_status": "active"}"#, Some(&index)), Ok(1));
    assert_eq!(run(r#"{"id": "nf.a.b", "contract_status": "", "status": "active"}"#, Some(&index)), Ok(1));
    assert_eq!(run(r#"{"id": "nf.a.b", "contract_status": "draft", "status": "active"}"#, Some(&index)), Ok(0));
    assert_eq!(run(r#"{"id": "nf.a.c", "contract_status": "active"}"#, Some(&index)), Ok(0));
    assert_eq!(run(r#"{"id": "nf.a.b", "contract_status": "active"}"#, None), Ok(0));
    assert!(matches!(run(r#"{"id": "nf.a.b"}"#, Some(&j("[1]"))), Err(ContractError::Type(_))));
    assert!(matches!(run(r#"{"id": "nf.a.b"}"#, Some(&j(r#"{"contracts": {"draft": [[1]]}}"#))), Err(ContractError::Type(_))));
    let claim = |doc: &str| {
        let d = j(doc);
        let d = d.as_dict().unwrap();
        let mut sink = FindingSink::new("l");
        check_verified_claim(d, d.get("identity").unwrap().as_dict().unwrap(), &mut sink);
        sink.into_findings().len()
    };
    assert_eq!(claim(r#"{"identity": {"verification_status": "verified"}}"#), 1);
    assert_eq!(claim(r#"{"identity": {"verification_status": "machine_checked"}, "certification": {"verifier_receipt": "r"}}"#), 0);
    assert_eq!(claim(r#"{"identity": {"verification_status": "verified"}, "evidence_required": [1]}"#), 0);
    assert_eq!(claim(r#"{"identity": {"verification_status": "executable"}}"#), 0);
}

fn golden_doc(path: std::path::PathBuf) -> PyValue {
    contracts::load_json(&path).unwrap()
}

fn d_mut<'a>(v: &'a mut PyValue, key: &str) -> &'a mut PyValue {
    match v {
        PyValue::Dict(d) => d.get_mut(key).unwrap(),
        _ => panic!(),
    }
}

fn l_mut(v: &mut PyValue, at: usize) -> &mut PyValue {
    match v {
        PyValue::List(l) => &mut l[at],
        _ => panic!(),
    }
}

fn set(v: &mut PyValue, key: &str, value: PyValue) {
    match v {
        PyValue::Dict(d) => d.insert(key, value),
        _ => panic!(),
    }
}

fn push(v: &mut PyValue, value: PyValue) {
    match v {
        PyValue::List(l) => l.push(value),
        _ => panic!(),
    }
}

#[test]
fn golden_models_report_python_locations() {
    let want = j(GOLDEN);
    let want: Vec<(String, Option<Vec<String>>)> = want
        .as_list()
        .unwrap()
        .iter()
        .map(|r| {
            let r = r.as_list().unwrap();
            let locs = r[1].as_list().map(|l| l.iter().map(|x| x.as_str().unwrap().to_string()).collect());
            (r[0].as_str().unwrap().to_string(), locs)
        })
        .collect();
    let std0 = golden_doc(paths::standard_path());
    let meta0 = golden_doc(paths::schema_v1_path());
    let defs0 = golden_doc(paths::definitions_path());
    let std_locs = |v: &PyValue| NormalFormStandard::model_validate(v).err().map(|e| e.locations());
    let meta_locs = |v: &PyValue| NormalFormContractMetaSchema::model_validate(v).err().map(|e| e.locations());
    let defs_locs = |v: &PyValue| NormalFormDefinitions::model_validate(v).err().map(|e| e.locations());
    let mut got: Vec<(String, Option<Vec<String>>)> = Vec::new();
    let mut case = |name: &str, base: &PyValue, edit: &dyn Fn(&mut PyValue), read: &dyn Fn(&PyValue) -> Option<Vec<String>>| {
        let mut d = base.clone();
        edit(&mut d);
        got.push((name.to_string(), read(&d)));
    };
    case("std_ok", &std0, &|_| {}, &std_locs);
    case("std_extra", &std0, &|d| set(d, "extra_key", PyValue::Int(1)), &std_locs);
    case("std_pillar_dup", &std0, &|d| {
        let first = l_mut(d_mut(d, "pillars"), 0).clone();
        *l_mut(d_mut(d, "pillars"), 3) = first;
    }, &std_locs);
    case("std_pillar_bad", &std0, &|d| set(l_mut(d_mut(d, "pillars"), 0), "id", "other".into()), &std_locs);
    case("std_terminal", &std0, &|d| push(d_mut(d, "canonical_terminals"), "Explode".into()), &std_locs);
    case("std_authority", &std0, &|d| set(d, "authority_effect", "Some".into()), &std_locs);
    case("std_auth_true", &std0, &|d| set(d_mut(d_mut(d, "document"), "authorization"), "certified_implies_authorized", true.into()), &std_locs);
    case("std_spectrum_year", &std0, &|d| set(l_mut(d_mut(d, "spectrum"), 0), "year", "nineteen".into()), &std_locs);
    case("std_spectrum_year_str", &std0, &|d| set(l_mut(d_mut(d, "spectrum"), 0), "year", "1971".into()), &std_locs);
    case("std_kcs", &std0, &|d| set(l_mut(d_mut(d, "spectrum"), 0), "key_component_screen", j(r#"{"note": "n", "more": 1}"#)), &std_locs);
    case("std_kcs_bad", &std0, &|d| set(l_mut(d_mut(d, "spectrum"), 0), "key_component_screen", j(r#"{"x": 1}"#)), &std_locs);
    case("std_missing", &std0, &|d| {
        if let PyValue::Dict(m) = d {
            m.remove("profile");
            m.remove("uniqueness");
        }
    }, &std_locs);
    case("std_uniq", &std0, &|d| set(d, "uniqueness", j(r#"{"one_file_per_id": "no"}"#)), &std_locs);
    case("std_lint", &std0, &|d| push(d_mut(d, "documentation_lints"), j(r#"{"id": "x", "fields": [1]}"#)), &std_locs);
    case("std_checks_null", &std0, &|d| set(d, "membership_checks", PyValue::None), &std_locs);
    case("meta_ok", &meta0, &|_| {}, &meta_locs);
    case("meta_terminal", &meta0, &|d| push(d_mut(d_mut(d, "canonical_terminals"), "enum"), "Zap".into()), &meta_locs);
    case("meta_version", &meta0, &|d| set(d, "schema_version", "v2".into()), &meta_locs);
    case("meta_registry", &meta0, &|d| set(d_mut(d, "loss_ledger_trigger_registry"), "t9", j(r#"{"description": "x", "extra": 1}"#)), &meta_locs);
    case("meta_checklist", &meta0, &|d| set(d, "protected_nf_checklist", j(r#"{"rule": 5}"#)), &meta_locs);
    case("meta_extra_allowed", &meta0, &|d| set(d, "anything", "ok".into()), &meta_locs);
    case("defs_ok", &defs0, &|_| {}, &defs_locs);
    case("defs_extra", &defs0, &|d| set(l_mut(d_mut(d, "ddc_alphabet"), 0), "glyph", "x".into()), &defs_locs);
    case("defs_pillars", &defs0, &|d| {
        if let PyValue::List(l) = d_mut(d_mut(d, "quadrilateral_criterion"), "pillars") {
            l.reverse();
        }
    }, &defs_locs);
    case("defs_pillar_index", &defs0, &|d| set(l_mut(d_mut(d_mut(d, "quadrilateral_criterion"), "pillars"), 0), "pillar_index", "V".into()), &defs_locs);
    case("defs_classical", &defs0, &|d| set(l_mut(d_mut(d, "classical_spectrum"), 0), "qualifies_as_true_normal_form", "maybe".into()), &defs_locs);
    case("defs_status", &defs0, &|d| set(d, "status", "DRAFT".into()), &defs_locs);
    case("defs_runes", &defs0, &|d| set(l_mut(d_mut(d, "ddc_operational_normal_forms"), 0), "runes", "abc".into()), &defs_locs);
    case("defs_theorems", &defs0, &|d| set(d_mut(d_mut(d, "dependency_algebra"), "reconstruction_theorems"), "t", PyValue::Int(3)), &defs_locs);
    case("defs_fsp_missing", &defs0, &|d| {
        if let PyValue::Dict(m) = l_mut(d_mut(d, "fsp_normal_forms"), 0) {
            m.remove("domain");
        }
    }, &defs_locs);
    case("defs_substrate", &defs0, &|d| set(d_mut(d, "relational_substrate"), "z", j(r#"{"name": "n"}"#)), &defs_locs);
    assert_eq!(got, want);
}

#[test]
fn quadrilateral_criterion_alone() {
    let ok = j(r#"{"summary": "s", "pillars": [
        {"pillar_index": "I", "id": "a", "name": "n", "requirement": "r", "formal_condition": "f"},
        {"pillar_index": "II", "id": "a", "name": "n", "requirement": "r", "formal_condition": "f"},
        {"pillar_index": "III", "id": "a", "name": "n", "requirement": "r", "formal_condition": "f"},
        {"pillar_index": "IV", "id": "a", "name": "n", "requirement": "r", "formal_condition": "f"}]}"#);
    assert_eq!(QuadrilateralCriterion::model_validate(&ok).unwrap().pillars.len(), 4);
    let mut short = ok.clone();
    if let PyValue::List(l) = d_mut(&mut short, "pillars") {
        l.pop();
    }
    let err = QuadrilateralCriterion::model_validate(&short).unwrap_err();
    assert_eq!(err.locations(), ["pillars"]);
    assert_eq!(err.0[0].kind, "value_error");
    assert!(QuadrilateralCriterion::model_validate(&PyValue::Int(1)).is_err());
}

#[test]
fn json_reader_follows_python_json_loads() {
    use normal_forms::contracts::json::parse;
    let v = parse(r#"{"b": 1, "a": [NaN, Infinity, -Infinity, 1.5e3, -0, 0.1], "b": 2}"#).unwrap();
    let d = v.as_dict().unwrap();
    assert_eq!(d.keys().collect::<Vec<_>>(), ["b", "a"], "a repeated key keeps its first slot");
    assert!(py_eq(d.get("b").unwrap(), &PyValue::Int(2)), "and takes the last value");
    assert_eq!(py_repr(d.get("a").unwrap()), "[nan, inf, -inf, 1500.0, 0, 0.1]");
    assert_eq!(py_str(&parse(r#""\ud83d\ude00 \u00e9 \n""#).unwrap()), "\u{1F600} \u{e9} \n");
    assert_eq!(py_str(&parse(r#""\ud800x""#).unwrap()), "\u{fffd}x");
    assert_eq!(py_repr(&parse("123456789012345678901234567890").unwrap()), "123456789012345678901234567890");
    assert_eq!(py_repr(&parse("0.30000000000000004").unwrap()), "0.30000000000000004");
    for bad in ["", "{", "[1,]", "{'a': 1}", "\"a\tb\"", "01", "1 2", "\"\\x\"", "tru", "-", "[1 2]"] {
        assert!(parse(bad).is_err(), "{bad:?} must be refused");
    }
    let deep = "[".repeat(600) + &"]".repeat(600);
    assert!(parse(&deep).unwrap_err().message.contains("deep"));
    let e = parse("[1, x]").unwrap_err();
    assert_eq!(e.offset, 4);
    assert_eq!(e.to_string(), "expecting value at byte 4");
}

#[test]
fn remaining_public_helpers_behave_like_python() {
    use normal_forms::contracts::model::path_name;
    use normal_forms::contracts::pyvalue::{py_is_space, py_printable, set_contains, str_repr, unhashable};
    use normal_forms::contracts::validate_v1::is_v1_version;
    // check_document is validate_contract with the path; both module flavours agree on a real contract.
    let path = catalog::contract_path("nf.epistemic.pvnf");
    let doc = catalog::load_contract_path(&path).unwrap();
    let std = catalog::default_standard().unwrap();
    let direct = catalog::validate_contract(&doc, Some(&std), None, Some(&path), None).unwrap();
    assert_eq!(catalog::check_document(&path, &doc, &std, None, None).unwrap(), direct);
    let legacy = contracts::parser::check_document(&path, &doc, &std, None, None).unwrap();
    assert_eq!(legacy, contracts::parser::validate_contract(&doc, Some(&std), None, Some(&path), None).unwrap());
    assert!(paths::golden_dir().join("standard.json").is_file());
    assert_eq!(paths::golden_dir(), paths::standard_path().parent().unwrap());
    assert_eq!(path_name(&path), "nf.epistemic.pvnf.json");
    assert_eq!(path_name(std::path::Path::new("/")), "");
    // `schema_version not in (...)`: both v1 names are accepted, nothing else.
    assert!(is_v1_version(&PyValue::from("smplx.nf.contract.v1")));
    assert!(is_v1_version(&PyValue::from("smplx.nf.contract_schema.v1")));
    assert!(!is_v1_version(&PyValue::from("smplx.nf.contract.v0")));
    assert!(!is_v1_version(&PyValue::None));
    assert!(!is_v1_version(&PyValue::from("0.9")));
    // FindingSink keeps the label and order.
    let mut sink = FindingSink::new("x.json");
    sink.fail("a", "first");
    sink.fail("b", String::from("second"));
    let got = sink.into_findings();
    assert_eq!(got.iter().map(|f| f.code.as_str()).collect::<Vec<_>>(), ["a", "b"]);
    assert_eq!(got[0], Finding::new("x.json", "a", "first"));
    // Dict access by attribute, as Python's `.get` on a non-dict raises AttributeError.
    let d = j(r#"{"k": 1}"#);
    assert!(py_eq(d.attr_get("k").unwrap(), &PyValue::Int(1)));
    assert!(py_eq(d.attr_get("z").unwrap(), &PyValue::None));
    assert!(py_eq(d.attr_get_or("z", &PyValue::Int(7)).unwrap(), &PyValue::Int(7)));
    assert_eq!(j("[1]").attr_get("k").unwrap_err().to_string(), "'list' object has no attribute 'get'");
    assert_eq!(j("3").attr_get_or("k", &PyValue::None).unwrap_err().to_string(), "'int' object has no attribute 'get'");
    assert!(py_eq(d.as_dict().unwrap().get_or_none("q"), &PyValue::None));
    // Hashing: lists and dicts are refused by `in` on a set.
    assert!(PyValue::from("s").hashable() && !j("[]").hashable() && !j("{}").hashable());
    let set = [PyValue::Int(1), PyValue::from("a")];
    assert!(set_contains(&set, &PyValue::Bool(true)).unwrap(), "True == 1 in Python");
    assert!(!set_contains(&set, &PyValue::from("b")).unwrap());
    assert_eq!(set_contains(&set, &j("{}")).unwrap_err().to_string(), "unhashable type: 'dict'");
    assert_eq!(unhashable(&j("[]")).to_string(), "unhashable type: 'list'");
    // str.isspace and repr escaping.
    for c in [' ', '\t', '\n', '\u{1c}', '\u{85}', '\u{a0}', '\u{3000}', '\u{2028}'] {
        assert!(py_is_space(c), "{c:?}");
    }
    assert!(!py_is_space('\u{200b}') && !py_is_space('x'));
    assert!(py_printable('a') && py_printable('\u{e9}') && !py_printable('\u{7f}') && !py_printable('\u{3000}'));
    assert_eq!(str_repr("it's"), "\"it's\"");
    assert_eq!(str_repr("a'\"b"), "'a\\'\"b'");
    assert_eq!(str_repr("\u{7f}\u{e9}\\"), "'\\x7f\u{e9}\\\\'");
}
