use pfp_operads::datum::Datum;

#[test]
fn exact_datum_readers_preserve_kind_and_numeric_lexemes() {
    for digits in [
        "-9223372036854775808",
        "9223372036854775807",
        "9007199254740993",
        "99999999999999999999999999999999999999",
    ] {
        let parsed = Datum::parse(digits).unwrap();
        assert_eq!(parsed.as_int().unwrap().to_string(), digits);
        assert_eq!(parsed.canonical(), digits);
        assert_eq!(Datum::parse(&parsed.canonical()).unwrap(), parsed);
    }
    let decimal = Datum::parse("9007199254740993.000").unwrap();
    assert_eq!(decimal, Datum::Decimal("9007199254740993.000".to_owned()));
    assert_eq!(decimal.canonical(), "9007199254740993.000");
    assert_eq!(Datum::parse("true").unwrap(), Datum::Bool(true));
    assert_eq!(Datum::parse("false").unwrap(), Datum::Bool(false));
    assert_eq!(Datum::parse("\"1\"").unwrap().as_text(), Some("1"));
    assert_eq!(Datum::parse("true").unwrap().as_int(), None);
    assert_eq!(Datum::parse("false").unwrap().as_int(), None);
}

#[test]
fn datum_rejects_duplicate_keys_at_both_levels() {
    for text in ["{\"x\":1,\"x\":2}", "{\"outer\":{\"x\":1,\"x\":2}}"] {
        let refused = Datum::parse(text).unwrap_err();
        assert_eq!(refused.code, "BAD_JSON");
        assert_eq!(refused.message, "the key x appears twice in one object");
    }
}
