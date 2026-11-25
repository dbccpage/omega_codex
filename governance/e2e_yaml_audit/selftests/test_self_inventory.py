"""Hermetic positive and poisoned negative-control self-tests for F1-F4 validators."""

from __future__ import annotations

import copy
from pathlib import Path

import pytest
from audit_lib.claim_hygiene import validate_role_summary
from audit_lib.inventory_validators import (
    validate_code_inventory_envelope,
    validate_inventory_complexity,
    validate_inventory_enumeration,
    validate_inventory_summaries,
    validate_inventory_test_counts,
)
from audit_lib.repo_discovery import (
    count_python_test_defs,
    count_rust_test_attrs,
    walk_non_build_files,
)
from audit_lib.yaml_fastload import load_structured_file


@pytest.mark.selftest
def test_self_inventory_valid_mini_repo_passes(mini_repo: Path) -> None:
    inv = load_structured_file(mini_repo / "code_inventory.yaml")
    walked_files, walked_dirs = walk_non_build_files(mini_repo / "code")
    assert walked_dirs == 4
    assert len(walked_files) == 7
    assert "rust/target/debug.rs" not in walked_files

    assert validate_code_inventory_envelope(inv) == []
    assert (
        validate_inventory_enumeration(
            inv,
            walked_files,
            walked_dirs,
            expected_file_count=len(walked_files),
            expected_dir_count=walked_dirs,
        )
        == []
    )
    assert validate_inventory_summaries(inv) == []
    assert validate_inventory_test_counts(inv) == []
    assert validate_inventory_complexity(inv, strict_method_sum=True) == []


@pytest.mark.selftest
@pytest.mark.parametrize("bad_count", [6, 8], ids=["off_by_minus_one", "off_by_plus_one"])
def test_self_inventory_rejects_file_count_drift(mini_repo: Path, bad_count: int) -> None:
    inv = load_structured_file(mini_repo / "code_inventory.yaml")
    walked_files, walked_dirs = walk_non_build_files(mini_repo / "code")
    poison = copy.deepcopy(inv)
    poison["total_non_build_files"] = bad_count
    errs = validate_inventory_enumeration(
        poison,
        walked_files,
        walked_dirs,
        expected_file_count=7,
        expected_dir_count=4,
    )
    assert any("total_non_build_files" in e for e in errs)


@pytest.mark.selftest
def test_self_inventory_rejects_dir_count_drift_and_duplicate_path(mini_repo: Path) -> None:
    inv = load_structured_file(mini_repo / "code_inventory.yaml")
    walked_files, walked_dirs = walk_non_build_files(mini_repo / "code")
    poison = copy.deepcopy(inv)
    poison["total_directories"] = 3
    poison["files"][1]["rel_path"] = poison["files"][0]["rel_path"]
    errs = validate_inventory_enumeration(
        poison,
        walked_files,
        walked_dirs,
        expected_file_count=7,
        expected_dir_count=4,
    )
    assert any("total_directories" in e for e in errs)
    assert any("duplicate rel_path" in e for e in errs)


@pytest.mark.selftest
@pytest.mark.parametrize(
    ("target_rel", "bad_ext"),
    [
        ("rust/src/prompt.rs.parked", ".rs"),
        ("rust/src/mod.rs.legacy", ".rs"),
        ("rust/src/.gitkeep", ".gitkeep"),
    ],
    ids=["parked_as_rs", "legacy_as_rs", "gitkeep_as_ext"],
)
def test_self_inventory_rejects_extension_misclassification(
    mini_repo: Path,
    target_rel: str,
    bad_ext: str,
) -> None:
    inv = load_structured_file(mini_repo / "code_inventory.yaml")
    walked_files, walked_dirs = walk_non_build_files(mini_repo / "code")
    poison = copy.deepcopy(inv)
    for item in poison["files"]:
        if item["rel_path"] == target_rel:
            item["extension"] = bad_ext
    errs = validate_inventory_enumeration(
        poison,
        walked_files,
        walked_dirs,
        expected_file_count=7,
        expected_dir_count=4,
    )
    assert any(target_rel in e and "extension expected" in e for e in errs)


@pytest.mark.selftest
def test_self_inventory_rejects_backslash_and_build_path_leak(mini_repo: Path) -> None:
    inv = load_structured_file(mini_repo / "code_inventory.yaml")
    walked_files, walked_dirs = walk_non_build_files(mini_repo / "code")
    poison = copy.deepcopy(inv)
    poison["files"][0]["rel_path"] = "rust\\src\\lib.rs"
    poison["files"][1]["rel_path"] = "rust/target/leaked.rs"
    errs = validate_inventory_enumeration(
        poison,
        walked_files,
        walked_dirs,
        expected_file_count=7,
        expected_dir_count=4,
    )
    assert any("not relative POSIX" in e for e in errs)
    assert any("build/cache segment" in e for e in errs)


@pytest.mark.selftest
@pytest.mark.parametrize(
    ("summary", "should_pass"),
    [
        ("a" * 200, True),
        ("a" * 201, False),
        ("", False),
        ("   \t\n  ", False),
        (None, False),
        ("Uses simply_put helper identifier for bounded checks.", True),
        ("This file proves universal soundness.", False),
        ("Mathematically verifies all outputs.", False),
        ("This script mathematically  verifies all outputs.", False),
        ("Valid bounded summary\nwith hidden newline.", False),
        ("Valid summary\x7fwith DEL.", False),
        ("Valid summary\x85with NEL.", False),
        ("Valid summary\u2028with line sep.", False),
        ("Valid summary\u2029with para sep.", False),
        ("This module pro\u200bves soundness.", False),
        ("This module pro\u20ddves soundness.", False),
    ],
    ids=[
        "len_200_ok",
        "len_201_fail",
        "empty",
        "whitespace",
        "none",
        "ident_ok",
        "hype_proves",
        "hype_verifies",
        "hype_multispace",
        "control_newline",
        "control_del",
        "control_nel",
        "sep_u2028",
        "sep_u2029",
        "zwsp_u200b",
        "enclosing_me_u20dd",
    ],
)
def test_self_summary_length_and_claim_hygiene_boundaries(
    summary: object,
    should_pass: bool,
) -> None:
    errs = validate_role_summary(summary, context="sample")
    if should_pass:
        assert errs == []
    else:
        assert errs


@pytest.mark.selftest
@pytest.mark.parametrize(
    "bad_tests",
    [
        {"unit": True, "integration": 0, "e2e": 0, "mutation": 0},
        {"unit": -1, "integration": 0, "e2e": 0, "mutation": 0},
        {"unit": 0, "integration": 0, "e2e": 0},
    ],
    ids=["bool_true_trap", "negative_int", "missing_mutation"],
)
def test_self_inventory_rejects_invalid_test_counts(
    mini_repo: Path,
    bad_tests: dict[str, object],
) -> None:
    inv = load_structured_file(mini_repo / "code_inventory.yaml")
    poison = copy.deepcopy(inv)
    poison["files"][0]["tests"] = bad_tests
    errs = validate_inventory_test_counts(poison)
    assert errs


@pytest.mark.selftest
def test_self_python_ast_test_counter_ignores_embedded_rust_macro_strings() -> None:
    macro_gen_py = (
        'TEMPLATE = """\n'
        "#[cfg(test)]\n"
        "mod tests {\n"
        "    #[test]\n"
        "    fn generated_test() {}\n"
        "}\n"
        '"""\n'
        "def emit():\n"
        "    return TEMPLATE\n"
    )
    assert count_python_test_defs(macro_gen_py) == 0


@pytest.mark.selftest
def test_self_inventory_complexity_boundaries(mini_repo: Path) -> None:
    inv = load_structured_file(mini_repo / "code_inventory.yaml")
    # 0-function .rs is valid when methods=[] and total_ccn=0
    zero_fn = copy.deepcopy(inv)
    for item in zero_fn["files"]:
        if item["rel_path"] == "rust/src/lib.rs":
            item["complexity"]["methods"] = []
            item["complexity"]["total_ccn"] = 0
            item["complexity"]["max_ccn"] = 0
            item["complexity"]["avg_ccn"] = 0.0
    assert validate_inventory_complexity(zero_fn) == []

    # Inverted line range & ccn <= 0 must fail
    bad_method = copy.deepcopy(inv)
    for item in bad_method["files"]:
        if item["rel_path"] == "rust/src/lib.rs":
            item["complexity"]["methods"][0]["start_line"] = 20
            item["complexity"]["methods"][0]["end_line"] = 10
            item["complexity"]["methods"][0]["ccn"] = 0
    errs = validate_inventory_complexity(bad_method)
    assert any("inverted or invalid line range" in e for e in errs)
    assert any("ccn must be >= 1" in e for e in errs)

    # Non-code .rs.parked scored as active code must fail (both with and without methods key)
    bad_non_code = copy.deepcopy(inv)
    for item in bad_non_code["files"]:
        if item["rel_path"] == "rust/src/prompt.rs.parked":
            item["complexity"] = {"tool": "lizard", "methods": [{"name": "parked_fn"}]}
    errs_nc = validate_inventory_complexity(bad_non_code)
    assert any("non-code extension '.parked'" in e for e in errs_nc)

    bad_non_code_no_methods = copy.deepcopy(inv)
    for item in bad_non_code_no_methods["files"]:
        if item["rel_path"] == "rust/src/prompt.rs.parked":
            item["complexity"] = {"tool": "lizard", "file_nloc": 999, "total_ccn": 50}
    errs_nc2 = validate_inventory_complexity(bad_non_code_no_methods)
    assert any("non-code extension '.parked'" in e for e in errs_nc2)


@pytest.mark.selftest
def test_self_inventory_rejects_nan_avg_ccn_bool_ext_extra_test_key_and_empty_meta(
    mini_repo: Path,
) -> None:
    inv = load_structured_file(mini_repo / "code_inventory.yaml")
    walked_files, walked_dirs = walk_non_build_files(mini_repo / "code")

    # NaN avg_ccn and zero avg_ccn with non-empty methods
    bad_nan = copy.deepcopy(inv)
    for item in bad_nan["files"]:
        if item["rel_path"] == "rust/src/lib.rs":
            item["complexity"]["avg_ccn"] = float("nan")
    errs_nan = validate_inventory_complexity(bad_nan)
    assert any("avg_ccn invalid" in e for e in errs_nan)

    bad_avg = copy.deepcopy(inv)
    for item in bad_avg["files"]:
        if item["rel_path"] == "rust/src/lib.rs":
            item["complexity"]["total_ccn"] = 9999
            item["complexity"]["avg_ccn"] = 0.0
    errs_avg = validate_inventory_complexity(bad_avg)
    assert any("avg_ccn=0.0 < mean(methods.ccn)" in e for e in errs_avg)

    # bool True == 1 in extension_counts
    bad_ext = copy.deepcopy(inv)
    bad_ext["extension_counts"][".py"] = True
    errs_ext = validate_inventory_enumeration(
        bad_ext,
        walked_files,
        walked_dirs,
        expected_file_count=len(walked_files),
        expected_dir_count=walked_dirs,
    )
    assert any("extension_counts['.py'] expected non-negative int" in e for e in errs_ext)

    # Extra unknown test tier key
    bad_tier = copy.deepcopy(inv)
    bad_tier["files"][0]["tests"]["fuzz"] = -99
    errs_tier = validate_inventory_test_counts(bad_tier)
    assert any("unexpected extra test tier key" in e for e in errs_tier)

    # Empty complexity_tools_used / test_counting_methodology / dag integration in envelope
    bad_env = copy.deepcopy(inv)
    bad_env["complexity_tools_used"] = []
    bad_env["test_counting_methodology"] = "   "
    bad_env["dag_master_summary_ref"] = ""
    errs_env = validate_code_inventory_envelope(bad_env)
    assert any("complexity_tools_used must be non-empty" in e for e in errs_env)
    assert any("test_counting_methodology must be non-empty" in e for e in errs_env)
    assert any("dag_master_summary_ref" in e for e in errs_env)

    bad_env_dict = copy.deepcopy(inv)
    del bad_env_dict["dag_master_summary_ref"]
    bad_env_dict["dag_useful_data"] = {}
    errs_env_dict = validate_code_inventory_envelope(bad_env_dict)
    assert any("dag_useful_data" in e for e in errs_env_dict)


@pytest.mark.selftest
def test_self_rust_active_test_attrs_strips_comments_strings_and_macros() -> None:
    rust_src = '''
// #[test]
// fn commented_line() {}

/*
#[test]
fn outer_block_comment() {}
/*
#[test]
fn nested_block_comment() {}
*/
#[test]
fn still_inside_outer_block() {}
*/

const S1: &str = "#[test]\\nfn in_string() {}";
const S2: &[u8] = b"#[test]\\nfn in_byte_string() {}";
const S3: &str = r#"#[test]
fn in_raw_string() {}"#;
const C1: char = '{';
const C2: char = '\\'';

macro_rules! mk_test {
    ($name:ident) => {
        #[test]
        fn $name() {}
    };
}

macro_rules! mk_paren (
    ($name:ident) => {
        #[test]
        fn $name() {}
    };
);

macro_rules! mk_bracket [
    ($name:ident) => {
        #[test]
        fn $name() {}
    };
];

#[cfg(test)]
mod tests {
    fn helper<'a>(_x: &'a str) {}

    #[test]
    fn real_sync_test() {}

    #[tokio::test]
    async fn real_tokio_test() {}

    #[async_std::test]
    async fn real_async_std_test() {}

    #[core::prelude::v1::test]
    fn real_core_test() {}

    #[tokio::test(flavor = "multi_thread")]
    async fn real_tokio_flavor_test<'b>(_y: &'b str) {}
}
'''
    counts = count_rust_test_attrs(rust_src)
    assert counts["line_test_attrs"] == 5
    assert counts["active_test_attrs"] == 5


@pytest.mark.selftest
def test_self_inventory_rejects_complexity_c1_to_c4_bypasses(mini_repo: Path) -> None:
    inv = load_structured_file(mini_repo / "code_inventory.yaml")

    # C1: max_ccn > total_ccn
    c1 = copy.deepcopy(inv)
    for item in c1["files"]:
        if item["rel_path"] == "rust/src/lib.rs":
            item["complexity"]["max_ccn"] = 9999
    assert any("max_ccn=9999 > total_ccn=" in e for e in validate_inventory_complexity(c1))

    # C2: file_nloc < max(methods.nloc)
    c2 = copy.deepcopy(inv)
    for item in c2["files"]:
        if item["rel_path"] == "rust/src/lib.rs":
            item["complexity"]["file_nloc"] = 0
            item["complexity"]["methods"][0]["nloc"] = 50
    assert any("file_nloc=0 < max(methods.nloc)=50" in e for e in validate_inventory_complexity(c2))

    # C3: 0-method .rs with non-zero CCN must fail; 0-method .py with top-level mccabe CCN must pass
    c3 = copy.deepcopy(inv)
    for item in c3["files"]:
        if item["rel_path"] == "rust/src/lib.rs":
            item["complexity"]["methods"] = []
            item["complexity"]["total_ccn"] = 999
            item["complexity"]["max_ccn"] = 999
            item["complexity"]["avg_ccn"] = 999.0
        elif item["rel_path"] == "rust/src/tool.py":
            item["complexity"]["methods"] = []
            item["complexity"]["total_ccn"] = 8
            item["complexity"]["max_ccn"] = 8
            item["complexity"]["avg_ccn"] = 8.0
    errs_c3 = validate_inventory_complexity(c3)
    assert any("0-method .rs file must have total_ccn=0" in e for e in errs_c3)
    assert any("0-method .rs file must have max_ccn=0" in e for e in errs_c3)
    assert any("0-method .rs file must have avg_ccn=0.0" in e for e in errs_c3)
    assert not any("tool.py" in e for e in errs_c3)

    # C4: avg_ccn > max_ccn even when strict_method_sum=False
    c4 = copy.deepcopy(inv)
    for item in c4["files"]:
        if item["rel_path"] == "rust/src/lib.rs":
            item["complexity"]["total_ccn"] = 9999
            item["complexity"]["max_ccn"] = 2
            item["complexity"]["avg_ccn"] = 50.0
    errs_c4 = validate_inventory_complexity(c4, strict_method_sum=False)
    assert any("avg_ccn=50.0 > max_ccn=2" in e for e in errs_c4)


@pytest.mark.selftest
def test_self_inventory_closes_new1_to_new5_and_gap_d_gap_f_bypasses(mini_repo: Path) -> None:
    inv = load_structured_file(mini_repo / "code_inventory.yaml")

    # NEW-1 & NEW-2: metadata lists containing only blank strings must fail
    bad_meta = copy.deepcopy(inv)
    bad_meta["complexity_tools_used"] = ["", "   "]
    bad_meta["dag_master_summary_ref"] = [""]
    errs_meta = validate_code_inventory_envelope(bad_meta)
    assert any("complexity_tools_used must be non-empty" in e for e in errs_meta)
    assert any("dag_master_summary_ref" in e for e in errs_meta)

    # NEW-3: 0-method .py file with avg_ccn > max_ccn must fail
    new3 = copy.deepcopy(inv)
    for item in new3["files"]:
        if item["rel_path"] == "rust/src/tool.py":
            item["complexity"]["methods"] = []
            item["complexity"]["total_ccn"] = 100
            item["complexity"]["max_ccn"] = 1
            item["complexity"]["avg_ccn"] = 99.0
    errs_new3 = validate_inventory_complexity(new3, strict_method_sum=False)
    assert any("avg_ccn=99.0 > max_ccn=1" in e for e in errs_new3)

    # NEW-4: non-empty methods with file_nloc=0 and method.nloc=0 must fail
    new4 = copy.deepcopy(inv)
    for item in new4["files"]:
        if item["rel_path"] == "rust/src/lib.rs":
            item["complexity"]["file_nloc"] = 0
            item["complexity"]["methods"][0]["nloc"] = 0
    errs_new4 = validate_inventory_complexity(new4)
    assert any("nloc invalid (must be >= 1)" in e for e in errs_new4)
    assert any("non-empty methods require file_nloc >= 1" in e for e in errs_new4)

    # NEW-5: combining diacritic bypass in claim hygiene must fail
    errs_new5 = validate_role_summary("This module pro\u0301ves soundness.", context="new5")
    assert any("forbidden claim-hygiene phrase" in e and "proves" in e for e in errs_new5)

    # GAP-D: inflated prod_total_ccn / prod_max_ccn must fail
    gap_d = copy.deepcopy(inv)
    for item in gap_d["files"]:
        if item["rel_path"] == "rust/src/lib.rs":
            item["complexity"]["prod_total_ccn"] = 999999
            item["complexity"]["prod_max_ccn"] = 99
    errs_gap_d = validate_inventory_complexity(gap_d)
    assert any("prod_total_ccn=999999 > total_ccn=" in e for e in errs_gap_d)
    assert any("prod_max_ccn=99 > max_ccn=" in e for e in errs_gap_d)

    # GAP-F: 17-char Rust Unicode char escape '\u{1_0_F_F_F_F}' must not swallow trailing string
    rust_unicode = (
        "const MAX_U: char = '\\u{1_0_F_F_F_F}';\n"
        "const FAKE: &str = \"#[test]\\nfn not_real() {}\";\n"
        "#[test]\nfn real_one() {}\n"
    )
    counts = count_rust_test_attrs(rust_unicode)
    assert counts["active_test_attrs"] == 1


@pytest.mark.selftest
def test_self_inventory_closes_r2_gap2_prod_avg_ccn_and_duplicate_methods(mini_repo: Path) -> None:
    inv = load_structured_file(mini_repo / "code_inventory.yaml")

    # PROBE-C1a: prod_avg_ccn=0.0 on multi-method .rs file with true mean=2.0 must fail
    c1a = copy.deepcopy(inv)
    for item in c1a["files"]:
        if item["rel_path"] == "rust/src/lib.rs":
            m1 = copy.deepcopy(item["complexity"]["methods"][0])
            m1["name"] = "f1"
            m1["ccn"] = 1
            m2 = copy.deepcopy(m1)
            m2["name"] = "f2"
            m2["start_line"] = 11
            m2["end_line"] = 20
            m2["ccn"] = 3
            item["complexity"]["file_nloc"] = 20
            item["complexity"]["methods"] = [m1, m2]
            item["complexity"]["total_ccn"] = 4
            item["complexity"]["max_ccn"] = 3
            item["complexity"]["avg_ccn"] = 2.0
            item["complexity"]["prod_total_ccn"] = 4
            item["complexity"]["prod_max_ccn"] = 3
            item["complexity"]["prod_avg_ccn"] = 0.0
    errs_c1a = validate_inventory_complexity(c1a, strict_method_sum=True)
    assert any("prod_avg_ccn=0.0" in e for e in errs_c1a)

    # PROBE-C1b: prod_avg_ccn=1.5 with prod_max_ccn omitted (single prod method ccn=3) must fail
    c1b = copy.deepcopy(inv)
    for item in c1b["files"]:
        if item["rel_path"] == "rust/src/lib.rs":
            item["complexity"]["methods"][0]["ccn"] = 3
            item["complexity"]["total_ccn"] = 3
            item["complexity"]["max_ccn"] = 3
            item["complexity"]["avg_ccn"] = 3.0
            item["complexity"]["prod_total_ccn"] = 3
            item["complexity"]["prod_avg_ccn"] = 1.5
    errs_c1b = validate_inventory_complexity(c1b, strict_method_sum=False)
    assert any("prod_avg_ccn=1.5" in e for e in errs_c1b)

    # PROBE-C1b (0 prod methods): prod_avg_ccn=1.5 with only #[test] methods and prod_max/total omitted must fail
    c1b_zero = copy.deepcopy(inv)
    for item in c1b_zero["files"]:
        if item["rel_path"] == "rust/src/lib.rs":
            item["complexity"]["methods"][0]["is_test"] = True
            item["complexity"]["prod_avg_ccn"] = 1.5
    errs_c1b_zero = validate_inventory_complexity(c1b_zero, strict_method_sum=False)
    assert any("0-prod-method .rs file must have prod_avg_ccn=0.0" in e for e in errs_c1b_zero)

    # PROBE-C1d: duplicate (name, start_line, end_line) method entries must fail
    c1d = copy.deepcopy(inv)
    for item in c1d["files"]:
        if item["rel_path"] == "rust/src/lib.rs":
            dup = copy.deepcopy(item["complexity"]["methods"][0])
            item["complexity"]["methods"].append(dup)
            item["complexity"]["total_ccn"] = 4
            item["complexity"]["avg_ccn"] = 2.0
    errs_c1d = validate_inventory_complexity(c1d, strict_method_sum=True)
    assert any("duplicate method entry" in e for e in errs_c1d)
