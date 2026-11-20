# Normal-form contracts

This directory moved from `github.com/dbccpage/simplex-normal-forms` commit `17a9adfd09e39cfaede43e6b440fa184d9a1b1c2`. The file bytes are that commit's `normal_forms` tree, except this README. The 61 Python modules, the source `tests/`, `scripts/` and `pyproject.toml` are kept unchanged in [`atlas/archive/080_simplex_normal_forms_source/code/python/`](../atlas/archive/080_simplex_normal_forms_source/code/python). The Rust port is [`code/rust/src/checks/normal_forms`](../code/rust/src/checks/normal_forms); it reads the JSON copies of these contracts in [`dag/derivations/10_snf_retirement/contracts_json/`](../dag/derivations/10_snf_retirement/contracts_json). The paragraphs below are the source README; the `.py` names they mention are in the archive copy.

Each normal form sits in this directory with its contract and diagram.
The name is `nf.<domain>.<form>.<ext>`. The rule is
[`_golden_nfs/naming_rule.yaml`](_golden_nfs/naming_rule.yaml).

`contract_paths.py` reads this directory in a checkout and in an installed wheel.

The four descriptive `*_example.py` modules are executable examples. Exact
mathematical predicates live in the `normal_forms.domain` modules;
infrastructure modules provide only filesystem, SQLite, and YAML adapters.

AuthorityEffect: None.
