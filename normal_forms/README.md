# Normal-form Python tools

This directory moved from `github.com/dbccpage/simplex-normal-forms` commit `17a9adfd09e39cfaede43e6b440fa184d9a1b1c2`. The file bytes are that commit's `normal_forms` tree.

Each normal form sits in this directory with its contract and diagram.
The name is `nf.<domain>.<form>.<ext>`. The rule is
[`_golden_nfs/naming_rule.yaml`](_golden_nfs/naming_rule.yaml).

`contract_paths.py` reads this directory in a checkout and in an installed wheel.

The four descriptive `*_example.py` modules are executable examples. Exact
mathematical predicates live in the `normal_forms.domain` modules;
infrastructure modules provide only filesystem, SQLite, and YAML adapters.

AuthorityEffect: None.
