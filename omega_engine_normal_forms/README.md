# Normal-form contracts

This directory moved from `github.com/dbccpage/simplex-normal-forms` commit `17a9adfd09e39cfaede43e6b440fa184d9a1b1c2`. The original contract triples retain that edition’s contents. The FSP editions listed below were subsequently moved here from the Omega Codex archive. The 61 Python modules, the source `tests/`, `scripts/` and `pyproject.toml` are kept unchanged in [`atlas/archive/080_simplex_normal_forms_source/code/python/`](../atlas/archive/080_simplex_normal_forms_source/code/python). The Rust port is [`code/rust/checks/normal_forms`](../code/rust/checks/normal_forms). It reads the JSON snapshot of the original edition in [`dag/derivations/10_snf_retirement/contracts_json/`](../dag/derivations/10_snf_retirement/contracts_json). The paragraphs below are the source README; the `.py` names they mention are in the archive copy.

Each normal form sits in this directory with its contract and diagram.
The name is `nf.<domain>.<form>.<ext>`. The rule is
[`_golden_nfs/naming_rule.yaml`](_golden_nfs/naming_rule.yaml).

`contract_paths.py` reads this directory in a checkout and in an installed wheel.

The four descriptive `*_example.py` modules are executable examples. Exact
mathematical predicates live in the `normal_forms.domain` modules;
infrastructure modules provide only filesystem, SQLite, and YAML adapters.

AuthorityEffect: None.

## Fermion sign problem contracts

The `_fsp` suffix identifies the contracts from the fermion sign problem archive. They record operational checks on declared inputs. Each page gives the four-pillar assessment, the route diagram, and a link to the source YAML at the revision preceding the move. [FSP audit](../atlas/archive/006_quantum_mechanics_and_gravity/004_sign_problem_fermions/docs/normal_form_audit.md)

| Family | FSP contracts |
| --- | --- |
| Change and experimental gauge | [Boundary-quotient repair](nf.change.bqnf_fsp.md), [Gauge predicates](nf.experimental.gauge_fsp.md) |
| Fermions on causal dynamical triangulations | [Determinant signs](nf.physics.cdt_fermion_sign_fsp.md), [Kähler–Dirac projection](nf.physics.cdt_kd_doubling_fsp.md), [Overlap fermions](nf.physics.cdt_overlap_fermions_fsp.md), [Zolotarev approximation](nf.physics.cdt_zolotarev_overlap_fsp.md) |
| Constraint and index diagnostics | [Witten index](nf.physics.cdt_susy_witten_fsp.md), [Topological charge](nf.physics.cdt_topological_charge_fsp.md), [Wheeler–DeWitt kernel](nf.physics.wdwnf_fsp.md) |
