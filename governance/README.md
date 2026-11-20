# TFQM build contracts

The `tfqm_auth_incompleteness` build script uses the TFQM policy and baseline in this directory to check its Rust sources against their companion records. The paths and historical decisions in those files belong to TFQM revision `be848a5c3858ec1babe9201464bfc3cb66a2413a`. Omega's workspace checks are described in [CONTRIBUTING.md](../CONTRIBUTING.md).

From the repository root on PowerShell, run the package checks with enforcement enabled.

```powershell
$env:TFQM_GOVERNANCE = 'enforce'
cargo test --offline --locked --manifest-path code/rust/src/auth_incompleteness/Cargo.toml -p governance -p tfqm_auth_incompleteness
```

The build hook checks the package that invokes it. The separate `governance-check` command can also evaluate a TFQM checkout using that checkout's own baseline. [Original policy and operating guide](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/be848a5c3858ec1babe9201464bfc3cb66a2413a/governance)
