# TFQM build contracts

The `tfqm_auth_incompleteness` build script uses the TFQM policy and baseline in this directory to check its Rust sources against their companion records. The paths and historical decisions in those files belong to TFQM revision `be848a5c3858ec1babe9201464bfc3cb66a2413a`. Omega's workspace checks are described in [CONTRIBUTING.md](../CONTRIBUTING.md).

From the repository root on PowerShell, run the package checks with enforcement enabled.

```powershell
$env:TFQM_GOVERNANCE = 'enforce'
cargo test --offline --locked --manifest-path code/rust/src/auth_incompleteness/Cargo.toml -p governance -p tfqm_auth_incompleteness
```

The build hook checks the package that invokes it. The separate `governance-check` command can also evaluate a TFQM checkout using that checkout's own baseline. [Original policy and operating guide](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/be848a5c3858ec1babe9201464bfc3cb66a2413a/governance)


## M5 and M6 migration records

The migration retired the former `code/rust/src/tfqm_import/` crate tree. The archive preserves the original paths and bytes of 367 non-Rust files from revision `dd49bc46ad0239e27ee3f5e761a0576c586af03c` whose blobs have no surviving copy at the migration head `7a4429c994312286c7bf54132ee286469fcee816`. It includes 354 contract and scoring history files. The other 13 entries are package manifests, a lockfile, an engine README and fixture or documentation inputs. Each entry can be compared with `git show <revision>:<entry-path>`. [Download the historical records](tfqm/history/m5-m6-import-records.zip)
