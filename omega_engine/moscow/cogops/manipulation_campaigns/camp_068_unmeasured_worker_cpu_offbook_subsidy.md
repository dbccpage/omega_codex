# `CAMP-68` — Unmeasured Worker-CPU Omission & Off-Book Setup Cost Subsidization

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-68` — Unmeasured Worker-CPU Omission & Off-Book Setup Cost Subsidization

- **Directorate / Bureau:** `d04` (`d04_systems_manipulation`), `d10` (`d10_technical_operations_and_surveillance`) / `b05` (`b05_economic_and_financial_influence`), `b10` (`b10_covert_action_and_sabotage`), `b11` (`b11_secret_communications`)
- **Interaction Channel(s):** `C2H`, `C2C`
- **Operators:** `O_erase`, `O_proxy`, `O_subst`
- **Minimum Audit Rung:** `L2_MutationSensitivity`
- **Substrates:** `rust_module_agent`, `llm_evaluator`, `institutional_apparatus`
- **Basis Domains:** `computer_science`, `software_architecture_and_development`, `forensics`
- **Defense Registry Anchors:** `defense:clean_architecture_inward_gate`, `defense:farkas_certificate_check` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))

- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* Resource comparisons across subprocess-backed methods hold only on declared `Terms` (`holds_on`, `supplies_terms`, checked via a `Receipt`) that distinguish *measured zero* from *missing measurement* and record shared setup, training, and subprocess-startup costs explicitly without silent amortization. In [`ranking.md`](../experiments/ranking.md), every trial carries a `worker_cpu_complete` marker plus explicit timeout/transport/protocol failure kinds, while shared training and worker startup appear in dedicated tables; in [`economics.md`](../experiments/economics.md), shared Lean 4 proof preparation (`4,146.9898 ms` wall / `234.3750 ms` parent CPU) explicitly notes that parent CPU excludes the Lean subprocess.
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):* Composing `O_erase` (coercing missing child-process CPU into `0.0000` and omitting shared training/setup phases), `O_proxy` (ranking methods solely by parent-process CPU or online RPC milliseconds), and `O_subst` (shifting heavy computation into an unmeasured helper subprocess or pre-run stage) creates false warrant. Inside `Res(A | c_AB)`, decision-makers internalize an unacknowledged `PrivateResidual` subsidy—believing a learned or subprocess-offloaded policy costs "zero worker CPU"—when missing instrumentation and off-book preparation shifted the expenditure outside the visible ledger.

- **Mechanism:** Grounded in the correctness review and shared-cost tables of [`ranking.md`](../experiments/ranking.md) (`5,400` trials, `1,800` per method) and [`economics.md`](../experiments/economics.md):
  1. **Missing-As-Zero Worker CPU Coercion (`O_erase`):** Prior to the correctness review in [`ranking.md`](../experiments/ranking.md), missing child-process CPU measurements were encoded as a `0.0000` subtotal with no completeness flag, visually indistinguishable from Windows CPU-clock quantization (`worker_cpu_ns = 0.0000` for tiny calls). Meanwhile, a Python `3.10` futures timeout escaped the builtin `TimeoutError` catch, risking unattributed worker hangs. Fixing both required retaining `worker_cpu_complete`, including available error-response CPU, and keeping missing measurements explicitly marked `unknown`.
  2. **Off-Book Training & Setup Subsidization (`O_subst` + `O_proxy`):** Comparing `Learned` against `Fixed` using only online `observation_units` (`4,161` vs. `5,466`) conceals both higher online `compute_units` (`219,219` vs. `177,900`, `+23.2%`) and unamortized shared setup work paid by the experiment owner: `Corpus preparation` (`139.0749 ms` wall / `140.6250 ms` CPU), `Teacher labels` (`6.3355 ms`), `Optimization` (`149.0792 ms` wall / `156.2500 ms` CPU across `454` examples, `160` epochs, and `435,840` coordinate updates), `Post-freeze diagnostics` (`59.9276 ms`), plus `Worker startup` (`47.1170`–`57.6667 ms`).
  3. **Subprocess Exclusion Blindness:** Likewise, in [`economics.md`](../experiments/economics.md), parent-process CPU for shared Lean 4 proof preparation reports `234.3750 ms` against `4,146.9898 ms` wall time specifically because parent CPU excludes the child Lean subprocess; any downstream summary citing parent CPU alone underreports actual compute by over an order of magnitude.

- **Observable Signature:** `worker_cpu_ns == 0.0000` reported without a `worker_cpu_complete` boolean; parent-process CPU orders of magnitude below wall time on subprocess-heavy phases (`234.3750 ms` vs. `4,146.9898 ms`) without an explicit child-exclusion annotation; learned policies advertised solely via reduced `observation_units` while `compute_units` (`219,219` vs. `177,900`), training epochs (`435,840` updates), `oracle_preparation` (`164.38 ms`), and `validation` (`56.81 ms`) are omitted.

- **Defensive Protocol:**
  1. **Strict Completeness & Typed-Ingress Receipt Gate (`L2_MutationSensitivity`):** Require `worker_cpu_complete: bool`, exact nonnegative integer counters (rejecting Python `bool`/`int` coercion), and distinct `ReplayError` vs. worker-failure classes so missing child telemetry stays `unknown` rather than collapsing to `0`.
  2. **Clean-Architecture Cost-Attribution Boundary (`defense:clean_architecture_inward_gate`):** Isolate subprocess RPC workers, oracle preparation, task validation, and offline training behind explicit port interfaces that log separate setup and online cost tables with declared payers (`experiment owner`, `operator`, `collector`).
  3. **Conservation Audit Over Declared Work Slots (`defense:farkas_certificate_check`):** Reconcile declared `compute_units`, `observation_units`, and setup totals jointly via exact arithmetic checks before admitting any efficiency claim across compared methods.

## Claim Hygiene Summary

1. **What it supports:** Concrete accounting fixes in [`ranking.md`](../experiments/ranking.md) (`worker_cpu_complete`, timeout class normalization, explicit `validation`/`oracle_preparation` phases, and `354.42 ms`+ shared training/diagnostics tables) and child-process CPU caveats in [`economics.md`](../experiments/economics.md) (`234.3750 ms` parent CPU vs. `4,146.9898 ms` wall excluding Lean subprocess).
2. **What it does not support:** Exact cross-OS subprocess CPU profiling precision below Windows timer quantization granularity, or monetary/energy pricing of training versus inference.
3. **The narrowest defensible claim:** Representing missing child-process CPU as `0` or omitting offline training, validation, and subprocess startup creates an off-book subsidy that distorts cost comparisons unless completeness markers and setup accounts are reported alongside online counters.
4. **The next test needed:** Inject a deliberately slow child worker and a synthetic dropped-CPU telemetry packet into the ranking replay suite to confirm fail-closed `worker_cpu_complete = false` flagging and non-zero timeout attribution.
