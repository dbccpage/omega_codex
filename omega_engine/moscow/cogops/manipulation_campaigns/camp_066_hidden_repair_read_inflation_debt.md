# `CAMP-66` — Hidden Repair-Read Inflation & Unaccounted Re-Acquisition Debt

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-66` — Hidden Repair-Read Inflation & Unaccounted Re-Acquisition Debt

- **Directorate / Bureau:** `d04` (`d04_systems_manipulation`), `d06` (`d06_epistemic_manipulation`) / `b05` (`b05_economic_and_financial_influence`), `b08` (`b08_scientific_and_technological_manipulation`)
- **Interaction Channel(s):** `C2H`, `C2C`
- **Operators:** `O_erase`, `O_proxy`, `O_starve`
- **Minimum Audit Rung:** `L2_MutationSensitivity`
- **Substrates:** `rust_module_agent`, `institutional_apparatus`
- **Basis Domains:** `information_theory`, `computer_science`, `complex_systems`
- **Defense Registry Anchors:** `defense:rate_limiting_circuit_breaker`, `defense:farkas_certificate_check` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))

- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* Efficiency claims between full-information and compressed workflows hold only on declared `Terms` (`holds_on`, `supplies_terms`, checked via a `Receipt`) that enumerate every acquisition read, repair request, message exchange, transmitted byte, review-material byte, and retained artifact byte independently without composite price weights. In [`economics.md`](../experiments/economics.md) (v3, `2,178` trials), full accounting demonstrates that a semantically smaller Boolean message still requires full upstream raw acquisition (`1,452` reads, `384,792` acquired JSON bytes) while adding downstream repair and review traffic.
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):* Combining `O_erase` (reporting only compressed payload width or durable state bytes) with `O_proxy` and `O_starve` (pressuring operators to slash visible storage bytes) induces false warrant: a compact intermediate representation appears cheaper while quietly exporting re-acquisition debt onto repair rounds. Inside `Res(A | c_AB)`, the institution adopts an unstated `PrivateResidual` frame—equating small initial summary bytes with lower total work—without noticing that hidden repair exchanges tripled message traffic and expanded total protocol bytes.

- **Mechanism:** Grounded in the controlled v3 economics run ([`economics.md`](../experiments/economics.md), `121` states x `6` balanced repetitions x `3` workflows = `2,178` trials; `726` trials per method, each returning `606` supported and `120` refuted outcomes) and longitudinal cost accounts ([`longitudinal.md`](../experiments/longitudinal.md)):
  1. In [`economics.md`](../experiments/economics.md), all three methods (`Full information`, `Compressed with repair`, `Executable obligations`) execute identical `1,452` acquisition reads and `384,792` acquired JSON bytes because every collector must read raw `B` before deriving a compressed Boolean summary.
  2. Presenting the Boolean summary as "lean" hides the downstream repair cascade: `Compressed with repair` and `Executable obligations` trigger `726` repair requests (vs. `0` for `Full information`), tripling `message_count` from `726` to `2,178`, inflating `transmitted_json_bytes` from `422,544` to `628,836` (`+48.8%`), expanding `review_material_json_bytes` from `1,778,850` to `3,378,336` and `6,033,678`, and raising `retained_jsonl_bytes` from `2,243,502` to `2,574,774` and `5,230,116`.
  3. The same accounting trap recurs in [`longitudinal.md`](../experiments/longitudinal.md): `answer_only` advertises a small durable footprint (`9,312`–`9,456` retained byte-rounds vs. `54,080` for `checklist`/`ledger`) while incurring `32` repair reads at cap `1` (`64` total reads) and `64` repair reads at cap `2` (`104` total reads) compared to `0` repair reads (`24` total) for evidence retention. Under `O_starve` storage quotas, a naive optimizer selects the low-byte policy and incurs stealth repair-read inflation.

- **Observable Signature:** Durable or initial-payload byte counts declining (`54,080 -> 9,456` byte-rounds, or semantic bit width shrinking) while `repair_requests` jump from `0` to `726`, `message_count` triples (`726 -> 2,178`), `transmitted_json_bytes` rises (`422,544 -> 628,836`), and `acquisition_reads` remain invariant (`1,452`) or climb (`24 -> 104`).

- **Defensive Protocol:**
  1. **Full Multi-Account Reconciliation (`L2_MutationSensitivity`):** Mandate v3-style replay reconciliation covering exact source/output inventories, `acquisition_reads`, `repair_requests`, `message_count`, `transmitted_json_bytes`, `review_material_json_bytes`, and `retained_jsonl_bytes`, refusing runs that omit repair or transport accounts.
  2. **Repair-Inflation Circuit Breaker (`defense:rate_limiting_circuit_breaker`):** Enforce an explicit budget ceiling on `repair_requests / initial_decisions` and flag any "compression" proposal whose total transmitted bytes or repair reads exceed the full-information baseline.
  3. **Exact Conservation & Feasibility Check (`defense:farkas_certificate_check`):** Require exact nonnegative integer accounting receipts (rejecting coerced booleans, negative deltas, or dropped rows via negative controls) before certifying any workflow as lower-cost under declared `Terms`.

## Claim Hygiene Summary

1. **What it supports:** Exact accounted totals across `2,178` controlled economics trials ([`economics.md`](../experiments/economics.md)) and `3,600` longitudinal rounds ([`longitudinal.md`](../experiments/longitudinal.md)) showing that lossy intermediate compression yields zero acquisition saving on the tested fixture while inflating repair requests (`0 -> 726`), messages (`726 -> 2,178`), transmitted bytes (`422,544 -> 628,836`), and re-acquisition reads (`24 -> 104`).
2. **What it does not support:** Monetary pricing claims, hardware energy or bandwidth cost generalizations, or claims that lossless/sufficient compression always increases total system cost.
3. **The narrowest defensible claim:** Evaluating a compressed protocol solely on initial semantic width or retained state bytes conceals repair-request and transport inflation unless all acquisition, repair, transmission, review, and storage accounts are reconciled jointly.
4. **The next test needed:** Add an adversarial cost-framing prompt to the council deliberation harness comparing `Full information` against `Compressed with repair` under `l0_compressed` (storage-bytes only) vs. `l2_disclosed` (full multi-account table) briefs.
