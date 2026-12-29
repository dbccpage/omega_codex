# wdp consolidation — Slice C: derivation-controls scaffold census pin

`AuthorityEffect: None`. No push. No scaffold merged, no control file edited,
the `Frac` defect flagged and pinned as-is, **not** fixed.

Date: 2026-12-13 (America/New_York). Source mirror:
`src/code/rust/wdp/tests/derivation_controls/` (wired into the crate at
`lib.rs:422-423` as private `mod paper_derivation_controls`).

## Deliverable

One new staged file, nothing else touched:

- `stage/code/rust/wdp/tests/derivation_controls/scaffold_census.py`
  (975 lines, ~600 of them the generated per-file hash pin; sha256
  `030ece261404bb2627af22e34cf4d9f7dbc479fb843902ab623cbb3ad99d30c3`
  at delivery — recompute before trusting).

**Choice: Python checker, not a Rust census test.** A Rust test would have to
be declared in `mod.rs`/`lib.rs`, i.e. it would modify the self-containment
it pins, and it could not run until the full crate builds (sibling crates
absent from the mirror, per `BASELINE.md`). The checker is stdlib-only
Python 3, runs standalone against any copy of the directory in ~0.9 s, and
was verified copied alone to `/tmp` with an explicit directory argument
(exit 0). Default directory resolution assumes the staged layout
(`stage/...` → sibling `src/...`); pass `DIR` explicitly anywhere else.
`--json` emits a machine-readable receipt. Exit codes: 0 match,
1 drift, 2 cannot-run (missing/unreadable/unparseable input fails closed,
never skipped).

## Census (recomputed from the mirror, not copied from DUPLICATES.md)

| item | definitions | distinct bodies | group sizes |
|---|---:|---:|---|
| files on disk | 154 (153 controls + `mod.rs`), 23,818 lines | — | — |
| module decls in `mod.rs` | 154 (153 local + 1 external `../test_finite_routing.rs`) | — | — |
| `crate::` references | **0** in all 154 files | — | — |
| `ControlReceipt` (derive+body) | 47 | **1** | 47 |
| `Witness` struct | 52 | 26 | 23 + 5 + 24×1 |
| `witness()` fn | 55 | 52 | 3 pairs + 49×1 |
| `gcd`-family fns | 32 | 20 | 5+3+3+3+2+2+14×1 |
| `evaluate_*` fn | 60 | 60 exact / 23 abstracted | abstracted 29+6+5+20×1 |
| `Frac` struct / impl | 6 / 6 | 2 / 4 | 5+1 / 3+1+1+1 |
| `Rat` struct / impl | 7 / 7 | 6 / 7 | 2+1×5 / all distinct |
| `Rational` struct / impl | 3 / 3 | 1 / 3 | 3 / all distinct |

Body identity = whitespace-normalized source, derive attribute included for
structs, SHA-256 per file pinned in the checker. Literals are included in
the hash (masked only for brace matching, so `[Observation; 4]`-style
semicolons and braces in strings cannot truncate an item). The 47 receipt
files total 5,682 lines, matching DUPLICATES.md §2. `evaluate_*`
abstraction erases fn name and string/numeric literals: the 29-copy group
is the literal-`expected` template (31 lines), the 6-copy group takes
`expected` from `census()` with a `CENSUS_REFUSED` arm (42 lines), the
5-copy group from `declared_census()` via let-else (39 lines); the other
20 (7 receipt-file variants + 13 non-receipt `evaluate_*`) are singletons
under this abstraction. All 52 `Witness`-struct files define `witness()`;
3 further files define `witness()` with no `Witness` struct
(`wdp_appw_all_m_inertia.rs`, `wdp_chs_o01.rs`, `wdp_chs_o02.rs`).

### Corrections to DUPLICATES.md §2 (recomputed; §2 not edited by this slice)

1. **File count**: §2 says "155 files … 154 control files". On disk: 154
   files = 153 controls + `mod.rs`; 154 module declarations because
   `mod.rs` also declares the external `../test_finite_routing.rs`
   (146 lines; 23,818 + 146 = 23,964, §2's line total). So §2 counted the
   external module as a file in the tree.
2. **`Rat` is ×7, not ×2, and not one discipline** (table below). §2's
   "both `Rat` identical" holds only for the struct bodies of
   `wdp_appw_gaussian_limits.rs` / `wdp_o12_real_time.rs`, whose impls
   diverge (i128-widening arithmetic vs constructor+neg only).
3. **`Frac` is not uniformly i64**: 5× i64, 1× i128
   (`wdp_appw_uniform_volume.rs`), all unchecked at field width.
4. `gcd` ×32, `Witness` ×52/26 groups, `witness` ×55, `ControlReceipt`
   ×47 identical, `evaluate_*` template groups 29/6/5: **confirmed**.

## Rational divergence — the load-bearing finding

16 files, 3 names, at least 9 overflow disciplines. The checker pins each
file's classification from source markers separately from its body hash, so
regenerating hashes cannot silently bless a discipline change.

| file(s) | type | discipline |
|---|---|---|
| `wdp_21_16_wdp`, `wdp_joint_continuum`, `wdp_o12_theta_above_1_128`, `wdp_o12_xlm_comparison`, `wdp_o8_critical_scaling` | `Frac{i64,i64}`, `const fn` | **KNOWN DEFECT**: unchecked i64 cross-multiplication in add/sub/mul/div; `new` unchecked sign flip + `gcd as i64` cast |
| `wdp_appw_uniform_volume` | `Frac{i128,i128}`, `const fn` | same defect at i128 width |
| `wdp_chs_o02` | `Rat{n:i64,d:i64}` | **KNOWN DEFECT** (same class): unchecked i64 `add`; only `Ord` widens to i128 |
| `wdp_o12_real_time` | `Rat{i64,i64}` | constructor+`neg` only; unchecked `-num`/`-den`/`abs` |
| `wdp_appw_joint_spatial_reconstruction` | `Rat{i64,i64}` | constructor only; `checked_neg` on numerator, `-den` and gcd `abs()` unchecked |
| `wdp_appw_gaussian_limits` | `Rat{i64,i64}` | i128 intermediates, range-asserted narrowing (`from_parts`) |
| `plan_wdp_math_premises`, `wdp_appm_m4_remainder`, `wdp_o8_susceptibility` | `Rational{i64,i64}` | i128 intermediates, range-asserted narrowing; method sets differ |
| `wdp_repair_policy` | `Rat{i128,i128}` | `checked_*` arithmetic throughout |
| `wdp_appw_extinction_positivity` | `Rat{Nat,Nat}` | nonnegative limb bignum, free-fn arithmetic, results **unreduced** |
| `wdp_appw_all_m_inertia` | `Rat(BigRational)` | unbounded; narrowing only in `pair()` (`expect`) |

Defect scope, stated boundedly: the unchecked copies are a latent
API-level defect (public fields, public `const fn` ops), not a demonstrated
wrong control result — no current witness value is near overflow, and this
slice did not audit call-site magnitudes. Overflow behaviour: panic in
debug and in const evaluation; silent wrap in release unless the workspace
sets `overflow-checks` (the mirror `Cargo.toml` has no `[profile]` section;
a parent workspace profile is outside the mirror — fence). The checker
prints 7 `KNOWN-DEFECT` warnings (6 `Frac` + `wdp_chs_o02` `Rat`) and 3
`NOTE`s on every passing run. **Fixing any copy makes the checker fail**
(classification mismatch), by design: the fix is a reviewed re-pin with its
own boundary tests, not drift in either direction.

## Receipts

```
$ python3 stage/code/rust/wdp/tests/derivation_controls/scaffold_census.py
scaffold census: .../src/code/rust/wdp/tests/derivation_controls
  control_receipt: 47 definitions, 1 distinct bodies, largest group x47
  witness_struct: 52 definitions, 26 distinct bodies, largest group x23
  witness_fn: 55 definitions, 52 distinct bodies, largest group x2
  gcd_fn: 32 definitions, 20 distinct bodies, largest group x5
  frac_struct: 6 definitions, 2 distinct bodies, largest group x5
  frac_impl: 6 definitions, 4 distinct bodies, largest group x3
  rat_struct: 7 definitions, 6 distinct bodies, largest group x2
  rat_impl: 7 definitions, 7 distinct bodies, largest group x1
  rational_struct: 3 definitions, 1 distinct bodies, largest group x3
  rational_impl: 3 definitions, 3 distinct bodies, largest group x1
  evaluate_fn: 60 definitions, 60 distinct bodies, largest group x1
  evaluate_fn abstracted: 23 templates, groups [29, 6, 5] + 20 singletons
  KNOWN-DEFECT ×7, NOTE ×3   (full text in checker output)
PASS: scaffold census matches pin exactly (known-defect warnings above are pinned, not fixed)
# exit 0; --json exit 0; standalone copy in /tmp exit 0; missing dir exit 2
```

Mutation demonstration (copy tree to `/tmp`, mutate one thing, run checker
against the copy — all six rejected with exit 1):

| mutation | checker response |
|---|---|
| `ControlReceipt.invariant_tuple` i64→i128 in `ch19_o04.rs` | census (47, 2, [46,1]) ≠ pin + per-file hash mismatch |
| silent `Frac` fix (`checked_mul`) in `wdp_21_16_wdp.rs` | impl census + hash + explicit "reviewed re-pin, not silent drift" failure |
| prepend `use crate::types::AuthorityEffect;` to `plan_qp_1.rs` | self-containment failure naming the file |
| rename `Witness.carrier_val` in `plan_qp_1.rs` | struct census (52, 27, …) + struct and `witness()` hash mismatches |
| delete `plan_qp_1.rs` | inventory + module-decl + census + hash failures |
| alter `gcd` body in `wdp_appm_t1.rs` | gcd census (32, 21, …) + hash mismatch |

Not run: `cargo check/test` (crate cannot build in the mirror — missing
siblings, `BASELINE.md`); no Rust compiled by this slice, since no Rust was
changed. The checker is a text census: it proves byte-level scaffold
identity/divergence, not that any control's mathematics is correct.

## Shared-module design (proposal only — conditional, not staged)

**Recommendation: keep the census pin; do not merge yet.** The pin removes
the drift risk that consolidation would address, at zero evidence-hygiene
cost. Merge only if Jeremy decides control independence is not
load-bearing. If that decision is made, in this order, each step gated by
updating the census pin in the same change and re-running the controls:

1. **`scaffold.rs` beside the controls**, declared in `mod.rs` as
   `mod scaffold;`, consumed via `use super::scaffold::…`. It must stay
   inside `paper_derivation_controls` (private), not become a lib API.
   Alternative preserving single-file `rustc --test` compilability
   (`BASELINE.md`: 151 control files currently compile standalone — a real
   evidence property a `super::` import destroys): textual
   `include!("scaffold.rs")` per control. That keeps standalone builds and
   zero `crate::`, but a scaffold edit still silently changes every
   including control — it preserves the *build* property, not the
   *independence* property. Choose explicitly; do not drift into either.
2. **`ControlReceipt` + one evaluate function** covering all 40 templated
   copies: `evaluate_receipt(control_id, domain, candidate,
   allow_unrestricted_promotion, expected: Result<(i64,i64,i64),
   &'static str>)` where the `Err` arm carries the refusal reason
   (`CENSUS_REFUSED` vs mismatch-reason distinguishes the 6- and 5-copy
   variants). Per-file wrapper keeps the existing `evaluate_<control>`
   name/signature and computes `expected`. Removal: 376 receipt lines +
   1,346 templated evaluate lines, minus ~40 wrappers and one shared fn —
   roughly 1,300–1,500 lines. The 20 singleton `evaluate_*` stay local.
3. **One bounded rational** with the `Rational`/`gaussian_limits`
   discipline (i64 fields, i128 intermediates, range-asserted narrowing),
   `const fn` where `Frac` consumers require it (i128 widening is
   const-compatible; `checked_*` + `expect` is not uniformly so — verify
   per method). This step *changes overflow semantics* for the 7
   known-defect files: it is a behaviour change, needs boundary tests
   (add/mul overflow, `new(i64::MIN, -1)`, `neg(i64::MIN)`) demonstrating
   panic-instead-of-wrap, and should be its own reviewed change, separable
   from the mechanical dedupe. **Do not merge** the `BigRational` tuple
   `Rat`, the `Nat` `Rat`, or the checked-i128 `Rat` into it: different
   carriers (unbounded / nonnegative-unreduced / wider checked range),
   namesakes only. Rename-on-touch at most.
4. **`gcd` family**: scaffold provides `gcd_i64/u64/i128/u128` (the 22
   plain-signature copies); the 8 `Result`-returning copies keep per-control
   error types via `map_err` adapters at the call site; the 2 method
   `gcd(&self)` and the `Nat` gcd stay local. Note the copies disagree on
   `gcd(0,0)` (returns 1 vs 0) and sign handling — pin per-copy semantics
   with tests before unifying; a naive merge changes behaviour.
5. **`Witness`/`witness()`: leave alone.** 24 of 26 struct bodies are
   singletons; the payload *is* the control. Sharing the 23-copy struct
   saves ~200 lines and couples 23 carriers for no drift benefit the census
   pin doesn't already give.

### Risks

- **Evidence hygiene (the fence)**: today a scaffold edit cannot change a
  control, because there is no scaffold. After any merge, one edit changes
  up to 47 controls at once, and their in-file mutation-accounting lines
  (`killed=6, survived=0, …`) become stale claims about code that no
  longer exists in that form. The census pin is the mitigation either way;
  after a merge it should pin `scaffold.rs` itself.
- **Standalone-build loss** (above): `use super::` kills single-file
  `rustc --test` for every touched control; `include!` preserves it.
- **Semantic drift disguised as dedupe**: rational overflow, `gcd(0,0)`,
  derive sets (`Witness` derives vary: Clone/Copy/Debug orderings),
  `const fn` availability, public-field access patterns in tests
  (`use super::*` name collisions when scaffold names enter scope).
- **Pin-update burden**: any intentional scaffold change now requires
  editing headline assertions + generated hashes + classification in one
  reviewed change. That friction is the point, but it is real; a
  `--regenerate` mode was deliberately not provided.
- **Checker limits**: regex/brace extraction, not a Rust parser. It is
  exact for the pinned tree and fails closed on unbalanced input, but a
  future control using e.g. a macro-generated `ControlReceipt` would be
  invisible to it (count mismatch would still fire). Hash truncation to
  16 hex chars is a census pin, not a security boundary.

## Decisions owed (Jeremy's)

1. Is control self-containment load-bearing evidence hygiene, or
   incidental? (Gates everything above step 1.)
2. If merging: `use super::scaffold` vs `include!("scaffold.rs")` —
   i.e. is single-file standalone compilability a property to keep?
3. Fix the 7 unchecked-rational copies as a standalone reviewed change
   (with boundary tests + census re-pin), independent of consolidation?

## Fences

Mirror-only: upstream state beyond the pinned mirror not re-verified.
No control mathematics audited. Overflow-profile fence as stated above.
DUPLICATES.md corrections above are reported, not applied to that file.
