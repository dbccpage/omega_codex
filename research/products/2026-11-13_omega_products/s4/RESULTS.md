# S4 software verification results

**Software and firmware are ready for review; physical acceptance is pending.**
The implementation revision is `2582f905610963b49b5b377adfa6905de4a457df`,
based on S3 `3a876b9ec4842614933755db68495a88b5dbe8f2`. This subsequent evidence
commit adds the report. No board was flashed, connected, measured or ordered.
The PR is stacked on S3 rather than merging it.

## Performed checks

| Check | Actual result |
|---|---|
| Offline Rust workspace | **3,524 passed, 0 failed, 11 ignored**; 405.49 s |
| Full pinned Lean 4.33.0 build | **397 jobs passed** |
| AutoP S1 gate, including Lean | 15 passed |
| AutoP S2 gate | 25 passed, one Lean integration test ignored here and enabled by S3 |
| AutoP S3 gate | 3 passed, including real Lean execution, theorem/source audit and mutations |
| S4 gate, including Lean | **12 passed**, no ignored tests |
| Fresh Arm firmware release build | Passed with locked dependencies offline; 98.62 s |
| Fresh scoped circuit build | 7 jobs passed; independent build directory |
| Fresh circuit execution | All 512 output rows equal the audited Rust/TSV/Lean census |
| Existing C5 Rust/Lean comparisons | 10 passed |
| Live environment axiom census | 14 passed with OMEGA_TEST_AXIOM_CENSUS=1 |
| Existing C5 receipts | EditableChordSquare, HiddenChordSquare and PricedHiddenChordSquare verified |
| Required Fisher test compilation | Both named test targets compiled |
| Rust workspace build, formatting, diff checks | Passed |
| UF2 conversion and file inspection | Passed; picotool recognizes RP2350 Arm image metadata |

Exact commands, wall times, exit codes, log hashes and ignored-test names are
in [results.json](results.json). These are local checks, not a hosted CI claim.
Cargo test totals include default-environment opt-in functions that return
early. The separately enabled checks above identify the actual Lean execution;
other optional legacy mutation suites were not run.

The workspace run preceded the final fix confined to S4's ignored Lean audit
test. The complete S4 gate then recompiled and ran that final source, both
when recording the new receipt and with recording disabled. Production host,
protocol, firmware and Lean theorem sources were unchanged by that fix.

## What the S4 checks established

- Two synthetic 512-input sweeps agree with both the actual TSV evaluator and
  the independent endpoint oracle. Each sweep has **16 zero-residual pairs**
  and **128 flat-face pairs**. These are different predicates.
- The two synthetic manual cases go through AutoP preparation, budget checks,
  device protocol, serialization/reparse and live-ledger verification. Hidden
  chord 0 produces mask 4; hidden chord 1 produces mask 1. Both charge one
  left-face observation, reserve one permitted edit and use three GPIO samples.
- Sixteen reply-fault variants produce no accepted reading or automatic retry.
  Seven board/source/input/invocation mutations are refused before observation.
  Altering and resealing a reading cannot transplant it into the live ledger.
- The framing checks reject all 1,024 single-bit corruptions of a 128-byte
  frame, invalid lengths/padding/versions, and check all 127 fragmentation
  split positions. Partial frames have a deadline from their first byte.
  Mode, replay, instability, offer and reset controls are exercised.
- A forced arbitrary GPIO word is preserved as measured data and causes bench
  mismatches. It is not replaced by calculated expected output. These are
  tests of the shared state machine and host using fake I/O; actual RP2350
  GPIO and USB execution still require the board.
- Three concrete wiring mutations have independent finite counterexamples and
  fail the generated Lean netlist equality at its intended obligation.

Seven authored circuit theorems plus the generated TSV equality pass.
Five authored theorems use no axioms; one uses only `propext`; one uses
`propext` and `Quot.sound`. The generated equality uses none.
[THEOREMS.md](THEOREMS.md) prints the exact checked statements and dependencies;
[circuit_lean_receipt.json](circuit_lean_receipt.json) binds their source closure.

The theorems establish the residual/face equations, independence from supplied
vertex labels, the supplied-label fitting criterion, and the separate
existence-of-some-labels criterion. They do not prove the firmware binary,
electrical thresholds, honest hardware, measurement provenance or performance.
S3's 49-theorem audit is rerun against a new
[S4 regression receipt](s3_regression_lean_receipt.json); the original S3
receipt and all earlier circuit/derivation evidence remain unchanged.

## Firmware package

The [UF2](firmware/atpu-c5.uf2) is **69,632 bytes**.
Its SHA-256 is
`d14c8d7ac9e363da45e5931ffcefe1d1ec2ad16f8931de6748e30f6791e27a23`.
The [artifact manifest](firmware/manifest.json) records the 66,048-byte ELF
hash, UF2 hash, dependency/source hashes, exact Rust compiler, build flags,
picotool 2.3.1 archive hash and conversion command. The source/build fingerprint
was independently recomputed from its inputs and equals the compiled identity.

Picotool recognizes the UF2 family as `rp2350-arm-s`, with an image-definition
block at 0x10000110 and extra security disabled. This is file inspection,
not firmware execution, device authentication or secure-boot provisioning.
The build reports a transitive future-compatibility warning for
proc-macro-error2 2.0.1; the recorded Rust 1.99.0 build succeeds.

## Corrections and preserved limitations

The first normal S4 receipt comparison failed because the generated theorem
record included an unused-variable warning containing its temporary path.
Explicit audit markers now extract only the checked declaration; both new
receipt recording and a separate no-record run pass. That failed attempt is
retained in the local logs and the results manifest.

The firmware's initial API/linker integration was corrected against the pinned
HAL: the timer uses its actual ticks API, and the Arm linker ran with the
needed local process permission. No image was flashed. A prior cache inspection
used a different directory from the active Cargo home; its absence claim is
not used as setup evidence.

Successful logical observations report three samples. Failed or timed-out
attempts may have unknown sample counts; no accepted evidence or automatic
retry is issued. The protocol cannot detect an honest-looking but false
stable reading without independent physical ground truth. The manual switch
is not latched, and the board/firmware/host remain trusted infrastructure.

## Parts and next physical work

The [parts specification](PARTS.md) totals **$220 planned** against a **$300
hard cap**, including tools, shipping/tax allowance and contingency. It selects
one non-wireless Pico 2 with headers, four TI SN74HC86N packages plus two
spares, two breadboards, passives, a manual switch/jumper and basic instruments.
It is an allowance plan, not a delivered quotation.

The [assembly guide](ASSEMBLY.md) provides one-gate bring-up, the 1,024-trial
bench command, twenty fresh manual trial bindings and separate failure tests.
All physical obligations remain pending: photos/part revision, measured supply,
actual raw GPIO/USB records, operator ground truth, unplug/reset diagnostics
and any later soldered retest. No GPU, energy, timing or new-device-physics
advantage is claimed by this software delivery.

Command durations above are measured tool execution times and can overlap;
they are not human time sheets. No human assembly/testing occurred in this
delivery. Review these results and parts before starting physical testing.
