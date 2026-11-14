# Physical assembly and acceptance handoff

**Prepared instructions, not performed measurements.** Start with the
[buy-first and first-session plan](PHYSICAL_TEST_PLAN.md). Keep each
failed run, photograph and measurement; do not overwrite an earlier record.

## Assembly stages

1. With USB disconnected, inspect the exact Pico 2 and SN74HC86N part markings.
   Photograph them and the planned board. Use the [original schematic](../atpu_c5_schematic.svg)
   and [pin-level table](../HARDWARE.md). Fit the ICs across the breadboard
   centre gap, checking notch orientation and actual pin numbers.
2. Establish +3V3 and GND rails, join split sections/both boards, and check
   continuity while unpowered. Pico physical pin 36 is 3V3 OUT, pin 38 GND.
   Do not use VBUS. Connect U1–U4 pin 14 to +3V3 and pin 7 to GND. Fit a
   100 nF capacitor at each package, plus 10 µF across the rails with correct
   polarity. Record the eventual measured supply voltage.
3. Bring up **one XOR gate before the full network**. With its inputs isolated
   from Pico GPIO, tie U1 pins 1/2 through jumper wires to GND or +3V3. Tie
   every other unused input on installed packages to a defined level. Power
   and measure U1 pin 3 for 00,01,10,11: expected low,high,high,low. Disconnect
   USB before changing wiring; never tie an enabled GPIO/output to a rail.
   Record voltages and the truth table. These are meter checks, not USB
   firmware measurements. Remove the temporary input ties when unpowered.
4. Wire all 15 active gates exactly by the original TSV net names. Ground U4
   pins 12/13 and leave pin 11 unconnected. Connect the eight sampled outputs
   to GP11–GP18 in the declared order. Fit 10 kΩ pulldowns on the nine input
   nets. Connect GP2–GP5 and GP7–GP10. Leave optional GP19/LED unconnected.
5. J1 pin 1 is GP6 (BENCH_H03), pin 2 h03, pin 3 MANUAL_H03. The switch
   connects MANUAL_H03 to GND or +3V3. Use exactly one shunt: 1–2 for bench,
   2–3 for manual. Change J1 with USB disconnected. Never bridge all three
   pins or connect the switch and an enabled GP6 driver together.

The [official pinout](https://pip-assets.raspberrypi.com/categories/1005-raspberry-pi-pico-2/documents/RP-008301-DS-1-Pico-2-Pinout.pdf)
and [TI datasheet](https://www.ti.com/lit/ds/symlink/sn74hc86.pdf) are the
electrical references. GPIO numbers and physical header numbers differ.

## Firmware and first full bench run

Use only the corrected [UF2](firmware/review/atpu-c5.uf2),
[identity](firmware/review/firmware-identity.json) and [manifest](firmware/review/manifest.json)
together. Once flashing is agreed, use Pico BOOTSEL drag-and-drop for this UF2;
do not run OTP or secure-boot provisioning. Identify the resulting COM port
in Windows Device Manager. The development USB ID is 16c0:27dd and the product
label is "C5 S4 experimental serial"; this is identification, not authentication.

With J1 in bench position and the entire circuit checked, the following
command will perform the later experiment. Replace COM7 with the observed
port and choose a new output path in an existing folder:

```powershell
$identity = 'research/products/2026-11-13_omega_products/s4/firmware/review/firmware-identity.json'
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p omega_atpu_c5 --bin atpu-c5 -- bench COM7 $identity .lake/s4/physical-bench-001.json
```

One invocation performs 512 canonical trials and 512 in a deterministic
shuffled order (the exact order is saved), three samples per trial after
settling. Acceptance requires all 1,024 trials with zero mismatches or
instability, 16 all-zero-residual inputs and 128 flat-face inputs **per sweep**.
These counts refer to 512 pairs of edge/label words, not 512 distinct circuits.
A return code of zero and `bench_corpus_agrees` are necessary, not the full
physical acceptance record.

Any timeout, unstable reply, mismatch or disconnect retains the run as failed.
Do not reset the result to success by discarding failed trials. Investigate,
record a wiring/firmware revision if changed, and start a fresh full run.

## Manual hidden-chord trials

Disconnect USB, put J1 in manual position, and set the switch. Keep it fixed
until the run has closed. Firmware keeps GP6 high impedance, labels zero,
and only returns the requested offered instrument. Public data is outer 8,
editable mask 5, chord/left/right prices 3/1/2, and budget 2. The existing
fixture additionally offers outer parity for zero cost; that bit does not
separate the two cases and does not alter the expected left-face selection.

Use the same AutoP source and problem fields in all trials. The following
prepares a fresh version and request ID without putting the switch value
into solver input. Run it **one trial at a time**, after the operator has set
the next switch value and completed the physical record:

```powershell
$trial = 1 # increment independently of switch value; use 1 through 20
$folder = '.lake/s4'
$inputPath = "$folder/manual-$trial-input.json"
$specPath = "$folder/manual-$trial-spec.json"
$outputPath = "$folder/manual-$trial-run.json"
if ((Test-Path $inputPath) -or (Test-Path $specPath) -or (Test-Path $outputPath)) { throw 'Choose a fresh trial number; retain earlier files.' }
$public = Get-Content code/rust/autop_s2/examples/board.json -Raw | ConvertFrom-Json
$public.b.version = 1000 + $trial
$public | ConvertTo-Json -Depth 8 -Compress | Set-Content -Encoding utf8NoBOM $inputPath
$source = 'code/rust/autop_s2/examples/resolve.autop'
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p omega_atpu_c5 --bin atpu-c5 -- spec $source resolve $inputPath (1000 + $trial) 1000000 $specPath
if ($LASTEXITCODE -ne 0) { throw 'Preparation failed; do not run the device.' }
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p omega_atpu_c5 --bin atpu-c5 -- manual COM7 $identity $source resolve $inputPath $specPath $outputPath
```

Choose and record a mixed order containing ten switch-0 and ten switch-1
trials. Keep operator ground truth in a separate physical worksheet, outside
AutoP input. Allocate versions/request IDs by trial number, not hidden value.
The host independently generates a fresh session token.

| Actual switch | Expected face pair | Expected minimum repair |
|---|---|---|
| 0 | (0,1) | Flip 32; mask 4 |
| 1 | (1,0) | Flip 01; mask 1 |

Each successful trial must charge one left-face read and propose one
permitted edit. The result is a plan; no edit is applied to the circuit.
The host serializes/reparses and checks the receipt against its live ledger
before closing. A later `replay OUTPUT_JSON` checks recorded frames only
and reports `RecordedReplay`, with `live_authority=false`.

## Remaining physical obligations

Record board/part revision, photographs, wiring revision, actual rail voltage,
image/source hashes, operator truth, trial identity, raw output files and all
failures. Count actual completed samples separately from charged logical reads.
Unstable/timeout attempts may have an unknown sample count.

After a successful bench run, separately record controlled reset/unplug
failures and a safely disconnected-input diagnostic. Never short outputs or
move J1 while powered. Software fault injection does not substitute for these
experiments. A stable stuck signal can fool the manual logical checker;
the independent bench/ground-truth checks are essential.

Optional perfboard soldering follows breadboard acceptance and requires the
same complete retest. Physical acceptance is pending until these observations
exist; neither firmware compilation nor saved simulated transcripts fill it.
