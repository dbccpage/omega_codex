# ATPU-C5: a buildable first physical kernel

Design proposal, 2026-11-13. This is a pin-level breadboard design, not a built or electrically measured device. [The schematic](atpu_c5_schematic.svg) and [netlist](atpu_c5_netlist.tsv) specify the same circuit. Its logic-level exhaustive check is recorded in [PROVENANCE.md](PROVENANCE.md).

**The selected equipment**

Use a **Raspberry Pi Pico 2, non-wireless, with headers**, four **Texas Instruments SN74HC86N** PDIP-14 XOR packages, two full-size solderless breadboards, and ordinary passive components. The Pico is a microcontroller; the laptop remains the development host. It fills the controller role an Arduino could serve, so the first build needs just this one controller.

The Pico 2 product page lists a starting price of $5, with the header version and reseller costs potentially higher. Rust support for RP2350 is documented by Raspberry Pi. [Product](https://www.raspberrypi.com/products/raspberry-pi-pico-2/), [Rust support](https://www.raspberrypi.com/news/rust-on-rp2350/).

The SN74HC86 contains four independent XOR gates and supports a 2–6 V supply; use the `N` through-hole package at 3.3 V. The chosen gate pin pairs are `(1,2)→3`, `(4,5)→6`, `(9,10)→8`, `(12,13)→11`; power is pin 14 and ground pin 7. [TI datasheet, pin configuration](https://www.ti.com/lit/ds/symlink/sn74hc86.pdf).

**What the gates compute**

Preserve the Codex vertex names `0,1,2,3` and edge order `01,13,32,20,03`. Inputs are five edge bits `h` and four proposed vertex labels `u`. All arithmetic is XOR over F₂:

\[
g_{ij}=u_i\oplus u_j,\qquad r_{ij}=h_{ij}\oplus g_{ij},
\]
\[
s_L=r_{01}\oplus r_{13}\oplus r_{03},\qquad
s_R=r_{32}\oplus r_{20}\oplus r_{03},\qquad
s_O=s_L\oplus s_R.
\]

Each vertex label occurs twice around a face, so the face outputs also equal `h01 xor h13 xor h03` and `h32 xor h20 xor h03`. They are invariant under changing the candidate vertex labels. The two triangles fill the square: both face defects vanish iff some vertex labelling fits (DER-342). The **supplied** candidate fits iff all five residual outputs are zero. These are different checks.

Fifteen of the sixteen gates are used. This is a small spatial datapath: wire propagation performs the XOR computation without a CPU executing those XOR instructions. It is fixed-function, combinational, and finite. It supplies neither general search nor a universal ATPU, and it is not new device physics.

**Connections**

Top-view PDIP numbering is from the notch: pin 1 is at upper left, counting down that side and then up the right. Put each IC across the breadboard's central gap. Use labels from the netlist rather than assuming a particular breadboard row numbering. Every repeated net label is one electrical connection.

| Package / gate | Input pin → net | Input pin → net | Output pin → net |
|---|---|---|---|
| U1 A | 1 → u0 | 2 → u1 | 3 → g01 |
| U1 B | 4 → u1 | 5 → u3 | 6 → g13 |
| U1 C | 9 → u3 | 10 → u2 | 8 → g32 |
| U1 D | 12 → u2 | 13 → u0 | 11 → g20 |
| U2 A | 1 → u0 | 2 → u3 | 3 → g03 |
| U2 B | 4 → h01 | 5 → g01 | 6 → r01 |
| U2 C | 9 → h13 | 10 → g13 | 8 → r13 |
| U2 D | 12 → h32 | 13 → g32 | 11 → r32 |
| U3 A | 1 → h20 | 2 → g20 | 3 → r20 |
| U3 B | 4 → h03 | 5 → g03 | 6 → r03 |
| U3 C | 9 → r01 | 10 → r13 | 8 → tL |
| U3 D | 12 → r32 | 13 → r20 | 11 → tR |
| U4 A | 1 → tL | 2 → r03 | 3 → sL |
| U4 B | 4 → tR | 5 → r03 | 6 → sR |
| U4 C | 9 → sL | 10 → sR | 8 → sO |
| U4 D, unused | 12 → GND | 13 → GND | 11 → unconnected |

| Pico GPIO / physical pin | Direction at Pico | Net |
|---|---|---|
| GP2 / 4 | Output | h01 |
| GP3 / 5 | Output | h13 |
| GP4 / 6 | Output | h32 |
| GP5 / 7 | Output | h20 |
| GP6 / 9 | Output | BENCH_H03, via J1 |
| GP7 / 10 | Output | u0 |
| GP8 / 11 | Output | u1 |
| GP9 / 12 | Output | u2 |
| GP10 / 14 | Output | u3 |
| GP11 / 15 | Input | r01 |
| GP12 / 16 | Input | r13 |
| GP13 / 17 | Input | r32 |
| GP14 / 19 | Input | r20 |
| GP15 / 20 | Input | r03 |
| GP16 / 21 | Input | sL |
| GP17 / 22 | Input | sR |
| GP18 / 24 | Input | sO |
| GP19 / 25 | Output | Optional status LED through 1 kΩ |
| 3V3 OUT / 36 | Power | +3V3 rail |
| GND / 38 | Power | GND rail |

Physical pin assignments were checked against the official [Pico 1/2 pinout](https://pip-assets.raspberrypi.com/categories/1005-raspberry-pi-pico-2/documents/RP-008301-DS-1-Pico-2-Pinout.pdf). GP numbers and physical pin numbers are deliberately both given.

Power every U1–U4 pin 14 from +3V3 and pin 7 from GND. Put one 100 nF ceramic capacitor directly between those pins at each package. Put a 10 µF electrolytic across the supply rails, positive leg at +3V3. Connect any split rail sections and both breadboards explicitly. Fit a 10 kΩ pulldown from each of the nine logical input nets (`h01,h13,h32,h20,h03,u0,u1,u2,u3`) to GND so startup inputs are defined. No inductor is needed for this digital circuit.

J1 is a three-pin header: pin 1 = BENCH_H03, pin 2 = h03, pin 3 = MANUAL_H03. A single jumper connects 1–2 in test mode or 2–3 in manual mode. An SPDT switch drives MANUAL_H03 from +3V3 or GND. Never fit both jumpers: that could connect a driven GPIO to a supply rail. Move J1 with power disconnected. The manual mode lets another person set the hidden chord independently of the laptop.

Use USB to power the Pico and its 3.3 V output for this small circuit. Do not use VBUS/5 V for the gates or signal wiring. Disconnect power before rewiring; check rail polarity and shorts with the multimeter. The optional LED is driven by GP19 after sampling, not hung on a logic output. This avoids adding LED load to the measured datapath. These are circuit-specific assembly requirements, not additional approval gates.

**Sampling and evidence**

Start with a deliberately slow test: firmware sets all nine outputs, waits 1 ms, samples the eight inputs, and returns the commanded input, measured output, sequence number, and transport checksum. The delay is an initial engineering margin, not a measured propagation bound. Configure GP11–GP18 as inputs before driving the board. Read/write GPIO masks together where supported. Test reset and reconnect behaviour.

A microcontroller sampling a combinational network can see transition glitches. Samples during an input change have no promised meaning. The logic analyser can diagnose settling at its own resolution; a low-cost analyser cannot establish nanosecond timing or accurate energy per operation. Any high-speed claim needs an appropriate timing instrument or a separately validated synchronous interface.

In manual hidden-chord mode, the solver receives only the public outer record and permitted-mask. A firmware observation service exposes a face reading only on a charged request. This is a **trusted software interface restriction**, not protection against malicious Pico firmware: the face signals remain physically connected. Proof that arbitrary hostile software cannot read them would require a different access-control design.

For every physical run retain firmware/source revision, board photograph/revision, wiring revision, input/output transcript, supply reading, sampling rule, and failures. A SHA digest binds a transcript; it does not authenticate what was soldered or prove a measurement happened. No physical measurements have been made in this proposal.

**Acceptance sequence**

1. Check power and ground, then one XOR gate with all four input combinations.
2. In bench mode test all `32 × 16 = 512` edge-word/vertex-label combinations against direct edge equations. This is a small exhaustive digital input test, not exhaustive electrical characterisation.
3. Test the two hidden-chord cases from the main proposal. The face read must select different permitted flips even though the reported minimum is one in both cases.
4. Ask the host checker to reject an altered edge, wrong mask, stale sequence, truncated reply, and fabricated certificate. Unplugging the board must give a transport stop, never a successful answer.
5. Solder a perfboard version only after the breadboard transcript agrees. Retest after soldering. Preserve the first evidence rather than replacing it.

Changing a vertex label is a gauge change and leaves face defects invariant. Flipping an edge changes the task's data; it must obey an explicit edit permission and be recorded as such. Neither operation alone establishes fidelity to an external fact.

**Budget: $300 total, starting with no equipment**

These are purchasing allowances, not a filled shopping cart or promises of availability. Only the Pico starting price and the FPGA listing below were directly checked. Fit the delivered basket to the cap before ordering.

| Item | Allowance USD |
|---|---:|
| Pico 2 with headers and USB data cable | 15 |
| 4 × SN74HC86N plus two spare chips | 12 |
| Two full-size breadboards and jumper wires | 22 |
| Resistors, ceramic/electrolytic capacitors, SPDT switch, headers, jumper, LED | 12 |
| Basic digital multimeter | 22 |
| Entry-level 3.3 V compatible USB logic analyser | 20 |
| Soldering iron kit, solder, stand, eye protection, cutters, perfboard | 45 |
| Basic USB voltage/current meter, coarse whole-board readings only | 12 |
| **Breadboard, basic measurement, and soldering subtotal** | **160** |
| Optional FPGA reserve | 80 |
| Shipping, tax, replacements, contingency | 60 |
| **Maximum planned basket** | **300** |

The core experiment uses the $160 subtotal; the remaining money need not be spent. A scope is not included. A coarse USB current meter cannot substantiate tiny per-gate energy savings, and its whole-system reading includes the controller. Defer precise energy claims if suitable equipment cannot be borrowed.

**The existing ATPU path**

`omega_atpu` is more advanced than a speculative block diagram. Its CPU implementation performs exact finite-field/rational rank and related boundary calculations with replayable certificates. Its hardware directory already contains a bounded rank-certificate checker, UART transport, testbenches, pin constraints, and an iCEBreaker build. It checks lower and upper rank bounds; it does not run Gaussian elimination on the FPGA.

The source records 1,080 RTL and post-synthesis vector agreements and 13 killed mutants, and explicitly says there has been no real-board run. Those are historical source reports, not tests rerun here. The CUDA backend is labelled compile-checked and physically unmeasured. Do not promote either to a current performance result.

The current manufacturer listing is **iCEBreaker V1.1b, $79.95, out of stock** at inspection. The legacy constraints name an older board revision; verify pin compatibility before using a later board. This makes FPGA delivery conditional, not a one-week dependency. [Manufacturer listing](https://1bitsquared.com/products/icebreaker).

Before that backend is adopted, provide a Rust serial host adapter: the legacy host script is Python, which is outside this repository's implementation policy. Leave the existing HDL and historical logs in their source repository. Any new HDL work needs its own agreed ownership and validation slice.

**Why this does not yet rival NVIDIA**

Turing computability, von Neumann organisation, and cellular/spatial computation address different questions. DER-187 explicitly connects a supplied Turing model and word rewriting. Calling difference more primitive does not give an algorithm extra information, abolish memory or communication, or bypass that result.

For scale, NVIDIA documents a B200 configuration with 180 GB of HBM3e and up to 8 TB/s memory bandwidth. That is a named existing comparator, not a claim about the fastest current NVIDIA device. [NVIDIA platform components](https://docs.nvidia.com/enterprise-reference-architectures/hgx-ai-factory-h100-h200-b200/latest/components.html). This breadboard has 15 used XOR gates, no bulk matrix memory, and a microcontroller interface. It cannot compete on dense neural training/inference or broad throughput.

The legacy FPGA's UART is 115,200 baud, 8N1. Its largest declared request is `827 × 4 + 8 = 3,316` bytes, costing about **288 ms of serial transmission alone**. Even an instantaneous checker cannot remove that transport. Counting only arithmetic clocks would conceal the main bottleneck.

A defensible competitive target is narrower: continuously arriving local constraints or small certificates near their data, where a spatial kernel avoids host transfers or repeated setup. Measure end-to-end latency, throughput, delivered cost, and eventually energy at equal correctness. Compare a packed-bit Rust implementation and a conventional FPGA implementation of the same operation; a deliberately slow scalar program is not a meaningful baseline. If there is no suitable GPU available, label GPU advantage untested.

**A proposal worth showing device researchers**

The plausible research direction is a **reconfigurable local constraint fabric whose compiler carries the question, admissible transformations, and checkable obstruction/repair evidence into placement**. Its hypothesis is that preserving locality and updating only affected checks can save communication and recomputation. This is an architectural hypothesis, not a new electronic component.

There is relevant prior work unusually close to the user's contacts: Gershenfeld's [asynchronous logic automata](https://fab.cba.mit.edu/classes/862.22/notes/computation/Gershenfeld-2011.pdf) already links spatial programs, local state transport, and hardware. MIT Lincoln Laboratory also reports a four-node low-cost LC [oscillator Ising machine](https://www.ll.mit.edu/r-d/publications/analog-coupled-oscillator-based-weighted-ising-machine). An oscillator network is therefore not automatically an unprecedented invention.

An analog proposer could later suggest repairs while the digital ATPU checks them. It still needs a specified dynamical equation, component tolerances, encoding/decoding, stability/noise analysis, calibration cost, and a distribution of successful and failed trials. A ring oscillator settling into a state does not certify global optimality or truth. No novel component is justified by the inspected sources today.

The useful external review package is a one-page hypothesis, the pinned finite contract, the wired result, failure data, comparison baselines, and a precise question: **can an asynchronous/local implementation reduce the measured cost of this certified workload after including setup, observation, and checking?** The user can carry that package to their brother; no contact has been made.
