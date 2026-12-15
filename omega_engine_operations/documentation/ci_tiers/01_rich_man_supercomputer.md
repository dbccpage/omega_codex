# Tier 1: the rich man's version, a 1996 supercomputer

AuthorityEffect: None. Design note; prices are rough orientation, not quotes. This is a research-computing vision, outside the production roadmap ([Production Minimum](00_production_minimum.md)). The times below are design targets, not measured or guaranteed; they need their own performance review.

## The idea

In 1996 a serious lab did not rent compute. It owned a machine room: ASCI Red at Sandia, one building, one owner, the first teraflop. This tier does the same. Anomalon owns its build farm, its GPU racks and its signing hardware. Nothing waits in a queue. Every push to every branch gets every lane, and the heavy research runs never stop.

## Hardware

| Pool | What | Rough size | Job |
|---|---|---|---|
| CPU build farm | AMD EPYC class, 1–2 TB RAM per node, local NVMe | ~2,000 cores | Rust, Python, Lean, web; L0–L3 for every push |
| Remote cache and execution | NVMe cache cluster, content-addressed (Bazel-style remote execution, sccache backend) | ~500 TB | no crate, `.olean` or wheel is ever built twice |
| GPU racks | NVIDIA HGX-class nodes, 8 GPUs each | 16 nodes, 128 GPUs | local model inference, exact integer search kernels |
| Perf lab | identical machines, fixed BIOS, frequency pinned, turbo off, isolated cores | 8 machines per SKU, 3 SKUs (x86 server, Arm server, Windows desktop) | L4 benchmarks, nothing else |
| Windows and macOS fleet | bare-metal Windows hosts, Mac minis | 32 + 8 | Windows parity on every push, not weekly |
| Signing | HSMs in a locked cage; release key held by the author | 2 (primary, standby) | sign receipts and releases |
| Network | 400 Gb fabric between farm and cache | one room | |

Rough cost: about $10M+ up front (GPU racks dominate), ~1 MW of power, and ~$2M a year in power, cooling, space and four infrastructure engineers.

## How the lanes run

| Lane | Here |
|---|---|
| L0 fast | on the developer's machine through remote execution: seconds, because the cache already has nearly everything |
| L1 PR | full impacted closure, all platforms in parallel; target under 5 minutes |
| L2 main | the whole estate on every push to every branch, not just main; target under 15 minutes |
| L3 nightly | becomes continuous: native integration against a real Postgres primary and replica pair, Redis Cluster with failover drills, Docker and container-escape tests, Windows parity, the full Lean estate with Mathlib (it builds here), mutation testing of every crate |
| L4 perf | every merge benchmarked on all three SKUs; trends recorded as evidence, regressions open an issue, never fail a build |
| L5 research | never stops; see below |

## What the GPUs are for, and the line they cannot cross

GPUs are built for float arithmetic, though they do integer work too. The no-floats rule still holds, so GPU work splits into two kinds.

1. **Exact integer kernels.** Searches that can be phrased in integers mod primes: MUB6 candidate sweeps, finite cochain campaigns, exhaustive enumeration over declared finite spaces. Each prime runs on its own GPU and the residues are recombined with the Chinese remainder theorem on CPU. Running mod primes is not by itself evidence of an exact result. Two more things are needed:
   - **A reconstruction bound, proved in advance.** A bound B on the absolute value of the true integer (for example Hadamard's bound for a determinant), and primes whose product exceeds 2B. Without it, CRT returns a residue, not the integer. For a rational result, rational reconstruction needs the matching bound on numerator and denominator.
   - **Independent verification.** The existing exact certifiers (`Qi`, `Mat4Qi`, `GaussRat`) check the reconstructed value against the exact statement on CPU, without trusting the GPU or the CRT step. The GPU proposes; the CPU certifier compares.

   These kernels need a separate mathematical review before any result is cited.
2. **Model inference.** Open-weight models served locally run the Woland retinue (Begemot, Koroviev, Margarita) and Lean premise selection with no per-token bill, so bouts can run around the clock. Inference is float. It sits inside a sealed f64 contract the author holds, and its output carries AuthorityEffect None: a proposal a test or a proof must still accept.

Nothing a GPU computes is a receipt by itself.

## Evidence and authority

- Every lane writes a receipt signed by the HSM: command, tool version, exit status, scope, commit SHA, host class `on-prem`.
- Hermetic builds: the farm has no internet; toolchains and crates come from an internal mirror pinned by hash. Two independent machines rebuild each release and must match byte for byte.
- The farm never merges and never releases. Merge stays with the author; the release key is in the cage.

## What this buys over tier 2

Zero queueing, Mathlib in CI, Windows parity on every push, continuous mutation testing, and research compute with no marginal cost. The price is owning hardware: depreciation, failures and staff.
