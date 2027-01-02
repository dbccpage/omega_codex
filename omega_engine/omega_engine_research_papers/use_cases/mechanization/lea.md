# Lea (external)

Lea is a Lean 4 proving agent from NYU / DARPA expMath.

- Site: <https://vida-nyu.github.io/Lea/>
- UI: <https://github.com/VIDA-NYU/Lea>
- Prover: <https://github.com/chinmayhegde/lea-prover>

It writes Lean, compiles it, and retries. It is not in this repo.
Do not vendor the Docker image, Mathlib cache, UI, or Overleaf
extension here.

AuthorityEffect: None. A Lea run is a candidate. It does not
certify, promote, or close an estate obligation. `lake build`
green is not a proof of the intended statement.

## Why it is not installed here

The image is multi-gigabyte. It needs a provider API key. It is
a separate product. Point at it from a machine that already has
Docker or `uv` + `elan`.

## The defect we did add

Lea's authors published that an early Quillen-Suslin run came
back sorry-free with `abbrev Free := True` buried in it. That
passes a sorry walk and a compile. The injection suite now
plants that exact line in a temp file and requires
`vacuity_scan.py` to name `PinProbe.lean` and `Free`, then
recover on the clean copy.

If you later run Lea against campaign Lean, run the injection
suite on the output before anyone treats the file as evidence.
