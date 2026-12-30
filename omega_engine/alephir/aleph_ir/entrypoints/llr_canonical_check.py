"""Compare free-standing Lean certificates to a last-position oracle."""

import itertools
import json

if __package__:
    from ..infrastructure.llr_differential import HERE, lean
    from ..domain.llr_oracle import canonical, decode
else:
    from ..infrastructure.llr_differential import HERE, lean
    from ..domain.llr_oracle import canonical, decode

DRIVER = """
import Aleph.«0.8.1.0.5.LastLiteralCanonical»
import Lean.Data.Json
open Aleph.FiniteReport.IR

-- Context, schema and normalizer version are consumer-supplied terms.
abbrev Context := Nat × Nat × Nat
def receipt : BoundLLR Context := ⟨(2, 3, 4), [5, 4, 5], normalizeColumn [7, 7, 7]⟩
def rows : Rows := [(5, 7), (4, 7), (5, 7)]
example : boundLLRCheck (2, 3, 4) rows receipt = true := by decide
example : boundLLRCheck (1, 3, 4) rows receipt = false := by decide
example : boundLLRCheck (2, 1, 4) rows receipt = false := by decide
example : boundLLRCheck (2, 3, 1) rows receipt = false := by decide
example : boundLLRCheck (2, 3, 4) [(5, 8), (4, 7), (5, 8)] receipt = false := by decide
example : boundLLRCheck (2, 3, 4) [(4, 7), (5, 7), (5, 7)] receipt = false := by decide
example : boundLLRCheck (2, 3, 4) [(5, 7), (4, 7)] receipt = false := by decide
example : boundLLRCheck (2, 3, 4) [(5, 7), (4, 7), (4, 7)] receipt = false := by decide
-- A selector that discards an invalid intermediate index can spuriously succeed.
example : (restrictColumn [7] [99, 0] >>= fun c => restrictCert c [1]) = none := by decide
example : (selectOccs [99, 0] [1] >>= restrictColumn [7]) = some (normalizeColumn [7]) := by decide

structure Input where
  word : List Nat
  dict : List Nat
  deriving Lean.FromJson

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let r : Input ← IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson?)
    let c : LLR := ⟨r.word, r.dict⟩
    let values := decode c.word c.dict
    let renormalized := values.map normalizeColumn
    IO.println (Lean.Json.mkObj [
      ("values", Lean.toJson values),
      ("structural", Lean.toJson (structuralCheck c)),
      ("fixed", Lean.toJson (renormalized == some c))]).compress
"""


def lists(bound, max_len):
    for length in range(max_len + 1):
        for items in itertools.product(range(bound), repeat=length):
            yield list(items)


def conditions(word, dictionary):
    # Rank labels by their final position independently of the Lean suffix scan.
    final = {label: pos for pos, label in enumerate(word)}
    return {
        "bounds": all(i < len(dictionary) for i in word),
        "distinct": len(set(dictionary)) == len(dictionary),
        "coverage": set(range(len(dictionary))) <= final.keys(),
        "order": sorted(final, key=final.get) == sorted(final),
    }


def main():
    cases = [(w, d) for w in lists(4, 4) for d in lists(3, 3)]
    inputs = (json.dumps({"word": w, "dict": d}) for w, d in cases)
    actual = lean(DRIVER, stdin="\n".join(inputs) + "\n").splitlines()
    witnesses = {}
    accepted = 0
    for (word, dictionary), line in zip(cases, actual, strict=True):
        values = decode(word, dictionary)
        fixed = values is not None and canonical(values) == (word, dictionary)
        failed = [k for k, ok in conditions(word, dictionary).items() if not ok]
        expected = {"values": values, "structural": not failed, "fixed": fixed}
        if fixed != (not failed) or json.loads(line) != expected:
            raise ValueError((word, dictionary, expected, line))
        accepted += fixed
        if len(failed) == 1:
            rank = (len(word) + len(dictionary), word, dictionary)
            key = failed[0]
            if key not in witnesses or rank < witnesses[key]:
                witnesses[key] = rank
    smallest = {k: {"word": w, "dict": d} for k, (_, w, d) in witnesses.items()}
    if smallest != json.loads((HERE / "canonical_counterexamples.json").read_text()):
        raise ValueError(smallest)
    print(f"{len(cases)} certificates, {accepted} canonical, four minimal weakenings verified")


if __name__ == "__main__":
    from aleph_ir.infrastructure.memory_cap import run_capped

    raise SystemExit(run_capped(main, keep_rc=False))
