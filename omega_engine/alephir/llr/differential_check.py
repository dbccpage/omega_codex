"""Execute Lean checks against an independent Python oracle and checker mutations."""

from __future__ import annotations

from itertools import product
import json
from pathlib import Path
from random import Random
import re
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from .reference_sweep import canonical, conflicting
else:
    from reference_sweep import canonical, conflicting

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
IMPORT = "import Aleph.«0.8.1.0.4.LastLiteralReportReadout»"
CHECKER = ROOT / "fm/lean/Aleph/0.8.1.0.2.LastLiteralReport.lean"

MUTATIONS = {
    "omitConsistency": "decide (cert = llrOfRows rows)",
    "omitCanonicality": "consistent rows",
    "wordOnly": "consistent rows && decide (cert.word = (llrOfRows rows).word)",
    "dictOnly": "consistent rows && decide (cert.dict = (llrOfRows rows).dict)",
    "orInsteadOfAnd": "consistent rows || decide (cert = llrOfRows rows)",
    "invertConsistency": "!consistent rows && decide (cert = llrOfRows rows)",
    "invertCanonicality": "consistent rows && !decide (cert = llrOfRows rows)",
}

DRIVER = """
structure TestCase where
  rows : Rows
  word : List Nat
  dict : List Nat
  deriving Lean.FromJson

-- Binding keeps source order and multiplicity even when the payload is constant.
def bound : BoundLLR Nat := ⟨17, [4, 5, 4], ⟨[0, 0, 0], [7]⟩⟩
example : boundLLRCheck 17 [(4, 7), (5, 7), (4, 7)] bound = true := by decide
example : boundLLRCheck 18 [(4, 7), (5, 7), (4, 7)] bound = false := by decide
example : boundLLRCheck 17 [(5, 7), (4, 7), (4, 7)] bound = false := by decide
example : boundLLRCheck 17 [(4, 7), (5, 7), (5, 7)] bound = false := by decide
example : boundLLRCheck 17 [(4, 7), (5, 7), (4, 9)] bound = false := by decide

example : (restrictColumn [7, 9] [1, 0, 1] >>= fun c => restrictCert c [2, 0, 1]) =
    restrictColumn [7, 9] [1, 1, 0] := by decide
example : (restrictColumn [7, 9] [2] >>= fun c => restrictCert c []) = none := by decide
example : (restrictColumn [7, 9] [0] >>= fun c => restrictCert c [1]) = none := by decide

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let test : TestCase ←
      IO.ofExcept (Lean.Json.parse line >>= Lean.fromJson?)
    let cert : LLR := ⟨test.word, test.dict⟩
    let actual := llrOfRows test.rows
    IO.println (Lean.Json.mkObj [
      ("word", Lean.toJson actual.word),
      ("dict", Lean.toJson actual.dict),
      ("accepted", Lean.toJson (llrCheck test.rows cert)),
      ("mutants", Lean.toJson [MUTATION_RESULTS])]).compress
"""


def lean(source, *, stdin=None):
    with TemporaryDirectory(prefix="aleph-llr-") as directory:
        path = Path(directory) / "Audit.lean"
        path.write_text(source, encoding="utf-8")
        command = ["lake", "env", "lean"]
        if stdin is not None:
            command.append("--run")
        result = subprocess.run(
            [*command, str(path)], cwd=ROOT, input=stdin,
            capture_output=True, text=True,
        )
        if result.returncode:
            raise RuntimeError(result.stdout + result.stderr)
        return result.stdout


def driver_source():
    # Tie each executable mutation to the implementation under test.
    checker = "consistent rows && decide (cert = llrOfRows rows)"
    expected = f"def llrCheck (rows : Rows) (cert : LLR) : Bool :=\n  {checker}\n"
    if expected not in CHECKER.read_text(encoding="utf-8"):
        raise RuntimeError("llrCheck changed. Review the mutation operators.")
    declarations = "\n".join(
        f"def {name} (rows : Rows) ({'cert' if 'cert' in body else '_cert'} : LLR) : Bool := {body}"
        for name, body in MUTATIONS.items()
    )
    results = ", ".join(f"{name} test.rows cert" for name in MUTATIONS)
    return (
        f"{IMPORT}\nimport Lean.Data.Json\nopen Aleph.FiniteReport.IR\n"
        f"{declarations}\n{DRIVER.replace('MUTATION_RESULTS', results)}"
    )


def stress_cases():
    rng = Random(1254)
    for length in (8, 16, 32, 64, 128):
        offset = 10**25
        for trial in range(8):
            values = [offset + rng.randrange(length) for _ in range(length)]
            unique = [(offset + i, value) for i, value in enumerate(values)]
            repeated = [
                (offset + i % (length // 2), values[i % (length // 2)])
                for i in range(length)
            ]
            rng.shuffle(repeated)
            yield unique
            yield repeated
            # At least one other occurrence still carries its original value.
            source, value = repeated[trial]
            yield repeated[:trial] + [(source, value + length)] + repeated[trial + 1:]


def audit_cases():
    alphabet = tuple(product(range(3), repeat=2))
    for length in range(5):
        for rows in product(alphabet, repeat=length):
            yield "exhaustive", rows, None
    for rows in stress_cases():
        yield "stress", rows, None

    rows = [(0, 7), (1, 9), (2, 7)]
    for word, dictionary in (
        ([0, 1, 0], [7, 9]),
        ([1, 0, 1], [7, 9]),
        ([1, 0, 1], [9, 7, 42]),
        ([2, 0, 2], [9, 42, 7]),
        ([2, 0, 2], [9, 7]),
        ([1, 0], [9, 7]),
        ([1, 0, 1, 0], [9, 7]),
    ):
        yield "adversarial", rows, (word, dictionary)


def differential():
    inputs = []
    expected = []
    counts = {"exhaustive": 0, "stress": 0, "adversarial": 0}
    for kind, rows, candidate in audit_cases():
        first = {}
        for source, value in rows:
            first.setdefault(source, value)
        word, dictionary = canonical([first[source] for source, _ in rows])
        candidate = (word, dictionary) if candidate is None else candidate
        accepted = not conflicting(rows) and candidate == (word, dictionary)
        inputs.append(json.dumps({"rows": rows, "word": candidate[0], "dict": candidate[1]}))
        expected.append((word, dictionary, accepted))
        counts[kind] += 1

    outputs = lean(driver_source(), stdin="\n".join(inputs) + "\n").splitlines()
    killed = {}
    for index, (output, (word, dictionary, accepted)) in enumerate(
        zip(outputs, expected, strict=True)
    ):
        result = json.loads(output)
        actual = (result["word"], result["dict"], result["accepted"])
        if actual != (word, dictionary, accepted):
            raise RuntimeError(f"Case {index}: {inputs[index]} gave {actual}")
        for name, mutated in zip(MUTATIONS, result["mutants"], strict=True):
            if mutated != accepted:
                killed.setdefault(name, index)

    survivors = MUTATIONS.keys() - killed.keys()
    if survivors:
        raise RuntimeError(f"Surviving checker mutations: {sorted(survivors)}")
    for kind, count in counts.items():
        print(f"{kind}_cases {count}")
    print(f"lean_agreement {len(expected)}")
    for name, index in killed.items():
        actual = json.loads(outputs[index])["mutants"][list(MUTATIONS).index(name)]
        print(f"caught {name} expected={expected[index][2]} actual={actual} input={inputs[index]}")


def census():
    receipt = json.loads((HERE / "evidence/receipt.v1.json").read_text(encoding="utf-8"))
    pending = set(receipt["census_coverage"]["declarations_pending_axiom_print"])
    original = pending | {entry["declaration"] for entry in receipt["axioms_by_declaration"]}
    names = {}
    for path in sorted({entry.split(":")[0] for entry in original}):
        source = (ROOT / path).read_text(encoding="utf-8")
        namespace = re.search(r"^namespace (\S+)", source, re.MULTILINE)[1]
        for name in re.findall(r"^(?:def|theorem|structure|abbrev) (\S+)", source, re.MULTILINE):
            names[f"{path}:{name}"] = f"{namespace}.{name}"
    if not original <= names.keys():
        raise RuntimeError(f"Missing receipt declarations: {original - names.keys()}")

    printing = "\n".join(f"#print axioms {name}" for name in names.values())
    output = lean(f"{IMPORT}\n{printing}\n")
    printed = {}
    for match in re.finditer(
        r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
        output, re.MULTILINE,
    ):
        name, axioms = match.groups()
        printed[name] = set(axioms.split(", ")) if axioms else set()
    if printed.keys() != set(names.values()):
        raise RuntimeError(f"Incomplete axiom census:\n{output}")
    for name, axioms in printed.items():
        if not axioms <= {"propext", "Quot.sound"}:
            raise RuntimeError(f"Unexpected axioms for {name}: {sorted(axioms)}")
    print(output, end="")
    print(f"public_source_declarations {len(printed)}")
    print(f"historical_pending_declarations_audited {len(pending)}")


if __name__ == "__main__":
    differential()
    census()
