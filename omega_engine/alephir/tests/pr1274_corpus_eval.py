#!/usr/bin/env python3
"""PR #1274 corpus evaluation for MUSE-IR-003 (not a unittest).

Compiles the owner modules + staged FiberDescent (current staged state:
joint/fin_pigeonhole already reused, so pair 1 uses a labelled
reconstruction of the pre-remediation FiberDescent.joint definition),
exports IR, and runs verify_pairs over the six review-named pairs.
AuthorityEffect: None. Usage: python3 tests/pr1274_corpus_eval.py [workdir]
"""
import json, os, shutil, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HERE))
from aleph_ir.infrastructure.verify_common import CandidatePair, CheckSpec, LeanEnv
from aleph_ir.infrastructure.verify_replay import verify_pairs

LEAN = os.path.expanduser(
    "~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean")
SRC = Path.home() / "workspace/discovery_po/src/fm/lean"
STAGE = Path.home() / "workspace/discovery_po/stage/fm/lean"
MODULES = [  # (source path, module path under root)
    (SRC / "Aleph/0.0.0.0.0.Mark.lean", "Aleph/0.0.0.0.0.Mark.lean"),
    (SRC / "Aleph/0.0.0.0.1.Relation.lean", "Aleph/0.0.0.0.1.Relation.lean"),
    (SRC / "Aleph/0.0.0.0.2.Reports.lean", "Aleph/0.0.0.0.2.Reports.lean"),
    (SRC / "Aleph/0.0.0.0.3.Obstruction.lean", "Aleph/0.0.0.0.3.Obstruction.lean"),
    (Path.home() / "workspace/discovery_po/scratch_import/fm/lean/Aleph/0.0.0.0.4.Refinement.lean",
     "Aleph/0.0.0.0.4.Refinement.lean"),
    (SRC / "Aleph/0.1.5.0.0.ReportCapacity.lean", "Aleph/0.1.5.0.0.ReportCapacity.lean"),
    (SRC / "Aleph/0.2.4.9.0.InstitutionRecovery.lean", "Aleph/0.2.4.9.0.InstitutionRecovery.lean"),
    (SRC / "Aleph/1.1.0.0.198.FiniteDistinction.lean", "Aleph/1.1.0.0.198.FiniteDistinction.lean"),
]

def main():
    work = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("/tmp/pr1274_corpus")
    root = work / "root"; oleans = work / "olean"
    if work.exists(): shutil.rmtree(work)
    for src, rel in MODULES:
        dst = root / rel; dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(src, dst)
        out = oleans / (rel[:-5] + ".olean"); out.parent.mkdir(parents=True, exist_ok=True)
        env = dict(os.environ, LEAN_PATH=str(oleans))
        r = subprocess.run([LEAN, f"--root={root}", "-o", str(out), str(dst)],
                           capture_output=True, text=True, env=env)
        print(rel, "compile exit", r.returncode)
        if r.returncode: print(r.stdout[-2000:], r.stderr[-2000:]); return 1
    preamble = """
/-- Labelled reconstruction of pre-remediation FiberDescent.joint
    (e606f590); current staged FiberDescent reuses the owner. -/
def ReconJoint {X : Type u} {R : Type v} {S : Type w}
    (p : X → R) (q : X → S) : X → R × S := fun x => (p x, q x)
/-- Extracted verbatim from staged FiberDescent (Refines). -/
def ReconRefines {X : Type u} {R : Type v} {S : Type w} (p : X → R) (q : X → S) :
    Prop := ∀ a b, p a = p b → q a = q b
/-- Extracted verbatim from staged FiberDescent. -/
theorem reconExistsCollision {n : Nat} (pi : Fin (n + 1) → Fin n) :
    ∃ a b : Fin (n + 1), a ≠ b ∧ pi a = pi b :=
  Aleph.ReportCapacity.fin_pigeonhole pi
/-- Extracted verbatim from staged FiberDescent. -/
theorem reconJointEqIff {X : Type u} {R : Type v} {S : Type w}
    (p : X → R) (q : X → S) (a b : X) :
    Aleph.Refinement.Joint p q a = Aleph.Refinement.Joint p q b
      ↔ p a = p b ∧ q a = q b :=
  Aleph.Refinement.joint_eq_iff p q a b
/-- Boundary theorem proof inline (FiberWidth statement): Factors iff
    Recoverable ∧ (Nonempty R → Nonempty Q). -/
theorem reconFactorsBoundary {X : Type u} {R : Type v} {Q : Type w}
    (p : X → R) (q : X → Q) :
    Aleph.Obstruction.Factors p q ↔
    InstitutionalReasoning.Recoverable p q ∧ (Nonempty R → Nonempty Q) := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨?_, fun ⟨r⟩ => ⟨d r⟩⟩
    rw [InstitutionalReasoning.recoverable_iff_fiber_constant]
    intro a b hab
    exact (hd a).symm.trans ((congrArg d hab).trans (hd b))
  · rintro ⟨hrec, hne⟩
    rw [InstitutionalReasoning.recoverable_iff_fiber_constant] at hrec
    by_cases hR : Nonempty R
    · obtain ⟨q0⟩ := hne hR
      classical
      refine ⟨fun r => if h : ∃ a, p a = r then q (Classical.choose h) else q0,
        fun a => ?_⟩
      show (if h : ∃ b, p b = p a then q (Classical.choose h) else q0) = q a
      rw [dif_pos ⟨a, rfl⟩]
      exact hrec _ _ (Classical.choose_spec (⟨a, rfl⟩ : ∃ b, p b = p a))
    · exact ⟨fun r => (hR ⟨r⟩).elim, fun a => (hR ⟨p a⟩).elim⟩
"""
    def check(kind, stmt, proof, hyps=()):
        return CheckSpec(kind=kind, statement=stmt, proof_term=proof, hypotheses=hyps)
    pairs = [
        # 1 Joint / joint(reconstructed): definitional equality
        CandidatePair("Aleph.Refinement.Joint", "ReconJoint",
                      universe_count=3, same_body=True),
        # 2 fin_pigeonhole / exists_collision: Eq of theorem decls
        CandidatePair("Aleph.ReportCapacity.fin_pigeonhole",
                      "reconExistsCollision",
                      checks=(check("propositional",
                        "@Aleph.ReportCapacity.fin_pigeonhole = "
                        "@reconExistsCollision",
                        "rfl"),)),
        # 3 joint_eq_iff pair
        CandidatePair("Aleph.Refinement.joint_eq_iff",
                      "reconJointEqIff",
                      checks=(check("propositional",
                        "@Aleph.Refinement.joint_eq_iff = "
                        "@reconJointEqIff", "rfl"),)),
        # 4 FiberConstant / Refines: definitional candidate (arg order:
        #    FiberConstant C q = ∀ x x', C x = C x' → q x = q x' = Refines C q)
        CandidatePair("InstitutionalReasoning.FiberConstant",
                      "ReconRefines",
                      universe_count=3, same_body=True),
        # 5 Factors / Recoverable: conditional only, NOT merged.
        #    Unconditional iff attempt must fail/demote; conditional form
        #    with boundary hypothesis is the honest relation.
        CandidatePair("Aleph.Obstruction.Factors",
                      "InstitutionalReasoning.Recoverable",
                      checks=(
                        check("iff",
                          "∀ (X : Type) (R Q : Type) (p : X → R) (q : X → Q), "
                          "Aleph.Obstruction.Factors p q ↔ "
                          "InstitutionalReasoning.Recoverable p q",
                          "fun X R Q p q => Iff.rfl"),
                        check("conditional",
                          "∀ (X : Type) (R Q : Type) (p : X → R) (q : X → Q), "
                          "(Nonempty R → Nonempty Q) → "
                          "(Aleph.Obstruction.Factors p q ↔ "
                          "InstitutionalReasoning.Recoverable p q)",
                          "fun X R Q p q h => ⟨fun hf => "
                          "((reconFactorsBoundary p q).mp hf).1, fun hr => "
                          "(reconFactorsBoundary p q).mpr ⟨hr, h⟩⟩",
                          hyps=("Nonempty R → Nonempty Q",)),
                      )),
        # 6 RealizedReportFiber / Image: equivalence of presentations
        #    (Quotient of setoid vs Quot of relation): iff of decoders is
        #    not the claim; Eq attempt expected to fail, recorded as such.
        CandidatePair("Aleph.Obstruction.RealizedReportFiber",
                      "InstitutionalReasoning.Image",
                      checks=(check("propositional",
                        "@Aleph.Obstruction.RealizedReportFiber = "
                        "@InstitutionalReasoning.Image", "rfl"),)),
    ]
    env = LeanEnv(lean_bin=LEAN, workdir=str(work / "verify"),
                  lean_path=(str(oleans),), preamble=preamble,
                  imports=("Aleph.«0.0.0.0.4.Refinement»","Aleph.«0.1.5.0.0.ReportCapacity»","Aleph.«0.2.4.9.0.InstitutionRecovery»"))
    result = verify_pairs(pairs, env=env)
    for r in result.rows:
        print(json.dumps({k: r.get(k) for k in
              ("left", "right", "class", "scope", "edge_promoted",
               "unconditional_edge_promoted", "evidence",
               "elaborated_export_status")}))
    (work / "rows.json").write_text(result.to_json())
    print("rows:", len(result.rows), "workdir:", work)
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
