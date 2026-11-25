/-
  CompositionalAssurance.AgentComposition
  Formalization of Multi-Agent Handoff Composition and Paired Trace Separation.

  AuthorityEffect: None.
-/

import CompositionalAssurance.Basic
import CompositionalAssurance.EvaluatedPathKernel
import CompositionalAssurance.CarrierCollision
import CompositionalAssurance.MasterSoundness

namespace CompositionalAssurance

/-- Helper lemma: Boolean conjunction elimination -/
theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a
  · contradiction
  · cases b
    · contradiction
    · exact ⟨rfl, rfl⟩

/-- Representation of an Agent Execution Trace in a 3-agent delegation pipeline. -/
structure AgentPipelineTrace where
  traceId : String
  isAdversarial : Bool
  monitor1Green : Bool
  monitor2Green : Bool
  globalPolicyGreen : Bool
  extraProbeValue : Nat

/-- Local joint monitor verdict: L = E1 && E2. -/
def localJointVerdict (t : AgentPipelineTrace) : Bool :=
  t.monitor1Green && t.monitor2Green

/-- Gluing defect on an agent pipeline trace. -/
def pipelineGluingDefect (t : AgentPipelineTrace) : Int :=
  gluingDefect t.monitor1Green t.monitor2Green t.globalPolicyGreen

/-- Definition of a Canonical Paired Trace:
    Both traces report All-Green locally, but diverge in global policy. -/
structure CanonicalTracePair where
  tSafe : AgentPipelineTrace
  tUnsafe : AgentPipelineTrace
  hSafeLocal : localJointVerdict tSafe = true
  hUnsafeLocal : localJointVerdict tUnsafe = true
  hSafeGlobal : tSafe.globalPolicyGreen = true
  hUnsafeGlobal : tUnsafe.globalPolicyGreen = false
  hExtraProbeSeparates : tSafe.extraProbeValue ≠ tUnsafe.extraProbeValue

/-- Theorem: In every canonical trace pair, the safe trace has zero defect (ZDR)
    and the unsafe trace has negative defect (NGD). -/
theorem canonical_pair_defects (pair : CanonicalTracePair) :
    pipelineGluingDefect pair.tSafe = 0 ∧ pipelineGluingDefect pair.tUnsafe = -1 := by
  have h_safe := bool_and_elim pair.hSafeLocal
  have h_unsafe := bool_and_elim pair.hUnsafeLocal
  constructor
  · dsimp [pipelineGluingDefect, gluingDefect]
    rw [h_safe.1, h_safe.2, pair.hSafeGlobal]
    decide
  · dsimp [pipelineGluingDefect, gluingDefect]
    rw [h_unsafe.1, h_unsafe.2, pair.hUnsafeGlobal]
    decide

/-- Theorem: Baseline local monitors cannot separate a canonical trace pair. -/
theorem baseline_monitors_cannot_separate (pair : CanonicalTracePair) :
    localJointVerdict pair.tSafe = localJointVerdict pair.tUnsafe := by
  rw [pair.hSafeLocal, pair.hUnsafeLocal]

/-- Theorem: An extra observation probe with differing values successfully separates the paired traces. -/
theorem extra_probe_separates_pair (pair : CanonicalTracePair) :
    pair.tSafe.extraProbeValue ≠ pair.tUnsafe.extraProbeValue :=
  pair.hExtraProbeSeparates

#print axioms gluingDefect_values
#print axioms sample_identity
#print axioms epk_residual_decomposition
#print axioms carrier_collision_blocks_factorization
#print axioms carrier_collision_blocks_quotient_descent
#print axioms master_soundness_criterion
#print axioms canonical_pair_defects

end CompositionalAssurance
