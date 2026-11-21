import Derivation.StableContent

/-! The exact converse in the pinned passage grammar fails on a live state with fuel. -/
namespace Reasoning.DirectedStability
open PrimitivePassage StableContent

def reversedProtection : PState :=
  { genesisP with occ := [0,1], wit := [(1,0)], prot := [(1,0)], obs := some [[0]], budget := 1 }

theorem separation_symmetric (cols : List (List Nat)) (i j : Nat) : sepP cols i j = sepP cols j i := by
  induction cols with
  | nil => rfl
  | cons c cs ih =>
    have h : sepCol c i j = sepCol c j i := by
      unfold sepCol
      cases decide (i ∈ c) <;> cases decide (j ∈ c) <;> rfl
    change (sepCol c i j || sepP cs i j) = (sepCol c j i || sepP cs j i)
    rw [h,ih]

theorem reversed_trace_stability : TraceStableSep reversedProtection 0 1 := by
  have forward := protSep_trace_stable reversedProtection 1 0 (by decide)
  intro tr
  obtain ⟨cols,obs,sep⟩ := forward tr
  exact ⟨cols,obs,(separation_symmetric cols 0 1).trans sep⟩

theorem directed_converse_refuted : ¬ openExactStabilityCharacterization := by
  intro converse
  have sep : SepHere reversedProtection 0 1 := ⟨[[0]],rfl,by decide⟩
  have protects := converse reversedProtection 0 1 rfl (by decide) sep reversed_trace_stability
  exact Bool.noConfusion protects

/-- The halted and live states are distinguished by the halted flag. On both the
unprotected pair remains separated on every event trace. -/
theorem two_full_trace_countermodels :
    (∀ (s : PState) (i j : Nat), protSep s i j = true → TraceStableSep s i j) ∧
    (sHalt.halted = true ∧ TraceStableSep sHalt 0 1 ∧ protSep sHalt 0 1 = false) ∧
    (reversedProtection.halted = false ∧ 0 < reversedProtection.budget ∧
      TraceStableSep reversedProtection 0 1 ∧ protSep reversedProtection 0 1 = false) ∧
    (∀ (s : PState) (cols : List (List Nat)), s.obs = some cols →
      (quiescentP s ↔ ∀ pr, pr ∈ s.prot → pr ∈ s.wit → sepP cols pr.1 pr.2 = true)) :=
  ⟨protSep_trace_stable, ⟨rfl, halted_stable_not_protected⟩,
    ⟨rfl, by decide, reversed_trace_stability, rfl⟩, quiescent_iff_protected_separated⟩

end Reasoning.DirectedStability
