import FourStartingPoints
import Ignition
import UnaryDescent
import PrimitivePassage
import EncounterPerformance

/-!
# From a well-formed question to a declared observation

A datum occupies a position in a supplied finite regime. Each well-formed
context gives one column listing the positions where its plug is derivable.
The ordered column readings can be computed. Readout descent and a party's
warrant then have the same zero classes, with different quantifiers.
-/
namespace OmegaCodex.U1.GenesisReadings

open Derivation PrimitivePassage DiffInterface
open OmegaCodex.Cosmos.EncounterPerformance

/-- The bits a reader with access to these columns gets at one position. -/
def columnReading : List (List Nat) → Nat → List Bool
  | [], _ => []
  | c :: cs, i => decide (i ∈ c) :: columnReading cs i

theorem reading_eq_iff (cols : List (List Nat)) (i j : Nat) :
    columnReading cols i = columnReading cols j ↔
      ∀ c ∈ cols, (i ∈ c ↔ j ∈ c) := by
  induction cols with
  | nil => simp [columnReading]
  | cons c cs ih =>
    have bit : decide (i ∈ c) = decide (j ∈ c) ↔ (i ∈ c ↔ j ∈ c) := by
      by_cases hi : i ∈ c <;> by_cases hj : j ∈ c <;> simp [hi, hj]
    simp only [columnReading, List.cons.injEq, List.forall_mem_cons, bit, ih]

/-- This is the zero judgment used by the archived passage simulator. -/
theorem zero_iff_reading (cols : List (List Nat)) (i j : Nat) :
    zeroP cols i j = true ↔ columnReading cols i = columnReading cols j := by
  induction cols with
  | nil => simp [zeroP, sepP, columnReading]
  | cons c cs ih =>
    rw [zeroP_cons]
    by_cases hi : i ∈ c <;> by_cases hj : j ∈ c <;>
      simp [columnReading, sepCol, hi, hj, ih]

/-- Only the data registered in the regime enter a compiled column. -/
def contextColumn (r : Regime) (c : Ctx) : List Nat :=
  (List.range r.data).filter fun d => decide (derivable r (plug c d))

theorem mem_contextColumn (r : Regime) (c : Ctx) (d : Fin r.data) :
    d.val ∈ contextColumn r c ↔ derivable r (plug c d.val) := by
  simp [contextColumn, d.isLt]

def contextColumns (r : Regime) : List (List Nat) :=
  (Ignition.ctxList r).map (contextColumn r)

/-- Finite executable presentation of the historical contextual collapse. -/
theorem collapsed_iff_zero (r : Regime) (i j : Fin r.data) :
    collapsed r i.val j.val ↔ zeroP (contextColumns r) i.val j.val = true := by
  rw [zero_iff_reading, reading_eq_iff]
  constructor
  · intro same col member
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp member
    exact (mem_contextColumn r c i).trans
      ((same c (Ignition.mem_ctxList.mp hc)).trans (mem_contextColumn r c j).symm)
  · intro same c hc
    have member : contextColumn r c ∈ contextColumns r :=
      List.mem_map.mpr ⟨c, Ignition.mem_ctxList.mpr hc, rfl⟩
    exact (mem_contextColumn r c i).symm.trans
      ((same _ member).trans (mem_contextColumn r c j))

/-- An actual context separating the two registrations can be returned to the reader. -/
def separatingContext (r : Regime) (i j : Fin r.data) : Option Ctx :=
  (Ignition.ctxList r).find? fun c => decide (Ignition.question r c i.val ≠ Ignition.question r c j.val)

/-- The particular returned context is well formed and gives opposite verdicts. -/
theorem returned_context_sound {r : Regime} {i j : Fin r.data} {c : Ctx}
    (found : separatingContext r i j = some c) :
    wfCtx r c ∧ ¬ (derivable r (plug c i.val) ↔ derivable r (plug c j.val)) := by
  unfold separatingContext at found
  refine ⟨Ignition.mem_ctxList.mp (List.mem_of_find?_eq_some found), ?_⟩
  have split : decide (Ignition.question r c i.val ≠ Ignition.question r c j.val) = true :=
    List.find?_some (p := fun key => decide (Ignition.question r key i.val ≠ Ignition.question r key j.val)) found
  exact fun equiv => (of_decide_eq_true split) ((Ignition.question_eq_iff ..).mpr equiv)

theorem separatingContext_spec (r : Regime) (i j : Fin r.data) :
    (separatingContext r i j).isSome = true ↔ separable r i.val j.val := by
  cases found : separatingContext r i j with
  | some c => exact ⟨fun _ => ⟨c, returned_context_sound found⟩, fun _ => rfl⟩
  | none =>
    refine ⟨fun yes => Bool.noConfusion yes, ?_⟩
    rintro ⟨c, valid, split⟩
    unfold separatingContext at found
    have denied := List.find?_eq_none.mp found c (Ignition.mem_ctxList.mpr valid)
    exact (denied (decide_eq_true (fun eq => split ((Ignition.question_eq_iff ..).mp eq)))).elim

def contextView (r : Regime) (i : Fin r.data) : List Bool :=
  columnReading (contextColumns r) i.val

theorem collapsed_iff_view (r : Regime) (i j : Fin r.data) :
    collapsed r i.val j.val ↔ contextView r i = contextView r j :=
  (collapsed_iff_zero r i j).trans (zero_iff_reading _ _ _)

theorem separated_positions {r : Regime} {i j : Fin r.data} (h : separable r i.val j.val) :
    i ≠ j :=
  Eschaton.Relation.ne_of_local_refusal (R := fun x y : Fin r.data => separable r x.val y.val)
    h (fun self => separable_not_collapsed self (fun _ _ => Iff.rfl))

/-- One readout on every quotient class. The archive requires agreement on every collapsed pair. -/
theorem readout_descends_iff (r : Regime) {Y : Type} (f : Fin r.data → Y) :
    (∃ g : ObsQuotient (kernelObs (contextView r)) → Y,
      ∀ i, g (ObsQuotient.mk _ i) = f i) ↔
      ∀ i j : Fin r.data, collapsed r i.val j.val → f i = f j := by
  rw [ObsDescent.descend_exists_iff]
  constructor
  · intro respects i j same
    exact respects i j ((collapsed_iff_view r i j).mp same)
  · intro respects i j same
    exact respects i j ((collapsed_iff_view r i j).mpr same)

/-- The pointed claim at one position only needs its own class. -/
theorem context_warrant_iff (r : Regime) (claim : Fin r.data → Prop) (here : Fin r.data) :
    WarrantsAt (contextView r) claim here ↔
      ∀ i : Fin r.data, collapsed r i.val here.val → claim i := by
  rw [warrantsAt_iff]
  constructor
  · intro sound i same
    exact sound i ((collapsed_iff_view r i here).mp same)
  · intro sound i same
    exact sound i ((collapsed_iff_view r i here).mpr same)

end OmegaCodex.U1.GenesisReadings
