import Lean

/-! Integer slots on a fixed directed cycle (OWE-3661). The edge at the canonical
minimum-weight index is singled out. The sums of the two unchanged lists of
edges make the effect of replacing that one edge explicit. -/
namespace Reasoning.CycleSumSlots

structure Cycle where
  before : List Int
  edge : Int
  after_ : List Int

def Cycle.index (c : Cycle) : Nat := c.before.length

def Cycle.total (c : Cycle) : Int := c.before.sum + c.edge + c.after_.sum

structure Slots where
  reported : Int
  index : Nat
  original : Int
  updated : Int

def Partial (c : Cycle) (z : Slots) : Prop :=
  z.index = c.index ∧ z.original = c.edge ∧ z.updated + z.reported = z.original

def slots (c : Cycle) (error : Int) : Slots :=
  ⟨c.total + error, c.index, c.edge, c.edge - (c.total + error)⟩

theorem param_accepted (c : Cycle) (d : Int) : Partial c (slots c d) := by
  exact ⟨rfl, rfl, Int.sub_add_cancel ..⟩

theorem recover_slots (c : Cycle) (z : Slots) (h : Partial c z) :
    slots c (z.reported - c.total) = z := by
  obtain ⟨s, i, a, b⟩ := z
  obtain ⟨rfl, rfl, hsum⟩ := h
  simp only [slots, Slots.mk.injEq]
  dsimp at hsum ⊢
  exact ⟨by omega, trivial, trivial, by omega⟩

theorem recover_error (c : Cycle) (d : Int) : (slots c d).reported - c.total = d := by
  dsimp [slots]
  omega

theorem zero_iff_canonical (c : Cycle) (d : Int) : slots c d = slots c 0 ↔ d = 0 := by
  constructor
  · intro h
    have eq := congrArg (fun z : Slots => z.reported - c.total) h
    simpa only [recover_error] using eq
  · intro h
    rw [h]

theorem residual (c : Cycle) (d : Int) :
    c.before.sum + (slots c d).updated + c.after_.sum = -d := by
  dsimp [slots, Cycle.total]
  omega

theorem closed_iff_canonical (c : Cycle) (z : Slots) (h : Partial c z) :
    c.before.sum + z.updated + c.after_.sum = 0 ↔ z = slots c 0 := by
  let d := z.reported - c.total
  have hz : slots c d = z := recover_slots c z h
  rw [← hz, residual, zero_iff_canonical]
  exact Int.neg_eq_zero

def Complete (c : Cycle) (z : Slots) : Prop := Partial c z ∧ z.reported = c.total

def FalseGreen (c : Cycle) (z : Slots) : Prop := Partial c z ∧ ¬ Complete c z

theorem false_green_iff_nonzero_error (c : Cycle) (z : Slots) :
    FalseGreen c z ↔ ∃ error : Int, error ≠ 0 ∧ slots c error = z := by
  constructor
  · intro ⟨accepted, rejected⟩
    refine ⟨z.reported - c.total, ?_, recover_slots c z accepted⟩
    intro zero
    exact rejected ⟨accepted, by omega⟩
  · rintro ⟨error, nonzero, rfl⟩
    refine ⟨param_accepted c error, ?_⟩
    intro complete
    have zero := recover_error c error
    rw [complete.2, Int.sub_self] at zero
    exact nonzero zero.symm

theorem false_green_positive_repair_cost (c : Cycle) (z : Slots)
    (h : FalseGreen c z) (weight : Nat) (positive : 0 < weight) :
    0 < weight * (c.before.sum + z.updated + c.after_.sum).natAbs := by
  obtain ⟨error, nonzero, rfl⟩ := (false_green_iff_nonzero_error c z).mp h
  rw [residual]
  exact Nat.mul_pos positive (Int.natAbs_pos.mpr (fun zero => nonzero (Int.neg_eq_zero.mp zero)))

end Reasoning.CycleSumSlots
