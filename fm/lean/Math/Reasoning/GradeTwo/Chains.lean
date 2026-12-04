namespace Reasoning.GradeTwo.Chains
open Lean.Grind

/-- On a source cycle the H d term vanishes. Arguments have different source
and target types, with the filling one degree above the supplied cycle. -/
theorem lift_filling {S T U V : Type} [IntModule S] [IntModule U]
    (dS : U → S) (dT : V → T) (p : S → T) (i : T → S)
    (iNext : V → U) (H : S → U) (z : S) (b : V)
    (subD : ∀ u v, dS (u-v) = dS u - dS v)
    (chain : ∀ v, dS (iNext v) = i (dT v))
    (onCycle : i (p z) - z = dS (H z)) (fills : dT b = p z) :
    dS (iNext b - H z) = z := by rw [subD,chain,fills,← onCycle, AddCommGroup.sub_eq_iff, AddCommMonoid.add_comm z, AddCommGroup.sub_add_cancel]

theorem obstruction_pairing {S T V : Type} [IntModule T] (p : S → T) (i : T → S)
    (d : V → T) (G : T → V) (α : T → Int) (y : T)
    (subα : ∀ a b, α (a-b) = α a - α b)
    (closed : ∀ b, α (d b) = 0) (onCycle : p (i y) - y = d (G y)) :
    (α ∘ p) (i y) = α y := by
  have h := congrArg α onCycle
  rw [subα,closed] at h
  exact Int.sub_eq_zero.mp h

end Reasoning.GradeTwo.Chains

namespace Reasoning.GradeTwo.Chains
open Lean.Grind

/-- The two homotopy identities evaluated at cycles. All boundaries and maps
have separate types in the three adjacent degrees. -/
theorem transport_obstruction {S T SPrev TPrev SNext TNext : Type}
    [Zero SPrev] [Zero TPrev] [IntModule T] [IntModule TNext]
    (i : T → S) (p : S → T) (iPrev : TPrev → SPrev) (pNext : SNext → TNext)
    (ds : S → SPrev) (dt : T → TPrev) (dsNext : SNext → S) (dtNext : TNext → T)
    (G : T → TNext) (gPrev : TPrev → T)
    (inc : ∀ y, ds (i y) = iPrev (dt y)) (proj : ∀ b, p (dsNext b) = dtNext (pNext b))
    (incZero : iPrev 0 = 0) (gZero : gPrev 0 = 0)
    (htpy : ∀ y, p (i y) - y = dtNext (G y) + gPrev (dt y))
    (y : T) (α : T → Int) (hy : dt y = 0)
    (subα : ∀ a b, α (a-b) = α a - α b)
    (closed : ∀ b, α (dtNext b) = 0) (detect : α y ≠ 0) :
    ds (i y) = 0 ∧ (∀ b, (α ∘ p) (dsNext b) = 0) ∧
      (α ∘ p) (i y) = α y ∧ (α ∘ p) (i y) ≠ 0 := by
  have hom := htpy y
  rw [hy,gZero,AddCommMonoid.add_zero] at hom
  have pairing := obstruction_pairing p i dtNext G α y subα closed hom
  exact ⟨by rw [inc,hy,incZero], fun b => by change α (p (dsNext b)) = 0; rw [proj,closed],
    pairing, fun h => detect (pairing.symm.trans h)⟩

end Reasoning.GradeTwo.Chains
