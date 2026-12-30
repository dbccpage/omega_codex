import Mathlib

namespace RamanujanBound.Formal

structure IsRank {R : Type*} [Ring R] (rk : R → ℝ) : Prop where
  pos {a : R} : a ≠ 0 → 0 < rk a
  mul_le_left (a b : R) : rk (a * b) ≤ rk a
  mul_le_right (a b : R) : rk (a * b) ≤ rk b
  add {e f : R} : e * e = e → f * f = f → e * f = 0 → f * e = 0 → rk (e + f) = rk e + rk f

class IsRankRing (R : Type*) [Ring R] : Prop where
  regular (a : R) : ∃ b, a * b * a = a
  exists_rank : ∃ rk : R → ℝ, IsRank rk

instance {R : Type*} [Ring R] [h : IsRankRing R] : IsRankRing Rᵐᵒᵖ where
  regular a := let ⟨b, e⟩ := h.regular a.unop; ⟨.op b, MulOpposite.unop_injective (by simpa [mul_assoc] using e)⟩
  exists_rank := let ⟨rk, r⟩ := h.exists_rank
    ⟨fun a => rk a.unop, fun n => r.pos (by simpa), fun _ _ => r.mul_le_right .., fun _ _ => r.mul_le_left ..,
      fun a b c d => r.add (congrArg MulOpposite.unop a) (congrArg MulOpposite.unop b) (congrArg MulOpposite.unop d) (congrArg MulOpposite.unop c)⟩

class IsLocallyFinite (k : Type*) [Field k] (p : ℕ) : Prop where
  out (a : k) : ∃ n > 0, a ^ p ^ n = a

open TensorProduct in
noncomputable def frob (p : ℕ) (R O : Type*) [Ring R] [CommRing O] [ExpChar O p] : R ⊗[ℤ] O →ₐ[ℤ] R ⊗[ℤ] O :=
  Algebra.TensorProduct.map (.id ℤ R) (frobenius O p).toIntAlgHom

open TensorProduct in
@[simp] theorem frob_tmul (p : ℕ) {R O : Type*} [Ring R] [CommRing O] [ExpChar O p] (r : R) (f : O) : frob p R O (r ⊗ₜ f) = r ⊗ₜ (f ^ p) := rfl

end RamanujanBound.Formal
