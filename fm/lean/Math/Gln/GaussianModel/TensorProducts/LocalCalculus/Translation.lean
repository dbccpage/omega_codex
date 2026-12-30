import Gln.GaussianModel.TensorProducts.LocalCalculus.Rules

noncomputable section
namespace GaussianTensorProducts

section
variable {P : Type} {U V : P → ℝ} {w : P → ℂ}

def Loc.shift (U : P → ℝ) : Loc P →ₐ[ℂ] Loc P where
  toFun X p s := X p (s + (U p).toNNReal)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem Loc.shift_apply (X : Loc P) (p s) : shift U X p s = X p (s + (U p).toNNReal) := rfl
@[simp] theorem Loc.shift_poly (η) : shift U (poly η) = poly η := rfl
@[simp] theorem Loc.shift_complexDivisor : shift U (divisorCondition w) = divisorCondition w := rfl
@[simp] theorem Loc.shift_divisor : shift U (dv V) = dv V := rfl
@[simp] theorem Loc.shift_label : shift U (lab w) = lab w := rfl
theorem Loc.shift_cut : shift U (cut V) = cut fun p => max (V p - max (U p) 0) 0 := by
  ext p s; exact if_congr (by simp [lt_sub_iff_add_lt]) rfl rfl

end

namespace Theory
variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ι : Type} {R : ι → ℝ} {𝒯 : Theory R P} {U V ϑ : ι → P → ℝ} {X : ι → Loc P}

theorem IsTest.shift (a : 𝒯.IsTest ϑ X) (h : 𝒯.Slim U) (k : 𝒯.Slim V) (l : ∀ i, ∀ p ∈ 𝒯.good i, U i p + V i p ≤ ϑ i p) :
    𝒯.Null fun i => cut (V i) * (Loc.shift (U i) (X i) - X i) := by
  have c : 𝒯.Carries 𝒯 fun i => .move (fun p s => s + (U i p).toNNReal) (fun V p => max (V p - max (U i p) 0) 0) (by simp [lt_sub_iff_add_lt]) := .mk fun e =>
    have h := (h.comp e).max .zero
    ⟨fun _ _ => id, fun _ _ => id, id, id, id, id, fun k => .posPart (k.good.sub h.good) (k.vertical.sub h.vertical), fun k => (k.sub .refl).max .refl,
      fun _ _ => Below.refl.abs.of_le fun _ _ _ => by simp only [Change.move, id]; grind, id, .zero⟩
  refine ((a.move c).mul (.cut k)).congr_good (fun i => (Step.cut _).mul (((a.carry c).step i).sub (a.step i))) fun i p m s => ?_
  have := l i p m; have := h.nonneg i p m
  change (Loc.shift (U i) (cut (ϑ i)) * cut (ϑ i) * (Loc.shift (U i) (X i) - X i) * cut (V i)) p s = _
  simp only [Loc.shift_cut, Pi.mul_apply, cut]; grind

end Theory
end GaussianTensorProducts
