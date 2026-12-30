import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.TorusStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ThetaConstants

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open ShtukaTheory.Abelian Matrix Complex
open AppellHumbert₂ (E Period lat Theta)
open SiegelFamily (sym classicalThetaSeries pos Std)
open SiegelFamily.TorusParameterExistence (factor)
open CanonicalThetaHeight.LatticeAveraging CanonicalThetaHeight.Series
open scoped Real

namespace EvenAux
variable {g : ℕ}

def rot {R : Type} [Neg R] (y : HomologyBasisIndex g → R) : HomologyBasisIndex g → R := Sum.elim (fun i => -y (.inr i)) fun i => y (.inl i)

def rotInv : (HomologyBasisIndex g → ℝ) →ₗ[ℝ] (HomologyBasisIndex g → ℝ) where
  toFun a := Sum.elim (fun i => a (.inr i)) fun i => -a (.inl i)
  map_add' a b := by ext (i | i) <;> simp [add_comm]
  map_smul' c a := by ext (i | i) <;> simp

theorem exists_period {Ω : Period g} (h : Std Ω) : ∃ (τ : sym g) (L : (Fin g → ℂ) ≃L[ℂ] E g),
    Std (fun a => L (pos τ a)) ∧ ∀ y, Ω y = L (pos τ (rot y)) := by
  obtain ⟨per, hper⟩ := (SiegelFamily.period g).1
  let A : (HomologyBasisIndex g → ℝ) →L[ℝ] E g := LinearMap.toContinuousLinearMap (Ω.toLinearMap ∘ₗ rotInv)
  have hA : Std A := fun a b => by
    refine (h (rotInv a) (rotInv b)).trans ?_
    conv_rhs => rw [SiegelFamily.SymplecticPeriodMatrix.elim_eta a, SiegelFamily.SymplecticPeriodMatrix.elim_eta b, SiegelFamily.SymplecticPeriodMatrix.form_elim]
    refine (SiegelFamily.SymplecticPeriodMatrix.form_elim _ _ _ _).trans ?_
    simp [dotProduct, add_comm, sub_eq_add_neg]
  obtain ⟨-, ⟨-, L, hL⟩, -⟩ := hper A hA
  refine ⟨per A, L, funext hL ▸ hA, fun y => ?_⟩
  rw [← hL]
  change _ = Ω (rotInv (rot y))
  congr 1
  ext (i | i) <;> simp [rotInv, rot]

theorem un_eq_sh (Ω : Period g) (φ : E g → ℂ) (x : HomologyBasisIndex g → ℝ) : un Ω φ x = sh 1 (Ω x) φ 0 := by
  have h : (inner ℂ (Ω x) (Ω x) : ℂ) = (‖Ω x‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  rw [un, sh_apply, zero_add, inner_zero_right, h, mul_comm]
  push_cast
  congr 2; ring

theorem thR_eq (τ : sym g) (y : HomologyBasisIndex g → ℝ) :
    ee (-∑ i, rot y (.inl i) * rot y (.inr i)) * th τ (rot y) 0 = thR (of τ.1) y := by
  rw [th, thR, ← tsum_mul_left]
  refine tsum_congr fun ν => ?_
  rw [ee, ← exp_add]
  congr 1
  simp only [rot, Sum.elim_inl, Sum.elim_inr, dotProduct, mulVec, of_apply, Pi.zero_apply, zero_add, mul_assoc, ← Finset.mul_sum]
  push_cast
  ring

theorem can_neg (τ : sym g) (L : (Fin g → ℂ) ≃L[ℂ] E g) (w : E g) : can τ L (-w) = can τ L w := by
  rw [can, can, map_neg, vth_eq_tsum, vth_eq_tsum, ← (Equiv.neg (Fin g → ℤ)).tsum_eq]
  simp [factor, AppellHumbert₂.CountAux.mult, AppellHumbert₂.CountAux.bil_eq]

end EvenAux
open EvenAux

theorem even : EvenRiemannThetaFunction := by
  intro g Ω hΩ
  obtain ⟨τ, L, hS, hL⟩ := exists_period hΩ
  have h1 : ∀ n : HomologyBasisIndex g → ℤ, lat Ω n = L (pos τ fun i => (rot n i : ℤ)) := fun n => by
    rw [lat, hL]
    congr 2
    ext (i | i) <;> simp [rot]
  refine ⟨of τ.1, fun n => ee (-∑ i, ((rot n (.inl i) : ℤ) : ℝ) * (rot n (.inr i) : ℤ)), can τ L,
    IsSymm.ext fun i j => τ.2 j i, ?_,
    ⟨fun n => ?_, can_ne hS, theta_one.2 (theta_iff.2 ⟨can_diff hS, fun n => funext fun w => ?_⟩), can_neg τ L⟩, funext fun y => ?_⟩
  · refine PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => ?_) fun a ha => ?_
    · simp [τ.2 i j]
    · simpa [dotProduct, mulVec, Finset.mul_sum, mul_assoc] using mem_siegel hS a ha
  · rw [realExpChar_pow, ← ee_two_mul_eq_one (-∑ i, rot n (.inl i) * rot n (.inr i))]
    push_cast
    rfl
  · obtain ⟨z, rfl⟩ := L.surjective w
    rw [h1, sh_can hS, th_int, Pi.smul_apply, smul_eq_mul, can, L.symm_apply_apply]
  · rw [un_eq_sh, hL, ← map_zero L, sh_can hS, ← thR_eq]
    simp [factor, AppellHumbert₂.CountAux.mult, AppellHumbert₂.CountAux.bil_eq]

end AbelianMotives.ClassicalResults₂.PeriodTheorem
