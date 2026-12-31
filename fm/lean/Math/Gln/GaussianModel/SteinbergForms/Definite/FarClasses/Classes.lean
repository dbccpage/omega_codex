import Gln.GaussianModel.SteinbergForms.Definite.FarClasses.MeanProduct
import Gln.GaussianModel.SteinbergForms.Crossing.Averaging.Main

noncomputable section
namespace SteinbergForms.Definite.Far
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Matrix Descent Cyc Crossing MeasureTheory

section
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] [IsRich E]
  {𝔰 : Scope C E} {𝓜 : Model 𝔰} {e : 𝔾c → ℝ} {N : Wide}

variable (𝔰 N) in
@[simps] def toSym : pairs N C →* 𝔰.Sym where
  toFun s := ⟨((1, s.1.1), s.1.2), 𝔰.pair_mem s.2.1 (N.le_units s.2.2)⟩
  map_one' := rfl
  map_mul' _ _ := Subtype.ext (by simp)

variable {B : Basis 𝓜 e} {ρ : pairs N C →* Matrix (Fin B.r) (Fin B.r) ℝ} (h : B.Represents (toSym 𝔰 N) ρ)

def shrink (s : pairs N C) : ℝ := Real.exp (-(3 * m / 2) * C.Z.pos s.1.1)

include h in
theorem transpose_mul_inv (s) : (shrink s • ρ s)ᵀ * B.matrix⁻¹ * (shrink s • ρ s) = B.matrix⁻¹ := by
  have u := B.det_ne.isUnit
  have k : (shrink s • ρ s) * B.matrix * (shrink s • ρ s)ᵀ = B.matrix := by
    simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, h.multiplies, smul_smul]
    convert one_smul ℝ B.matrix
    simp [shrink, DimGroup.vol, ← Real.exp_nat_mul, ← Real.exp_add]; ring
  generalize shrink s • ρ s = a at k
  refine (inv_eq_right_inv ?_).symm
  rw [← mul_assoc, mul_eq_one_comm, ← mul_assoc, ← mul_assoc, k]; exact mul_nonsing_inv _ u

abbrev classes : Classes N C where
  r := B.r
  dot := Matrix.toLinearMapₛₗ₂' ℂ _ _ (B.matrix⁻¹.map Complex.ofReal)
  ρ := Complex.ofRealHom.mapMatrix.toMonoidHom.comp ⟨⟨fun s => shrink s • ρ s, by simp [shrink]⟩, fun s t => by
    simp [shrink, C.Z.pos_mul, mul_add, Real.exp_add, smul_smul, mul_comm]⟩
  continuous := Continuous.matrix_map (Continuous.smul (by unfold shrink; fun_prop) h.continuous) Complex.continuous_ofReal
  dot_act s v w := by
    have k (M : Matrix _ _ ℂ) (v w : Fin B.r → ℂ) : Matrix.toLinearMapₛₗ₂' ℂ (starRingEnd ℂ) (.id ℂ) M v w = star v ⬝ᵥ M *ᵥ w := by
      simp [toLinearMapₛₗ₂'_apply, dotProduct, mulVec, Finset.mul_sum, mul_comm (w _)]
    rw [k, k, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    conv_rhs => rw [← transpose_mul_inv h s]
    congr 2; ext
    change (((shrink s • ρ s).map Complex.ofReal)ᴴ * B.matrix⁻¹.map Complex.ofReal * (shrink s • ρ s).map Complex.ofReal) _ _ = _
    generalize shrink s • ρ s = a; simp [mul_apply]

theorem classes_dot (v w) : (classes h).dot v w = ∑ a, ∑ b, Star.star (v a) * B.matrix⁻¹ a b * w b := by
  simp [toLinearMapₛₗ₂'_apply, mul_assoc, mul_comm (w _)]

theorem classes_act (s v a) : ((classes h).ρ s *ᵥ v) a = shrink s * ∑ b, ρ s a b * v b := by simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

end

open Spread
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor Fn] [Complete Fn] [IsRich Fn]
  {𝔰 : Scope C E} {𝓜₀ : Model 𝔰} [𝓜₀.S.Smooth] {e : 𝔾c → ℝ} {B : Basis 𝓜₀ e} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E' : Lin} [Tensor E'] [Complete E']
  {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜 : 𝓕.Framed}
  (W : Spread B 𝓜) {N : Wide} {S : Set Site} {size : ℝ} {U : Subgroup (inert 𝔰)} {lift : U → Φ} {y : Cyc (FieldUltrapower B.𝒰 B.K) 𝓜₀.v.toGround} {t : ℕ → E'.Sub Unit}

variable [IsRich E']

variable [𝓜.S.Smooth] {ρ : pairs N C →* Matrix (Fin B.r) (Fin B.r) ℝ}

theorem proportional (int : Integrable e) (symm : ∀ g, e g⁻¹ = e g) (rep : B.Represents (toSym 𝔰 N) ρ) (closed : IsClosed (U : Set (inert 𝔰))) (still : Still B U)
    (lifts : ∀ x, W.Lifts (lift x) (ofInert x)) (keeps : ∀ u g, e ((𝔰.functions.scaling (toSym 𝔰 N u)).aut g) = e g) (count : S.Countable) (b : W.Bundle y size t S)
    (small : ∀ u, ((𝔰.functions.scaling (toSym 𝔰 N u)).app y.cell).supp ⊆ 𝓜₀.S.nhd)
    {T : Bool → Track 𝓜 n S} {u : Bool → pairs N C} {φ : Bool → Φ} {d : Bool → Width} {ξ : Bool → (Fin B.r → ℝ) × ℝ} {v : Bool → ℝ} {c : ℝ} {𝒱 : Ultrafilter ℕ}
    (l : ∀ k, W.Lifts (φ k) (toSym 𝔰 N (u k))) (eq : v = fun k => grown (Cyc.size 𝔾c Unit size) (toSym 𝔰 N (u k)))
    (wide : ∀ k, (T k).Wide (Cyc.size 𝔾c Unit (v k)) (d k)) (linear : ∀ k, W.Linear (T k) (v k) (d k) (ξ k))
    (same : ∀ z t, W.Bundle z (Cyc.size 𝔾c Unit size) t S → z.cell = y.cell →
      ∀ g, letI f (k) (j : ℕ × ℕ) := (T k).far (Cyc.size 𝔾c Unit (v k)) (d k) j.2 (𝓕.act (φ k) (𝓕.translate g (W.fn z (t j.1))))
      Tendsto (fun j => f true j - c * f false j) (Filter.curry B.𝒰 (𝒱 : Filter ℕ)) (𝓝 0))
    (mix : ∀ s : Finset (Fn.Sub Unit), (∀ A ∈ s, On S A) → ∀ ε > 0, ∃ (α : Type) (_ : Fintype α) (r : α → ℝ) (x : α → U), (0 ≤ r ∧ ∑ k, r k = 1) ∧
      ∀ k, ∀ A ∈ s, (T k).Mixes r (fun j => 𝓕.act (φ k) (𝓕.act (lift (x j)) A)) ε) :
    letI f (k) := value B y ((𝔾c.vol (𝔰.functions.scaling (toSym 𝔰 N (u k))).scale)⁻¹ • ρ (u k) *ᵥ (ξ k).1, (ξ k).2); f true = c * f false := by
  classical
  have := Unbounded.of_le_atTop B.le_atTop
  choose z bz cell cz near using W.exists_conjugate closed still lifts b
  choose Y conj fn val using fun k => (l k).exists_conjugates lifts rfl count b bz (fun x => cell x ▸ small _) near
  subst eq
  replace val (k x) := val k (linear k) x
  choose σ _ ext bundle val using val
  replace val (k x) := ((val k x).trans (value_sym (coords_sym symm rep rfl (bz x).whole (ext k x) (bundle k x) (keeps _)) _)).trans (cz ..)
  have aut (g) : (𝔰.functions.scaling (toSym 𝔰 N ((u false)⁻¹ * u true))).aut ((𝓕.scaling (φ false)).aut g) = (𝓕.scaling (φ true)).aut g := by
    rw [W.ext.scaling_eq, W.ext.scaling_eq, (l _).1, (l _).1, ← 𝔰.functions.aut_mul, ← map_mul, mul_inv_cancel_left]
  refine (wide true).proportional (𝒱 := 𝒱) (conj true) (wide false) (conj false) B.le_atTop int (val true) (val false) _ (keeps ((u false)⁻¹ * u true))
    (fun x => (𝓕.scaling (φ false)).aut.surjective.forall.2 fun g => ?_) fun s i ε p => ?_
  · simpa only [aut, fn, 𝓕.act_translate] using same _ _ (bz x) (cell x) g
  obtain ⟨α, _, r, x, one, k⟩ := mix (s.image fun g => 𝓕.translate ((𝓕.scaling (φ false)).aut.symm g) (W.fn y (t i))) (Finset.forall_mem_image.2 fun _ _ =>
    SitedFieldEmbedding.on _ (by simpa using (conj true).on i 1)) ε p
  refine ⟨α, _, r, x, one, (𝓕.scaling (φ false)).aut.surjective.forall.2 fun g m => ?_⟩
  have fix (x g) : (𝓕.scaling (lift x)).aut g = g := by rw [W.ext.scaling_eq, (lifts x).1, scaling_inert]; rfl
  replace k (j) := k j _ (Finset.mem_image_of_mem _ m)
  simp only [𝓕.act_translate, fix, ContinuousMulEquiv.symm_apply_apply] at k
  exact aut g ▸ ⟨k true, k false⟩

end SteinbergForms.Definite.Far
