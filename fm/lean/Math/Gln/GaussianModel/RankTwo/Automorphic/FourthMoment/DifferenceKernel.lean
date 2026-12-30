import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Defs
import Gln.GaussianModel.RankTwo.Automorphic.HeckeCharacters.SubgroupSums

noncomputable section
namespace Automorphic.Fourth
open NumberField Finset ComplexConjugate Module GaussianFoundations.HeckeCharacters₂
open Complex (I)
open scoped Classical ContDiff Real
variable {F : Type} [Field F] [NumberField F]

theorem expand_test {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {G : V → ℂ} (c : ContDiff ℝ ∞ G)
    (k : HasCompactSupport G) (A : ℕ) : ∃ C, ∀ {ι : Type} (s : Finset ι) (p : ι → V) (β : ι → ℂ) M,
    (∀ L : V →L[ℝ] ℝ, ‖∑ i ∈ s, β i * ec (L (p i))‖ ≤ M * (1 + ‖L‖) ^ A) → ‖∑ i ∈ s, β i * G (p i)‖ ≤ C * M := by
  obtain ⟨N, C, h⟩ := Abelian.exists_expansion (⊥ : Submodule ℤ V) k A
  obtain ⟨B, t⟩ := Abelian.exists_test c k N
  refine ⟨C * B, fun s p β M le => ?_⟩
  have := h t (G := Unit) (R := fun _ z => z = 0) ⟨rfl, by simp +contextual, by simp⟩ s 1 p β (M := M) fun k L _ => by
    simpa only [Pi.one_apply, map_one, Circle.coe_one, mul_one] using le L
  simpa using this

theorem exists_plane (L : Point F →L[ℝ] ℝ) {B} (h : ∀ z, ‖L z‖ ≤ B * ‖z‖) : ∃ ξ, (∀ v, ‖ξ v‖ ≤ 16 * B) ∧ ∀ z, ec (L z) = plane ξ z := by
  refine ⟨fun v => (2 * π) • ⟨L (Pi.single v 1), -L (Pi.single v I)⟩, fun v => ?_, fun z => ?_⟩
  · have a := h (Pi.single v 1)
    have b := h (Pi.single v I)
    simp only [Pi.norm_single, norm_one, Complex.norm_I, Real.norm_eq_abs] at a b
    grw [norm_smul, Real.norm_of_nonneg (by positivity), Real.pi_le_four, Complex.norm_le_abs_re_add_abs_im]
    simp only [abs_neg]; linarith
  · have (v : InfinitePlace F) : Pi.single v (z v) = (z v).re • (Pi.single v 1 : Point F) + (z v).im • (Pi.single v I : Point F) := by
      ext w; by_cases e : w = v <;> simp [e]
    conv_lhs => rw [← univ_sum_single z]
    rw [ec, plane, map_sum, mul_sum]
    congr 4 with v
    simp [this]; ring

theorem plane_add (ξ ξ' z : Point F) : plane (ξ + ξ') z = plane ξ z * plane ξ' z := by
  simp only [plane, Pi.add_apply, add_mul, Complex.add_re, sum_add_distrib, Complex.ofReal_add, Complex.exp_add]

theorem conj_plane (ξ z : Point F) : conj (plane ξ z) = plane (-ξ) z := by
  simp only [plane, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Pi.neg_apply, neg_mul, Complex.neg_re, sum_neg_distrib,
    Complex.ofReal_neg, mul_neg]

theorem plane_div (ξ η z z' : Point F) : plane ξ ((z - z') / η) = plane (ξ / η) z * plane (-(ξ / η)) z' := by
  simp only [plane, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, ← sum_add_distrib, ← Complex.add_re]
  congr 4 with v; congr 1; simp; ring

variable (F) in
def sector (c : ℝ) : Set (Point F) := Metric.closedBall 0 c ∩ ⋂ v, {z | |(z v).im| ≤ 1}

variable {w : Point F → ℂ} (s : ContDiff ℝ ∞ w) (k : HasCompactSupport w)
include s k

theorem exists_third (c : ℝ) : ∃ G : (Point F × Point F) × Point F → ℂ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
    ∀ z ∈ sector F c, ∀ z' ∈ sector F c, ∀ η : Point F, G ((z, z'), (z - z') / η) = w fun v => ((z v).exp - (z' v).exp) / η v := by
  let D (p : Point F × Point F) : Point F := fun v => (p.2 v).exp * dslope Complex.exp 0 (p.1 v - p.2 v)
  have e (x : ℂ) : x * dslope Complex.exp 0 x = x.exp - 1 := by simpa using sub_smul_dslope Complex.exp 0 x
  have : ContDiff ℝ ∞ (dslope Complex.exp 0) := (Differentiable.contDiff <| differentiableOn_univ.1 <|
    (Complex.differentiableOn_dslope Filter.univ_mem).2 Complex.differentiable_exp.differentiableOn).restrict_scalars ℝ
  have d : ContDiff ℝ ∞ D := by fun_prop
  have K : IsCompact (sector F c) := (isCompact_closedBall ..).inter_right (isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop))
  obtain ⟨W, a, b, sub, one⟩ := Family.exists_cutoff (K.prod K) (U := ⋂ v, {p | D p v ≠ 0}) (f := fun _ => (1 : ℂ))
    (isOpen_iInter_of_finite fun v => isOpen_ne_fun ((continuous_apply v).comp d.continuous) continuous_const)
    (fun p m => Set.mem_iInter.2 fun v => mul_ne_zero (Complex.exp_ne_zero _) fun z => by
      have h := e (p.1 v - p.2 v)
      have x := abs_le.1 (Set.mem_iInter.1 m.1.2 v).out
      have y := abs_le.1 (Set.mem_iInter.1 m.2.2 v).out
      have := Real.pi_gt_three
      have l := Complex.log_exp (x := p.1 v - p.2 v) (by simp only [Complex.sub_im]; linarith) (by simp only [Complex.sub_im]; linarith)
      rw [z, mul_zero, eq_comm, sub_eq_zero] at h
      rw [← l, h] at z; simp at z) fun _ _ => contDiffAt_const
  have n {p} (m : p ∈ tsupport W) (v) : D p v ≠ 0 := Set.mem_iInter.1 (sub m) v
  refine ⟨fun x => W x.1 * w (D x.1 * x.2), by fun_prop, .of_support_subset_isCompact ((b.prod k).image_of_continuousOn
    (f := fun x => (x.1, x.2 / D x.1)) ?_) fun x h => ?_, fun z m z' m' η => ?_⟩
  · have := d.continuous
    exact continuousOn_fst.prodMk (continuousOn_pi.2 fun v => .div (by fun_prop) (by clear_value D; fun_prop) fun x m => n m.1 v)
  · have m := subset_tsupport W (left_ne_zero_of_mul h)
    exact ⟨(x.1, D x.1 * x.2), ⟨m, subset_tsupport w (right_ne_zero_of_mul h)⟩, Prod.ext rfl (funext fun v => mul_div_cancel_left₀ _ (n m v))⟩
  · simp only [one (z, z') ⟨m, m'⟩, one_mul]
    congr 1 with v
    simp only [D, Pi.mul_apply, Pi.div_apply, Pi.sub_apply]
    rw [← mul_div_assoc, mul_assoc, mul_comm (dslope ..), e, Complex.exp_sub]; field_simp

theorem expand_difference (c : ℝ) {r : ℝ} (p : 0 ≤ r) : ∃ C, ∀ η : Point F, (∀ v, ‖η v‖ ∈ Set.Ioc 0 r) →
    ∀ {ι : Type} (s : Finset ι) (z z' : ι → Point F) (β : ι → ℂ) M, (∀ i, β i ≠ 0 → z i ∈ sector F c ∧ z' i ∈ sector F c) →
    (∀ R ≥ 1, ∀ ξ ξ', (∏ v, ‖η v‖ ^ v.mult) * size ξ ≤ R → (∏ v, ‖η v‖ ^ v.mult) * size ξ' ≤ R →
      ‖∑ i ∈ s, β i * (plane ξ (z i) * conj (plane ξ' (z' i)))‖ ≤ M * R ^ 4) →
    ‖∑ i ∈ s, β i * w fun v => ((z i v).exp - (z' i v).exp) / η v‖ ≤ C * M := by
  obtain ⟨G, s, k, e⟩ := exists_third s k c
  obtain ⟨C, h⟩ := expand_test s k (finrank ℚ F * 4)
  refine ⟨C * (16 * r + 16) ^ (finrank ℚ F * 4), fun η m ι s z z' β M mem le => ?_⟩
  rw [mul_assoc]
  refine le_of_eq_of_le (congrArg _ (sum_congr rfl fun i _ => ?_)) (h s (fun i => ((z i, z' i), (z i - z' i) / η)) β _ fun L => ?_)
  · by_cases n : β i = 0
    · simp [n]
    · rw [e _ (mem i n).1 _ (mem i n).2]
  obtain ⟨ξ₁, l₁, e₁⟩ := exists_plane (L ∘L .inl .. ∘L .inl ..) (B := ‖L‖) fun z => (L.le_opNorm _).trans (by simp)
  obtain ⟨ξ₂, l₂, e₂⟩ := exists_plane (L ∘L .inl .. ∘L .inr ..) (B := ‖L‖) fun z => (L.le_opNorm _).trans (by simp)
  obtain ⟨ξ₃, l₃, e₃⟩ := exists_plane (L ∘L .inr ..) (B := ‖L‖) fun z => (L.le_opNorm _).trans (by simp)
  have := norm_nonneg L
  have sz (ξ : Point F) (l : ∀ v, ‖ξ v‖ ≤ 16 * ‖L‖) : (∏ v, ‖η v‖ ^ v.mult) * size (ξ + ξ₃ / η) ≤ ((16 * r + 16) * (1 + ‖L‖)) ^ finrank ℚ F := by
    simp only [size, ← prod_mul_distrib, ← mul_pow, ← InfinitePlace.sum_mult_eq, ← prod_pow_eq_pow_sum]
    gcongr 2 with v
    grw [Pi.add_apply, norm_add_le, Pi.div_apply, norm_div, mul_add, mul_add, mul_div_cancel₀ _ (m v).1.ne', (m v).2, l, l₃]
    nlinarith
  convert le _ (one_le_pow₀ (by nlinarith)) _ _ (sz ξ₁ l₁) (sz (-ξ₂) (by simpa)) using 1
  · congr 2 with i
    rw [conj_plane, neg_add, neg_neg, plane_add, plane_add, mul_mul_mul_comm, ← plane_div, ← e₁, ← e₂, ← e₃, ← additiveCharacter_add₂, ← additiveCharacter_add₂]
    simp [← map_add]
  · rw [← pow_mul, mul_pow]; ring

end Automorphic.Fourth
