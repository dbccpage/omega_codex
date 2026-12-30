import Gln.GaussianModel.TensorProducts.Polarisation.QuadraticErrorBoundsCost.NegligibleClasses
import Gln.GaussianModel.TensorProducts.Polarisation.QuadraticErrorBoundsCost.BaseFactorTerms
import Gln.GaussianModel.TensorProducts.Polarisation.QuadraticErrorBoundsCost.Errors

noncomputable section
namespace GaussianTensorProducts.Polar
open Grand.Limit Filter Real Topology

variable {I : Type} {n : I → ℕ} [Fintype I]

namespace IsPolarisationBoundedCost
variable {P ι : Type} [Setting I n P] {R : ι → ℝ} {H : ι → P → ℝ} {x y : ι → Cls P}

theorem tendsto_big : Tendsto (fun i => big (R i)) (large R) atTop := tendsto_comap

theorem tendsto_zero {δ : ι → ℝ} (h : Negligible R δ) : Tendsto δ (large R) (𝓝 0) :=
  Negligible.tendsto (by simpa only [Negligible, big_big] using h) tendsto_big

variable (R) in
def ErrorTendsToZero (H : ι → P → ℝ) (y : ι → Cls P) : Prop := ∃ γ, Tendsto γ (large R) (𝓝 0) ∧ ∀ i, IsPolarisationBoundedCost (H i) (γ i) (y i)

theorem ErrorTendsToZero.add : ErrorTendsToZero R H x → ErrorTendsToZero R H y → ErrorTendsToZero R H fun i => x i + y i
  | ⟨_, a, h⟩, ⟨_, b, k⟩ => ⟨_, by simpa using (a.add b).const_mul (2 ^ power P), fun i => (h i).add (k i)⟩

theorem ErrorTendsToZero.of_le {γ : ι → ℝ} (h : ∀ i, IsPolarisationBoundedCost (H i) (γ i) (y i)) (l : ∀ i, γ i * big (R i) ≤ 1) : ErrorTendsToZero R H y :=
  ⟨_, tendsto_big.const_div_atTop 1, fun i => (h i).le ((le_div_iff₀ (big_pos _)).2 (l i))⟩

theorem exists_tiny {k} {ξ : ι → Cls P} {Λ : ι → ℝ} (g : ∀ i, ξ i ∈ grade P k) (a : IsNegligibleClass R x) (b : IsNegligibleClass R y) (bΛ : Bounded R Λ) (pos : ∀ i, 0 < Λ i) :
    ∃ E : ι → P → ℝ, (∀ i, IsConvex (E i)) ∧ (∀ i, SizeLE (E i) (Λ i)⁻¹) ∧ ∀ H : ι → P → ℝ, BoundedSize R H → (∀ i, IsConvex fun p => H i p - E i p) →
      (∀ i, ξ i ∈ dominated (H i) k) ∧ ErrorTendsToZero R H fun i => x i + y i * cl (E i) := by
  obtain ⟨⟨δ, d, -, a⟩, δ', d', -, b⟩ := And.intro (exists_negligible_bound_mul_effective a) (exists_negligible_bound_mul_effective b)
  obtain ⟨K, c, ⟨Q, q, s⟩, h⟩ := a.and b
  choose L c' s' dom using fun i => exists_dominated (g i)
  have sum (i) := ((s i).add (s' i)).mono (le_big _)
  have o (i) := big_pos (Q i + 1)
  obtain ⟨m, bm, em⟩ : ∃ m : ι → ℝ, Bounded R m ∧ ∀ i, m i = big (Λ i) * (2 * big (Q i + 1)) := ⟨_, by bounded, fun _ => rfl⟩
  have one (i) : 1 ≤ m i := em i ▸ one_le_mul_of_one_le_of_one_le (one_le_big _) (by linarith [one_le_big (Q i + 1)])
  have pm (i) := one_pos.trans_le (one i)
  have z (i) := (inv_pos.2 (pm i)).le
  have cm (i) := (isConvex_majorant (P := P)).const_mul (o i).le
  have cE (i) := (((c i).add (c' i)).add (cm i)).const_mul (z i)
  refine ⟨_, cE, fun i => (((sum i).add (sizeLE_majorant.const_mul (o i).le)).const_mul (z i)).mono ?_, fun H ⟨M, bM, sH⟩ rest => ?_⟩
  · have := o i; have := pos i; have := big_pos (Λ i)
    exact le_trans (le_of_eq (by rw [em]; field_simp; ring)) (inv_anti₀ (pos i) (le_big _))
  have all (i) : IsConvex fun p => m i * H i p - (K i p + L i p) := (((rest i).const_mul (pm i).le).add (cm i)).congr fun _ => by have := pm i; field_simp; ring
  have cost (i) := h i _ (summand_left (all i) (c' i))
  have size (i) := ((sH i).const_mul (pm i).le).mono (le_big _)
  exact ⟨fun i => dom i _ _ (pm i) (summand_right (all i) (c i)), ErrorTendsToZero.add
    ⟨_, tendsto_zero ((bm.pow 2).mul_negligible (d.mul_bounded ((bm.mul bM).big.pow _))), fun i =>
      (scale (pm i) ((cost i).1 _ (size i) (one_le_big _) 1 (one_mem _))).congr (mul_one _)⟩
    ⟨_, tendsto_zero ((bm.pow 2).mul_negligible (d'.mul_bounded ((bm.mul bM).big.pow _))), fun i => scale (pm i) ((cost i).2 _ (size i) (one_le_big _) _
      (mem_effective (((cE i).dominates.mono (rest i)).enlarge (one i)) fun p => mul_nonneg (z i) (by linarith [(sum i).neg_le p])))⟩⟩

end IsPolarisationBoundedCost

open IsPolarisationBoundedCost in
theorem exists_sign (P : Type) [Setting I n P] (A : Type) [Fintype A] : ∃ C : ℕ, ∀ {ι : Type} {R : ι → ℝ} {H Y Y' : ι → P → ℝ} {ξ : ι → Cls P} {a : A → ι → ℂ} {t k ε : A → ι → ℝ}
    {y : A → ι → Cls P}, (∀ i, IsConvex (H i)) → BoundedSize R H → IsBase R Y → IsBase R Y' → (∀ i, ξ i ∈ grade P (half n)) → Bdd R ξ → Admits R H ξ →
    (∀ e, Bounded R (a e) ∧ Bounded R (fun i => exp |t e i|) ∧ Bounded R (k e) ∧ Bounded R (ε e) ∧ ∀ i, 0 ≤ ε e i) →
    (∀ e, HasGaugedErrorSizePrice R H Y Y' (t e) (k e) (ε e) (y e)) → Based R H (fun i p => Y i p + Y' i p) (fun i => cl (H i) * ξ i - ∑ e, a e i • y e i) →
    Based R H Y' (fun i => cl (Y i) * ξ i) → IsNegligibleClass R (fun i => cl (Y' i) * ξ i) →
    ∀ᶠ i in large R, -(1 + ∑ e, ‖a e i‖ ^ 2 * exp (-(half n * t e i)) * (ε e i * big (k e i) ^ C)) ≤ (-1) ^ half n * (deg (ξ i * star (ξ i))).re := by
  obtain ⟨C, poly⟩ := (show Bounded (fun k => k) fun k => 2 ^ power P * big (Fintype.card A) ^ power P * growth P k by unfold growth; bounded).exists_le
  refine ⟨C, fun {ι R H Y Y' ξ a t k ε y} cH sH base base' g _ admits bounds priced first second third => ?_⟩
  choose ba bt bk be pos using bounds
  obtain ⟨Q, x, q, near, cost⟩ := of_based first cH sH (base.add base')
  obtain ⟨Q', x', q', near', cost'⟩ := of_based second cH sH base'
  have up {Q : ι → ℝ} (b : Bounded R Q) : ∃ M : ι → ℝ, Bounded R M ∧ (∀ i, 0 < M i) ∧ ∀ i, Q i ≤ M i := ⟨_, b.big, fun _ => big_pos _, fun _ => le_big _⟩
  obtain ⟨M, bM, pM, lM⟩ := up (q.mul Bounded.self.big)
  obtain ⟨M', bM', pM', lM'⟩ := up (((bM.pow 2).mul q').mul Bounded.self.big)
  have low := (base.add base').const_mul bM (pM · |>.le)
  have low' := base'.const_mul bM' (pM' · |>.le)
  have huge := low.add low'
  obtain ⟨Q₀, x₀, q₀, near₀, cost₀⟩ := of_admits (admits.mono fun i => (huge.1 i).congr fun p => (add_sub_cancel_left (H i p) _).symm)
    (fun i => (cH i).add (huge.1 i)) (sH.add huge.2)
  choose T bT gauge using fun e => size_gauge (P := P) (R := R) (t := (-t e ·)) (by simpa using bt e)
  obtain ⟨Λ, bΛ, pΛ, lΛ⟩ := up ((Bounded.const 1).max ((q₀.mul Bounded.self.big).max (.sum (s := .univ) fun e _ => bT e)))
  simp only [max_le_iff] at lΛ
  have one (i) := inv_le_one_of_one_le₀ (lΛ i).1
  obtain ⟨E, cE, sE, tiny⟩ := exists_tiny g ((near.add (near'.smul bM.ofReal)).add (third.smul (bM.add bM').ofReal)) near₀ bΛ pΛ
  have size := (sH.add ⟨_, .const 1, fun i => (sE i).mono (one i)⟩).add huge.2
  obtain ⟨dom, cheap⟩ := tiny _ size fun i => ((cH i).add (huge.1 i)).congr fun _ => by ring
  obtain ⟨γ, lim, small⟩ := ((cheap.add (.of_le (fun i => cost i _ (pM i) _ _ (huge.low i) (by simpa using low'.1 i) (cE i) ((sE i).mono (one i))) fun i => by
    rw [div_mul_eq_mul_div]; exact div_le_one_of_le₀ (lM i) (pM i).le)).add
    (.of_le (fun i => (cost' i _ (pM' i) _ _ (huge.low i) (by simpa using low.1 i) (cE i) ((sE i).mono (one i))).smul (M i)) fun i => by
      rw [Complex.norm_real, norm_eq_abs, sq_abs, mul_div, div_mul_eq_mul_div]; exact div_le_one_of_le₀ (lM' i) (pM' i).le)).add
    (.of_le (fun i => (cost₀ i _ _ (one i) (cE i) (sE i)).of_eq fun _ => add_right_comm ..) fun i => by
      rw [mul_right_comm]; exact mul_inv_le_one_of_le₀ (lΛ i).2.1 (pΛ i).le)
  choose δ d err using fun e => price_exists_negligible_errorBound (priced e) (bt e) (bk e) (be e) (pos e) bM (bM.add bM') cH cE (fun i p => by
    have l := ((gauge e i).mono ((Finset.single_le_sum (fun e _ => (gauge e i).nonneg) (Finset.mem_univ e)).trans (lΛ i).2.2)).le (flow (t e i) p)
    simp only [flow_flow, neg_add_cancel, flow_zero] at l
    exact ((sE i).abs_le p).trans ((inv_mul_le_iff₀ (pΛ i)).2 l)) (fun _ _ => by ring) size fun i => ((cE i).add (huge.1 i)).congr fun _ => by ring
  have total := ((((tendsto_zero (.sum (s := .univ) fun e _ => ((ba e).norm.pow 2).mul_negligible (d e))).const_mul (big (Fintype.card A) ^ power P)).add lim).const_mul
    (2 ^ power P)).eventually_le_const (u := 1) (by simp)
  refine total.mono fun i l => sign (((cH i).add (cE i)).add (huge.1 i)) (g i) (dom i)
    ((((sum (fun e => (err e i).smul (a e i)) (one_le_big _) (le_big _)).add (small i)).le ?_).congr ?_)
  · grw [← l, ← Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (poly (k e i)) (pos e i))
      (mul_nonneg (sq_nonneg ‖a e i‖) (exp_pos (-(half n * t e i))).le)]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [add_rotate]
    exact add_le_add le_rfl (Finset.sum_le_sum fun e _ => le_of_eq (by ring))
  simp only [cl_add, cl_mul, Algebra.smul_def (R := ℂ), Complex.ofReal_add, map_add]
  ring

end GaussianTensorProducts.Polar
