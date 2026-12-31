import Gln.Motives.Weights.Statement

noncomputable section
namespace Weights.LFunction
open Weights.Statement NumberField Filter Topology Complex Asymptotics MeasureTheory

def half (c : ℝ) : Set ℂ := {z | c < z.re}

@[simp] theorem mem_half {c : ℝ} {z : ℂ} : z ∈ half c ↔ c < z.re := Iff.rfl

theorem isOpen_half (c : ℝ) : IsOpen (half c) := isOpen_lt continuous_const continuous_re

theorem isPreconnected_half (c : ℝ) : IsPreconnected (half c) := (convex_halfSpace_re_gt c).isPreconnected

theorem isExactOn_half {c : ℝ} {f : ℂ → ℂ} (hf : ∀ z, c < z.re → DifferentiableAt ℂ f z) :
    IsExactOn f (half c) := by
  have hd : DifferentiableOn ℂ (fun u : ℂ => f (c + (1 + u) / (1 - u)) * (2 / (1 - u) ^ 2)) (Metric.ball 0 1) := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    have ne : 1 - u ≠ 0 := fun h => by rw [← sub_eq_zero.1 h] at hu; simp at hu
    refine (DifferentiableAt.mul ((hf _ ?_).comp u (by fun_prop (disch := assumption)))
      (by fun_prop (disch := exact pow_ne_zero _ ne))).differentiableWithinAt
    have h1 : normSq u < 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
    rw [add_re, ofReal_re, lt_add_iff_pos_right, div_re, ← add_div]
    refine div_pos ?_ (normSq_pos.2 ne)
    simp only [normSq_apply, add_re, one_re, sub_re, add_im, one_im, sub_im] at h1 ⊢
    nlinarith
  obtain ⟨G, hG⟩ := hd.isExactOn_ball
  refine ⟨fun z => G ((z - c - 1) / (z - c + 1)), fun z hz => ?_⟩
  rw [mem_half] at hz
  have ne : z - c + 1 ≠ 0 := fun h => by have := congrArg re h; simp at this; linarith
  have mem : (z - c - 1) / (z - c + 1) ∈ Metric.ball 0 1 := by
    rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 ne)]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    simp only [← normSq_eq_norm_sq, normSq_apply, add_re, one_re, sub_re, add_im, one_im, sub_im, ofReal_re, ofReal_im]
    nlinarith
  have h := ((hasDerivAt_id' z).sub_const (c : ℂ))
  refine ((hG _ mem).comp z ((h.sub_const 1).fun_div (h.add_const 1) ne)).congr_deriv ?_
  have e1 : 1 - (z - c - 1) / (z - c + 1) = 2 / (z - c + 1) := by field_simp; ring
  have e2 : c + (1 + (z - c - 1) / (z - c + 1)) / (2 / (z - c + 1)) = z := by field_simp; ring
  beta_reduce
  rw [e1, e2]
  field_simp
  ring

theorem exists_LSeries {f : ℕ → ℂ} {C : ℕ}
    (h : (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n) =O[atTop] fun x : ℝ => √x * Real.log x ^ C) :
    ∃ g : ℂ → ℂ, (∀ s, 1 / 2 < s.re → DifferentiableAt ℂ g s) ∧
      ∀ s, 1 < s.re → LSeriesSummable f s → LSeries f s = g s := by
  set A := fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n with hA
  have big {r : ℝ} (hr : 1 / 2 < r) : A =O[atTop] fun x : ℝ => x ^ r := by
    refine h.trans (((isBigO_refl (fun x : ℝ => √x) atTop).mul
      (isLittleO_log_rpow_rpow_atTop C (sub_pos.2 hr)).isBigO).congr' (by simp) ?_)
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx, add_sub_cancel]
  have zero {x : ℝ} (hx : x < 1) : A x = 0 := by simp [hA, Nat.floor_eq_zero.2 hx]
  refine ⟨fun s => s * mellin A (-s), fun s hs => ?_, fun s hs hS => ?_⟩
  · obtain ⟨r, h1, h2⟩ := exists_between hs
    refine differentiableAt_id.mul ((mellin_differentiableAt_of_isBigO_rpow (a := -r) (b := -s.re - 1) ?_
      (by simpa using big h1) (by simpa) ?_ (by simp)).comp s differentiableAt_id.neg)
    · simpa using (locallyIntegrableOn_mul_sum_Icc f (m := 1) le_rfl
        (locallyIntegrableOn_const 1)).mono_set Set.Ioi_subset_Ici_self
    · exact EventuallyEq.trans_isBigO (f₂ := fun _ => (0 : ℂ))
        (nhdsWithin_le_nhds ((eventually_lt_nhds one_pos).mono fun x => zero)) (isBigO_zero _ _)
  · rw [LSeries_eq_mul_integral f zero_le_one hs hS
      (by simpa [hA, Function.comp_def] using (big (r := 1) (by norm_num)).comp_tendsto tendsto_natCast_atTop_atTop),
      ← integral_Ici_eq_integral_Ioi]
    refine congrArg _ ?_
    rw [mellin, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ici 1) (t := Set.Ioi (0 : ℝ))
      measurableSet_Ioi (Set.Ici_subset_Ioi.2 one_pos) fun x hx => by rw [zero (not_le.1 hx.2), smul_zero]]
    congr 1 with t
    rw [smul_eq_mul, mul_comm, neg_add']

variable {K : Type} [Field K] [NumberField K]

theorem two_le_placeNorm (v : Place K) : 2 ≤ ResidueFieldSize v := HeightOneSpectrum.one_lt_absNorm v

theorem one_lt_placeNorm₅ (v : Place K) : (1 : ℝ) < ResidueFieldSize v := mod_cast two_le_placeNorm v

theorem placeNorm_pos₅ (v : Place K) : (0 : ℝ) < ResidueFieldSize v := one_pos.trans (one_lt_placeNorm₅ v)

theorem placeNorm_cast_ne_zero (v : Place K) : (ResidueFieldSize v : ℂ) ≠ 0 := mod_cast (placeNorm_pos₅ v).ne'

theorem norm_placeNorm_cpow_neg (v : Place K) (z : ℂ) : ‖(ResidueFieldSize v : ℂ) ^ (-z)‖ = (ResidueFieldSize v : ℝ) ^ (-z.re) :=
  norm_natCast_cpow_of_pos (mod_cast placeNorm_pos₅ v) _

theorem differentiable_placeNorm_cpow_neg (v : Place K) : Differentiable ℂ fun z : ℂ => (ResidueFieldSize v : ℂ) ^ (-z) :=
  differentiable_neg.const_cpow (.inl (placeNorm_cast_ne_zero v))

theorem finite_placeNorm_le (n : ℕ) : {v : Place K | ResidueFieldSize v ≤ n}.Finite :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).preimage
    (f := IsDedekindDomain.HeightOneSpectrum.asIdeal) fun _ _ _ _ => IsDedekindDomain.HeightOneSpectrum.ext

theorem summable_placeNorm_rpow {s : ℝ} (hs : s < -1) : Summable fun v : Place K => (ResidueFieldSize v : ℝ) ^ s := by
  have L : LSeriesSummable (fun n => ((Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) : ℂ)) (-s : ℝ) := by
    refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1) ?_ (fun _ => Nat.cast_nonneg _) zero_le_one
      (by simp; linarith)
    simp only [Real.rpow_one]
    refine (isBigO_of_le _ fun n => ?_).trans (isBigO_of_div_tendsto_nhds
      (f := fun n : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ (n : ℝ)} : ℝ))
      ((eventually_gt_atTop 0).mono fun n hn h => by simp [hn.ne'] at h) _
      ((Ideal.tendsto_norm_le_div_atTop K).comp tendsto_natCast_atTop_atTop))
    simp only [← Nat.cast_sum, Real.norm_natCast, Nat.cast_le]
    rw [← Finset.card_preimage_eq_sum_card_image_eq fun k _ => Ideal.finite_setOfPred_absNorm_eq k]
    exact Nat.card_mono (Ideal.finite_setOfPred_absNorm_le n) fun I (hI : Ideal.absNorm I ∈ Finset.Icc 1 n) =>
      show Ideal.absNorm I ≤ n from (Finset.mem_Icc.1 hI).2
  have all : Summable fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ s := by
    rw [← (Equiv.sigmaFiberEquiv fun I : Ideal (𝓞 K) => Ideal.absNorm I).summable_iff,
      summable_sigma_of_nonneg fun _ => by dsimp; positivity]
    have fin (n) : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := Ideal.finite_setOfPred_absNorm_eq n
    refine ⟨fun n => .of_finite, L.norm.congr fun n => ?_⟩
    rw [tsum_congr (g := fun _ => (n : ℝ) ^ s) fun I => by simp [I.2], tsum_const, LSeries.norm_term_eq]
    split_ifs with h
    · simp [h, Real.zero_rpow (by linarith : s ≠ 0)]
    · simp [Real.rpow_neg]
  exact all.comp_injective (i := IsDedekindDomain.HeightOneSpectrum.asIdeal)
    fun _ _ => IsDedekindDomain.HeightOneSpectrum.ext

theorem holomorphic_tsum {ι : Type} {F : ι → ℂ → ℂ} {x : ℝ} (hF : ∀ v z, x < z.re → DifferentiableAt ℂ (F v) z)
    (hu : ∀ y > x, ∃ u : ι → ℝ, Summable u ∧ ∀ v z, y < z.re → ‖F v z‖ ≤ u v) {z : ℂ} (hz : x < z.re) :
    Summable (F · z) ∧ DifferentiableAt ℂ (fun z => ∑' v, F v z) z ∧
      HasSum (fun v => deriv (F v) z) (deriv (fun z => ∑' v, F v z) z) := by
  obtain ⟨y, h1, h2⟩ := exists_between hz
  obtain ⟨u, su, hu⟩ := hu y h1
  have d (v) : DifferentiableOn ℂ (F v) (half y) := fun z hz => (hF v z (h1.trans hz)).differentiableWithinAt
  exact ⟨su.of_norm_bounded fun v => hu v z h2,
    (differentiableOn_tsum_of_summable_norm su d (isOpen_half y) hu).differentiableAt ((isOpen_half y).mem_nhds h2),
    hasSum_deriv_of_summable_norm su d (isOpen_half y) hu h2⟩

def dirichlet (b : Place K → ℂ) (s : ℂ) : ℂ := ∑' v, b v * (ResidueFieldSize v : ℂ) ^ (-s)

variable {b : Place K → ℂ} {B : ℝ}

theorem dirichlet_spec (hb : ∀ v, ‖b v‖ ≤ B) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun v => b v * (ResidueFieldSize v : ℂ) ^ (-s)) (dirichlet b s) ∧ DifferentiableAt ℂ (dirichlet b) s ∧
      HasSum (fun v => b v * Real.log (ResidueFieldSize v) * (ResidueFieldSize v : ℂ) ^ (-s)) (-deriv (dirichlet b) s) := by
  obtain ⟨h1, h2, h3⟩ := holomorphic_tsum (F := fun v s => b v * (ResidueFieldSize v : ℂ) ^ (-s))
    (fun v z _ => (differentiable_placeNorm_cpow_neg v z).const_mul _)
    (fun y hy => ⟨_, (summable_placeNorm_rpow (neg_lt_neg hy)).mul_left B, fun v z hz => by
      rw [norm_mul, norm_placeNorm_cpow_neg]
      exact mul_le_mul (hb v) (Real.rpow_le_rpow_of_exponent_le (one_lt_placeNorm₅ v).le (by linarith)) (by positivity)
        ((norm_nonneg _).trans (hb v))⟩) hs
  refine ⟨h1.hasSum, h2, h3.neg.congr_fun fun v => ?_⟩
  rw [(((hasDerivAt_neg' s).const_cpow (.inl (placeNorm_cast_ne_zero v))).const_mul (b v)).deriv, natCast_log]
  ring

theorem exists_exp_dirichlet (hb : ∀ v, ‖b v‖ ≤ B) {m C : ℕ}
    (h : (fun x : ℝ => (∑ᶠ (v : Place K) (_ : ResidueFieldSize v ≤ x), b v * Real.log (ResidueFieldSize v)) - m * x)
      =O[atTop] fun x : ℝ => √x * Real.log x ^ C) :
    ∃ G : ℂ → ℂ, (∀ s, 1 / 2 < s.re → DifferentiableAt ℂ G s) ∧
      ∀ s, 1 < s.re → cexp (dirichlet b s) = cexp (G s) / (s - 1) ^ m := by
  classical
  let fib (n : ℕ) := (finite_placeNorm_le (K := K) n).toFinset.filter (ResidueFieldSize · = n)
  have mem (n v) : v ∈ fib n ↔ ResidueFieldSize v = n := by simp +contextual [fib]
  let c (n : ℕ) := ∑ v ∈ fib n, b v * Real.log (ResidueFieldSize v)
  obtain ⟨g, dg, hg⟩ := exists_LSeries (f := c - (m : ℂ) • 1) (C := C) (by
    have small : (fun x : ℝ => (m : ℂ) * (x - ⌊x⌋₊ : ℝ)) =O[atTop] fun x : ℝ => √x * Real.log x ^ C := by
      refine IsBigO.const_mul_left (.of_bound' ?_) _
      filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x h1 h2
      rw [norm_real]
      exact (Nat.abs_sub_floor_le (by linarith)).trans
        ((one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.2 h1) (one_le_pow₀ h2)).trans (le_abs_self _))
    refine (h.add small).congr' ?_ .rfl
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [finsum_cond_eq_sum_of_cond_iff (t := (Finset.Icc 1 ⌊x⌋₊).biUnion fib) _ fun {v} _ => by
      have := two_le_placeNorm v
      simp only [Finset.mem_biUnion, mem, exists_eq_right', Finset.mem_Icc, ← Nat.le_floor_iff hx]
      omega,
      Finset.sum_biUnion fun i _ j _ ne => Finset.disjoint_left.2 fun v hi hj =>
        ne (((mem _ _).1 hi).symm.trans ((mem _ _).1 hj))]
    simp [c]
    ring)
  have der (s : ℂ) (hs : 1 < s.re) : deriv (dirichlet b) s = -(g s + m * riemannZeta₀ s) - m * (s - 1)⁻¹ := by
    have hc : LSeriesHasSum c s (-deriv (dirichlet b) s) := by
      refine ((dirichlet_spec hb hs).2.2.tsum_fiberwise ResidueFieldSize).congr_fun fun n => ?_
      rw [show ResidueFieldSize ⁻¹' {n} = (fib n : Set (Place K)) by ext; simp [mem],
        Finset.tsum_subtype' (fib n) fun v => b v * Real.log (ResidueFieldSize v) * (ResidueFieldSize v : ℂ) ^ (-s),
        LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re hs), Finset.sum_div]
      exact Finset.sum_congr rfl fun v hv => by rw [cpow_neg, (mem _ _).1 hv, div_eq_mul_inv]
    have := hc.sub ((LSeriesHasSum_one hs).smul (m : ℂ))
    rw [← hg s hs this.LSeriesSummable, this.LSeries_eq,
      riemannZeta_eq_inv_sub_add (by rintro rfl; simp at hs)]
    ring
  obtain ⟨G, G2, hG⟩ := (isExactOn_half (c := 1 / 2) (f := fun s => -(g s + m * riemannZeta₀ s)) fun s hs =>
    ((dg s hs).add ((differentiable_riemannZeta₀ s).const_mul _)).neg).with_val_at 2 (dirichlet b 2)
  have dG (s : ℂ) (hs : 1 < s.re) :
      HasDerivAt (fun s => G s - m * Complex.log (s - 1)) (deriv (dirichlet b) s) s := by
    rw [der s hs, inv_eq_one_div]
    exact (hG s (mem_half.2 (by linarith))).fun_sub
      ((((hasDerivAt_id' s).sub_const 1).clog (.inl (by simpa))).const_mul _)
  have eq := (isOpen_half 1).eqOn_of_deriv_eq (x := 2) (isPreconnected_half 1)
    (fun s hs => (dirichlet_spec hb hs).2.1.differentiableWithinAt)
    (fun s hs => (dG s hs).differentiableAt.differentiableWithinAt) (fun s hs => (dG s hs).deriv.symm)
    (by simp) (by norm_num [G2])
  refine ⟨G, fun s hs => (hG s hs).differentiableAt, fun s hs => ?_⟩
  rw [eq hs, exp_sub, exp_nat_mul, exp_log (sub_ne_zero.2 (by rintro rfl; simp at hs))]

end Weights.LFunction
