import Gln.GaussianModel.Foundations.Zeros.EulerProduct.IntegratedFormula

noncomputable section
namespace GaussianFoundations.Zeros.LFun
open Complex Filter Topology Set Statement

variable {a : ℝ → ℂ} {d p : ℝ} {m : ℂ}

theorem norm_archimedean_k1_le (hm : Measurable a) (ha : ∀ ξ, ‖a ξ‖ ≤ d) (k : ℕ) :
    ‖arch k1 a (1 / 2 + 2 ^ k : ℝ)‖ ≤ ‖arch k1 a (3 / 2 : ℝ)‖ + 2 * d * k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hx : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    have hd := (norm_nonneg _).trans (ha 0)
    rw [pow_succ]
    generalize (2 : ℝ) ^ k = x at *
    have := (convex_halfSpace_re_ge (1 / 2 + x)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := d / (x / 2))
      (s := {s : ℂ | 1 / 2 + x ≤ s.re}) (f := arch k1 a) (f' := arch k2 a)
      (fun (s : ℂ) (hs : 1 / 2 + x ≤ s.re) => (hasDerivAt_archimedean_k1 hm ha (by linarith)).hasDerivWithinAt)
      (fun (s : ℂ) (hs : 1 / 2 + x ≤ s.re) => (norm_archimedean_k2_le ha (by linarith)).trans (by gcongr; linarith))
      (x := (1 / 2 + x : ℝ)) (y := (1 / 2 + x * 2 : ℝ)) (by simp) (by simp; linarith)
    rw [← ofReal_sub, Complex.norm_of_nonneg (by linarith),
      show d / (x / 2) * (1 / 2 + x * 2 - (1 / 2 + x)) = 2 * d by field_simp; ring] at this
    rw [Nat.cast_succ]
    linarith [(norm_sub_norm_le _ _).trans this]

theorem Formula.norm_poles_le {n} (h : Formula a d m n) :
    ∃ C, ∀ k : ℕ, ‖poles n (up (1 / 2 + 2 ^ k : ℝ)) * -I‖ ≤ C + 2 * d * k := by
  obtain ⟨B, hB⟩ := h.first
  have hs := (LSeriesSummable_of_abscissaOfAbsConv_lt_re (f := LSeries.logMul (logCoeff a)) (s := (3 / 2 : ℝ))
    (by rw [LSeries.abscissaOfAbsConv_logMul]; exact abscissa_lt h.bound (by norm_num))).norm.hasSum
  generalize (∑' _, _ : ℝ) = L at hs
  refine ⟨‖m‖ * (2 + 2) + L + ‖arch k1 a (3 / 2 : ℝ)‖ + ‖B‖, fun k => ?_⟩
  have hx : (3 / 2 : ℝ) ≤ 1 / 2 + 2 ^ k := by linarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := k)]
  have h1 := norm_archimedean_k1_le h.measurable h.bound k
  generalize (1 / 2 + 2 ^ k : ℝ) = x at *
  have inv {y : ℝ} (hy : 2⁻¹ ≤ y) : ‖(y : ℂ)⁻¹‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_of_nonneg (by linarith)]; exact inv_le_of_inv_le₀ two_pos hy
  rw [hB x (by simp; linarith)]
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_sub_le_of_le (norm_mul_le_of_le le_rfl
    (norm_add_le_of_le (inv (by linarith)) (by exact_mod_cast inv (y := x - 1) (by linarith) : _ ≤ (2 : ℝ))))
    (tsum_of_norm_bounded hs (LSeries.norm_term_le_of_re_le_re _ hx))) h1) le_rfl).trans (by linarith)

variable {n : ℝ → ℕ}

theorem Formula.summable (h : Formula a d m fun γ => n γ) (hp : 1 < p) : Summable fun γ => n γ / |γ| ^ p := by
  obtain ⟨C, hC⟩ := h.norm_poles_le
  have hs (x : ℝ) : HasSum (fun γ => n γ * (x / (x ^ 2 + γ ^ 2))) (poles (fun γ => n γ) (up (1 / 2 + x : ℝ)) * -I).re :=
    (hasSum_re ((h.sparse.summable_mul small_pole _).hasSum.mul_right (-I))).congr_fun fun γ => by
      simp [pole, up, normSq_apply]; left; ring
  set r : ℝ := (2 ^ (p - 1))⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr0]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by linarith))
  have h2 : Summable fun q : ℕ × ℝ => r ^ q.1 * (n q.2 * (2 ^ q.1 / ((2 ^ q.1) ^ 2 + q.2 ^ 2))) := by
    refine (summable_prod_of_nonneg fun q => by dsimp; positivity).2 ⟨fun k => (hs (2 ^ k)).summable.mul_left (r ^ k), ?_⟩
    refine (((summable_geometric_of_norm_lt_one hr).mul_left C).add
      ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left (2 * d))).of_nonneg_of_le
      (fun k => by positivity) fun k => ?_
    dsimp only
    grw [tsum_mul_left, (hs _).tsum_eq, re_le_norm, hC]; exact le_of_eq (by ring)
  choose! k hk using fun (γ : ℝ) (h : 1 ≤ |γ|) => exists_nat_pow_near h one_lt_two
  refine ((h2.comp_injective (i := fun γ => (k γ, γ)) fun _ _ h => congrArg Prod.snd h).mul_left 5).of_norm_bounded_eventually ?_
  filter_upwards [(h.sparse.finite 1).eventually_cofinite_notMem] with γ hγ
  by_cases h0 : n γ = 0
  · simp [h0]
  have h1 : 1 ≤ |γ| := by contrapose! hγ; simp [hγ.le, h0]
  obtain ⟨h3, h4⟩ := hk γ h1
  have e : r ^ k γ = ((2 ^ k γ) ^ (p - 1))⁻¹ := by rw [inv_pow, Real.rpow_pow_comm zero_le_two]
  have hx : (0 : ℝ) < 2 ^ k γ := by positivity
  rw [pow_succ] at h4
  rw [Real.norm_of_nonneg (by positivity), Function.comp, e, ← sq_abs γ]
  dsimp only
  generalize (2 : ℝ) ^ k γ = x at *
  calc _ ≤ n γ / x ^ p := by gcongr
    _ = 5 * ((x ^ (p - 1))⁻¹ * (n γ * (x / (x ^ 2 + (x * 2) ^ 2)))) := by rw [Real.rpow_sub_one hx.ne']; field_simp; ring
    _ ≤ _ := by gcongr

theorem norm_elem_le (h1 : 1 ≤ p) (h2 : p ≤ 2) (γ : ℝ) (u : ℂ) :
    ‖elem γ u‖ ≤ Real.exp ((if γ = 0 then 1 else 4 / |γ| ^ p) * ‖u‖ ^ p) := by
  split_ifs with h0
  · have : ‖u‖ ≤ ‖u‖ ^ p + 1 := by
      rcases le_total ‖u‖ 1 with h | h
      · linarith [Real.rpow_nonneg (norm_nonneg u) p]
      · linarith [Real.self_le_rpow_of_one_le h h1]
    simpa [elem, lin, h0] using this.trans (Real.add_one_le_exp _)
  have e : ‖u / γ‖ = ‖u‖ / |γ| := by simp
  rw [show 4 / |γ| ^ p * ‖u‖ ^ p = 4 * ‖u / γ‖ ^ p by rw [e, Real.div_rpow (norm_nonneg _) (abs_nonneg _)]; ring]
  rcases le_total ‖u / γ‖ (1 / 2) with h | h
  · rw [← exp_logElem (lin_mem' ((div_lt_one (abs_pos.2 h0)).1 (by linarith)))]
    grw [norm_exp_le_exp_norm, norm_logElem_le h0 h]
    have := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (u / γ)) (by linarith) (by linarith) h2
    rw [Real.rpow_two] at this
    exact Real.exp_le_exp.2 (by linarith [sq_nonneg ‖u / γ‖])
  · rw [elem, lin, ite_eq_right h0, norm_mul]
    grw [norm_exp_le_exp_norm, norm_sub_le, norm_one, add_comm, Real.add_one_le_exp, ← Real.exp_add, ← two_mul,
      Real.self_le_rpow_of_one_le (x := 2 * ‖u / γ‖) (by linarith) h1, Real.mul_rpow zero_le_two (norm_nonneg _)]
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two h2).trans (by norm_num)

theorem Formula.norm_product_le (h : Formula a d m fun γ => n γ) (h1 : 1 < p) (h2 : p ≤ 2) :
    ∃ K ≥ 0, ∀ u, ‖product (fun γ => n γ) u‖ ≤ Real.exp (K * ‖u‖ ^ p) := by
  have hs : Summable fun γ => n γ * if γ = 0 then 1 else 4 / |γ| ^ p :=
    ((h.summable h1).mul_left 4).congr_cofinite ((eventually_cofinite_ne 0).mono fun γ h => by simp [h]; ring)
  refine ⟨∑' γ, n γ * if γ = 0 then 1 else 4 / |γ| ^ p, by positivity, fun u => ?_⟩
  refine le_of_tendsto' (Sparse.multipliable (n := fun γ => n γ) h.sparse u).hasProd.norm fun s => ?_
  grw [← hs.sum_le_tsum s fun _ _ => by positivity]
  rw [Finset.sum_mul, Real.exp_sum]
  gcongr with γ
  simp only [zpow_natCast, norm_pow, mul_assoc, Real.exp_nat_mul]
  gcongr
  exact norm_elem_le h1.le h2 γ u

theorem rpow_le_add {K q : ℝ} (hK : 0 ≤ K) (hp : 0 ≤ p) (h : p < q) : ∃ C, ∀ x ≥ (0 : ℝ), K * (x + 1) ^ p ≤ C + x ^ q := by
  obtain ⟨X, hX⟩ := eventually_atTop.1
    ((eventually_ge_atTop 1).and ((tendsto_rpow_atTop (sub_pos.2 h)).eventually_ge_atTop (K * 2 ^ p)))
  have h1 := (hX X le_rfl).1
  refine ⟨K * (X + 1) ^ p, fun x hx => ?_⟩
  rcases le_total x X with h | h
  · exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
  · obtain ⟨h2, h3⟩ := hX x h
    refine le_add_of_nonneg_of_le (by positivity) ?_
    grw [show x + 1 ≤ 2 * x by linarith, Real.mul_rpow zero_le_two hx, ← mul_assoc, h3]
    rw [← Real.rpow_add (by linarith), sub_add_cancel]

def IsEntireOfOrderOne (Λ : ℂ → ℂ) : Prop :=
  Differentiable ℂ Λ ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ s, ‖Λ s‖ ≤ C * Real.exp (‖s‖ ^ (1 + ε))

theorem Formula.orderOne (h : Formula a d m fun γ => n γ) (A B : ℂ) :
    IsEntireOfOrderOne fun s => product (fun γ => n γ) (up s) * exp (B * s + A) := by
  refine ⟨fun s => ((Sparse.analyticAt_product (n := fun γ => n γ) h.sparse (.inr fun _ => by positivity)).comp
    analyticAt_up).differentiableAt.fun_mul (by fun_prop), fun ε hε => ?_⟩
  obtain ⟨p, h1, h2⟩ := exists_between (lt_min (lt_add_of_pos_right 1 hε) one_lt_two)
  rw [lt_min_iff] at h2
  obtain ⟨K, hK, h⟩ := h.norm_product_le h1 h2.2.le
  obtain ⟨C, hC⟩ := rpow_le_add (K := K + ‖B‖) (by positivity) (by linarith) h2.1
  refine ⟨Real.exp (C + ‖A‖), fun s => ?_⟩
  have h3 : ‖up s‖ ≤ ‖s‖ + 1 := by
    rw [up, norm_mul, norm_neg, norm_I, one_mul]; exact norm_sub_le_of_le le_rfl (by norm_num)
  have h4 : ‖B * s‖ ≤ ‖B‖ * (‖s‖ + 1) ^ p :=
    norm_mul_le_of_le le_rfl (by linarith [Real.self_le_rpow_of_one_le (x := ‖s‖ + 1) (by simp) h1.le])
  grw [norm_mul, h, norm_exp_le_exp_norm, norm_add_le, h3, h4]
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith [hC ‖s‖ (norm_nonneg s)]

end GaussianFoundations.Zeros.LFun
