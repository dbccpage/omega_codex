import Gln.Reciprocity.FontaineMazur.Fibres.Continuity
import Gln.Reciprocity.FontaineMazur.Fibres.Mismatch

open Finset Real RealFiltration Filter Topology
open scoped BigOperators

namespace FontaineMazurTheory.Fibres

variable {Λ : DepthSpace} {W : Bundle Λ} {R t : ℝ}

theorem abs_norm_sq_sub_le_defect {δ : Λ} (hδ : 0 ≤ δ) {x y : RealFiltration W.Sub} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (ht : 0 ≤ t) :
    t * (size δ * |‖x‖ ^ 2 - ‖y‖ ^ 2|) ≤ R * (size δ * t ^ 2 + (defect δ x y + defect δ y x)) := by
  have s := size_nonneg hδ
  have x0 := EuclideanCone.norm_nonneg x
  have y0 := EuclideanCone.norm_nonneg y
  have R0 := x0.trans hx
  have low : size δ * |‖x‖ - ‖y‖| ^ 2 ≤ defect δ x y + defect δ y x := by
    simp only [defect, sq_abs]
    linarith [le_of_abs_le (abs_pairing_le hδ x y), le_of_abs_le (abs_pairing_le hδ y x)]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg x0 y0)]
  calc _ ≤ t * (size δ * ((R + R) * |‖x‖ - ‖y‖|)) := by gcongr
    _ = R * (size δ * (2 * t * |‖x‖ - ‖y‖|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [mul_nonneg s (sq_nonneg (t - |‖x‖ - ‖y‖|))]) R0

theorem abs_norm_sq_sub_le_dist {x y : RealFiltration W.Sub} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (h : dist x y ≤ t) :
    |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ 2 * R * t := by
  have x0 := EuclideanCone.norm_nonneg x
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg x0 (EuclideanCone.norm_nonneg y))]
  exact mul_le_mul (by linarith) ((abs_dist_sub_le x y 0).trans h) (abs_nonneg _) (by linarith)

variable {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ} {law : ℕ → K → ℝ}
  {V : PlaceDepths P bad law}

theorem abs_expect_norm_sq_sub_le {p : ℕ} (hp : p.Prime) (good : p ∉ bad) {δ : ℝ} (hδ : 0 < δ)
    {x y : K → RealFiltration W.Sub} (hx : ∀ κ, ‖x κ‖ ≤ R) (hy : ∀ κ, ‖y κ‖ ≤ R) (ht : 0 < t)
    (h : 𝔼 κ, mismatch V p δ (x κ) (fun g => y (g * κ)) ≤ δ * log p * t ^ 2) :
    |𝔼 κ, ‖x κ‖ ^ 2 - 𝔼 κ, ‖y κ‖ ^ 2| ≤ 2 * R * t := by
  have l : 0 < log p := log_pos (mod_cast hp.one_lt)
  have R0 := (EuclideanCone.norm_nonneg _).trans (hx 1)
  have place (g : K) : t * (size (δ • V p g) * |𝔼 κ, ‖x κ‖ ^ 2 - 𝔼 κ, ‖y κ‖ ^ 2|) ≤
      R * (size (δ • V p g) * t ^ 2 +
        𝔼 κ, (defect (δ • V p g) (x κ) (y (g * κ)) + defect (δ • V p g) (y (g * κ)) (x κ))) := by
    have n := smul_nonneg hδ.le (V.nonneg p g)
    have s := size_nonneg n
    have := expect_le_expect (s := univ) fun κ _ => abs_norm_sq_sub_le_defect n (hx κ) (hy (g * κ)) ht.le
    rw [← mul_expect, ← mul_expect, ← mul_expect, expect_add_distrib, Fintype.expect_const] at this
    refine le_trans ?_ this
    rw [← Fintype.expect_equiv (Equiv.mulLeft g) (fun κ => ‖y (g * κ)‖ ^ 2) (‖y ·‖ ^ 2) fun _ => rfl,
      ← expect_sub_distrib]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_expect_le _ _) s) ht.le
  have total : ∑ g, size (δ • V p g) = δ * log p := by simp only [size_smul, ← mul_sum, sum_size_places V hp good]
  have := sum_le_sum (s := univ) fun g _ => place g
  rw [← mul_sum, ← mul_sum, sum_add_distrib, ← sum_mul, ← sum_mul, total, ← expect_sum_comm] at this
  simp only [mismatch] at h
  refine le_of_mul_le_mul_left (a := t * (δ * log p)) ?_ (by positivity)
  linarith [mul_le_mul_of_nonneg_left h R0]

theorem eventually_exists_good_prime (bad : Finset ℕ) (x : ℝ) {r : ℝ} (pos : 0 < r) :
    ∀ᶠ X in atTop, ∃ p : ℕ, p.Prime ∧ p ∉ bad ∧ X ≤ x + log p ∧ x + log p ≤ X + r := by
  filter_upwards [(tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-x) tendsto_id)).eventually
    ((Primes.hasDensity_one.outside bad).eventually_exists_prime (one_lt_exp_iff.2 pos))] with X ⟨p, hp, h₁, h₂, h₃⟩
  simp only [Function.comp_apply, id, ← exp_add] at h₁ h₂
  have := Primes.mem_between_exp.1 (Primes.mem_between.2 ⟨hp, h₁, h₂⟩)
  exact ⟨p, hp, fun mem => by simp [Primes.outside, mem] at h₃, by linarith, by linarith⟩

variable [W.IsNeutral] {C : ℕ} {γ b M : ℝ} {z : Marking K W}

theorem HasFibres.exists_norm_translate_sq (fib : HasFibres V W C γ) (dim : W.dim = 1) (hγ : 1 ≤ γ) (hb : 0 < b)
    (hM : γ ≤ M) (h : HasSize b M z) (c : ℝ) : ∃ v, ∀ N ≥ M, ∀ x, N ^ (2 * C) ≤ exp x →
      |𝔼 κ, ‖(eta V b z x κ).translate c‖ ^ 2 - v| ≤ 2 * (4 * M ^ 2 + |c|) / N := by
  have M1 := hγ.trans hM
  have e : CompleteMetricLattice.mass W.Sub = 1 := dim
  have norm (x κ) : ‖(eta V b z x κ).translate c‖ ≤ 4 * M ^ 2 + |c| :=
    (dist_triangle_left _ 0 (eta V b z x κ)).trans <| (add_comm _ _).trans_le <|
      add_le_add (h.norm_eta_le V dim hb M1 x κ) (by simp [dist_translate, e])
  have R0 : 0 < 4 * M ^ 2 + |c| := by positivity
  generalize 4 * M ^ 2 + |c| = R at *
  set F : ℝ → ℝ := fun x => 𝔼 κ, ‖(eta V b z x κ).translate c‖ ^ 2
  obtain ⟨v, -, cluster⟩ := (isCompact_Icc (a := 0) (b := R ^ 2)).exists_mapClusterPt (f := atTop) (u := F)
    (tendsto_principal.2 (.of_forall fun x => ⟨expect_nonneg fun _ _ => sq_nonneg _,
      expect_le univ_nonempty fun κ _ => pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) (norm x κ) 2⟩))
  refine ⟨v, fun N hN x hx => le_of_forall_pos_le_add fun ε hε => ?_⟩
  have N1 := M1.trans hN
  have MN : M ≤ N ^ 2 := by nlinarith
  obtain ⟨δ, hδ, depth⟩ := exists_pos_mul_lt (mul_pos hb (exp_pos x)) (C * (γ + log (N ^ 2)))
  have step {p : ℕ} (hp : p.Prime) (good : p ∉ bad) : |F x - F (x + log p)| ≤ 2 * R / N := by
    refine abs_expect_norm_sq_sub_le (V := V) hp good hδ (norm x) (norm _) (t := N⁻¹) (by positivity) ?_
    have := fib.far hb (hM.trans MN) (h.mono hb.le (by linarith) MN) (x := x) (by rwa [← pow_mul]) hp good le_rfl
      hδ.le (by linarith)
    simpa only [mismatch_translate V p _ _ hδ.le, Nat.cast_one, one_mul, pow_one, inv_pow, div_eq_mul_inv] using this
  obtain ⟨r, r0, r1, hr⟩ : ∃ r > 0, r ≤ 1 ∧ r ≤ ε / (28 * R * M ^ 2) :=
    ⟨_, lt_min one_pos (by positivity), min_le_left _ _, min_le_right _ _⟩
  rw [le_div_iff₀ (by positivity)] at hr
  refine (isClosed_le (f := fun v => |F x - v|) (by fun_prop) continuous_const).mem_of_mapClusterPt cluster ?_
  filter_upwards [eventually_spread r0, eventually_exists_good_prime bad x r0] with X spread ⟨p, hp, good, h₁, h₂⟩
  refine (abs_sub_le _ _ _).trans (add_le_add (step hp good) ?_)
  simp only [F, ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun κ _ => ?_)
  exact (abs_norm_sq_sub_le_dist (norm _ κ) (norm _ κ) ((dist_translate_translate _ _ c).trans_le
    (h.dist_eta_le V dim hb M1 spread r1 le_rfl h₁ (abs_le.2 ⟨by linarith, by linarith⟩) κ))).trans (by linarith)

theorem HasFibres.exists_norm_sq (fib : HasFibres V W C γ) (dim : W.dim = 1) (hγ : 2 ≤ γ) (hb : 0 < b)
    (hM : γ ≤ M) (h : HasSize b M z) : ∃ v, Tendsto (fun x => 𝔼 κ, ‖eta V b z x κ‖ ^ 2) atTop (𝓝 v) ∧
      ∀ x, M ^ (12 * C) ≤ exp x → |𝔼 κ, ‖eta V b z x κ‖ ^ 2 - v| ≤ 1 / M := by
  obtain ⟨v, hv⟩ := fib.exists_norm_translate_sq dim (by linarith) hb hM h 0
  simp only [RealFiltration.translate_zero, abs_zero, add_zero] at hv
  have M2 := hγ.trans hM
  refine ⟨v, Metric.tendsto_nhds.2 fun ε hε => ?_, fun x hx => ?_⟩
  · obtain ⟨N, hN, lt⟩ := ((eventually_ge_atTop M).and
      (((tendsto_const_nhds (x := 2 * (4 * M ^ 2))).div_atTop tendsto_id).eventually_lt_const hε)).exists
    exact (tendsto_exp_atTop.eventually_ge_atTop _).mono fun x hx => (hv N hN x hx).trans_lt lt
  · refine (hv (M ^ 6) (le_self_pow₀ (by linarith) (by norm_num)) x (le_of_eq_of_le (by ring) hx)).trans ?_
    calc _ = 2 ^ 3 / M ^ 4 := by field_simp; ring
      _ ≤ M ^ 3 / M ^ 4 := by gcongr
      _ = _ := by field_simp

end FontaineMazurTheory.Fibres
