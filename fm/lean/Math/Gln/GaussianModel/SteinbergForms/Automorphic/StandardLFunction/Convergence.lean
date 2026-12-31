import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Poisson

namespace SteinbergForms.Analysis.Standard
open NumberField GaussianFoundations.Ideles Filter Finset
open MeasureTheory hiding integral
open Automorphic.Tate (Rapid envelope envelope_nonneg)

variable [Datum] {Φ : AlgebraAdeles → ℂ}

theorem sum_prod_le {d : ℕ} (c : D ≃ₗ[F] Fin d → F) {e : F → ℝ} {u : ℝ} (p : ∀ a, 0 ≤ e a) (z : e 0 = 1)
    (h : ∀ S : Finset F, 0 ∉ S → ∑ a ∈ S, e a ≤ u) (T : Finset Dˣ) : ∑ δ ∈ T, ∏ i, e (c δ i) ≤ u * ∑ i ∈ range d, (u + 1) ^ i := by
  classical
  let S := insert 0 (T.biUnion fun δ => univ.image (c δ))
  have a : ∑ a ∈ S, e a ≤ u + 1 := by rw [← sum_erase_add S e (mem_insert_self _ _), z]; linarith [h (S.erase 0) (by simp)]
  have b := sum_le_sum_of_subset_of_nonneg (f := fun v : Fin d → F => ∏ i, e (v i)) (s := insert 0 (T.image fun δ => c δ.1))
    (t := Fintype.piFinset fun _ => S) (insert_subset (by simp [S]) <| image_subset_iff.2 fun δ m => Fintype.mem_piFinset.2 fun i =>
      mem_insert_of_mem (mem_biUnion.2 ⟨δ, m, mem_image_of_mem _ (mem_univ i)⟩)) fun _ _ _ => prod_nonneg fun _ _ => p _
  rw [← sum_pow', sum_insert (by simp), sum_image fun _ _ _ _ k => Units.ext (c.injective k)] at b
  simp only [Pi.zero_apply, z, prod_const_one] at b
  linarith [pow_le_pow_left₀ (sum_nonneg fun _ _ => p _) a d, geom_sum_mul_add u d]

theorem IsRapid.theta_le (r : IsRapid Φ) {Ω : Set AlgebraAdelesˣ} (c : IsCompact Ω) {A : ℝ} (l : 1 ≤ A) : ∃ C, ∀ t, ∀ k ∈ Ω, ∀ T : Finset Dˣ,
    ∑ δ ∈ T, ‖Φ (rational δ * (ray t * k)).1‖ ≤ C * (Real.exp (-(t / n * A)) * max 1 (Real.exp (-(t / n * A))) ^ (n ^ 2 - 1)) := by
  obtain ⟨N, ne, h⟩ := Rapid.uniform r (Fin (n ^ 2)) (K := insert 0 <| ⋃ (i) (j), (fun k : AlgebraAdelesˣ => Alg.coords (Alg.basis D _ i * k⁻¹.1) j) '' Ω)
    (IsCompact.insert (a := 0) <| isCompact_iUnion fun i => isCompact_iUnion fun j => c.image <|
      (continuous_apply j).comp ((Alg.coords (B := D) (R := Adele F)).continuous.comp (Units.continuous_coe_inv.const_mul _)))
  obtain ⟨m, B, b, d⟩ := (Automorphic.Tate.sum_envelope_decay F ne l).exists
  obtain ⟨C, p, h⟩ := h m
  refine ⟨C * (B * (n ^ 2 * (B + 1) ^ (n ^ 2 - 1))), fun t k o T => ?_⟩
  set z := realIdele F (-(t / n))
  have e (δ : Dˣ) : ‖Φ (rational δ * (ray t * k)).1‖ ≤ C * ∏ i, envelope N m (z.1 * algebraMap F _ ((basisD D).equivFun δ i)) := by
    have x : (rational δ * (ray t * k)).1 * k⁻¹.1 = z.1 • Alg.of _ δ.1 := by simp [mul_assoc, ray, z, Algebra.smul_def, Algebra.commutes]
    generalize (rational δ * (ray t * k)).1 = a at x
    refine le_trans (by simp) (h (Alg.coords a) _ fun j => ⟨fun i => Alg.coords (Alg.basis D _ i * k⁻¹.1) j,
      fun i => .inr (Set.mem_iUnion₂.2 ⟨i, j, k, o, rfl⟩), .inl (sub_eq_zero.2 ?_)⟩)
    rw [← (Alg.basis D _).sum_repr a, sum_mul] at x
    simpa [dotProduct, Alg.coords_apply] using congrArg (Alg.coords · j) x.symm
  have s := sum_prod_le (basisD D).equivFun (e := fun a => envelope N m (z.1 * algebraMap F _ a)) (fun _ => envelope_nonneg)
    (by classical simp [envelope]) (d z) T
  rw [inorm_realIdele, ← Real.exp_mul, neg_neg, mul_neg] at s
  have x := Real.exp_pos (-(t / n * A))
  generalize Real.exp (-(t / n * A)) = y at s x
  have g : ∑ i ∈ range (n ^ 2), (B * y + 1) ^ i ≤ n ^ 2 * ((B + 1) * max 1 y) ^ (n ^ 2 - 1) := by
    simpa only [card_range, nsmul_eq_mul, ← Nat.cast_pow n] using sum_le_card_nsmul (range (n ^ 2)) (fun i => (B * y + 1) ^ i) (((B + 1) * max 1 y) ^ (n ^ 2 - 1)) fun i m =>
      (pow_le_pow_right₀ (by nlinarith) (Nat.le_sub_one_of_lt (mem_range.1 m))).trans
        (pow_le_pow_left₀ (by positivity) (by nlinarith [le_max_left 1 y, le_max_right 1 y]) _)
  refine (sum_le_sum fun δ _ => e δ).trans ?_
  rw [← mul_sum]; grw [s, g]; rw [mul_pow]; apply le_of_eq; ac_rfl

theorem IsRapid.integrable (r : IsRapid Φ) {σ : ℝ} (l : n + 1 < σ) : Integrable fun g : AlgebraAdelesˣ => ‖Φ g‖ * size g ^ σ := by
  have big : (3 : ℝ) ≤ n := mod_cast three_le_n
  set f := fun g : AlgebraAdelesˣ => ‖Φ g‖ * size g ^ σ
  have c : Continuous f := (r.continuous.comp Units.continuous_val).norm.mul (continuous_size.rpow_const fun g => .inl (size_pos g).ne')
  have p (g) : 0 ≤ f g := by have := size_pos g; positivity
  obtain ⟨Ω, o, h⟩ : ∃ Ω, IsCompact Ω ∧ ∀ g, ∃ (n : ℤ) (δ : Dˣ), ∃ k ∈ Ω, rational δ * (ray n * k) = g := by
    obtain ⟨C, c, h⟩ := exists_cover
    refine ⟨_, ((isCompact_Icc (a := 0) (b := 1)).image continuous_ray).mul c, fun g => ?_⟩
    obtain ⟨δ, t, k, m, rfl⟩ := h g
    exact ⟨⌊t⌋, δ, _, Set.mul_mem_mul ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩ m, by
      rw [← mul_assoc (ray _), ← ray_add, Int.floor_add_fract]⟩
  obtain ⟨C, b⟩ : ∃ C, ∀ t, ∀ k ∈ Ω, ∀ T : Finset Dˣ, ∑ δ ∈ T, f (rational δ * (ray t * k)) ≤ C * Real.exp (-|t|) := by
    obtain ⟨A, a⟩ := r.theta_le o le_rfl
    obtain ⟨B, b⟩ := r.theta_le o (A := n * (σ + 1)) (by nlinarith)
    obtain ⟨M, m⟩ := (o.image (continuous_size.rpow_const (p := σ) fun g => .inl (size_pos g).ne')).bddAbove
    refine ⟨(|A| + |B|) * M, fun t k i T => ?_⟩
    have s := size_pos k
    simp only [f, map_mul, size_rational, size_ray, one_mul, ← sum_mul]
    rw [Real.mul_rpow (by positivity) s.le, ← Real.exp_mul, ← mul_assoc, mul_right_comm _ M]
    refine mul_le_mul ?_ (m ⟨k, i, rfl⟩) (by positivity) (by positivity)
    obtain ⟨t, rfl⟩ : ∃ u, t = u * n := ⟨t / n, by field_simp⟩
    have e : t * n / n = t := by field_simp
    obtain q | q := le_total t 0
    · grw [a _ k i T]
      rw [e, max_eq_right (Real.one_le_exp (by linarith)), mul_pow_sub_one (by simp), ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add,
        abs_of_nonpos (a := t * n) (by nlinarith), Nat.cast_pow]
      gcongr ?_ * Real.exp ?_
      · linarith [le_abs_self A, abs_nonneg B]
      · nlinarith [show t * n ≤ 0 by nlinarith]
    · grw [b _ k i T]
      have : 0 ≤ t * n := by positivity
      rw [e, max_eq_left (Real.exp_le_one_iff.2 (by nlinarith)), one_pow, mul_one, mul_assoc, ← Real.exp_add, abs_of_nonneg this]
      gcongr ?_ * Real.exp ?_ <;> linarith [le_abs_self B, abs_nonneg A]
  have s : Summable fun n : ℤ => C * Real.exp (-|(n : ℝ)|) := .mul_left _ <| by
    refine .of_nat_of_neg ?_ ?_ <;> simpa using Real.summable_exp_neg_nat
  refine ⟨c.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall p)).2 ?_⟩
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top s.tsum_ofReal_lt_top (o.measure_lt_top (μ := volume)))
  rw [← setLIntegral_univ, ← show ⋃ (n : ℤ) (δ), (rational δ * ray n * ·) '' Ω = .univ from Set.eq_univ_of_forall fun g => by
    simpa only [Set.mem_iUnion, Set.mem_image, mul_assoc] using h g, ← ENNReal.tsum_mul_right]
  refine (lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum fun n => (lintegral_iUnion_le _ _).trans ?_)
  have e (x : AlgebraAdelesˣ) := (measurePreserving_mul_left volume x).setLIntegral_comp_emb (measurableEmbedding_mulLeft x) (fun g => .ofReal (f g)) Ω
  simp only [← e]
  rw [← lintegral_tsum fun δ => by fun_prop, ← setLIntegral_const]
  refine setLIntegral_mono' o.measurableSet fun k m => ENNReal.summable.tsum_le_of_sum_le fun T => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => p _]
  simpa only [mul_assoc] using ENNReal.ofReal_le_ofReal (b n k m T)

end SteinbergForms.Analysis.Standard
