import Gln.GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.HaarPoissonSummation

noncomputable section
namespace SteinbergForms.Actual.Linear
open NumberField GaussianFoundations.Ideles Filter Finset
open MeasureTheory hiding integral
open Automorphic.Tate (Rapid envelope envelope_nonneg)
open RamanujanBound.Change (detPos vol boundedDeterminantSet₂)
open RamanujanBound.Cusp (torus dilate)
open scoped Classical

variable [Rank] {Φ : AdelicMatrices → ℂ}

theorem sum_prod_le {e : F → ℝ} {u : ℝ} (p : ∀ a, 0 ≤ e a) (z : e 0 = 1) (h : ∀ S : Finset F, 0 ∉ S → ∑ a ∈ S, e a ≤ u) {T : Finset (Fin n → F)}
    (o : 0 ∉ T) : ∑ v ∈ T, ∏ i, e (v i) ≤ (u + 1) ^ n - 1 := by
  let S := insert 0 (T.biUnion fun v => univ.image v)
  have a : ∑ a ∈ S, e a ≤ u + 1 := by rw [← sum_erase_add S e (mem_insert_self _ _), z]; linarith [h (S.erase 0) (by simp)]
  have b := sum_le_sum_of_subset_of_nonneg (f := fun v : Fin n → F => ∏ i, e (v i)) (s := insert 0 T)
    (t := Fintype.piFinset fun _ => S) (insert_subset (by simp [S]) fun v m => Fintype.mem_piFinset.2 fun i =>
      mem_insert_of_mem (mem_biUnion.2 ⟨v, m, mem_image_of_mem _ (mem_univ i)⟩)) fun _ _ _ => prod_nonneg fun _ _ => p _
  rw [← sum_pow', sum_insert o] at b
  simp only [Pi.zero_apply, z, prod_const_one] at b
  linarith [pow_le_pow_left₀ (sum_nonneg fun _ _ => p _) a n]

theorem column_le {N : ℕ} (ne : N ≠ 0) {A : ℝ} (l : n ≤ A) : ∃ k, ∃ C ≥ 0, ∀ (z : Idele F) (T : Finset (Fin n → F)), 0 ∉ T →
    ∑ v ∈ T, ∏ i, envelope N k (z.1 * algebraMap F _ (v i)) ≤ C * inorm z ^ (-A) := by
  have one : (1 : ℝ) ≤ n := by simp
  obtain ⟨k, ⟨B, b, p⟩, C, c, q⟩ := ((Automorphic.Tate.sum_envelope_decay F ne (one.trans l)).and
    (Automorphic.Tate.sum_envelope_decay F ne ((one_le_div (by positivity)).2 l))).exists
  refine ⟨k, 2 ^ n * (B + C ^ n), by positivity, fun z T o => (sum_prod_le (e := fun a => envelope N k (z.1 * algebraMap F _ a))
    (fun _ => envelope_nonneg) (by simp [envelope]) (fun S s => le_min (p z S s) (q z S s)) o).trans ?_⟩
  have := inorm_pos z
  have key (u : ℝ) (p : 0 ≤ u) : (u + 1) ^ n - 1 ≤ 2 ^ n * (u + u ^ n) := by
    obtain l | l := le_total u 1
    · have (j : ℕ) : (u + 1) ^ j - 1 ≤ (2 ^ j - 1) * u := by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ, pow_succ]; nlinarith [one_le_pow₀ (n := j) (le_add_of_nonneg_left (b := u) (a := 1) p)]
      nlinarith [this n, show 0 ≤ 2 ^ n * u ^ n by positivity]
    · nlinarith [mul_pow 2 u n ▸ pow_le_pow_left₀ (a := u + 1) (b := 2 * u) (by positivity) (by linarith) n, show 0 ≤ 2 ^ n * u by positivity]
  refine (key _ (by positivity)).trans ?_
  rw [mul_assoc, add_mul]; gcongr _ * (?_ + ?_)
  · exact min_le_left ..
  grw [min_le_right]
  rw [mul_pow, ← Real.rpow_mul_natCast this.le, neg_mul, div_mul_cancel₀ _ (by positivity)]

theorem IsRapid.theta_le (r : IsRapid Φ) {A : ℝ} (l : n ≤ A) : ∃ C, ∀ g T, ∑ δ ∈ T, ‖Φ (global δ * g).1‖ ≤ C * size g ^ (-A) := by
  obtain ⟨Ω, c, red⟩ := RamanujanBound.Cusp.reduction n F
  obtain ⟨N, ne, h⟩ := Rapid.uniform r AdelicMatrixIndex (K := insert 0 <| ⋃ (i) (j), (fun k : AdelicMatricesˣ => k⁻¹.1 i j) '' Ω)
    (IsCompact.insert (a := 0) <| isCompact_iUnion fun i => isCompact_iUnion fun j => c.image (Units.continuous_coe_inv.matrix_elem i j))
  obtain ⟨k, B, b, d⟩ := column_le ne l
  obtain ⟨C, p, h⟩ := h k
  obtain ⟨M, big⟩ := (c.image (continuous_size.rpow_const (p := A) fun g => .inl (size_pos g).ne')).bddAbove
  refine ⟨C * B ^ n * M, fun g T => ?_⟩
  obtain ⟨γ, t, -, x, o, rfl⟩ := red g
  have e (δ) : ‖Φ (global δ * torus F t * x).1‖ ≤ C * ∏ j, ∏ i, envelope N k ((dilate F (t j)).1 * algebraMap F _ (δ i j)) := by
    refine (h (coords (global δ * torus F t * x).1) (fun p => (dilate F (t p.2)).1 * algebraMap F _ (δ p.1 p.2)) fun q =>
      ⟨fun p => if p.1 = q.1 then x⁻¹.1 p.2 q.2 else 0, fun p => ?_, .inl (sub_eq_zero.2 ?_)⟩).trans_eq (by rw [Fintype.prod_prod_type_right])
    · dsimp only; split
      exacts [.inr (Set.mem_iUnion₂.2 ⟨_, _, x, o, rfl⟩), .inl rfl]
    trans ((global δ * torus F t * x).1 * x⁻¹.1) q.1 q.2
    · rw [Units.val_mul, Units.mul_inv_cancel_right, Units.val_mul, RamanujanBound.Cusp.coe_torus, Matrix.mul_diagonal, mul_comm]; rfl
    · generalize (global δ * torus F t * x).1 = a
      simp [dotProduct, Fintype.sum_prod_type_right, coords_apply, Matrix.mul_apply]
  let V := T.biUnion fun δ => univ.image fun j i => (δ * γ) i j
  have z : 0 ∉ V := by
    simp only [V, mem_biUnion, mem_image]
    exact fun ⟨δ, _, j, _, e⟩ => (δ * γ).det_ne_zero (Matrix.det_eq_zero_of_column_eq_zero j (congrFun e))
  have s := sum_le_sum_of_injOn (s := T) (t := Fintype.piFinset fun _ => V) (g := fun a => ∏ j, ∏ i, envelope N k ((dilate F (t j)).1 * algebraMap F _ (a j i)))
    (fun δ j i => (δ * γ) i j) (fun a _ b _ e => mul_right_cancel (b := γ) (Units.ext (Matrix.ext fun i j => congr($e j i))))
    (image_subset_iff.2 fun δ m => Fintype.mem_piFinset.2 fun j => mem_biUnion.2 ⟨δ, m, mem_image.2 ⟨j, mem_univ _, rfl⟩⟩) (fun _ _ => le_rfl)
    fun _ _ _ => prod_nonneg fun _ _ => prod_nonneg fun _ _ => envelope_nonneg
  rw [← prod_univ_sum _ fun j (v : Fin n → F) => ∏ i, envelope N k ((dilate F (t j)).1 * algebraMap F _ (v i))] at s
  replace s := s.trans (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => envelope_nonneg) fun j _ => d _ V z)
  rw [prod_mul_distrib, Fin.prod_const, Real.finsetProd_rpow _ _ fun _ _ => (inorm_pos _).le, ← map_prod, ← RamanujanBound.Cusp.dilate_sum, ← RamanujanBound.Cusp.det_torus] at s
  simp only [← mul_assoc, ← map_mul global]
  grw [sum_le_sum fun δ _ => e (δ * γ), ← mul_sum, s]
  have u := size_pos x
  have w := size_pos (torus F t)
  rw [map_mul, map_mul, size_global, one_mul, Real.mul_rpow w.le u.le, Real.rpow_neg u.le]
  grw [← show size x ^ A ≤ M from big ⟨x, o, rfl⟩]
  refine le_of_eq (show C * (B ^ n * size (torus F t) ^ (-A)) = _ by field_simp)

theorem lintegral_exp : ∫⁻ g, .ofReal (Real.exp (-|detPos g|)) ∂vol n F < ⊤ := by
  have s : Summable fun k : ℤ => Real.exp 1 * Real.exp (-|(k : ℝ)|) := .mul_left _ <| by
    refine .of_nat_of_neg ?_ ?_ <;> simpa using Real.summable_exp_neg_nat
  have d := Module.finrank_pos (R := ℚ) (M := F)
  have (k : ℤ) : ∃ z : AdelicMatricesˣ, detPos z = -k := ⟨torus F fun _ => k / n / Module.finrank ℚ F, by simp [-Nat.cast_add]; field_simp⟩
  choose z e using this
  have o := (RamanujanBound.Change.isClosed_boundedDeterminantSet₂ (n := n) (E := F) (T := 1)).measurableSet
  refine lt_of_le_of_lt ((lintegral_mono (g := fun g => ∑' k : ℤ, (boundedDeterminantSet₂ n F 1).indicator (fun _ => .ofReal (Real.exp 1 * Real.exp (-|(k : ℝ)|))) (g * z k))
    fun g => le_trans ?_ (ENNReal.le_tsum (round (detPos g)))).trans_eq ?_) (ENNReal.mul_lt_top s.tsum_ofReal_lt_top (RamanujanBound.Change.vol_slab_lt_top (n := n) (E := F) 1))
  · have := (abs_sub_round (detPos g)).trans (half_le_self zero_le_one)
    rw [Set.indicator_of_mem (by rwa [RamanujanBound.Change.mem_boundedDeterminantSet_iff, RamanujanBound.Change.detPos_mul, e]), ← Real.exp_add]
    gcongr; grind
  rw [lintegral_tsum fun k => by exact ((measurable_const.indicator o).comp (measurable_mul_const _)).aemeasurable, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun k => (RamanujanBound.Change.lintegral_vol_mul (by simp [Set.indicator, RamanujanBound.Change.mem_boundedDeterminantSet_iff]) _).trans (lintegral_indicator_const o _)

theorem IsRapid.integrable (r : IsRapid Φ) {σ : ℝ} (l : n + 1 < σ) : Integrable fun g : AdelicMatricesˣ => ‖Φ g‖ * size g ^ σ := by
  set f := fun g : AdelicMatricesˣ => ‖Φ g‖ * size g ^ σ
  have c : Continuous f := (r.continuous.comp Units.continuous_val).norm.mul (continuous_size.rpow_const fun g => .inl (size_pos g).ne')
  have p (g) : 0 ≤ f g := by have := size_pos g; positivity
  obtain ⟨A, a⟩ := r.theta_le (A := σ - 1) (by linarith)
  obtain ⟨B, b⟩ := r.theta_le (A := σ + 1) (by linarith)
  refine ⟨c.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall p)).2 ((RamanujanBound.Change.lintegral_unfold c.measurable.ennreal_ofReal).symm.trans_lt ?_)⟩
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := A ⊔ B)) lintegral_exp)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun g => ENNReal.summable.tsum_le_of_sum_le fun T => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => p _, ← ENNReal.ofReal_mul' (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have s := size_pos g
  simp only [f, map_mul, size_global, one_mul, ← sum_mul]
  obtain e | e := abs_choice (detPos g)
  · grw [a, ← le_max_left, mul_assoc, ← Real.rpow_add s, e]; simp [size_eq]
  · grw [b, ← le_max_right, mul_assoc, ← Real.rpow_add s, e]; simp [size_eq, ← Real.exp_mul]

end SteinbergForms.Actual.Linear
