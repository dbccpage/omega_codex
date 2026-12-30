import Gln.GaussianModel.RankTwo.Automorphic.Measure.AdelicPlane

noncomputable section
namespace Automorphic
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped Matrix ENNReal
variable {F : Type} [Field F] [NumberField F]

theorem row_ratGL_mul (γ : GL (Fin 2) F) (g : GA F) : (rationalToAdelicGL2 γ * g).1 1 = vec (γ.1 1) g := rfl
theorem det_ratGL (γ : GL (Fin 2) F) : (rationalToAdelicGL2 γ).det = diag γ.det := Units.ext (RingHom.map_det ..).symm
theorem ratGL_diagonal (a d : Fˣ) : rationalToAdelicGL2 (diagonalGL a d) = diagonalGL (diag a) (diag d) := map_diagonalGL ..

theorem exists_row_eq {K : Type} [Field K] {v : Fin 2 → K} (n : v ≠ 0) : ∃ γ : GL (Fin 2) K, γ.det = 1 ∧ γ.1 1 = v := by
  obtain ⟨γ, e⟩ := (Semifield.isCoprime_iff.2 (Fin.exists_fin_two.1 (Function.ne_iff.1 n))).exists_SL2_row 1
  exact ⟨γ, by simp, funext (Fin.forall_fin_two.2 e)⟩

variable (F) in
theorem exists_short_vec : ∃ r, ∀ g : GA F, g.det = 1 → ∃ v ≠ 0, ∀ i, vec v g i ∈ cube F r := by
  obtain ⟨r, p, h⟩ := ((Filter.eventually_ge_atTop (0 : ℝ)).and (((Filter.tendsto_pow_atTop (Module.finrank_pos (R := ℚ) (M := F)).ne').atTop_mul_const
    (volume_cube_pos F one_pos)).eventually_gt_atTop 1)).exists
  rw [← volume_cube p, Measure.real, ← ENNReal.ofReal_lt_iff_lt_toReal zero_le_one isCompact_cube.measure_ne_top, ENNReal.ofReal_one] at h
  refine ⟨r + r, fun g d => ?_⟩
  let ι := (algebraMap F (Adele F)).toAddMonoidHom.compLeft (Fin 2)
  have := countable F
  have : Countable ι.range := (Set.countable_range ι).to_subtype
  have fund : IsAddFundamentalDomain ι.range (.pi .univ fun _ : Fin 2 => domain F) volume :=
    .mk' (MeasurableSet.univ_pi fun _ => measurableSet_domain).nullMeasurableSet fun z => by
      choose a p u using fun i => existsUnique_add_mem_domain (z i)
      simp only [add_comm (z _)] at p u
      refine ⟨⟨_, a, rfl⟩, fun i _ => p i, ?_⟩
      rintro ⟨_, b, rfl⟩ q; obtain rfl : b = a := funext fun i => u i _ (q i trivial); rfl
  have m : NullMeasurableSet (.pi .univ fun _ : Fin 2 => cube F r) := (isCompact_univ_pi fun _ => isCompact_cube).nullMeasurableSet
  obtain ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩, n, k⟩ := exists_pair_mem_lattice_not_disjoint_vadd fund (m.preimage (measurePreserving_vecMul d).quasiMeasurePreserving)
    (by simpa [(measurePreserving_vecMul d).measure_preimage m, volume_pi_pi] using one_lt_pow' h two_ne_zero)
  obtain ⟨_, ⟨y, p, rfl⟩, z, q, e : ι b + z = ι a + y⟩ := Set.not_disjoint_iff.1 k
  refine ⟨a - b, sub_ne_zero.2 (by rintro rfl; exact n rfl), fun i => ?_⟩
  change (ι (a - b) ᵥ* g.1) i ∈ _
  rw [show ι (a - b) = z - y by rw [map_sub]; linear_combination -e, Matrix.sub_vecMul]
  exact sub_mem_cube (q i trivial) (p i trivial)

variable (F) in
theorem exists_idele_reduction (T : ℝ) : ∃ C : Set (Idele F), IsCompact C ∧
    ∀ d : Idele F, ∃ a, ∃ c ∈ C, d = diag a * (realIdele F (pos (d : Class F) - T) * c) := by
  obtain ⟨C, k, h⟩ := exists_compact F
  refine ⟨_, k.image (continuous_const_mul (realIdele F T)), fun d => ?_⟩
  obtain ⟨a, m⟩ := h ((realIdele F (pos (d : Class F)))⁻¹ * d) (by simp [inorm_eq_exp d])
  refine ⟨a⁻¹, _, ⟨_, m, rfl⟩, ?_⟩
  rw [← mul_assoc _ (realIdele F T), ← realIdele_add, sub_add_cancel, mul_assoc, mul_inv_cancel_left, map_inv, mul_comm d, inv_mul_cancel_left]

open Classical in
theorem realIdele_mem_cube {t : ℝ} (h : 0 ≤ t) : (realIdele F t).1 ∈ cube F 1 :=
  ⟨norm_le_iff_normAtPlace.2 fun w => by
    rw [arch_realIdele, Algebra.algebraMap_eq_smul_one, mixedEmbedding.normAtPlace_smul]
    simpa using div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 h) (Module.finrank ℚ F).cast_nonneg, by simp [mem_integral]⟩

variable (F) in
theorem reduction_special : ∃ Ω : Set (GA F), IsCompact Ω ∧ (∀ k ∈ Ω, k.det = 1) ∧ ∀ g : GA F, g.det = 1 →
    ∃ γ : GL (Fin 2) F, γ.det = 1 ∧ ∃ t ≥ (0 : ℝ), ∃ k ∈ Ω, g = rationalToAdelicGL2 γ * (diagonalGL (realIdele F (-t)) (realIdele F t) * k) := by
  obtain ⟨r, short⟩ := exists_short_vec F
  obtain ⟨s, -, dom⟩ := exists_domain_subset F
  obtain ⟨C, cC, red⟩ := exists_idele_reduction F (-Real.log ((r * 1 + r * 1) ^ Module.finrank ℚ F))
  refine ⟨(fun z : Adele F × Idele F × GA F => upperRightHom z.1 * (diagonalGL z.2.1⁻¹ z.2.1 * z.2.2)) ''
    cube F (1 * (1 * s)) ×ˢ C ×ˢ ((maxCompact F : Set (GA F)) ∩ {k : GA F | k.det = 1}),
    (isCompact_cube.prod (cC.prod (isCompact_maxCompact.inter_right (isClosed_eq (by fun_prop) continuous_const)))).image (by fun_prop),
    ?_, fun g o => ?_⟩
  · rintro _ ⟨z, ⟨-, -, -, e : _ = _⟩, rfl⟩; simp only [map_mul, det_upper, e]; simp
  obtain ⟨v, n, m⟩ := short g o
  obtain ⟨γ, p, rfl⟩ := exists_row_eq n
  obtain ⟨x, d, k, K, q, e⟩ := exists_iwasawa_special (g := rationalToAdelicGL2 γ * g) (by rw [map_mul, det_ratGL]; simp [p, o])
  have l : d.1 ∈ cube F (r * 1 + r * 1) := by
    have : d.1 = (vec (γ.1 1) g ᵥ* k⁻¹.1) 1 := by rw [← row_ratGL_mul, ← row_mul, e, mul_inv_cancel_right, row_upper_mul]; rfl
    rw [this, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    simp only [← small_one] at m ⊢
    exact add_mem_small (mul_mem_small (m 0) (entry_mem_cube (inv_mem K) ..)) (mul_mem_small (m 1) (entry_mem_cube (inv_mem K) ..))
  obtain ⟨a, c, mc, h⟩ := red d
  obtain ⟨t, pt, rfl⟩ : ∃ t ≥ 0, d = diag a * (realIdele F t * c) :=
    ⟨_, sub_nonneg.2 (neg_le_neg (Real.log_le_log (inorm_pos d) ((inorm_le l ∅).trans_eq (mul_one _)))), h⟩
  obtain ⟨b, mb, -⟩ := existsUnique_add_mem_domain ((diag a * (diag a)⁻¹⁻¹).1 * x)
  have mul {z u} (h : z ∈ cube F u) : (realIdele F t).1 * z ∈ cube F (1 * u) := small_one (K := F) ▸ mul_mem_small (small_one (K := F) ▸ realIdele_mem_cube pt) h
  refine ⟨(upperRightHom b * diagonalGL a a⁻¹ * γ)⁻¹, by simp only [map_inv, map_mul, det_upper, p]; simp, t, pt, _,
    ⟨(_, c, k), ⟨mul (mul (dom mb)), mc, K, q⟩, rfl⟩, ?_⟩
  rw [map_inv, eq_inv_mul_iff_mul_eq, map_mul, mul_assoc, e, map_mul, ratGL_diagonal, map_upper, map_inv, realIdele_neg]
  simp only [← mul_assoc (G := GA F), mul_left_inj]
  rw [mul_assoc (upperRightHom _), diagonalGL_mul_upper, diagonalGL_mul_upper, ← mul_assoc (upperRightHom _), ← AddChar.map_add_eq_mul]
  simp [mul_assoc, diagonalGL_mul, add_comm, -mul_inv_rev, mul_inv, -Matrix.GeneralLinearGroup.upperRightHom_apply]

variable (F) in
theorem reduction : ∃ Ω : Set (GA F), IsCompact Ω ∧ ∀ g : GA F, ∃ (γ : GL (Fin 2) F) (s : ℝ), ∃ t ≥ (0 : ℝ), ∃ k ∈ Ω,
    g = rationalToAdelicGL2 γ * (diagonalGL (realIdele F s) (realIdele F s) * (diagonalGL (realIdele F (-t)) 1 * k)) := by
  obtain ⟨Ω, cΩ, -, h⟩ := reduction_special F
  obtain ⟨C, cC, red⟩ := exists_idele_reduction F 0
  refine ⟨(fun z => z.1 * diagonalGL z.2 1) '' Ω ×ˢ C, (cΩ.prod cC).image (by fun_prop), fun g => ?_⟩
  obtain ⟨a, c, m, d⟩ := red g.det
  rw [← add_halves (_ - _), realIdele_add] at d
  generalize (_ / _ : ℝ) = s at d
  obtain ⟨γ, -, t, p, k, n, e⟩ := h ((diagonalGL (diag a) 1)⁻¹ * g * (diagonalGL (realIdele F s) (realIdele F s) * diagonalGL c 1)⁻¹)
    (by rw [map_mul, map_inv _ (_ * _), mul_inv_eq_one]; simp [d])
  refine ⟨diagonalGL a 1 * γ, t + s, t + t, by positivity, _, ⟨(k, c), ⟨n, m⟩, rfl⟩, ?_⟩
  rw [mul_inv_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul] at e
  simp only [e, map_mul, ratGL_diagonal, mul_assoc, mul_right_inj]
  rw [← mul_assoc k, ← diagonalGL_comm]
  simp only [← mul_assoc, diagonalGL_mul, ← realIdele_add, mul_one, map_one]; ring_nf

end Automorphic
