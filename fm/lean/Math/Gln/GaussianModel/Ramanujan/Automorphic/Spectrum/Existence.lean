import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.CommonEigenvector
import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.EllipticMatrixPairing
import Gln.GaussianModel.RankTwo.Automorphic.EigenformExistence.Averaging

noncomputable section
namespace RamanujanBound.Cusp.Spectrum
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement Matrix
open Automorphic.Tate (psi)
attribute [-simp] Valued.toNormedField.norm_le_one_iff Valued.toNormedField.norm_le_iff Matrix.coe_units_inv
variable {n N : ℕ} {E : Type} [Field E] [NumberField E] {w : Place E}

variable (n w) in
theorem exists_functional : ∃ f : Matrix (Fin n) (Fin n) (w.adicCompletion E) →+ w.adicCompletion E, Continuous f ∧
    (∀ X r, 0 ≤ r → (∀ i j, ‖X i j‖ ≤ r) → ‖f X‖ ≤ r) ∧ ∀ k, 0 < k → k < n → ∀ (g : GL _ (w.adicCompletion E)) y,
      ∃ s X, (g⁻¹ * unipotent k s * g).1 - 1 = X ∧ (g⁻¹ * unipotent k s * g)⁻¹.1 - 1 = -X ∧ f X = y ∧ ∀ i j, ‖X i j‖ ≤ ‖y‖ := by
  obtain ⟨A, h⟩ := exists_unipotent n (w.adicCompletionIntegers E) (w.adicCompletion E)
  have i (i j) : ‖(algebraMap _ (w.adicCompletion E)).mapMatrix A i j‖ ≤ 1 := mem_integers.1 (A i j).2
  generalize (algebraMap _ (w.adicCompletion E)).mapMatrix A = A at h i
  refine ⟨.mk' (fun X => (A * X).trace) (by simp [mul_add]), (continuous_const_mul A).matrix_trace, fun X r p l => ?_, fun k a b g y => ?_⟩
  · simp only [AddMonoidHom.mk'_apply, trace, diag_apply, mul_apply]
    iterate 2 refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg p fun _ _ => ?_
    grw [norm_mul, i, l, one_mul]
  obtain ⟨s, X, p, q, e, l⟩ := h k a b g y
  exact ⟨s, X, p, q, e, fun i j => (l i j).elim fun x e => by rw [e]; exact (norm_mul_le_of_le le_rfl (mem_integers.1 x.2)).trans_eq (mul_one _)⟩

variable (n) in
theorem exists_character (ne : N ≠ 0) {x : w.adicCompletion E} (h : psi (adeleAt w x) ≠ 1) (l : ‖x * N‖ ≤ 1) :
    ∃ χ : GA n E → Circle, Continuous χ ∧ (∀ k ∈ principal n N E, ∀ l ∈ principal n N E, χ (k * l) = χ k * χ l) ∧
      (∀ k ∈ principal n (N * N) E, χ k = 1) ∧ ∀ k, 0 < k → k < n → ∀ g, ∃ s, ∃ h ∈ principal n N E, unipotent k s * g = g * h ∧ χ h ≠ 1 := by
  obtain ⟨f, c, bound, onto⟩ := exists_functional n w
  have one (X : Matrix (Fin n) (Fin n) _) (l : ∀ i j, ‖X i j‖ ≤ ‖(N * N : w.adicCompletion E)‖) : psi (adeleAt w (f X / (N * N))) = 1 := Automorphic.Tate.psi_adeleAt <| by
    rw [norm_div]; exact div_le_one_of_le₀ (bound X _ (norm_nonneg _) l) (norm_nonneg _)
  have : Continuous fun k : GA n E => (comp w k).1 := Units.continuous_val.comp continuous_comp
  refine ⟨fun k => psi (adeleAt w (f ((comp w k).1 - 1) / (N * N))),
    Automorphic.Tate.continuous_psi.comp' (continuous_adeleAt.comp' ((c.comp' (this.fun_sub continuous_const)).div_const _)), fun k a l b => ?_,
    fun k m => one _ (by simpa only [Near, Nat.cast_mul] using ((mem_principal.1 m).2 w).1), fun k a b g => ?_⟩
  · have one := one (((comp w k).1 - 1) * ((comp w l).1 - 1)) fun i j => by
      rw [mul_apply, norm_mul]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
        fun m _ => norm_mul_le_of_le (((mem_principal.1 a).2 w).1 i m) (((mem_principal.1 b).2 w).1 m j)
    rw [← mul_one (psi _ * psi _), ← one]
    simp only [← AddChar.map_add_eq_mul, ← map_add, ← add_div, MonoidHom.map_mul, Units.val_mul]
    congr 4; noncomm_ring
  obtain ⟨s, X, p, q, e, small⟩ := onto k a b (comp w g) (x * N * N)
  replace small (i j) := (small i j).trans ((norm_mul_le_of_le l le_rfl).trans_eq (one_mul _))
  refine ⟨fun i j => adeleAt w (s i j), matrixAt w ((comp w g)⁻¹ * unipotent k s * comp w g),
    matrixAt_mem ⟨by rwa [Near, p], by rw [Near, q]; simpa⟩, ?_, by simp only [comp_matrixAt, p, e]; simpa [mul_assoc, ne]⟩
  rw [mul_matrixAt]
  simp only [← mul_assoc, mul_inv_cancel, mul_inv_cancel_right, one_mul]
  exact congrArg (· * g) (Units.ext (Matrix.ext fun i j => by simp [matrixAt_apply, unipotent_apply, apply_ite (adeleAt w)]))

theorem exists_second (v : Place E) : ∃ N : ℕ, ‖(N : v.adicCompletion E)‖ = 1 ∧ ∃ (w : Place E) (x : _), psi (adeleAt w x) ≠ 1 ∧ ‖x * N‖ ≤ 1 := by
  have one : ‖((pnorm v + 1 : ℕ) : v.adicCompletion E)‖ = 1 := by
    have : ‖(pnorm v : v.adicCompletion E)‖ < 1 := by simpa only [map_natCast] using (norm_int_lt_iff v _).2 v.asIdeal.absNorm_mem
    simp [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, this.ne, this.le]
  obtain ⟨w, l⟩ : ∃ w : Place E, ‖((pnorm v + 1 : ℕ) : w.adicCompletion E)‖ < 1 := by
    by_contra! h
    refine inv_ne_zero (Nat.cast_ne_zero.2 (pnorm v).succ_ne_zero) (eq_zero_of_mem_cube (K := E) (r := (pnorm v + 1 : ℕ)⁻¹) ⟨?_, fun w => ?_⟩
      (inv_lt_one_of_one_lt₀ (by simpa using pnorm_pos v)))
    · rw [arch_algebraMap, norm_le_iff_normAtPlace]; intro w
      rw [mixedEmbedding.normAtPlace_apply, map_inv₀, InfinitePlace.map_natCast]
    · rw [ev_algebraMap, map_inv₀, map_natCast, norm_inv]; exact inv_le_one_of_one_le₀ (h w)
  obtain ⟨x, h⟩ := Automorphic.Tate.exists_psi_adeleAt_ne w
  obtain ⟨m, l⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one l).const_mul x).norm.eventually_le_const (u := 1) (by simp)).exists
  exact ⟨(pnorm v + 1) ^ m, by rw [Nat.cast_pow, norm_pow, one, one_pow], w, x, h, by rwa [Nat.cast_pow]⟩

theorem isClosed_global : IsClosed (Set.range (global (n := n) (E := E))) := CompactlyGeneratedSpace.isClosed fun K c => by
  rw [← Set.image_preimage_eq_range_inter]
  exact ((((Set.Finite.pi' fun i => .pi' fun j => finite_of_isCompact (c.image (Units.continuous_val.matrix_elem i j))).preimage
    (f := fun γ : GL (Fin n) E => γ.1) Units.val_injective.injOn).subset fun γ m i j => ⟨global γ, m, rfl⟩).image _).isClosed

theorem pos_det {k : GA n E} (m : k ∈ principal n N E) : pos (K := E) (k.det : Idele E) = 0 := by
  obtain ⟨C, b⟩ := (isCompact_principal (n := n) (N := N)).exists_bound_of_continuousOn (f := fun k => pos (K := E) (k.det : Idele E))
    (continuous_pos.comp (QuotientGroup.continuous_mk.comp GeneralLinearGroup.continuous_det)).continuousOn
  by_contra ne
  obtain ⟨i, l⟩ := exists_lt_nsmul (abs_pos.2 ne) C
  exact l.not_ge (by simpa using b _ (pow_mem m i))

theorem exists_equivariant {χ : GA n E → Circle} (c : Continuous χ) (mul : ∀ k ∈ principal n N E, ∀ l ∈ principal n N E, χ (k * l) = χ k * χ l) :
    ∃ φ : Fn n E, φ 1 ≠ 0 ∧ (∀ γ g, φ (global γ * g) = φ g) ∧ rightBy (centre (realIdele E 1)) φ = φ ∧
      ∀ k ∈ principal n N E, ∀ g, χ k * φ (g * k) = φ g := by
  have := isCompact_iff_compactSpace.1 (isCompact_principal (n := n) (N := N) (E := E))
  have : IsClosed ((global (n := n) (E := E)).range : Set (GA n E)) := isClosed_global
  obtain ⟨φ, ne, left, right⟩ := Automorphic.Existence.exists_equivariant global.range (principal n N E) c mul <| by
    rintro _ m ⟨γ, rfl⟩
    obtain rfl : γ = 1 := Units.ext <| Matrix.ext fun i j => mixedEmbedding_injective E <| by
      simpa [compArch_apply, one_apply] using congr($((mem_principal.1 m).1) i j)
    simpa using mul 1 (one_mem _) 1 (one_mem _)
  refine ⟨φ.compContinuous ⟨fun g => centre (realIdele E (-pos (K := E) (g.det : Idele E) / n)) * g, by fun_prop⟩, by simpa, fun γ g => ?_, ?_,
    fun k m g => by simpa [pos_det m, ← mul_assoc] using right k m _⟩
  · have : ((global γ).det : Idele E) = (1 : Class E) := by rw [GeneralLinearGroup.map_det]; exact Automorphic.mk_diag _
    simpa [this, (commute_centre ..).left_comm] using left _ ⟨γ, rfl⟩ _
  · refine DFunLike.ext _ _ fun g => congrArg φ ?_
    obtain rfl | ne := eq_or_ne n 0
    · exact Subsingleton.elim ..
    simp only [ContinuousMap.coe_mk, ContinuousMap.coe_mulRight]
    rw [← (commute_centre _ g).eq, ← mul_assoc, ← map_mul, ← realIdele_add, MonoidHom.map_mul, det_centre]
    congr 3
    simp [show pos (K := E) (realIdele E 1) = 1 from pos_real 1]; field_simp; ring

theorem integral_unipotent [MeasurableSpace (AdeleClass E)] [BorelSpace (AdeleClass E)] (μ : Measure (Fin n → Fin n → AdeleClass E))
    [μ.IsAddHaarMeasure] {φ : GA n E → ℂ} (left : ∀ γ g, φ (global γ * g) = φ g) (k s g) :
    ∫ x, φ (unipotent k (fun i j => (x i j).out) * g) ∂μ = ∫ x, φ (unipotent k (fun i j => (x i j).out) * (unipotent k s * g)) ∂μ := by
  rw [← integral_add_right_eq_self _ fun i j => (s i j : AdeleClass E)]
  refine congrArg _ (funext fun x => ?_)
  have this (i j) : ∃ a, algebraMap E (Adele E) a = (x i j + (s i j : AdeleClass E)).out - ((x i j).out + s i j) :=
    (QuotientAddGroup.eq_iff_sub_mem (N := AdeleRing.principalSubgroup (𝓞 E) E)).1 (by simp)
  choose a e using this
  rw [eq_comm, ← left (unipotent k a), map_unipotent]
  simp only [← mul_assoc, ← unipotent_add, Pi.add_def, e, add_assoc, sub_add_cancel]

end Spectrum
open GaussianFoundations.Ideles RamanujanBound.Statement Spectrum MeasureTheory

theorem formsExist (n : ℕ) : FormsExist n := fun E _ _ v => by
  obtain ⟨N, one, w, x, h, l⟩ := exists_second v
  have ne : N ≠ 0 := by rintro rfl; simp at one
  obtain ⟨χ, c, mul, trivial, radical⟩ := exists_character n ne h l
  obtain ⟨φ, nz, left, central, right⟩ := exists_equivariant c mul
  have level : HasLevel (N * N) φ := fun k m => DFunLike.ext _ _ fun g => by
    simpa [trivial k m] using right k (principal_le (dvd_mul_left ..) m) g
  have cusp : IsCuspidal φ := fun μ _ k a b g => by
    obtain ⟨s, h, m, e, ne⟩ := radical k a b g
    refine eq_zero_of_mul_eq_self_left (mt Circle.coe_eq_one.1 ne) ?_
    conv_lhs => rw [integral_unipotent μ left k s, e, ← integral_const_mul]
    simp only [← mul_assoc, right h m]
  obtain ⟨ψ, -, cusp, -, eigen⟩ := exists_eigen (z := realIdele E 1) (one_pos.trans_eq (pos_real 1).symm) (central.trans (one_smul ℂ φ).symm)
    ⟨fun e => nz (congrFun e 1), φ.continuous, ⟨_, φ.norm_coe_le_norm⟩, left, cusp⟩ (mul_ne_zero ne ne) level
  exact ⟨ψ, (eigen v (level.isUnramified (by simp [one]))).imp fun _ s => ⟨cusp, s⟩⟩

end RamanujanBound.Cusp
