import Gln.GaussianModel.Ramanujan.BaseChange.PoincareSeries.UnipotentDomain

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Compare
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
variable {n : ℕ} {E : Type} [Field E] [NumberField E]

theorem integral_unfold {Y X T Γ : Type} [MeasurableSpace Y] [Countable X] [Countable Γ] {μ ν : Measure Y} {τ : Γ → Y → Y}
    (m : ∀ γ, MeasurableEmbedding (τ γ)) (e : Measure.sum (fun γ => μ.map (τ γ)) = ν) {G : X → Y → ℂ} (i : ∀ x, Integrable (G x) μ)
    {K : Set Y} (ae : ∀ᵐ y ∂μ, y ∈ K) (fin : {x | ∃ y ∈ K, G x y ≠ 0}.Finite) (ι : T × Γ → X) (inj : ι.Injective)
    (onto : ∀ x y, G x y ≠ 0 → x ∈ Set.range ι) {H : T → Y → ℂ} (eq : ∀ t γ y, G (ι (t, γ)) y = H t (τ γ y)) :
    ∫ y, ∑' x, G x y ∂μ = ∑' t, ∫ y, H t y ∂ν := by
  have s : Summable fun x => ∫ y, ‖G x y‖ ∂μ := summable_of_ne_finset_zero (s := fin.toFinset) fun x h =>
    integral_eq_zero_of_ae (ae.mono fun y k => by simp_all)
  have s' : Summable fun p => ∫ y, G (ι p) y ∂μ := .of_norm_bounded (s.comp_injective inj) fun _ => norm_integral_le_integral_norm _
  rw [← integral_tsum_of_summable_integral_norm i s, ← inj.tsum_eq, s'.tsum_prod, ← e]
  · refine tsum_congr fun t => ?_
    rw [integral_sum_measure (integrable_sum_measure (fun γ => ?_) ?_)]
    · simp only [(m _).integral_map, eq]
    · simpa only [(m _).integral_map, Function.comp_def, eq] using (s.comp_injective inj).prod_factor t
    · simpa only [(m _).integrable_map_iff, Function.comp_def, ← eq] using i _
  · exact fun x h => (exists_ne_zero_of_integral_ne_zero h).elim (onto x)

theorem integrable_finite {Y X : Type} [MeasurableSpace Y] {μ : Measure Y} {G : X → Y → ℂ} (i : ∀ x, Integrable (G x) μ)
    {K : Set Y} (ae : ∀ᵐ y ∂μ, y ∈ K) (fin : {x | ∃ y ∈ K, G x y ≠ 0}.Finite) : Integrable (fun y => ∑' x, G x y) μ :=
  (integrable_finsetSum fin.toFinset fun x _ => i x).congr (ae.mono fun y k => (tsum_eq_sum fun x h => by simp_all).symm)

theorem sum_cell_left : Measure.sum (fun γ => (cell E (Above n)).map (umul (rat γ))) = volume := Measure.ext_of_lintegral _ fun f m => by
  rw [lintegral_sum_measure, ← tsum_lintegral_cell_left]
  exact tsum_congr fun γ => lintegral_map m (measurePreserving_unipotentMul_left _).measurable

theorem sum_cell_right : Measure.sum (fun γ => (cell E (Above n)).map (umul · (rat γ))) = volume := Measure.ext_of_lintegral _ fun f m => by
  rw [lintegral_sum_measure, ← tsum_lintegral_cell_right]
  exact tsum_congr fun γ => lintegral_map m (measurePreserving_unipotentMul_right _).measurable

variable (n E) in
theorem cell_compact : ∃ K, IsCompact K ∧ ∀ᵐ y ∂cell E (Above n), y ∈ K := by
  obtain ⟨r, -, h⟩ := exists_domain_subset E
  refine ⟨_, isCompact_univ_pi fun _ => isCompact_cube (r := r), ?_⟩
  rw [cell_eq]
  exact (ae_restrict_mem Series.measurable_tile).mono fun y m i t => h (m i t)

theorem finite_matrices {C : Set (Matrix (Fin n) (Fin n) (Adele E))} (k : IsCompact C) :
    {X : Matrix (Fin n) (Fin n) E | X.map (algebraMap E (Adele E)) ∈ C}.Finite :=
  (Set.Finite.pi' fun i => Set.Finite.pi' fun j => finite_of_isCompact (k.image (continuous_id.matrix_elem i j))).subset fun _ m _ _ => ⟨_, m, rfl⟩

theorem exists_jacobian {L ι κ : Type} [Field L] [NumberField L] [Fintype ι] [Fintype κ] {e : (ι → Adele L) → κ → Adele E} (h : IsHomeomorph e)
    (add : ∀ x y, e (x + y) = e x + e y) : ∃ z : ℂ, ∀ f : (κ → Adele E) → ℂ, ∫ y, f (e y) = z * ∫ y, f y ∧ z ≠ 0 := by
  let e' : (ι → Adele L) ≃ₜ+ (κ → Adele E) := .mk' h.homeomorph add
  have : (volume.map e).IsAddHaarMeasure := e'.isAddHaarMeasure_map volume
  refine ⟨(volume.map e).addHaarScalarFactor volume, fun f => ⟨?_, by exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ..).ne'⟩⟩
  rw [← h.isClosedEmbedding.integral_map]
  nth_rw 1 [Measure.isAddLeftInvariant_eq_smul (volume.map e) volume]
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

end RamanujanBound.Change.Compare
