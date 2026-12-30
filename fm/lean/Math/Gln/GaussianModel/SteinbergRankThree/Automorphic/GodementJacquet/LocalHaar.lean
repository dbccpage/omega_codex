import Gln.GaussianModel.SteinbergRankThree.Automorphic.GodementJacquet.Places
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.SimpleAlgebra

noncomputable section

namespace SteinbergRankThree.Analysis.Standard

open NumberField GaussianFoundations.Ideles Filter Topology Set
open MeasureTheory hiding integral
open Measure
open scoped NNReal ENNReal Pointwise

class IsLocal (K : Type) [NormedField K] : Prop where
  out : letI := borel K; ∃ μ : Measure K, μ.IsAddHaarMeasure ∧ ∀ (a : Kˣ) s, MeasurableSet s → μ (a • s) = ‖a.1‖₊ * μ s

instance : IsLocal ℝ := ⟨(volume : Measure ℝ), inferInstanceAs (volume : Measure ℝ).IsAddHaarMeasure, fun a s _ =>
  (addHaar_smul volume a.1 s).trans (by simp [← Real.enorm_eq_ofReal_abs, enorm_eq_nnnorm])⟩

variable [Datum]

theorem Local.prime_unit (v : Place E) (a) : (prime v).unit a = atFin v a := Units.ext <| Adele.ext
  (by show arch (1 + adeleAt v _) = _; rw [map_add, arch_adeleAt, add_zero]; rfl) fun w => by
    show ev w (1 + adeleAt v _) = (fin w (atFin v a)).1
    obtain rfl | n := eq_or_ne w v
    · simp
    · simp [ev_adeleAt_ne n, fin_ne n]

theorem inorm_atFin (v : Place E) (a) : inorm (atFin v a) = ‖a.1‖ := by
  rw [inorm_apply, finprod_eq_single _ v] <;> simp +contextual [fin_ne]

open Classical in
instance (v : Place E) : IsLocal (v.adicCompletion E) := by
  let := borel (v.adicCompletion E)
  have : BorelSpace (v.adicCompletion E) := ⟨rfl⟩
  let B : Set (Adele E) := {z | ‖arch z‖ ≤ 1 ∧ ∀ w ≠ v, ‖ev w z‖ ≤ 1}
  let μ := (volume.restrict B).map (ev v)
  have e {s} (m : MeasurableSet s) : μ s = volume (ev v ⁻¹' s ∩ B) :=
    have c : Measurable (ev v) := (by fun_prop : Continuous (ev v)).measurable
    (map_apply c m).trans (restrict_apply (c m))
  have : μ.IsAddLeftInvariant := (forall_measure_preimage_add_iff μ).1 fun a s m => by
    rw [e m, e (measurable_const_add a m), ← measure_preimage_add volume (adeleAt v a) (ev v ⁻¹' s ∩ B)]
    congr 1; ext z; simp +contextual [B, ev_adeleAt_ne]
  have b : μ (Metric.closedBall 0 1) = volume (cube E 1) := by
    rw [e measurableSet_closedBall]
    congr 1; ext z; simp only [B, cube, mem_integral, mem_inter_iff, mem_preimage, mem_closedBall_zero_iff, mem_ofPred]
    exact ⟨fun h => ⟨h.2.1, fun w => (eq_or_ne w v).elim (· ▸ h.1) (h.2.2 w)⟩, by aesop⟩
  refine ⟨μ, isAddHaarMeasure_of_isCompact_nonempty_interior μ _ (isCompact_closedBall 0 1)
    ⟨0, mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds 0 one_pos)⟩ (b ▸ (ENNReal.toReal_pos_iff.1 (volume_cube_pos E one_pos)).1.ne')
    (b ▸ isCompact_cube.measure_ne_top), fun a s m => ?_⟩
  rw [e m, e (m.const_smul a), ← enorm_eq_nnnorm, ← ofReal_norm, ← inorm_atFin, ← volume_smul]
  congr 1; ext z
  rw [GaussianFoundations.Ideles.mem_smul, ← map_inv, ← Local.prime_unit]
  show _ ↔ (1 + adeleAt v _) * z ∈ _
  rw [mem_inter_iff, mem_preimage, mem_smul_set_iff_inv_smul_mem]
  simp +contextual [B, ev_adeleAt_ne, Units.smul_def]

instance (p : Spot) : IsLocal (loc p).K := by
  obtain v | w := p; exacts [inferInstanceAs (IsLocal (v.adicCompletion E)), inferInstanceAs (IsLocal ℝ)]

variable {K : Type} [NormedField K] [ProperSpace K] [Algebra E K]

def scalar : Kˣ →* (Alg K)ˣ := Units.map (algebraMap K (Alg K)).toMonoidHom

@[simp] theorem val_scalar (a : Kˣ) : (scalar a).1 = algebraMap K _ a := rfl

theorem scalar_comm (a : Kˣ) (g) : scalar a * g = g * scalar a := Units.ext (Algebra.commutes ..)

@[simp] theorem reducedNorm_unit_ne_zero (g : (Alg K)ˣ) : reducedNorm₂ g.1 ≠ 0 := (det g).ne_zero
@[simp] theorem reducedNorm_unit_inv (g : (Alg K)ˣ) : reducedNorm₂ g⁻¹.1 = (reducedNorm₂ g.1)⁻¹ := map_units_inv ..

theorem isOpenEmbedding_val : IsOpenEmbedding (Units.val : _ → Alg K) := by
  have e : {x : Alg K | IsUnit x} = {x | reducedNorm₂ x ≠ 0} := by simp [← isUnit_reducedNorm]
  refine ⟨Units.isEmbedding_val_mk' (f := fun x => (reducedNorm₂ x)⁻¹ • x.adj) (e ▸ (continuous_reducedNorm₂.continuousOn.inv₀ fun _ => id).smul ?_) fun g => ?_, ?_⟩
  · unfold Alg.adj; fun_prop
  · exact Units.eq_inv_of_mul_eq_one_left (by simp [Alg.mul_adj, Algebra.algebraMap_eq_smul_one])
  · exact (e ▸ isOpen_ne_fun continuous_reducedNorm₂ continuous_const : IsOpen {x : Alg K | IsUnit x})

theorem hom_ext {f f' : (Alg K)ˣ →* ℝ≥0} (h : ∀ a, f (scalar a) = f' (scalar a)) (g) : f g = f' g := by
  have m := Alg.mem_commutator (x := g ^ 3 * (scalar (det g))⁻¹) (by simp)
  have e (f : (Alg K)ˣ →* ℝ≥0) : f g ^ 3 = f (scalar (det g)) := by
    have : f.toHomUnits _ = 1 := Abelianization.commutator_subset_ker _ m
    rw [map_mul, map_inv, mul_inv_eq_one, Units.ext_iff] at this
    simpa using this
  exact pow_left_injective three_ne_zero ((e f).trans ((h _).trans (e f').symm))

scoped instance : (volume : Measure (Alg K)ˣ).Regular := inferInstanceAs (Measure.haar (G := (Alg K)ˣ)).Regular

scoped instance : (volume : Measure (Alg K)ˣ).IsMulRightInvariant := ⟨fun g => by
  have : modularCharacterFun g = 1 := hom_ext (f := modularCharacter) (f' := 1) (fun a => by
    show modularCharacterFun _ = 1
    simp [modularCharacterFun_eq_haarScalarFactor volume, ← scalar_comm, map_mul_left_eq_self]) g
  rw [map_right_mul_eq_modularCharacterFun_smul, this, one_smul]⟩

theorem integrable_inv {V : Type} [NormedAddCommGroup V] {f : (Alg K)ˣ → V} (i : Integrable f) : Integrable fun g => f g⁻¹ := by
  refine Integrable.comp_measurable (g := f) ?_ measurable_inv
  rw [← Measure.inv_def, isMulLeftInvariant_eq_smul volume.inv volume]
  exact i.smul_measure_nnreal

variable [IsLocal K]

theorem volume_unit_smul (g : (Alg K)ˣ) (s : Set (Alg K)) : volume (g • s) = (‖reducedNorm₂ g.1‖₊ ^ 3 : ℝ≥0) * volume s := by
  have : (volume : Measure (Alg K)).Regular := inferInstanceAs (addHaar (G := Alg K)).Regular
  rw [← distribHaarChar_mul]
  congr 2
  refine hom_ext (f' := ⟨⟨fun g => ‖reducedNorm₂ g.1‖₊ ^ 3, by simp⟩, by simp [mul_pow]⟩) (fun a => ?_) g
  let := borel K
  have : BorelSpace K := ⟨rfl⟩
  obtain ⟨μ, _, h⟩ := IsLocal.out (K := K)
  let ν := (Measure.pi fun _ : Fin 9 => μ).map (Alg.coords (R := K)).symm
  have e (s : Set K) : ν (Alg.coords ⁻¹' univ.pi fun _ => s) = μ s ^ 9 :=
    ((Alg.coords (R := K)).symm.toHomeomorph.measurableEmbedding.map_apply _ _).trans (by simp [preimage_preimage])
  have : ν.IsAddHaarMeasure := inferInstance
  have : ν.Regular := by rw [isAddLeftInvariant_eq_smul ν addHaar]; infer_instance
  refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := ν) (s := Alg.coords ⁻¹' univ.pi fun _ => Metric.closedBall 0 1)
    (e _ ▸ pow_ne_zero _ (Metric.measure_closedBall_pos μ 0 one_pos).ne') (e _ ▸ ENNReal.pow_ne_top (isCompact_closedBall ..).measure_ne_top) ?_
  convert e (a • Metric.closedBall 0 1) using 1
  · congr 1; ext x; simp only [mem_preimage, mem_univ_pi, mem_smul_set_iff_inv_smul_mem]; simp [← map_inv, Units.smul_def, ← Algebra.smul_def]
  · rw [e, h _ _ measurableSet_closedBall]; simp; ring

variable (K) in
theorem exists_density : ∃ c : ℝ≥0, c ≠ 0 ∧
    (volume : Measure (Alg K)).comap Units.val = c • volume.withDensity fun g : (Alg K)ˣ => (‖reducedNorm₂ g.1‖₊ ^ 3 : ℝ≥0) := by
  have o : IsOpenEmbedding (Units.val : _ → Alg K) := isOpenEmbedding_val
  have m := o.measurableEmbedding
  set ν := (volume : Measure (Alg K)).comap Units.val
  have : IsFiniteMeasureOnCompacts ν := .comap' _ o.continuous m
  have d : Continuous fun g : (Alg K)ˣ => ‖reducedNorm₂ g⁻¹.1‖₊ ^ 3 := (continuous_reducedNorm₂.comp Units.continuous_coe_inv).nnnorm.pow 3
  have d' : Continuous fun g : (Alg K)ˣ => ‖reducedNorm₂ g.1‖₊ ^ 3 := by fun_prop
  let μ := ν.withDensity fun g => (‖reducedNorm₂ g⁻¹.1‖₊ ^ 3 : ℝ≥0)
  have : IsLocallyFiniteMeasure μ := .withDensity_coe d
  have k (g : (Alg K)ˣ) : ν.map (g * ·) = ‖reducedNorm₂ g⁻¹.1‖₊ ^ 3 • ν := by
    ext s h
    rw [map_apply (measurable_const_mul g) h, Measure.smul_apply, m.comap_apply, m.comap_apply, ENNReal.smul_def, smul_eq_mul, ← volume_unit_smul,
      ← image_mul_left', ← image_smul, image_image, image_image]
    rfl
  have : μ.IsMulLeftInvariant := (forall_measure_preimage_mul_iff μ).1 fun g s h => by
    rw [withDensity_apply _ h, withDensity_apply _ (measurable_const_mul g h)]
    have := setLIntegral_map (μ := ν) h (d.const_mul (‖reducedNorm₂ g.1‖₊ ^ 3)).measurable.coe_nnreal_ennreal (measurable_const_mul g)
    rw [k, restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top] at this
    have z : ‖reducedNorm₂ g.1‖₊ ≠ 0 := by simp
    convert this.symm using 3
    · congr 1; simp [field]
    · rw [← ENNReal.coe_mul]; congr 1; simp
  have e : ν = haarScalarFactor μ volume • volume.withDensity fun g : (Alg K)ˣ => (‖reducedNorm₂ g.1‖₊ ^ 3 : ℝ≥0) := by
    rw [ENNReal.smul_def, ← withDensity_smul_measure, ← ENNReal.smul_def, ← isMulLeftInvariant_eq_smul,
      ← withDensity_mul _ d.measurable.coe_nnreal_ennreal d'.measurable.coe_nnreal_ennreal]
    convert withDensity_one.symm
    ext g; simp only [Pi.mul_apply, ← ENNReal.coe_mul, Pi.one_apply, ENNReal.coe_eq_one]; simp
  refine ⟨_, fun z => o.isOpen_range.measure_ne_zero volume (range_nonempty _) ?_, e⟩
  rw [← image_univ, ← m.comap_apply]
  show ν _ = 0
  simp [e, z]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem integrable_units {f : Alg K → V} (i : Integrable f) : Integrable fun g : (Alg K)ˣ => ‖reducedNorm₂ g.1‖ ^ 3 • f g := by
  obtain ⟨c, n, e⟩ := exists_density K
  have m := (isOpenEmbedding_val (K := K)).measurableEmbedding
  have := m.integrableOn_range_iff_comap.1 i.integrableOn
  rwa [e, ENNReal.smul_def, integrable_smul_measure (by simpa) (by simp), integrable_withDensity_iff_integrable_smul (Continuous.measurable (by fun_prop))] at this

variable (K) in
theorem exists_integral_units : ∃ c > (0 : ℝ), ∀ f : Alg K → ℂ, ∫ x in {x | IsUnit x}, f x = c * ∫ g : (Alg K)ˣ, ‖reducedNorm₂ g.1‖ ^ 3 * f g := by
  obtain ⟨c, n, e⟩ := exists_density K
  have m := (isOpenEmbedding_val (K := K)).measurableEmbedding
  refine ⟨c, by positivity, fun f => ?_⟩
  show ∫ x in range Units.val, f x = _
  rw [← m.map_comap, m.integral_map, e, integral_smul_nnreal_measure, integral_withDensity_eq_integral_smul (Continuous.measurable (by fun_prop))]
  simp [NNReal.smul_def]

end SteinbergRankThree.Analysis.Standard
