import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Defs
import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Transfer
import Gln.GaussianModel.Foundations.Motives.Reductions.Tower
import Gln.GaussianModel.Foundations.Integers.Main

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Curves
open Filter Topology MeasureTheory Set Metric Motives
open Integers (placesOver Acts)
variable {Z Z' : Flow}

instance : IsProbabilityMeasure (volume.restrict (unitBand Z 0)) := ⟨by simp [unitBand, Z.volume_preimage_pos]⟩

theorem conj_phase (g c : Z) : Z.phase g * c * (Z.phase g)⁻¹ = g * c * g⁻¹ := by
  rw [Z.phase_apply, Z.real_comm, mul_assoc g, Z.real_comm]; group

theorem isClosed_isConj (c : Z) : IsClosed {z | IsConj c z} := by
  convert (Z.isCompact_ker.image (f := fun u => u * c * u⁻¹) (by fun_prop)).isClosed
  exact Subset.antisymm (fun z m => (isConj_iff.1 m).elim fun g e => ⟨_, Z.pos_phase g, (conj_phase g c).trans e⟩) (image_subset_iff.2 fun u _ => isConj_iff.2 ⟨u, rfl⟩)

def uniform (c : Z) : Measure Z := (volume.restrict (unitBand Z 0)).map fun g => g * c * g⁻¹

instance (c : Z) : IsProbabilityMeasure (uniform c) := ⟨by rw [uniform, Measure.map_apply (by fun_prop) .univ, preimage_univ, measure_univ]⟩

theorem map_uniform (q : Onto Z Z') (c : Z) : (uniform c).map q = uniform (q c) := by
  have m := q.measurePreserving.measurable
  rw [uniform, uniform, ← (q.measurePreserving.restrict_preimage (s := unitBand Z' 0) (Z'.measurable_pos measurableSet_Ico)).map_eq,
    Measure.map_map m (by fun_prop), Measure.map_map (by fun_prop) m]
  simp [Function.comp_def, unitBand, preimage, q.pos_hom]

theorem uniform_eq {c z : Z} (h : IsConj c z) : uniform c = uniform z := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 h
  rw [← conj_phase, uniform, ← ((measurePreserving_mul_right volume (Z.phase g)).restrict_preimage (s := unitBand Z 0) (Z.measurable_pos measurableSet_Ico)).map_eq,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp [uniform, Function.comp_def, unitBand, preimage, mul_assoc]

theorem eq_uniform {μ : Measure Z} [IsProbabilityMeasure μ] {c : Z} (i : ∀ g, μ.map (g * · * g⁻¹) = μ) (h : ∀ᵐ z ∂μ, IsConj c z) : μ = uniform c := by
  ext U m
  have k : MeasurableSet {x : Z × Z | x.1 * x.2 * x.1⁻¹ ∈ U} := m.preimage (by fun_prop)
  calc μ U = ∫⁻ g in unitBand Z 0, μ.map (g * · * g⁻¹) U := by simp only [i, lintegral_const, measure_univ, mul_one]
    _ = (volume.restrict (unitBand Z 0)).prod μ _ := (lintegral_congr fun g => Measure.map_apply (by fun_prop) m).trans (Measure.prod_apply k).symm
    _ = ∫⁻ z, uniform z U ∂μ := (Measure.prod_apply_symm k).trans (lintegral_congr fun z => (Measure.map_apply (by fun_prop) m).symm)
    _ = _ := lintegral_eq_const (h.mono fun z h => by rw [uniform_eq h])

theorem eq_of_lie {μ ν : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ∀ (Z' : Flow) (q : Onto Z Z'), Z'.Lie → μ.map q = ν.map q) : μ = ν :=
  GaloisCurveConstruction.measure_eq_of_le fun S c => ge_of_tendsto (tendsto_measure_thickening_of_isClosed ⟨1, one_pos, measure_ne_top ν _⟩ c) <|
    eventually_nhdsWithin_of_forall fun δ (d : 0 < δ) => by
      obtain ⟨Z', q, lie, k⟩ := Integers.exists_lie_hom (ball_mem_nhds (1 : Z) d)
      have m := (q.isProperMap.isClosedMap S c).measurableSet
      have e : μ.map q _ = ν.map q _ := congr($(h Z' (.ofHom q) lie) (q '' S))
      simp only [Measure.map_apply q.measurePreserving.measurable m] at e
      refine (measure_mono (subset_preimage_image q S)).trans (e.trans_le (measure_mono fun z ⟨y, i, e⟩ => mem_thickening_iff.2 ⟨y, i, ?_⟩))
      simpa [← dist_mul_left y (y⁻¹ * z)] using k (y⁻¹ * z) (by simp [e])

theorem isProbability_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (m : Measurable f) :
    IsProbabilityMeasure (μ.map f) := ⟨by rw [Measure.map_apply m .univ, preimage_univ, measure_univ]⟩

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {F : Frobenii D} {N : Galois.SubField L} {ρ : Acts Z N}

theorem exists_class (M : Motives.Tower F ρ) (p) [(M.inertia p).Normal] (cl : IsClosed (M.inertia p : Set Z)) : ∃ c, Z.pos c = Real.log p ∧
    ∀ U, MeasurableSet U → (∀ z ∈ U, ∀ u ∈ M.inertia p, z * u ∈ U) → placesOver D p {v | M.frob (p, v) ∈ U} = volume {g ∈ unitBand Z 0 | g * c * g⁻¹ ∈ U} := by
  have m : Measurable fun v => M.frob (p, v) := M.measurable_frob.comp measurable_prodMk_left
  have := isProbability_map (placesOver D p) m
  set μ := (placesOver D p).map fun v => M.frob (p, v)
  obtain ⟨c, s⟩ := Filter.nonempty_of_mem μ.support_mem_ae
  have mem {S : Set Z} (k : IsClosed S) (h : ∀ᵐ v ∂placesOver D p, M.frob (p, v) ∈ S) : c ∈ S :=
    Measure.support_subset_of_isClosed k ((mem_ae_map_iff m.aemeasurable k.measurableSet).2 h) s
  refine ⟨c, mem (isClosed_eq Z.continuous_pos continuous_const) (.of_forall fun _ => M.pos_frob _), fun U u inv => ?_⟩
  let π := Z.toQuotient _ cl (M.pos_inertia p)
  have k := π.measurePreserving.measurable
  have := isProbability_map μ k; have := isProbability_map (uniform c) k
  have e : μ.map π = (uniform c).map π := eq_of_lie fun Z' r lie => by
    let q := r.comp (.ofHom π)
    have j := q.measurePreserving.measurable
    have good := (M.good_iff q lie p).2 fun u m => (congrArg r (Flow.toQuotient_eq_one.2 m)).trans (map_one _)
    obtain ⟨g, h⟩ := (M.curve q lie).one_class p good
    have conj := (M.curve q lie).conj_frob p good
    simp only [M.frob_curve] at h conj
    have := isProbability_map μ j
    rw [Measure.map_map r.measurePreserving.measurable k, Measure.map_map r.measurePreserving.measurable k]
    refine (eq_uniform (μ := μ.map q) (fun g => ?_) ?_).trans
      ((uniform_eq (mem ((isClosed_isConj g).preimage q.hom.continuous) h)).trans (map_uniform q c).symm) <;> rw [Measure.map_map j m]
    exacts [(Measure.map_map (by fun_prop) (j.comp m)).trans (conj g), (ae_map_iff (j.comp m).aemeasurable (isClosed_isConj g).measurableSet).2 h]
  have sat : π ⁻¹' (π '' U) = U := (subset_preimage_image ..).antisymm' fun z ⟨y, i, e⟩ => by simpa using inv y i _ (Flow.toQuotient_eq.1 e)
  have w := (k.measurableSet_preimage_iff_of_surjective π.surjective).1 (sat.symm ▸ u)
  replace e := congr($e (π '' U))
  rw [Measure.map_apply k w, Measure.map_apply k w, sat, Measure.map_apply m u, uniform, Measure.map_apply (by fun_prop) u,
    Measure.restrict_apply (u.preimage (by fun_prop)), inter_comm] at e
  exact e

open scoped Matrix.Norms.Frobenius in
theorem eventually_good (M : Motives.Tower F ρ) {n : ℕ} (π : Z →ₜ* Matrix (Fin n) (Fin n) ℂ) : ∀ᶠ p in cofinite, ∀ u ∈ M.inertia p, π u = 1 := by
  obtain ⟨Z', q, _, lie, -, k, -⟩ := Onto.exists_lie ⟨π.toMonoidHom.toHomUnits, Units.continuous_iff.2 ⟨π.continuous, π.continuous.comp continuous_inv⟩⟩
    (Galois.noSmallSubgroups_of_injective (A := Matrix (Fin n) (Fin n) ℂ) (Units.coeHom _) Units.continuous_val Units.val_injective)
  exact (M.curve q lie).eventually_good.mono fun p g u m => congrArg Units.val ((k u).1 ((M.good_iff q lie p).1 g u m)).2

def tower (M : Motives.Tower F ρ) (normal : ∀ p, (M.inertia p).Normal) (closed : ∀ p, IsClosed (M.inertia p : Set Z))
    (isPart : ∀ p {U}, MeasurableSet U → IsPart D p {v | M.frob (p, v) ∈ U}) : Tower D Z := { M with
  θ := M.frob, measurable_θ := M.measurable_frob, pos_θ := M.pos_frob, isPart, normal, isClosed_inertia := closed, eventually_good := eventually_good M
  isFrobenius p := by filter_upwards [M.galois_frob p, F.isFrobenius p] with v e h using e ▸ h
  cls p := (exists_class M p (closed p)).choose
  pos_cls p := (exists_class M p (closed p)).choose_spec.1
  law p := (exists_class M p (closed p)).choose_spec.2 _ }

theorem ae_isConj (T : Tower D Z) (q : Onto Z Z') {p} (h : ∀ u ∈ T.inertia p, q u = 1) : ∀ᵐ v ∂placesOver D p, IsConj (q (T.cls p)) (q (T.θ (p, v))) :=
  (T.law p ((isClosed_isConj (q (T.cls p))).preimage q.hom.continuous).measurableSet.compl fun z m u i => by simpa [h u i] using m).trans <|
    measure_mono_null (fun g m => m.2 (isConj_iff.2 ⟨q g, by simp⟩)) measure_empty

end GaussianFoundations.SlidingFunctions.Curves
