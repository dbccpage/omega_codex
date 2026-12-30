import Gln.GaussianModel.Ramanujan.Automorphic.Spectrum.TranslateAverages
import Gln.GaussianModel.Ramanujan.Automorphic.Volume.Main
import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.IdeleHaarMeasure

noncomputable section
namespace RamanujanBound.Cusp.Spectrum
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement Topology Filter
open Automorphic (classRep measurable_classRep mk_classRep)
open mixedEmbedding (mixedSpace)
open scoped Classical
variable {n : ℕ} {E : Type} [Field E] [NumberField E]

theorem forall_of_ae {X ι : Type} [TopologicalSpace X] [MeasurableSpace X] [Countable ι] {μ : Measure X} [μ.IsOpenPosMeasure] {T : ι → X → X}
    {D : Set X} {P : X → Prop} (m : ∀ i, MeasurePreserving (T i) μ μ) (meets : ∀ x, ∃ i, T i x ∈ D) (h : ∀ᵐ x ∂μ.restrict D, P x)
    (c : IsClosed {x | P x}) (inv : ∀ i x, P (T i x) → P x) (x) : P x :=
  c.closure_subset <| μ.dense_of_ae ((ae_all_iff.2 fun i => (m i).quasiMeasurePreserving.ae (ae_imp_of_ae_restrict h)).mono
    fun x h => (meets x).elim fun i m => inv i x (h i m)) x

theorem existsUnique_zpow {z : Class E} (p : 0 < pos z) (c) : ∃! m : ℤ, pos (z ^ m * c) ∈ Set.Ioc 0 (pos z) := by
  simpa [add_comm] using existsUnique_add_zsmul_mem_Ioc p (pos c) 0

theorem integral_shift {Γ X : Type} [Group Γ] [Countable Γ] [Group X] [MeasurableSpace X] [MeasurableMul X] {μ : Measure X} [μ.IsMulRightInvariant]
    (ι : Γ →* X) (inv : ∀ γ, MeasurePreserving (ι γ * ·) μ μ) {D : Set X} (m : MeasurableSet D) (meets : ∀ x, ∃! γ, ι γ * x ∈ D) {f : X → ℂ}
    (h : ∀ γ x, f (ι γ * x) = f x) (y) : ∫ x in D, f x ∂μ = ∫ x in D, f (x * y) ∂μ := by
  let := MulAction.compHom X ι
  have : MeasurableConstSMul Γ X := ⟨fun γ => (inv γ).1⟩
  have : SMulInvariantMeasure Γ X μ := ⟨fun γ _ m => (inv γ).measure_preimage m.nullMeasurableSet⟩
  rw [← (measurePreserving_mul_right μ y).setIntegral_preimage_emb (measurableEmbedding_mulRight y) f]
  exact IsFundamentalDomain.setIntegral_eq (G := Γ) (.mk' (measurable_mul_const y m).nullMeasurableSet fun x => by simpa only [← mul_assoc] using! meets (x * y))
    (.mk' m.nullMeasurableSet meets) fun γ x => (congrArg f (mul_assoc ..)).trans (h γ _)

theorem invariant_zpow {G X : Type} [Group G] {F : G → X} {z : G} (h : ∀ g, F (z * g) = F g) (m : ℤ) (g) : F (z ^ m * g) = F g :=
  zpow_induction_left (P := fun x => F (x * g) = F g) (by simp) (by simp [mul_assoc, h]) (fun a e => by rw [← h]; simpa [mul_assoc]) m

theorem centre_class {X : Type} {F : GA n E → X} (left : ∀ γ g, F (global γ * g) = F g) {x y : Idele E} (e : (x : Class E) = y) (g) :
    F (centre x * g) = F (centre y * g) := by
  obtain ⟨a, e⟩ := QuotientGroup.eq.1 e
  rw [← eq_inv_mul_iff_mul_eq.1 e, mul_comm x, map_mul, mul_assoc, centre_diag, left]

@[fun_prop] theorem continuous_centre : Continuous (centre (n := n) (E := E)) := .units_map _ (Continuous.matrix_diagonal (continuous_pi fun _ => continuous_id))

theorem det_centre (z : Idele E) : (centre z : GA n E).det = z ^ n := by simp [Matrix.GeneralLinearGroup.det_scalar]

theorem exists_mean {z : Idele E} (p : 0 < pos (z : Class E)) (b : GA n E) : ∃ ν : Measure (GA n E), IsFiniteMeasure ν ∧
    ∀ F : Fn n E, (∀ γ g, F (global γ * g) = F g) → (∀ g, F (centre z * g) = F g) →
      (F =ᵐ[ν] 0 → F b = 0) ∧ ∀ (h : GA n E) y, h.det = y ^ n → ∫ g, F (g * h) ∂ν = ∫ g, F g ∂ν := by
  obtain ⟨μ, D, _, _, inv, meas, meets, fin⟩ := finite_volume n E
  have := isFiniteMeasure_restrict.2 fin.ne
  have : IsFiniteMeasure (volume.restrict (pos ⁻¹' .Ioc 0 (pos (z : Class E)) : Set (Class E))) :=
    isFiniteMeasure_restrict.2 (by simp [Facts.measurePreserving_pos.measure_preimage nullMeasurableSet_Ioc])
  have t : Continuous fun s : AdelicSpecialLinear n E => s.toGL * b := Matrix.SpecialLinearGroup.continuous_toGL.mul_const b
  have m : Measurable fun x : Class E × AdelicSpecialLinear n E => centre (classRep x.1) * (x.2.toGL * b) :=
    (continuous_centre.measurable.comp (measurable_classRep.comp measurable_fst)).mul (t.measurable.comp measurable_snd)
  refine ⟨((volume.restrict (pos ⁻¹' .Ioc 0 (pos (z : Class E)))).prod (μ.restrict D)).map fun x => centre (classRep x.1) * (x.2.toGL * b),
    inferInstance, fun F left central => ?_⟩
  have mul (y : Idele E) (c : Class E) (g) : F (centre (classRep ((y : Class E) * c)) * g) = F (centre y * (centre (classRep c) * g)) := by
    rw [← mul_assoc, ← map_mul]; exact centre_class left (by simp) g
  have period (k : ℤ) (c g) : F (centre (classRep ((z : Class E) ^ k * c)) * g) = F (centre (classRep c) * g) := by
    rw [← QuotientGroup.mk_zpow, mul, map_zpow, invariant_zpow central]
  have rational (y γ) (s : AdelicSpecialLinear n E) : F (centre y * ((globalSL γ * s).toGL * b)) = F (centre y * (s.toGL * b)) := by
    rw [MonoidHom.map_mul, mul_assoc, (commute_centre ..).left_comm, show (globalSL γ).toGL = global γ.toGL from Units.ext rfl, left]
  refine ⟨fun h => ?_, fun h y e => ?_⟩
  · rw [← one_mul b, ← map_one centre, centre_class left (mk_classRep _).symm]
    refine forall_of_ae (P := fun c => F (centre (classRep c) * b) = 0) (D := pos ⁻¹' .Ioc 0 (pos (z : Class E)))
      (fun k : ℤ => measurePreserving_mul_left volume ((z : Class E) ^ k))
      (fun c => (existsUnique_zpow p c).exists) ((Measure.ae_ae_of_ae_prod (ae_of_ae_map m.aemeasurable h)).mono fun c h => ?_)
      (isClosed_eq ((QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ((F.continuous.comp' (continuous_centre.mul_const b)).congr
        fun x => centre_class left (mk_classRep _).symm b)) continuous_const) (fun k c => (period k c b).symm.trans) _
    simpa only [map_one, one_mul] using forall_of_ae (P := fun s : AdelicSpecialLinear n E => F (centre (classRep c) * (s.toGL * b)) = 0) inv
      (fun g => (meets g).exists) h (isClosed_eq (F.continuous.comp' (t.const_mul _)) continuous_const) (fun γ s => (rational _ γ s).symm.trans) 1
  · obtain ⟨s, e⟩ : ∃ s : AdelicSpecialLinear n E, b * h = centre y * (s.toGL * b) := by
      have : ((centre y)⁻¹ * b * h * b⁻¹).det = 1 := by simp only [map_mul, map_inv, e, det_centre]; simp
      obtain ⟨s, e⟩ : ∃ s : AdelicSpecialLinear n E, s.toGL = (centre y)⁻¹ * b * h * b⁻¹ := ⟨⟨_, congr(($this).1)⟩, Units.ext rfl⟩
      exact ⟨s, by rw [e]; group⟩
    change ∫ g, rightBy h F g ∂_ = _
    simp only [integral_map m.aemeasurable (map_continuous (_ : Fn n E)).aestronglyMeasurable, integral_prod _ (integrable_comp _ m _)]
    have : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
    refine ((integral_shift (zpowersHom _ (z : Class E)) (fun _ => measurePreserving_mul_left ..) (continuous_pos.measurable measurableSet_Ioc)
      (existsUnique_zpow p) (by simp only [zpowersHom_apply, period, implies_true]) y).trans (congrArg _ (funext fun c => ?_))).symm
    rw [integral_shift globalSL inv meas meets (rational _) s]
    simp only [mul_comm c, mul, rightBy_apply, map_mul, mul_assoc, e, ← (commute_centre y _).left_comm]

theorem eventually_det : ∀ᶠ h : GL (Fin n) (mixedSpace E) in 𝓝 1, ∃ y, (archGL h).det = y ^ n := by
  obtain rfl | ne := eq_or_ne n 0
  · exact .of_forall fun h => ⟨1, by simp [Subsingleton.elim h 1]⟩
  have : map NormedSpace.exp (𝓝 (0 : mixedSpace E)) = _ :=
    HasStrictFDerivAt.map_nhds_eq_of_equiv (f' := .refl ℝ (mixedSpace E)) (hasStrictFDerivAt_exp_zero (𝕂 := ℝ))
  filter_upwards [Units.continuous_val.matrix_det.tendsto' (1 : GL (Fin n) (mixedSpace E)) _ (by simp) (this.ge range_mem_map)] with h ⟨x, e⟩
  refine ⟨archIdele (NormedSpace.isUnit_exp ((n : ℝ)⁻¹ • x)).unit, Units.ext (Adele.ext ?_ fun v => ?_)⟩
  · refine (arch.map_det _).trans (congr($(compArch_archGL h).1.det).trans ?_)
    simp [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ne, e]
  · exact ((ev v).map_det _).trans (congr($(comp_archGL (v := v) h).1.det).trans (by simp))

end RamanujanBound.Cusp.Spectrum
