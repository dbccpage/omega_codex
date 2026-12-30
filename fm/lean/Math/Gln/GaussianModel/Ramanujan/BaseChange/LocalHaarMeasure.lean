import Gln.GaussianModel.Ramanujan.BaseChange.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal Pointwise
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {a : E}

instance instProperSpaceAdicCompletionRingOfIntegers_gaussianModel : ProperSpace (v.adicCompletion E) :=
  let _ : NontriviallyNormedField (v.adicCompletion E) :=
    ⟨(algebraMap E _ (uniformiser v))⁻¹, by rw [norm_inv, norm_uniformiser, inv_inv]; exact one_lt_pnorm' v⟩
  .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace _

instance instNeBotAdicCompletionRingOfIntegersNhdsWithinOfNatComplSetSingleton : (𝓝[≠] (0 : v.adicCompletion E)).NeBot :=
  let _ : NontriviallyNormedField (v.adicCompletion E) :=
    ⟨(algebraMap E _ (uniformiser v))⁻¹, by rw [norm_inv, norm_uniformiser, inv_inv]; exact one_lt_pnorm' v⟩
  NormedField.nhdsNE_neBot _

instance (priority := high) instIsAddHaarMeasureAdicCompletionRingOfIntegersVolume : (volume : Measure (v.adicCompletion E)).IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure _

theorem volume_ball : volume (Metric.closedBall (0 : Loc v) 1) = 1 := by
  rw [show Metric.closedBall (0 : Loc v) 1 = v.adicCompletionIntegers E from Set.ext fun _ => mem_closedBall_zero_iff.trans mem_integers.symm]
  exact Measure.addHaarMeasure_self

theorem ev_atFin_self (t : (Loc v)ˣ) : ev v (atFin v t).1 = t := congr($(fin_self t).1)

theorem ev_atFin_other {w} (ne : w ≠ v) (t : (Loc v)ˣ) : ev w (atFin v t).1 = 1 := congr($(fin_ne ne t).1)

theorem inorm_atFin (t : (Loc v)ˣ) : inorm (atFin v t) = ‖t.1‖ := by
  rw [inorm_apply, finprod_eq_single _ v fun w ne => by simp [fin_ne ne]]; simp

open Classical in
theorem volume_mul (t : Loc v) (s : Set (Loc v)) : volume (t • s) = ‖t‖ₑ * volume s := by
  obtain rfl | ne := eq_or_ne t 0
  · simpa using measure_mono_null (Set.zero_smul_set_subset (α := Loc v) s) (measure_singleton (μ := volume) 0)
  lift t to (Loc v)ˣ using ne.isUnit
  let B : Set (Adele E) := {z | ‖arch z‖ ≤ 1 ∧ ∀ w ≠ v, ‖ev w z‖ ≤ 1}
  let μ := (volume.restrict B).map (ev v)
  have e {s} (m : MeasurableSet s) : μ s = volume (ev v ⁻¹' s ∩ B) :=
    have c : Measurable (ev v) := (by fun_prop : Continuous (ev v)).measurable
    (Measure.map_apply c m).trans (Measure.restrict_apply (c m))
  have : μ.IsAddLeftInvariant := (forall_measure_preimage_add_iff μ).1 fun a s m => by
    rw [e m, e (measurable_const_add a m), ← measure_preimage_add volume (adeleAt v a) (ev v ⁻¹' s ∩ B)]
    congr 1; ext z; simp +contextual [B]
  have b : μ (Metric.closedBall 0 1) = volume (cube E 1) := by
    rw [e measurableSet_closedBall]
    congr 1; ext z; simp only [B, cube, mem_integral, Set.mem_inter_iff, Set.mem_preimage, mem_closedBall_zero_iff, Set.mem_ofPred]
    exact ⟨fun h => ⟨h.2.1, fun w => (eq_or_ne w v).elim (· ▸ h.1) (h.2.2 w)⟩, by aesop⟩
  have := Measure.isAddHaarMeasure_of_isCompact_nonempty_interior μ _ (isCompact_closedBall 0 1)
    ⟨0, mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds 0 one_pos)⟩ (b ▸ (ENNReal.toReal_pos_iff.1 (volume_cube_pos E one_pos)).1.ne')
    (b ▸ isCompact_cube.measure_ne_top)
  have : μ.map (MeasurableEquiv.smul t⁻¹) = ‖t.1‖ₑ • μ := Measure.ext fun s m => by
    rw [MeasurableEquiv.map_apply, Measure.smul_apply, smul_eq_mul, e m, e (MeasurableEquiv.measurable _ m), ← ofReal_norm, ← inorm_atFin, ← volume_smul]
    congr 1; ext z
    have a : arch (atFin v t⁻¹).1 = 1 := map_one (InfiniteAdeleRing.ringEquiv_mixedSpace E)
    rw [GaussianFoundations.Ideles.mem_smul, ← map_inv]
    have p := ev_atFin_self t⁻¹
    have q (w ne) := ev_atFin_other (w := w) ne t⁻¹
    generalize atFin v t⁻¹ = x at a p q
    simp +contextual [B, a, p, q, Units.smul_def]
  have := congr($this s)
  rw [MeasurableEquiv.map_apply] at this
  rw [Measure.isAddLeftInvariant_eq_smul volume μ, Measure.smul_apply, Measure.smul_apply, mul_smul_comm]
  exact congrArg _ ((congrArg μ (Set.preimage_smul_inv t s)).symm.trans this)

theorem integral_scale {t : Loc v} (ne : t ≠ 0) (f : Loc v → ℂ) : ∫ x, f (t * x) = (‖t‖⁻¹ : ℝ) * ∫ x, f x := by
  have : volume.map (MeasurableEquiv.smul₀ t ne) = ‖t⁻¹‖ₑ • (volume : Measure (Loc v)) := Measure.ext fun s _ =>
    (MeasurableEquiv.map_apply ..).trans ((congrArg _ (Set.preimage_smul₀ ne s)).trans (volume_mul ..))
  refine (integral_map_equiv (MeasurableEquiv.smul₀ t ne) f).symm.trans ?_
  rw [this, integral_smul_measure, toReal_enorm, norm_inv, Complex.real_smul]

@[fun_prop] theorem continuous_additiveCharacter₆ : Continuous (adeleClassCharacter a) := continuous_coe_psi.comp (continuous_const.mul continuous_id)

@[fun_prop] theorem continuous_localAdditiveCharacter₂ : Continuous (localAdditiveCharacter₂ a v) := continuous_additiveCharacter₆.comp continuous_adeleAt

@[simp] theorem norm_additiveCharacter₄ (x) : ‖adeleClassCharacter a x‖ = 1 := Circle.norm_coe _

@[simp] theorem addChar_algebraMap_eq_one (x : E) : adeleClassCharacter a (algebraMap E _ x) = 1 := by rw [adeleClassCharacter_apply, ← map_mul, psi_algebraMap]; rfl

theorem localAdditiveCharacter₂_eq_one {x} : localAdditiveCharacter₂ a v x = 1 ↔ psi (adeleAt v (algebraMap E _ a * x)) = 1 := by
  rw [waveAt_apply, adeleClassCharacter_apply, Circle.coe_eq_one, show algebraMap E _ a * adeleAt v x = adeleAt v (algebraMap E _ a * x) from
    Adele.ext (by simp) fun w => by obtain rfl | ne := eq_or_ne w v <;> simp [*]]

theorem localAdditiveCharacter₂_ne_one (ne : a ≠ 0) : ∃ x, localAdditiveCharacter₂ a v x ≠ 1 :=
  let ⟨x, h⟩ := exists_psi_adeleAt_ne v
  ⟨(algebraMap E _ a)⁻¹ * x, by rw [Ne, localAdditiveCharacter₂_eq_one, mul_inv_cancel_left₀ ((map_ne_zero _).2 ne)]; exact h⟩

theorem selfDual_of_norm (e : ‖ev v (different E).1‖ * ‖algebraMap E (Loc v) a‖ = 1) : SelfDual (localAdditiveCharacter₂ a v) := fun x => by
  simp only [localAdditiveCharacter₂_eq_one, mul_left_comm (algebraMap E (Loc v) a)]
  exact psi_local_iff.trans (by rw [norm_mul, norm_mul, ← mul_assoc, e, one_mul])

theorem eventually_selfDual (ne : a ≠ 0) : ∀ᶠ p in cofinite, SelfDual (localAdditiveCharacter₂ a p) := by
  filter_upwards [eventually_unit (different E), eventually_norm_eq_one ne] with p d e
  exact selfDual_of_norm (by rw [e, mul_one]; exact d)

variable (v) in
theorem exists_selfDual : ∃ a : E, a ≠ 0 ∧ SelfDual (localAdditiveCharacter₂ a v) := by
  have : ‖ev v (different E).1‖ * ‖algebraMap E (Loc v) ((uniformiser v : E) ^ (-ord v (different E)))‖ = 1 := by
    rw [map_zpow₀, norm_zpow, norm_uniformiser, norm_ev, ← mul_zpow, mul_inv_cancel₀ (pnorm_pos v).ne', _root_.one_zpow]
  exact ⟨_, fun z => by rw [z, map_zero] at this; simp at this, selfDual_of_norm this⟩

theorem SelfDual.eq_one {ψ : AddChar (Loc v) ℂ} (s : SelfDual ψ) {x} (l : ‖x‖ ≤ 1) : ψ x = 1 := by simpa using (s x).2 l 1 (by simp)

theorem SelfDual.constant {ψ : AddChar (Loc v) ℂ} (s : SelfDual ψ) : IsLocallyConstant ψ := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y m
  rw [← sub_add_cancel y x, ψ.map_add_eq_mul, s.eq_one (mem_closedBall_iff_norm.1 m), one_mul]

private theorem exists_complement {G H : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsAddHaarMeasure] (ν : Measure H) [ν.IsAddHaarMeasure] (i : H →+ G) (p : G →+ H) (c : Continuous i) (d : Continuous p)
    (e : ∀ x, p (i x) = x) : ∃ ρ : Measure G, SigmaFinite ρ ∧ (∀ᵐ y ∂ρ, p y = 0) ∧ MeasurePreserving (fun z : H × G => i z.1 + z.2) (ν.prod ρ) μ ∧
      ∀ F : G → ℂ, ∫ g, F g ∂μ = ∫ z, F (i z.1 + z.2) ∂ν.prod ρ := by
  have k : IsClosedEmbedding (Subtype.val : p.ker → G) := (isClosed_singleton.preimage d).isClosedEmbedding_subtypeVal
  have := k.locallyCompactSpace
  have := k.secondCountableTopology
  let f : H × p.ker ≃ₜ+ G :=
    { toFun z := i z.1 + z.2
      invFun g := (p g, ⟨g - i (p g), by simp [e]⟩)
      left_inv z := by simp [e, show p z.2 = 0 from z.2.2]
      right_inv g := by simp
      map_add' _ _ := by simp; abel }
  have := f.isAddHaarMeasure_map (ν.prod .addHaar)
  obtain ⟨r, h⟩ : ∃ r : ℝ≥0, μ = r • (ν.prod .addHaar).map f := ⟨_, Measure.isAddLeftInvariant_eq_smul ..⟩
  have := k.measurableEmbedding.sigmaFinite_map (μ := r • .addHaar)
  have m : Measurable fun z : H × G => i z.1 + z.2 := by fun_prop
  replace h : μ = (ν.prod (r • .addHaar)).map f := by rw [Measure.prod_smul_right, Measure.map_smul, h]; fun_prop
  refine ⟨_, this, k.measurableEmbedding.ae_map_iff.2 (.of_forall Subtype.prop), ?_⟩
  rw [← ν.map_id, Measure.map_prod_map _ _ measurable_id k.measurable, h]
  exact ⟨⟨m, Measure.map_map m (by fun_prop)⟩, fun F => (f.toHomeomorph.measurableEmbedding.integral_map F).trans
    ((MeasurableEmbedding.id.prodMap k.measurableEmbedding).integral_map fun z : H × G => F (i z.1 + z.2)).symm⟩

variable (v) in
theorem exists_rest' (ι : Type) [Fintype ι] : ∃ ρ : Measure (ι → Adele E), SigmaFinite ρ ∧ (∀ᵐ y ∂ρ, ∀ i, ev v (y i) = 0) ∧
    MeasurePreserving (fun p : (ι → Loc v) × (ι → Adele E) => fun i => adeleAt v (p.1 i) + p.2 i) (volume.prod ρ) volume ∧
    ∀ F : (ι → Adele E) → ℂ, ∫ y, F y = ∫ p : (ι → Loc v) × (ι → Adele E), F (fun i => adeleAt v (p.1 i) + p.2 i) ∂volume.prod ρ :=
  let ⟨ρ, s, z, m⟩ := exists_complement volume volume ((adeleAt v).toAddMonoidHom.compLeft ι) ((ev v).toAddMonoidHom.compLeft ι)
    (continuous_pi fun i => continuous_adeleAt.comp (continuous_apply i))
    (continuous_pi fun i => (by fun_prop : Continuous (ev v)).comp (continuous_apply i)) fun _ => funext fun _ => ev_adeleAt _
  ⟨ρ, s, z.mono fun _ => congrFun, m⟩

variable (v) in
theorem exists_rest (ι : Type) [Fintype ι] : ∃ ρ : Measure (ι → Adele E), SigmaFinite ρ ∧ (∀ᵐ y ∂ρ, ∀ i, ev v (y i) = 0) ∧
    MeasurePreserving (fun p : (ι → Loc v) × (ι → Adele E) => fun i => adeleAt v (p.1 i) + p.2 i) (volume.prod ρ) volume :=
  let ⟨ρ, s, z, m, _⟩ := exists_rest' v ι; ⟨ρ, s, z, m⟩

theorem exists_factor {ι : Type} [Fintype ι] {G : (ι → Adele E) → ℂ} (inv : ∀ (x : ι → Loc v) y, G (fun i => adeleAt v (x i) + y i) = G y) :
    ∃ z : ℂ, ∀ f : (ι → Loc v) → ℂ, ∫ y, f (fun i => ev v (y i)) * G y = (∫ x, f x) * z := by
  obtain ⟨ρ, _, z, -, e⟩ := exists_rest' v ι
  refine ⟨∫ y, G y ∂ρ, fun f => ?_⟩
  rw [e, ← integral_prod_mul]
  exact integral_congr_ae ((Measure.quasiMeasurePreserving_snd.ae z).mono fun p h => by simp [inv, h])

end RamanujanBound.Change
