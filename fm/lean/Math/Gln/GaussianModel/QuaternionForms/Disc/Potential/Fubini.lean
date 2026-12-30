import Gln.GaussianModel.QuaternionForms.Disc.Potential.Reciprocity

set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

variable {F D B B' R R' ι : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing B] [NRing B'] [NRing R] [NRing R']
  [HasConst B] [HasConst B'] {c : Const F →ᵣ B} {c' : Const F →ᵣ B'} {d : Const F →ᵣ R} {d' : Const F →ᵣ R'} {y : Pt B} {K : Set (Pt B)}
  {s m n : ℝ} {u w : Pt R → ℝ≥0∞}

variable {V : Vars c d Unit} {ψ χ : Pt R → ℝ≥0∞} {N N' : ℝ≥0}

namespace DiscPotential

variable (V) in
structure Over (V' : Vars c' d' Unit) (β : B →ᵣ B') (φ : R →ᵣ R') : Prop where
  alg (b) : φ (V.alg b) = V'.alg (β b)
  var (b) : φ (V.var () b) = V'.var () b

theorem alg_injective (T : SeriesSpace F) : Injective V.alg := (injective_iff_map_eq_zero _).2 fun b h => by
  obtain ⟨g, -, k⟩ := (one_apart (A := B) (z := (T.variety V).act)).exists_copy b
  simpa [h, smul_eq_zero_iff_eq, eq_comm (a := (0 : B))] using congrArg MvPowerSeries.constantCoeff ((T.variety V).act_alg k)

namespace Over

variable {V' : Vars c' d' Unit} {β : B →ᵣ B'} {φ : R →ᵣ R'} (o : Over V V' β φ) {K' : Set (Pt B')} {y' : Pt B'}
include o

theorem t_eq (p : Pt R') : V.t (p.comap φ) = V'.t p := by
  rw [Vars.t, Point.depthAt_comap]
  exact congrArg (fun χ => (p.hom.comp χ).depth) (NHom.ext o.var)

theorem mapsTo (m : MapsTo (Pt.comap β) K' K) : MapsTo (Pt.comap φ) (V'.spaces K') (V.spaces K) := fun p h =>
  ⟨by simpa [show φ.comp V.alg = V'.alg.comp β from NHom.ext o.alg] using m h.1, fun _ => (t_pos h).trans_eq (o.t_eq p).symm⟩

theorem space (e : y'.comap β = y) : MapsTo (Pt.comap φ) (V'.space y') (V.space y) := o.mapsTo (by simpa)

theorem mass (m : MapsTo (Pt.comap β) K' K) (h : V.HasMass K w n) : V'.HasMass K' (fun p => w (p.comap φ)) n :=
  ⟨h.1, h.2.comap φ (o.mapsTo m), fun ε e => (h.3 ε e).imp fun δ k => ⟨k.1, fun p i => o.t_eq p ▸ k.2 _ (o.mapsTo m i)⟩⟩

theorem proper (e : y'.comap β = y) (h : IsProper (V.space y) V.t N ψ) : IsProper (V'.space y') V'.t N fun p => ψ (p.comap φ) :=
  h.comap φ (o.space e) fun p => (o.t_eq p).symm

theorem functional (e : y'.comap β = y) {L} (h : Functional y' V' L) : Functional y V fun w => L fun p => w (p.comap φ) :=
  have m : MapsTo (Pt.comap β) {y'} {y} := by simpa
  ⟨fun a b => h.add (o.mass m a) (o.mass m b), fun a => h.smul (o.mass m a),
    fun a b l => h.mono (o.mass m a) (o.mass m b) fun _ i => l _ (o.space e i), fun a => h.sup (o.mass m a)⟩

theorem map_rieszMeasure_comap (T : SeriesSpace F) [y.IsAnchored] (e : y'.comap β = y) (h : IsProper (V.space y) V.t N ψ) :
    (pz T V' y' fun p => ψ (p.comap φ)).map (Pt.comap φ) = pz T V y ψ := by
  obtain ⟨π, rfl, rfl, -⟩ := (T.isPower V).exists_hom (T.isPower V') β φ (.refl _)
    (fun a => alg_injective (V := V') T (by simpa [← o.alg] using o.var (𝒪.ofConst F a))) (by simpa using o.alg) fun _ => o.var
  exact π.map_zeros_of_surjective (n := fun _ => N) (fun _ => ⟨(), rfl⟩) e (onVariety T h) fun _ _ _ => rfl

end Over

theorem lintegral_of_map {U : Set (Pt R)} {μ : Measure (Pt R')} {ν} {φ : R →ᵣ R'} (e : μ.map (Pt.comap φ) = ν) (h : IsPot U u) (a : ∀ᵐ p ∂ν, p ∈ U) :
    ∫⁻ p, u (p.comap φ) ∂μ = ∫⁻ p, u p ∂ν := by
  subst e; exact (lintegral_map' (h.aemeasurable a) (by fun_prop)).symm

theorem measurableSet_space : MeasurableSet (V.space y) := 
  (Pt.measurable_comap V.alg (measurableSet_singleton y)).inter (measurableSet_setOfPred.2 (.forall fun _ => measurable_const.lt measurable_t))

theorem map_withDensity {μ : Measure (Pt R')} {φ : R →ᵣ R'} (h : Measurable u) :
    (μ.map (Pt.comap φ)).withDensity u = (μ.withDensity fun p => u (p.comap φ)).map (Pt.comap φ) := by
  ext A m
  have k := Pt.measurable_comap φ
  rw [withDensity_apply _ m, Measure.map_apply k m, withDensity_apply _ (k m), setLIntegral_map m h k]

theorem isKernel_zeros (T : SeriesSpace F) (a : Pt.Anchored K) (l : IsClosed K) (h : V.HasMass K w n) : IsKernel fun y : K => T.zeros V y w := by
  have _ (y : K) := a.isAnchored y.2
  have m (y : K) := h.mono (singleton_subset_iff.2 y.2)
  have _ y := finite_zeros T (m y)
  refine Pt.isKernel (fun _ => inferInstance) ⟨n.toNNReal, fun y => (T.zeros_univ (m y)).le⟩ fun u b => ?_
  obtain ⟨g, k, -, e⟩ := (T.isPot_zeros a l h b.isContinuousPotential₂.isPot).exists_baire
  convert ENNReal.measurable_toReal.comp (k.comp_continuous (continuous_subtype_val (p := (· ∈ K)))) with y
  exact (integral_eq_lintegral_of_nonneg_ae (.of_forall b.nonneg) b.continuous.aestronglyMeasurable).trans (congrArg _ (e y.2))

theorem baire_extend (l : IsClosed K) {g : K → ℝ≥0∞} (h : Baire g) : ∃ g' : Pt B → ℝ≥0∞, Baire g' ∧ g = g' ∘ Subtype.val := by
  refine Measurable.exists_eq_measurable_comp (mY := baire (Pt B)) (h.mono (iSup_le fun f => ?_) le_rfl)
  obtain ⟨f, rfl⟩ := f.exists_restrict_eq l
  exact ((Baire.of_real f.2).comp (comap_measurable _)).comap_le

variable [y.IsAnchored] [HasConst R] (T : SeriesSpace F) (W : Vars d d' Unit) {f : Pt R' → ℝ≥0∞}

theorem anchored_fibre : Pt.Anchored (Pt.comap V.alg ⁻¹' {y}) := Pt.IsAnchored.out.preimage _
theorem isClosed_fibre : IsClosed (Pt.comap V.alg ⁻¹' {y}) := isClosed_singleton.preimage (by fun_prop)

variable (V) in
theorem over_second : Over V W V.alg (V.second W) := ⟨by simp, by simp⟩

variable (V) in
def inner (w : Pt R → ℝ≥0∞) (f : Pt R' → ℝ≥0∞) (p : Pt R) : ℝ≥0∞ := ∫⁻ q, f q ∂T.zeros W p fun q => w (q.comap (V.second W))

theorem isPot_inner (h : V.HasMass {y} w n) (k : IsPot univ f) : IsPot (V.space y) (inner V T W w f) :=
  (T.isPot_zeros anchored_fibre isClosed_fibre ((over_second V W).mass (mapsTo_preimage ..) h) (k.mono (subset_univ _))).mono fun _ => And.left

theorem functional_inner (k : IsPot univ f) : Functional y V fun w => ∫⁻ p, inner V T W w f p ∂T.zeros V y u := by
  have a : ∀ᵐ p ∂T.zeros V y u, Functional y V (inner V T W · f p) := T.ae_zeros.mono fun p m =>
    have := V.isAnchored m; (over_second V W).functional m.1 (functional_zeros T (k.mono (subset_univ _)))
  have b {w n} (h : V.HasMass {y} w n) := (isPot_inner T W h k).aemeasurable (T.ae_zeros (u := u))
  refine ⟨fun h k => ?_, fun h r => ?_, fun h k l => lintegral_mono_ae (a.mono fun _ a => a.mono h k l), fun h => ?_⟩
  · rw [← lintegral_add_left' (b h)]; exact lintegral_congr_ae (a.mono fun _ a => a.add h k)
  · rw [← lintegral_const_mul' _ _ (by simp)]; exact lintegral_congr_ae (a.mono fun _ a => a.smul h r)
  · rw [← lintegral_iSup' (fun j => b (mass_min_nat h j)) (a.mono fun _ a i j l => a.mono (mass_min_nat h i) (mass_min_nat h j) fun _ _ => by gcongr)]
    exact lintegral_congr_ae (a.mono fun _ a => a.sup h)

variable (V) in
def both (u w : Pt R → ℝ≥0∞) : Unit ⊕ Unit → Pt R' → ℝ≥0∞ := Sum.elim (fun _ q => w (q.comap (V.second W))) fun _ q => u (q.comap W.alg)

theorem lintegral_both (h : IsProper (V.space y) V.t N u) (k : IsProper (V.space y) V.t N' w) (b : Baire f) :
    ∫⁻ p, inner V T W w f p ∂T.zeros V y u = ∫⁻ q, f q ∂(T.variety (V.trans W)).zeros y (both V W u w) := by
  have t := (T.isPower V).isTower (T.isPower W) (T.isPower (V.trans W)) (.refl _) (by simp) (by simp) (fun _ _ => rfl) (by simp)
  have o := over_second V W
  rw [(t.fubini (n := fun _ => N) (m := fun _ => N') (χ := both V W u w) (onVariety T h) (fun _ => ?_) (by simp [both]) b).2, T.zeros_of_proper h]
  · exact lintegral_congr_ae (ae_rieszMeasure_mem_space.mono fun p m => have := V.isAnchored m; congrArg (lintegral · f) (T.zeros_of_proper (o.proper m.1 k)))
  · rw [Variety.Proper, t.space_eq]
    exact k.comap _ (by simpa using! o.mapsTo (K := {y}) (K' := V.space y) fun _ => And.left) fun q => by simpa using (o.t_eq q).symm

theorem fubini_proper (h : IsProper (V.space y) V.t N u) (k : IsProper (V.space y) V.t N' w) (b : Baire f) :
    ∫⁻ p, inner V T W w f p ∂T.zeros V y u = ∫⁻ p, inner V T W u (fun q => f (q.comap (V.swap W))) p ∂T.zeros V y w := by
  rw [lintegral_both T W h k b, lintegral_both T W k h (b.comp_continuous (by fun_prop)), ← lintegral_map b.borel (Pt.measurable_comap _)]
  obtain ⟨π, e₁, e₂, e₃⟩ := (T.isPower (V.trans W)).exists_hom (T.isPower (V.trans W)) (.id B) (V.swap W) (Equiv.sumComm ..).toEmbedding
    (by simp) (by simp) (by rintro (_ | _) <;> simp)
  have s : (V.swap W).comp (V.second W) = W.alg := V.hom_ext (by simp) (by simp)
  have s' : (V.swap W).comp W.alg = V.second W := NHom.ext (by simp)
  have o := over_second V W
  have m : MapsTo (Pt.comap W.alg) ((V.trans W).space y) (V.space y) := fun q m => ⟨by simpa using m.1, fun i => by simpa using! m.2 (.inr i)⟩
  rw [← e₂, π.map_zeros_of_surjective (y := y) (n := Sum.elim (fun _ => N') fun _ => N) (ψ := both V W u w) (e₃ ▸ (Equiv.sumComm ..).surjective) (by simp [e₁])]
  · rintro (_ | _) <;> simp only [Variety.Proper, T.variety_space, T.variety_depth]
    · exact k.comap _ (fun q i => o.mapsTo (K' := V.space y) (fun _ => And.left) ⟨m i, fun j => i.2 (.inl j)⟩) fun q => (o.t_eq q).symm
    · exact h.comap _ m fun q => ((V.var ()).depthAt_comap W.alg q).symm
  · rintro (_ | _) <;> simp [e₂, e₃, both, s, s']

theorem exists_joint (h : V.HasMass {y} u m) (k : V.HasMass {y} w n) :
    ∃ ν : Measure (Pt R'), ν.Regular ∧ ∀ {f}, Baire f → ∫⁻ p, inner V T W w f p ∂T.zeros V y u = ∫⁻ q, f q ∂ν := by
  have κ := isKernel_zeros T anchored_fibre isClosed_fibre ((over_second V W).mass (mapsTo_preimage ..) k)
  have := finite_zeros T h
  refine ⟨_, regular_mix _ _, fun {f} b => .symm ((κ.lintegral_mix ((T.zeros V y u).comap Subtype.val) b).trans ?_)⟩
  refine (lintegral_subtype_comap isClosed_fibre.measurableSet (inner V T W w f)).trans ?_
  rw [Measure.restrict_eq_self_of_ae_mem (s := Pt.comap V.alg ⁻¹' {y}) (T.ae_zeros.mono fun _ => And.left)]

end DiscPotential

namespace SeriesSpace
open DiscPotential

variable (T : SeriesSpace F) [y.IsAnchored]

theorem map_zeros (V' : Vars c' d' Unit) (β : B →ᵣ B') (φ : R →ᵣ R') (a : ∀ b, φ (V.alg b) = V'.alg (β b)) (k : ∀ b, φ (V.var () b) = V'.var () b)
    {y' : Pt B'} (e : y'.comap β = y) (h : T.Integrable V y u) : T.Integrable V' y' (fun p => u (p.comap φ)) ∧
      T.boundary V' y' (fun p => u (p.comap φ)) = T.boundary V y u ∧ (T.zeros V' y' fun p => u (p.comap φ)).map (Pt.comap φ) = T.zeros V y u := by
  have o : Over V V' β φ := ⟨a, k⟩
  have := Pt.IsAnchored.of_comap e
  have i : T.Integrable V' y' fun p => u (p.comap φ) :=
    ⟨h.1.comap φ (o.space e), (lintegral_of_map (T.map_gauss V V' β φ a k e one_pos) h.1 DiscPotential.ae_gauss).trans_lt h.2⟩
  have := (T.isRiesz i).regular
  refine ⟨i, (T.riesz_eq h ?_).imp .symm .symm⟩
  have s := (ae_map_iff (Pt.measurable_comap φ).aemeasurable (measurableSet_space (V := V) (y := y))).2
    ((T.ae_zeros (u := fun p => u (p.comap φ))).mono (o.space e))
  refine ⟨s, ?_, fun p _ => ?_⟩
  · rw [map_withDensity (by fun_prop)]; simp only [o.t_eq]; exact regular_map (by fun_prop)
  · rw [← lintegral_of_map (o.map_rieszMeasure_comap T e p) h.1 ae_rieszMeasure_mem_space, formula i (o.proper e p), lintegral_of_map rfl (proper_isPot p) s]

variable [HasConst R] (W : Vars d d' Unit) {f : Pt R' → ℝ≥0∞}

theorem fubini (h : V.HasMass {y} u m) (k : V.HasMass {y} w n) (b : Baire f) :
    ∫⁻ p, ∫⁻ q, f q ∂T.zeros W p (fun q => w (q.comap (V.second W))) ∂T.zeros V y u =
      ∫⁻ p, ∫⁻ q, f (q.comap (V.swap W)) ∂T.zeros W p (fun q => u (q.comap (V.second W))) ∂T.zeros V y w := by
  obtain ⟨μ, _, e⟩ := exists_joint T W h k
  obtain ⟨ν, _, e'⟩ := exists_joint T W k h
  have s := Pt.continuous_comap (V.swap W)
  replace e' {f : Pt R' → ℝ≥0∞} (b : Baire f) := (e' (b.comp_continuous s)).trans (lintegral_map b.borel s.measurable).symm
  have := regular_map (μ := ν) s
  refine (e b).trans ((congrArg (lintegral · f) (Pt.measure_ext fun g p => ?_)).trans (e' b).symm)
  simp only [integral_eq_lintegral_of_nonneg_ae (.of_forall p.nonneg) p.continuous.aestronglyMeasurable]
  have q := (p.isContinuousPotential₂ (K := univ)).isPot
  have q' := q.comap (V.swap W) (mapsTo_univ _ univ)
  have t {u w m n} (h : V.HasMass {y} u m) (k : V.HasMass {y} w n) : ∫⁻ p, DiscPotential.inner V T W w (fun q => .ofReal (g q)) p ∂T.zeros V y u ≠ ∞ := by
    obtain ⟨μ, _, e⟩ := exists_joint T W h k
    exact ((e q.baire).trans_lt (Baire.integrable p.continuous).lintegral_lt_top).ne
  rw [← e q.baire, ← e' q.baire]
  refine congrArg _ ((functional_inner T W q).ext (functional_zeros T (isPot_inner T W h q')) (fun _ ψ a => ⟨?_, t h a.hasMass⟩) k)
  exact (functional_zeros T (isPot_inner T W a.hasMass q)).ext (functional_inner T W q')
    (fun _ χ b => ⟨fubini_proper T W b.1 a.1 q.baire, t b.hasMass a.hasMass⟩) h

theorem exists_baire {w} (k : W.HasMass (V.space y) w n) (b : Baire f) :
    ∃ g : Pt R → ℝ≥0∞, Baire g ∧ ∀ p ∈ V.space y, ∫⁻ q, f q ∂T.zeros W p w = g p := by
  have c (j : ℕ) := (V.isCompact_space (y := y) (s := 1 / (j + 1)) (by positivity)).isClosed
  choose g m e using fun j => baire_extend (c j)
    ((isKernel_zeros T (anchored_fibre.mono fun _ m => m.1.1) (c j) (k.mono (sep_subset ..))).baire_lintegral b)
  refine ⟨fun p => limsup (g · p) atTop, Measurable.limsup m, fun p i => .symm ((limsup_congr ?_).trans (limsup_const _))⟩
  filter_upwards [(ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat).eventually_le_const (u := V.t p) (by simpa using t_pos i)] with j l
  exact (congrFun (e j) ⟨p, i, fun _ => l⟩).symm

end SeriesSpace
end QuaternionForms
