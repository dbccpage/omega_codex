import Gln.GaussianModel.Ramanujan.Automorphic.AdelicGroups

noncomputable section
namespace RamanujanBound.Cusp.Bounded
open NumberField MeasureTheory Measure GaussianFoundations.Ideles RamanujanBound.Statement Matrix Topology Filter Function
open scoped Pointwise
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {f : GA n E → ℝ} {φ : GA n E → ℂ} {α : Fin n → ℂ}

instance : IsTopologicalGroup (GA n E) := inferInstance
instance : T2Space (GA n E) := Units.instT2Space
instance : RegularSpace (GA n E) := IsTopologicalGroup.regularSpace _
instance : SigmaCompactSpace (GA n E) := sigmaCompactSpace_of_locallyCompact_secondCountable
instance : SigmaFinite (haar : Measure (GA n E)) := IsHaarMeasure.sigmaFinite _
instance : SFinite (haar : Measure (GA n E)) := instSFiniteOfSigmaFinite
instance : IsProbabilityMeasure (box n E) := Measure.pi.instIsProbabilityMeasure _

theorem mem_maximalCompact {k : GL (Fin n) (v.adicCompletion E)} :
    k ∈ maximalCompact n v ↔ ∀ i j, k i j ∈ v.adicCompletionIntegers E ∧ k⁻¹ i j ∈ v.adicCompletionIntegers E := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨k, rfl⟩ i j; exact ⟨(k i j).2, (k⁻¹ i j).2⟩
  · have : Injective (algebraMap (v.adicCompletionIntegers E) (v.adicCompletion E)).mapMatrix := map_injective (m := Fin n) Subtype.val_injective
    exact ⟨⟨of fun i j => ⟨_, (h i j).1⟩, of fun i j => ⟨_, (h i j).2⟩, this (by rw [map_mul, map_one]; exact k.mul_inv),
      this (by rw [map_mul, map_one]; exact k.inv_mul)⟩, rfl⟩

theorem isOpen_maximalCompact : IsOpen (maximalCompact n v : Set (GL (Fin n) (v.adicCompletion E))) := by
  have o := Valued.isOpen_valuationSubring (v.adicCompletion E)
  simp only [← SetLike.setOfPred_mem_eq, mem_maximalCompact, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (o.preimage (Units.continuous_val.matrix_elem i j)).inter (o.preimage (Units.continuous_coe_inv.matrix_elem i j))

instance instCompactSpaceMatrixFinSubtypeAdicCompletionRingOfIntegersMemValuationSubringAdicCompletionIntegers : CompactSpace (Matrix (Fin n) (Fin n) (v.adicCompletionIntegers E)) := inferInstanceAs (CompactSpace (Fin n → Fin n → _))

theorem isCompact_maximalCompact : IsCompact (maximalCompact n v : Set (GL (Fin n) (v.adicCompletion E))) :=
  isCompact_range (Continuous.generalLinearGroup_map continuous_subtype_val)

theorem finite_cosets (a : GL (Fin n) (v.adicCompletion E)) : (MulAction.orbit (maximalCompact n v) (a : _ ⧸ maximalCompact n v)).Finite :=
  have := QuotientGroup.discreteTopology (isOpen_maximalCompact (n := n) (v := v))
  have := isCompact_iff_compactSpace.1 (isCompact_maximalCompact (n := n) (v := v))
  (isCompact_range (QuotientGroup.continuous_mk.comp (continuous_subtype_val.mul_const a))).finite_of_discrete

def cosetOp (a : GL (Fin n) (v.adicCompletion E)) (φ : GA n E → ℂ) (g : GA n E) : ℂ :=
  ∑ᶠ x ∈ MulAction.orbit (maximalCompact n v) (a : _ ⧸ maximalCompact n v), φ (g * matrixAt v x.out)

theorem cosetOp_eq (a : GL (Fin n) (v.adicCompletion E)) (φ : GA n E → ℂ) (g) :
    cosetOp a φ g = ∑ x ∈ (finite_cosets a).toFinset, φ (g * matrixAt v x.out) := finsum_mem_eq_finite_toFinset_sum ..

theorem cosetOp_translate (u : IsUnramified v φ) (a : GL (Fin n) (v.adicCompletion E)) {h : GA n E} (m : comp v h ∈ maximalCompact n v) (g) :
    cosetOp a (fun g => φ (g * h)) g = cosetOp a φ (g * h) := by
  let k : maximalCompact n v := ⟨_, m⟩
  conv_lhs => rw [cosetOp, ← MulAction.smul_orbit k, ← Set.image_smul, finsum_mem_image (MulAction.injective k).injOn]
  refine finsum_mem_congr rfl fun x _ => ?_
  obtain ⟨l, e⟩ := QuotientGroup.mk_out_eq_mul (maximalCompact n v) (comp v h * x.out)
  have : k • x = ↑(comp v h * x.out) := (MulAction.Quotient.coe_smul_out _ (comp v h) x).symm
  rw [this, e, ← u _ (l * k).2 (g * h * _)]
  exact congrArg φ (GA.ext (by simp) fun w => by obtain rfl | ne := eq_or_ne w v <;> simp [*, k, mul_assoc])

theorem ae_mem_domain : ∀ᵐ x ∂box n E, ∀ i j, x i j ∈ domain E :=
  ae_all_iff.2 fun i => ae_all_iff.2 fun j => (quasiMeasurePreserving_eval (fun _ => Automorphic.Tate.cell E (Fin n)) i).ae <|
    (quasiMeasurePreserving_eval (fun _ => volume.restrict (domain E)) j).ae (ae_restrict_mem measurableSet_domain)

theorem integrable_box {X : Type} [NormedAddCommGroup X] {F : (Fin n → Fin n → Adele E) → X} (c : Continuous F) : Integrable F (box n E) := by
  obtain ⟨r, -, s⟩ := exists_domain_subset E
  have := c.continuousOn.integrableOn_compact (μ := box n E) (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_cube (r := r))
  rwa [IntegrableOn, restrict_eq_self_of_ae_mem] at this
  exact ae_mem_domain.mono fun x m i _ j _ => s (m i j)

def conv (f : GA n E → ℝ) (φ : GA n E → ℂ) (g : GA n E) : ℂ := ∫ h, f h • φ (g * h) ∂haar

theorem conv_mul (f : GA n E → ℝ) (φ g y) : conv f φ (g * y) = conv (fun h => f (y⁻¹ * h)) φ g := by
  rw [conv, ← integral_mul_left_eq_self _ y⁻¹]; simp [conv, mul_assoc]

theorem conv_eq (f : GA n E → ℝ) (φ g) : conv f φ g = ∫ h, f (g⁻¹ * h) • φ h ∂haar := by simpa [conv] using conv_mul f φ 1 g

theorem conv_left {γ : GA n E} {z : ℂ} (h : ∀ᵐ g ∂haar, φ (γ * g) = z * φ g) (g) : conv f φ (γ * g) = z * conv f φ g := by
  rw [conv, conv, ← integral_const_mul]
  refine integral_congr_ae (((measurePreserving_mul_left haar g).quasiMeasurePreserving.ae h).mono fun x e => ?_)
  simp only [mul_assoc, e, mul_smul_comm]

structure IsKernel (f : GA n E → ℝ) : Prop where
  continuous : Continuous f
  compact : HasCompactSupport f

namespace IsKernel
variable (k : IsKernel f)
include k

theorem translate (y : GA n E) : IsKernel fun h => f (y * h) := ⟨k.1.comp (by fun_prop), k.2.comp_homeomorph (.mulLeft y)⟩

theorem integrable (i : LocallyIntegrable φ haar) (g) : Integrable (fun h => f h • φ (g * h)) haar := by
  simpa using (i.integrable_smul_left_of_hasCompactSupport (k.translate g⁻¹).1 (k.translate g⁻¹).2).comp_mul_left g

theorem continuous_conv (i : LocallyIntegrable φ haar) : Continuous (conv f φ) := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  obtain ⟨C, c, m⟩ := exists_compact_mem_nhds g
  rw [funext (conv_eq f φ)]
  refine (continuousOn_integral_bilinear_of_locally_integrable_of_compact_support (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip
    (f := fun g h => f (g⁻¹ * h)) (c.mul k.2) (k.1.comp (by fun_prop)).continuousOn (fun g h p q => ?_)
    (i.integrableOn_isCompact (c.mul k.2))).continuousAt m
  exact image_eq_zero_of_notMem_tsupport fun r => q ⟨g, p, _, r, by simp⟩

theorem continuous_norm (i : LocallyIntegrable φ haar) : Continuous fun g => ∫ h, ‖f h • φ (g * h)‖ ∂haar := by
  have : LocallyIntegrable (fun g => (‖φ g‖ : ℂ)) haar :=
    i.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable i.aestronglyMeasurable.norm) (.of_forall fun _ => by simp)
  refine (Complex.continuous_re.comp (continuous_conv ⟨k.1.norm, k.2.norm⟩ this)).congr fun g => ?_
  simp only [comp_def, conv, norm_smul]
  simp only [Complex.real_smul, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re]

theorem constant_term (i : LocallyIntegrable φ haar) {j : ℕ} (z : ∀ᵐ g ∂haar, ∫ x, φ (unipotent j x * g) ∂box n E = 0) (g) :
    ∫ x, conv f φ (unipotent j x * g) ∂box n E = 0 := by
  have c : Continuous fun x => unipotent j x * g := continuous_unipotent.mul_const g
  have q : QuasiMeasurePreserving (fun p : _ × GA n E => unipotent j p.1 * g * p.2) ((box n E).prod haar) haar :=
    QuasiMeasurePreserving.prod_of_right ((c.measurable.comp measurable_fst).mul measurable_snd)
      (.of_forall fun x => (measurePreserving_mul_left haar (unipotent j x * g)).quasiMeasurePreserving)
  have m := (k.1.aestronglyMeasurable.comp_snd (μ := box n E) (ν := haar)).smul (i.aestronglyMeasurable.comp_quasiMeasurePreserving q)
  have l := integrable_box ((k.continuous_norm i).comp c)
  simp only [comp_def, Pi.smul_def'] at m l
  unfold conv
  rw [integral_integral_swap ((integrable_prod_iff m).2 ⟨.of_forall fun x => k.integrable i (unipotent j x * g), l⟩)]
  refine integral_eq_zero_of_ae (((measurePreserving_mul_left haar g).quasiMeasurePreserving.ae z).mono fun h e => ?_)
  simp only [mul_assoc, integral_smul, e, smul_zero, Pi.zero_apply]

theorem isCuspidal (c : Continuous φ) (left : ∀ γ g, φ (global γ * g) = φ g) (z : IsCuspidal φ) : IsCuspidal (conv f φ) :=
  (isCuspidal_iff (k.continuous_conv c.locallyIntegrable) fun γ g => by simp only [conv, mul_assoc, left]).2 fun j p q =>
    k.constant_term c.locallyIntegrable (.of_forall ((isCuspidal_iff c left).1 z j p q))

theorem cosetOp_conv (i : LocallyIntegrable φ haar) (away : ∀ h, f h ≠ 0 → comp v h ∈ maximalCompact n v) (u : IsUnramified v φ)
    (a : GL (Fin n) (v.adicCompletion E)) (g) : cosetOp a (conv f φ) g = conv f (cosetOp a φ) g := by
  refine (cosetOp_eq ..).trans ((integral_finsetSum _ fun x _ => k.integrable i _).symm.trans (congrArg _ (funext fun h => ?_)))
  by_cases z : f h = 0
  · simp [z]
  · rw [← cosetOp_translate u a (away h z), cosetOp_eq, Finset.smul_sum]

end IsKernel

theorem isUnramified_conv (away : ∀ h, f h ≠ 0 → comp v h ∈ maximalCompact n v) (u : IsUnramified v φ) : IsUnramified v (conv f φ) := by
  refine fun k m g => congrArg (integral haar) (funext fun h => ?_)
  by_cases z : f h = 0
  · simp [z]
  · rw [← u _ (mul_mem (mul_mem (inv_mem (away h z)) m) (away h z)) (g * h), mul_assoc g h, mul_matrixAt h]
    simp [mul_assoc]

theorem IsKernel.hasSatake (k : IsKernel f) (i : LocallyIntegrable φ haar) (away : ∀ h, f h ≠ 0 → comp v h ∈ maximalCompact n v)
    (s : HasSatake v φ α) : HasSatake v (conv f φ) α := by
  refine ⟨isUnramified_conv away s.1, fun ϖ e j p q g => (k.cosetOp_conv i away s.1 _ g).trans ?_⟩
  simp only [conv, cosetOp, s.hecke ϖ e j p q, ← integral_const_mul, mul_smul_comm]

structure IsBump (V : Set (GA n E)) (f : GA n E → ℝ) : Prop extends IsKernel f where
  nonneg : 0 ≤ f
  mass : ∫ h, f h ∂haar = 1
  mem (h) : f h ≠ 0 → h ∈ V

variable {V : Set (GA n E)}

theorem IsKernel.isBump (k : IsKernel f) (p : 0 ≤ f) (ne : f 1 ≠ 0) (m : ∀ h, f h ≠ 0 → h ∈ V) : IsBump V fun h => (∫ h, f h ∂haar)⁻¹ * f h :=
  have := k.1.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := haar) k.2 p ne
  ⟨⟨k.1.const_mul _, k.2.mul_left⟩, fun h => mul_nonneg (by positivity) (p h), by rw [integral_const_mul, inv_mul_cancel₀ this.ne'],
    fun h z => m h (right_ne_zero_of_mul z)⟩

theorem exists_bump (m : V ∈ 𝓝 1) : ∃ f, IsBump V f := by
  obtain ⟨f, o, z, c, r⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := 1)) (isOpen_interior (s := V)).isClosed_compl
    (by simpa [mem_interior_iff_mem_nhds])
  exact ⟨_, IsKernel.isBump ⟨f.continuous, c⟩ (fun h => (r h).1) (by simp [o rfl]) fun h ne => interior_subset (not_not.1 fun m => ne (z m))⟩

theorem IsBump.norm_sub_le (b : IsBump V f) (i : LocallyIntegrable φ haar) {g : GA n E} {z : ℂ} {ε : ℝ} (l : ∀ h ∈ V, ‖φ (g * h) - z‖ ≤ ε) :
    ‖conv f φ g - z‖ ≤ ε := by
  have j : Integrable f haar := b.continuous.integrable_of_hasCompactSupport b.compact
  rw [← one_smul ℝ z, ← one_mul ε, ← b.mass, ← integral_smul_const, ← integral_mul_const, conv, ← integral_sub (b.integrable i g) (j.smul_const z)]
  refine norm_integral_le_of_norm_le (j.mul_const ε) (.of_forall fun h => ?_)
  by_cases e : f h = 0
  · simp [e]
  · rw [← smul_sub, norm_smul_of_nonneg (b.nonneg h)]
    exact mul_le_mul_of_nonneg_left (l h (b.mem h e)) (b.nonneg h)

variable (v) in
theorem eventually_away : ∀ᶠ h : GA n E in 𝓝 1, comp v h ∈ maximalCompact n v :=
  (isOpen_maximalCompact.preimage continuous_comp).mem_nhds (by simp)

theorem exists_conv_near (c : Continuous φ) (g) {ε : ℝ} (p : 0 < ε) : ∃ V ∈ 𝓝 1, ∀ f, IsBump V f → ‖conv f φ g - φ g‖ ≤ ε :=
  ⟨_, (c.comp (continuous_const_mul g)).tendsto' 1 (φ g) (by simp) (Metric.closedBall_mem_nhds _ p),
    fun _ b => b.norm_sub_le c.locallyIntegrable fun _ => mem_closedBall_iff_norm.1⟩

end RamanujanBound.Cusp.Bounded
