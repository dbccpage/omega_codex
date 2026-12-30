import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Chart

noncomputable section

open Set Filter Topology MeasureTheory MetricLattice

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {C : ℝ} {F : (X → ℝ) → ℝ}
  {A : Set X}

theorem ae_forall_of_isClosed {P : Type*} [TopologicalSpace P] [TopologicalSpace.SeparableSpace P] {R : X → P → Prop}
    (closed : ∀ x, IsClosed {p | R x p}) (h : ∀ p, ∀ᵐ x ∂μ, R x p) : ∀ᵐ x ∂μ, ∀ p, R x p := by
  obtain ⟨s, count, dense⟩ := TopologicalSpace.exists_countable_dense P
  exact ((ae_ball_iff count).2 fun p _ => h p).mono fun x hx => dense.induction hx (closed x)

variable (μ) in
structure IsLipschitzDisjointAdditive (C : ℝ) (F : (X → ℝ) → ℝ) : Prop where
  const_nonneg : 0 ≤ C
  add : ∀ {f g}, Integrable f μ → Integrable g μ → f ⊓ g = 0 → F (f + g) = F f + F g
  abs_sub_le : ∀ {f g}, Integrable f μ → Integrable g μ → 0 ≤ f → 0 ≤ g → |F f - F g| ≤ C * ∫ x, |f x - g x| ∂μ

theorem Chart.isPlacewise (c : Chart Λ μ) {F : Λ → ℝ} (hC : 0 ≤ C) (add : ∀ δ η : Λ, δ ⊓ η = 0 → F (δ + η) = F δ + F η)
    (lip : ∀ δ η : Λ, 0 ≤ δ → 0 ≤ η → |F δ - F η| ≤ C * ‖δ - η‖) : IsLipschitzDisjointAdditive μ C fun f => F (c f) :=
  ⟨hC, fun hf hg h => by rw [c.map_add hf hg, add _ _ (c.inf_eq_zero hf hg h)],
    fun hf hg h h' => c.norm_sub_eq hf hg ▸ lip _ _ (c.nonneg hf h) (c.nonneg hg h')⟩

theorem Chart.isPlacewise_lengthMod (c : Chart Λ μ) {E : Bundle Λ} (S T : E.Sub) :
    IsLipschitzDisjointAdditive μ (relVal S T) fun f => lengthMod (c f) S T :=
  c.isPlacewise (F := (lengthMod · S T)) (relVal_nonneg S T) (fun _ _ h => lengthMod_add h S T)
    fun _ _ h h' => (abs_lengthMod_depth_sub_le h h' S T).trans (mul_comm ..).le

variable (μ) in
structure IsIntegrand (C : ℝ) (F : (X → ℝ) → ℝ) (Φ : X → ℝ → ℝ) : Prop where
  measurable_left : ∀ s, Measurable (Φ · s)
  abs_sub_le : ∀ x s t, |Φ x s - Φ x t| ≤ C * |s - t|
  zero : ∀ x, Φ x 0 = 0
  eq : ∀ {f}, Integrable f μ → 0 ≤ f → F f = ∫ x, Φ x (f x) ∂μ

namespace IsIntegrand

variable {Φ : X → ℝ → ℝ} (h : IsIntegrand μ C F Φ)
include h

theorem lipschitzWith (x : X) : LipschitzWith C.toNNReal (Φ x) := .of_dist_le' (h.abs_sub_le x)

theorem continuous (x : X) : Continuous (Φ x) := (h.lipschitzWith x).continuous

theorem measurable : Measurable fun p : X × ℝ => Φ p.1 p.2 :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun s x => Φ x s) h.continuous h.measurable_left).comp measurable_swap

theorem abs_le (x : X) (s : ℝ) : |Φ x s| ≤ C * |s| := by simpa [h.zero] using h.abs_sub_le x s 0

theorem integrable {ν : Measure X} (hf : Integrable f ν) : Integrable (fun x => Φ x (f x)) ν :=
  (hf.abs.const_mul C).mono' (h.measurable.comp_aemeasurable (aemeasurable_id.prodMk hf.aemeasurable)).aestronglyMeasurable
    (.of_forall fun _ => h.abs_le _ _)

theorem integrableOn_const (fin : μ A ≠ ⊤) (s : ℝ) : IntegrableOn (Φ · s) A μ :=
  h.integrable (MeasureTheory.integrableOn_const fin)

theorem indicator_eq (hA : MeasurableSet A) (hf : IntegrableOn f A μ) (nonneg : ∀ x ∈ A, 0 ≤ f x) :
    F (A.indicator f) = ∫ x in A, Φ x (f x) ∂μ := by
  rw [h.eq (hf.integrable_indicator hA) (indicator_nonneg nonneg), ← integral_indicator hA]
  congr 1; ext x; by_cases hx : x ∈ A <;> simp [hx, h.zero]

theorem const_eq (hA : MeasurableSet A) (fin : μ A ≠ ⊤) {s : ℝ} (nonneg : 0 ≤ s) :
    F (A.indicator fun _ => s) = ∫ x in A, Φ x s ∂μ :=
  h.indicator_eq hA (MeasureTheory.integrableOn_const fin) fun _ _ => nonneg

end IsIntegrand

namespace IsLipschitzDisjointAdditive

variable (h : IsLipschitzDisjointAdditive μ C F)
include h

theorem zero : F 0 = 0 := by
  simpa using h.add (f := 0) (g := 0) (integrable_zero ..) (integrable_zero ..) (inf_idem _)

theorem abs_indicator_sub_le (hf : Integrable f μ) (hg : Integrable g μ) (f0 : 0 ≤ f) (g0 : 0 ≤ g) (hA : MeasurableSet A) :
    |F (A.indicator f) - F (A.indicator g)| ≤ ∫ x in A, C * |f x - g x| ∂μ := by
  refine (h.abs_sub_le (hf.indicator hA) (hg.indicator hA) (indicator_nonneg fun x _ => f0 x)
    (indicator_nonneg fun x _ => g0 x)).trans_eq ?_
  rw [integral_const_mul, ← integral_indicator hA]
  congr 2; ext x; by_cases hx : x ∈ A <;> simp [hx]

theorem ae_abs_sub_le {φ ψ : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (f0 : 0 ≤ f) (g0 : 0 ≤ g)
    (hφ : Integrable φ μ) (hψ : Integrable ψ μ) (eφ : ∀ A, MeasurableSet A → F (A.indicator f) = ∫ x in A, φ x ∂μ)
    (eψ : ∀ A, MeasurableSet A → F (A.indicator g) = ∫ x in A, ψ x ∂μ) : ∀ᵐ x ∂μ, |φ x - ψ x| ≤ C * |f x - g x| := by
  simp only [abs_sub_le_iff, eventually_and]
  refine ⟨ae_le_of_forall_setIntegral_le (hφ.sub hψ) ((hf.sub hg).abs.const_mul C) fun A hA _ => ?_,
    ae_le_of_forall_setIntegral_le (hψ.sub hφ) ((hf.sub hg).abs.const_mul C) fun A hA _ => ?_⟩
  · rw [integral_sub hφ.restrict hψ.restrict, ← eφ A hA, ← eψ A hA]
    exact (abs_sub_le_iff.1 (h.abs_indicator_sub_le hf hg f0 g0 hA)).1
  · rw [integral_sub hψ.restrict hφ.restrict, ← eφ A hA, ← eψ A hA]
    exact (abs_sub_le_iff.1 (h.abs_indicator_sub_le hf hg f0 g0 hA)).2

variable [SigmaFinite μ]

theorem exists_density (hf : Integrable f μ) (f0 : 0 ≤ f) :
    ∃ φ, Measurable φ ∧ Integrable φ μ ∧ ∀ A, MeasurableSet A → F (A.indicator f) = ∫ x in A, φ x ∂μ := by
  classical
  have int := hf.abs.const_mul C
  have := isFiniteMeasure_withDensity_ofReal int.2
  have bound (A : Set X) : ‖if MeasurableSet A then F (A.indicator f) else 0‖ₑ ≤ μ.withDensity (fun x => .ofReal (C * |f x|)) A := by
    split_ifs with hA
    · rw [withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal int.restrict
        (.of_forall fun x => mul_nonneg h.const_nonneg (abs_nonneg _)), Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (by simpa [h.zero] using h.abs_indicator_sub_le (g := 0) hf (integrable_zero ..) f0 le_rfl hA)
    · simp
  let m : SignedMeasure X := .of_additive_of_le_measure _ bound (fun A B hA hB disj => by
    rw [if_pos hA, if_pos hB, if_pos (hA.union hB), indicator_union_of_disjoint disj]
    exact h.add (hf.indicator hA) (hf.indicator hB) (indicator_inf_indicator_eq_zero f0 f0 disj)) fun _ h => if_neg h
  refine ⟨m.rnDeriv μ, m.measurable_rnDeriv μ, m.integrable_rnDeriv μ, fun A hA => ?_⟩
  rw [← withDensityᵥ_apply (m.integrable_rnDeriv μ) hA, m.withDensityᵥ_rnDeriv_eq]
  · exact (if_pos hA).symm
  refine .mk fun B hB null => ?_
  rw [Measure.toENNRealVectorMeasure_apply_measurable hB] at null
  exact enorm_eq_zero.1 (le_zero_iff.1 ((bound B).trans_eq (withDensity_absolutelyContinuous _ _ null)))

theorem exists_integrand : ∃ Φ, IsIntegrand μ C F Φ := by
  have hC := h.const_nonneg
  obtain ⟨w, pos, mw, fin⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  have hw : Integrable (fun x => (w x : ℝ)) μ := ⟨by fun_prop, hasFiniteIntegral_iff_ofNNReal.2 (fin.trans ENNReal.one_lt_top)⟩
  let u (q : ℚ) (x : X) : ℝ := |(q : ℝ)| * w x
  have hu (q : ℚ) : Integrable (u q) μ := hw.const_mul _
  have u0 (q : ℚ) (x : X) : 0 ≤ u q x := by positivity
  have ex (q : ℚ) : ∃ φ, Measurable φ ∧ Integrable φ μ ∧ (∀ x, |φ x| ≤ C * u q x) ∧
      ∀ A, MeasurableSet A → F (A.indicator (u q)) = ∫ x in A, φ x ∂μ := by
    obtain ⟨φ, mφ, hφ, eq⟩ := h.exists_density (hu q) (u0 q)
    have ae : φ =ᵐ[μ] fun x => if |φ x| ≤ C * u q x then φ x else 0 :=
      (h.ae_abs_sub_le (g := 0) (ψ := 0) (hu q) (integrable_zero ..) (u0 q) le_rfl hφ (integrable_zero ..) eq
        (by simp [h.zero])).mono fun x le => (if_pos (by simpa [abs_of_nonneg (u0 q x)] using le)).symm
    refine ⟨_, .ite (measurableSet_le (by fun_prop) (by fun_prop)) mφ measurable_const, hφ.congr ae, fun x => ?_,
      fun A hA => (eq A hA).trans (integral_congr_ae ae.restrict)⟩
    split_ifs with le
    exacts [le, by simpa using mul_nonneg hC (u0 q x)]
  choose φ mφ hφ le eq using ex
  have lower (x : X) (s : ℝ) (q : ℚ) : -(C * |s|) ≤ φ q x + C * |s - u q x| := by
    nlinarith [(abs_le.1 (le q x)).1, le_abs_self s, neg_le_abs (s - u q x)]
  let Φ (x : X) (s : ℝ) := ⨅ q, φ q x + C * |s - u q x|
  have upper (x : X) (s : ℝ) (q : ℚ) : Φ x s ≤ φ q x + C * |s - u q x| := ciInf_le ⟨_, forall_mem_range.2 (lower x s)⟩ q
  have lip (x : X) (s t : ℝ) : Φ x s - Φ x t ≤ C * |s - t| := sub_le_comm.1 <| le_ciInf fun q => by
    nlinarith [upper x s q, _root_.abs_sub_le s t (u q x)]
  refine ⟨Φ, fun s => .iInf fun q => by fun_prop, fun x s t => abs_sub_le_iff.2 ⟨lip x s t, abs_sub_comm s t ▸ lip x t s⟩,
    fun x => le_antisymm ((upper x 0 0).trans ?_) (le_ciInf fun q => le_trans (by simp) (lower x 0 q)), fun {f} hf f0 => ?_⟩
  · simpa [u] using (abs_le.1 (le 0 x)).2
  obtain ⟨ψ, -, hψ, eψ⟩ := h.exists_density hf f0
  rw [show F f = ∫ x, ψ x ∂μ by simpa using eψ univ .univ]
  refine integral_congr_ae ((ae_all_iff.2 fun q => h.ae_abs_sub_le hf (hu q) f0 (u0 q) hψ (hφ q) eψ (eq q)).mono
    fun x near => le_antisymm (le_ciInf fun q => by linarith [(abs_le.1 (near q)).2]) ?_)
  have all (r : ℝ) : Φ x (f x) ≤ ψ x + 2 * (C * |f x - |r| * w x|) := by
    refine Rat.denseRange_cast.induction_on r (isClosed_le (by fun_prop) (by fun_prop)) fun q => ?_
    show _ ≤ _ + 2 * (C * |f x - u q x|)
    linarith [upper x (f x) q, (abs_le.1 (near q)).1]
  simpa [abs_of_nonneg (div_nonneg (f0 x) (w x).coe_nonneg), (pos x).ne'] using all (f x / w x)

theorem le_integral_of_const {ι : Type*} [Countable ι] {U : ι → Set X} (hU : ∀ i, MeasurableSet (U i))
    (hf : Integrable f μ) (hg : Integrable g μ) (f0 : 0 ≤ f) (g0 : 0 ≤ g) (cover : ∀ᵐ x ∂μ, 0 < f x → ∃ i, x ∈ U i)
    (le : ∀ i, ∀ a > (0 : ℝ), ∀ A ⊆ U i, MeasurableSet A → μ A ≠ ⊤ → (∀ x ∈ A, a < f x) →
      F (A.indicator fun _ => a) ≤ ∫ x in A, g x ∂μ) : F f ≤ ∫ x, g x ∂μ := by
  obtain ⟨Φ, hΦ⟩ := h.exists_integrand
  have one (a : ℝ) : ∀ᵐ x ∂μ, a ∈ Ioo 0 (f x) → Φ x a ≤ g x := by
    rcases le_or_gt a 0 with ha | pos
    · exact .of_forall fun x m => (ha.not_gt m.1).elim
    obtain ⟨A, sub, hA, eq⟩ := (nullMeasurableSet_lt (aemeasurable_const (b := a)) hf.aemeasurable).exists_measurable_subset_ae_eq
    have fin {B : Set X} (h : B ⊆ A) : μ B ≠ ⊤ := ((measure_mono (h.trans sub)).trans_lt (hf.measure_gt_lt_top pos)).ne
    have each (i : ι) : ∀ᵐ x ∂μ, x ∈ U i ∩ A → Φ x a ≤ g x := by
      refine ae_imp_of_ae_restrict (ae_le_of_forall_setIntegral_le (hΦ.integrableOn_const (fin inter_subset_right) a)
        hg.restrict fun B hB _ => ?_)
      have m := hB.inter ((hU i).inter hA)
      rw [Measure.restrict_restrict hB, ← hΦ.const_eq m (fin fun _ h => h.2.2) pos.le]
      exact le i a pos _ (fun _ h => h.2.1) m (fin fun _ h => h.2.2) fun _ h => sub h.2.2
    filter_upwards [cover, eq.mem_iff, ae_all_iff.2 each] with x cover e each m
    exact (cover (pos.trans m.2)).elim fun i hi => each i ⟨hi, e.2 m.2⟩
  have closed (x : X) : IsClosed {a | Φ x a ≤ g x} := isClosed_le (hΦ.continuous x) continuous_const
  rw [hΦ.eq hf f0]
  refine integral_mono_ae (hΦ.integrable hf) hg
    ((ae_forall_of_isClosed (fun x => isClosed_imp isOpen_Ioo (closed x)) one).mono fun x all => ?_)
  by_cases e : 0 = f x
  · simpa [← e, hΦ.zero] using g0 x
  · exact closure_minimal (s := Ioo 0 (f x)) all (closed x) (closure_Ioo e ▸ right_mem_Icc.2 (f0 x))

theorem le_integral_of_local [TopologicalSpace X] [SecondCountableTopology X] [OpensMeasurableSpace X]
    (hf : Integrable f μ) (hg : Integrable g μ) (f0 : 0 ≤ f)
    (le : ∀ x, ∃ U ∈ 𝓝 x, ∀ A ⊆ U, MeasurableSet A → F (A.indicator f) ≤ ∫ x in A, g x ∂μ) : F f ≤ ∫ x, g x ∂μ := by
  obtain ⟨φ, -, hφ, eq⟩ := h.exists_density hf f0
  rw [show F f = ∫ x, φ x ∂μ by simpa using eq univ .univ]
  choose U mem le using le
  obtain ⟨s, count, cover⟩ := TopologicalSpace.countable_cover_nhds fun x => interior_mem_nhds.2 (mem x)
  refine integral_mono_ae hφ hg ?_
  rw [← μ.restrict_univ, ← cover]
  refine (ae_restrict_biUnion_iff _ count _).2 fun x _ => ae_le_of_forall_setIntegral_le hφ.restrict hg.restrict fun B hB _ => ?_
  rw [Measure.restrict_restrict hB, ← eq _ (hB.inter measurableSet_interior)]
  exact le x _ (inter_subset_right.trans interior_subset) (hB.inter measurableSet_interior)

end IsLipschitzDisjointAdditive

end FontaineMazurTheory
