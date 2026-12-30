import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Contact

noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace FontaineMazurTheory.Chart

variable {Λ : DepthSpace} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  (c : Chart Λ μ) {f g : X → ℝ} {ι : Type*} {F : ι → X → ℝ} {A B : Set X}

@[simp] protected theorem map_zero : c 0 = 0 := by
  have := c.map_smul 0 (f := 0) (integrable_zero X ℝ μ)
  rwa [zero_smul, zero_smul] at this

@[simp] theorem fun_zero : (c fun _ => 0) = 0 := c.map_zero

protected theorem map_neg (hf : Integrable f μ) : c (-f) = -c f := by simpa using c.map_smul (-1) hf

protected theorem map_sub (hf : Integrable f μ) (hg : Integrable g μ) : c (f - g) = c f - c g := by
  rw [sub_eq_add_neg, c.map_add hf hg.neg, c.map_neg hg, sub_eq_add_neg]

protected theorem map_sup (hf : Integrable f μ) (hg : Integrable g μ) : c (f ⊔ g) = c f ⊔ c g := by
  have := c.map_inf hf.neg hg.neg
  rwa [← neg_sup, c.map_neg (hf.sup hg), c.map_neg hf, c.map_neg hg, ← neg_sup, neg_inj] at this

protected theorem map_abs (hf : Integrable f μ) : c |f| = |c f| :=
  (c.map_sup hf hf.neg).trans (by rw [c.map_neg hf]; rfl)

protected theorem map_sum {s : Finset ι} (h : ∀ i ∈ s, Integrable (F i) μ) : c (∑ i ∈ s, F i) = ∑ i ∈ s, c (F i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.sum_cons, Finset.sum_cons, c.map_add h.1 (integrable_finsetSum' s h.2), ih h.2]

theorem fun_add (hf : Integrable f μ) (hg : Integrable g μ) : (c fun x => f x + g x) = c f + c g := c.map_add hf hg

theorem fun_sub (hf : Integrable f μ) (hg : Integrable g μ) : (c fun x => f x - g x) = c f - c g := c.map_sub hf hg

theorem fun_const_mul (a : ℝ) (hf : Integrable f μ) : (c fun x => a * f x) = a • c f := c.map_smul a hf

theorem fun_min (hf : Integrable f μ) (hg : Integrable g μ) : (c fun x => min (f x) (g x)) = c f ⊓ c g :=
  c.map_inf hf hg

theorem fun_max (hf : Integrable f μ) (hg : Integrable g μ) : (c fun x => max (f x) (g x)) = c f ⊔ c g :=
  c.map_sup hf hg

theorem fun_sum {s : Finset ι} (h : ∀ i ∈ s, Integrable (F i) μ) : (c fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, c (F i) := by
  rw [← c.map_sum h, Finset.sum_fn]

theorem norm_eq (hf : Integrable f μ) : ‖c f‖ = ∫ x, |f x| ∂μ := by
  rw [norm_eq_size_abs, ← c.map_abs hf]; exact c.size_eq hf.abs

theorem norm_sub_eq (hf : Integrable f μ) (hg : Integrable g μ) : ‖c f - c g‖ = ∫ x, |f x - g x| ∂μ := by
  rw [← c.map_sub hf hg]; exact c.norm_eq (hf.sub hg)

theorem eq_iff (hf : Integrable f μ) (hg : Integrable g μ) : c f = c g ↔ f =ᵐ[μ] g := by
  rw [← norm_sub_eq_zero_iff, c.norm_sub_eq hf hg,
    integral_eq_zero_iff_of_nonneg (f := fun x => |f x - g x|) (fun _ => abs_nonneg _) (hf.sub hg).abs]
  simp [EventuallyEq, sub_eq_zero]

theorem congr_ae (hf : Integrable f μ) (h : f =ᵐ[μ] g) : c f = c g := (c.eq_iff hf (hf.congr h)).2 h

theorem le_iff (hf : Integrable f μ) (hg : Integrable g μ) : c f ≤ c g ↔ f ≤ᵐ[μ] g := by
  rw [← inf_eq_left, ← c.map_inf hf hg, c.eq_iff (hf.inf hg) hf]
  simp [EventuallyEq, EventuallyLE]

theorem mono_ae (hf : Integrable f μ) (hg : Integrable g μ) (h : f ≤ᵐ[μ] g) : c f ≤ c g := (c.le_iff hf hg).2 h

theorem mono (hf : Integrable f μ) (hg : Integrable g μ) (h : f ≤ g) : c f ≤ c g := c.mono_ae hf hg (.of_forall h)

theorem nonneg_ae (hf : Integrable f μ) (h : 0 ≤ᵐ[μ] f) : 0 ≤ c f :=
  c.map_zero.ge.trans (c.mono_ae (integrable_zero ..) hf h)

theorem nonneg (hf : Integrable f μ) (h : 0 ≤ f) : 0 ≤ c f := c.nonneg_ae hf (.of_forall h)

theorem inf_eq_zero (hf : Integrable f μ) (hg : Integrable g μ) (h : f ⊓ g = 0) : c f ⊓ c g = 0 := by
  rw [← c.map_inf hf hg, h, c.map_zero]

theorem apart {s : Finset ι} (hF : ∀ i ∈ s, Integrable (F i) μ) (nonneg : ∀ i ∈ s, 0 ≤ F i)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, F i x = 0 ∨ F j x = 0) : Depth.Apart s fun i => c (F i) := by
  refine ⟨fun i hi => c.nonneg (hF i hi) (nonneg i hi), fun i hi j hj ne => c.inf_eq_zero (hF i hi) (hF j hj) ?_⟩
  ext x
  rcases h i hi j hj ne x with e | e
  · simpa [e] using nonneg j hj x
  · simpa [e] using nonneg i hi x

theorem indicator_nonneg (hf : Integrable f μ) (h : 0 ≤ f) (hA : MeasurableSet A) : 0 ≤ c (A.indicator f) :=
  c.nonneg (hf.indicator hA) (Set.indicator_nonneg fun x _ => h x)

theorem indicator_le (hf : Integrable f μ) (h : 0 ≤ f) (hA : MeasurableSet A) : c (A.indicator f) ≤ c f :=
  c.mono (hf.indicator hA) hf (indicator_le_self' fun x _ => h x)

theorem size_indicator (hf : IntegrableOn f A μ) (hA : MeasurableSet A) : size (c (A.indicator f)) = ∫ x in A, f x ∂μ := by
  rw [c.size_eq (hf.integrable_indicator hA), integral_indicator hA]

theorem indicator_add_compl (hf : Integrable f μ) (hA : MeasurableSet A) : c (A.indicator f) + c (Aᶜ.indicator f) = c f := by
  rw [← c.map_add (hf.indicator hA) (hf.indicator hA.compl), indicator_self_add_compl]

omit [MeasurableSpace X] in
theorem _root_.FontaineMazurTheory.indicator_inf_indicator_eq_zero (hf : 0 ≤ f) (hg : 0 ≤ g) (h : Disjoint A B) :
    A.indicator f ⊓ B.indicator g = 0 := by
  ext x
  by_cases hx : x ∈ A
  · simpa [hx, disjoint_left.1 h hx] using hf x
  · simpa [hx] using Set.indicator_nonneg (s := B) (f := g) (fun x _ => hg x) x

theorem indicator_const (hA : MeasurableSet A) (fin : μ A ≠ ⊤) (a : ℝ) :
    c (A.indicator fun _ => a) = a • c (A.indicator 1) := by
  rw [← c.map_smul a (f := A.indicator 1) ((integrableOn_const fin).integrable_indicator hA)]
  congr 1; ext x; by_cases h : x ∈ A <;> simp [h]

theorem tendsto {l : Filter ι} (hF : ∀ᶠ i in l, Integrable (F i) μ) (hf : Integrable f μ)
    (h : Tendsto (fun i => ∫ x, |F i x - f x| ∂μ) l (𝓝 0)) : Tendsto (fun i => c (F i)) l (𝓝 (c f)) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (h.congr' (hF.mono fun _ hi => (c.norm_sub_eq hi hf).symm))

theorem tendsto_of_dominated {l : Filter ι} [l.IsCountablyGenerated] (hF : ∀ᶠ i in l, AEStronglyMeasurable (F i) μ)
    (hf : Integrable f μ) (hg : Integrable g μ) (bound : ∀ᶠ i in l, ∀ᵐ x ∂μ, |F i x| ≤ g x)
    (lim : ∀ᵐ x ∂μ, Tendsto (F · x) l (𝓝 (f x))) : Tendsto (fun i => c (F i)) l (𝓝 (c f)) := by
  refine c.tendsto ((hF.and bound).mono fun i h => hg.mono' h.1 h.2) hf ?_
  simpa using tendsto_integral_filter_of_dominated_convergence (F := fun i x => |F i x - f x|) (f := fun _ => 0)
    (fun x => g x + |f x|) (hF.mono fun i h => (h.sub hf.1).norm)
    (bound.mono fun i h => h.mono fun x h => by
      rw [Real.norm_eq_abs, abs_abs]; linarith [abs_sub (F i x) (f x)]) (hg.add hf.abs)
    (lim.mono fun x h => by simpa using (h.sub_const (f x)).abs)

@[simps] def push (π : X → Y) (w : X → ℝ) (hw : 0 ≤ w)
    (h : ∀ f, Integrable f ν → Integrable (fun x => w x * f (π x)) μ ∧ ∫ x, w x * f (π x) ∂μ = ∫ y, f y ∂ν) :
    Chart Λ ν where
  toFun f := c fun x => w x * f (π x)
  map_add hf hg := by rw [← c.fun_add (h _ hf).1 (h _ hg).1]; simp only [Pi.add_apply, mul_add]
  map_smul a _ hf := by rw [← c.fun_const_mul a (h _ hf).1]; simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  map_inf hf hg := by
    rw [← c.fun_min (h _ hf).1 (h _ hg).1]
    exact congrArg c (funext fun x => mul_min_of_nonneg _ _ (hw x))
  size_eq hf := (c.size_eq (h _ hf).1).trans (h _ hf).2

def pushDensity {π : X → Y} {w : X → ℝ} (hπ : Measurable π) (hw : Measurable w) (nonneg : 0 ≤ w) :
    Chart Λ ((μ.withDensity fun x => .ofReal (w x)).map π) :=
  c.push π w nonneg fun f hf => by
    have e (x) : (ENNReal.ofReal (w x)).toReal = w x := ENNReal.toReal_ofReal (nonneg x)
    constructor
    · simpa [e] using (integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal (by simp)).1 (hf.comp_measurable hπ)
    · rw [integral_map hπ.aemeasurable hf.1, integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal (by simp)]
      simp [e]

@[simp] theorem pushDensity_apply {π : X → Y} {w : X → ℝ} (hπ : Measurable π) (hw : Measurable w) (nonneg : 0 ≤ w)
    (f : Y → ℝ) : c.pushDensity hπ hw nonneg f = c fun x => w x * f (π x) := rfl

@[simps] def comp {π : X → Y} (h : MeasurePreserving π μ ν) : Chart Λ ν where
  toFun f := c (f ∘ π)
  map_add hf hg := c.map_add (h.integrable_comp_of_integrable hf) (h.integrable_comp_of_integrable hg)
  map_smul a _ hf := c.map_smul a (h.integrable_comp_of_integrable hf)
  map_inf hf hg := c.map_inf (h.integrable_comp_of_integrable hf) (h.integrable_comp_of_integrable hg)
  size_eq hf := by
    rw [c.size_eq (h.integrable_comp_of_integrable hf)]
    obtain ⟨m, rfl⟩ := h
    exact (integral_map m.aemeasurable hf.1).symm

structure _root_.FontaineMazurTheory.Depth.IsClosedIdeal (I : Set Λ) : Prop where
  closed : IsClosed I
  zero : 0 ∈ I
  sup : SupClosed I
  lower : IsLowerSet I

theorem _root_.FontaineMazurTheory.Bundle.Sub.isClosedIdeal_red_le {E : Bundle Λ} (S T : E.Sub) :
    Depth.IsClosedIdeal {δ | S.red δ ≤ T.red δ} :=
  ⟨isClosed_le (by fun_prop) (by fun_prop), by simp, fun _ h _ h' => Bundle.Sub.red_le_depth_sup h h',
    fun _ _ le h => Bundle.Sub.red_le_of_depth_le h le⟩

theorem _root_.FontaineMazurTheory.Bundle.Lat.isClosedIdeal_le_sup {E : Bundle Λ} {Y Z₀ : E.Lat} (h : Y ≤ Z₀) (Z : E.Lat) :
    Depth.IsClosedIdeal {δ : Λ | Y ≤ Z ⊔ (-δ +ᵥ Z₀)} :=
  ⟨isClosed_le (by fun_prop) (by fun_prop), by simpa using le_sup_of_le_right h,
    fun _ h _ h' => by rw [mem_setOf, neg_sup, Bundle.Lat.sup_inf_vadd]; exact le_inf h h',
    fun _ _ le h => le_trans h (sup_le_sup_left (Bundle.Lat.vadd_le_vadd (neg_le_neg le) le_rfl) _)⟩

theorem _root_.FontaineMazurTheory.isClosedIdeal_contact {E : Bundle Λ} (S T : E.Sub) :
    Depth.IsClosedIdeal {δ | contact (δ ⊔ 0) S T ≤ 0} := by
  refine ⟨isClosed_le (by fun_prop) (by fun_prop), by simp, fun δ h η h' => ?_,
    fun _ _ le h => le_trans (contact_mono le_sup_right (sup_le_sup_right le _) S T) h⟩
  refine le_trans (contact_mono le_sup_right ?_ S T)
    ((contact_add_le le_sup_right le_sup_right S T).trans (add_nonpos h h'))
  rw [sup_sup_distrib_right]
  exact sup_le (le_add_of_nonneg_right le_sup_right) (le_add_of_nonneg_left le_sup_right)

variable {I : Set Λ}

theorem mem_of_cover (hI : Depth.IsClosedIdeal I) [Countable ι] (hF : ∀ i, Integrable (F i) μ) (mem : ∀ i, c (F i) ∈ I)
    (hf : Integrable f μ) (cover : ∀ᵐ x ∂μ, ∀ a, 0 < a → a < f x → ∃ i, a ≤ F i x) : c f ∈ I := by
  have (s : Finset ι) : ∃ H, Integrable H μ ∧ c H ∈ I ∧ 0 ≤ H ∧ ∀ i ∈ s, F i ≤ H := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, integrable_zero .., by simpa using hI.zero, le_rfl, by simp⟩
    | cons i s _ ih =>
      obtain ⟨H, int, m, nonneg, le⟩ := ih
      exact ⟨F i ⊔ H, (hF i).sup int, c.map_sup (hF i) int ▸ hI.sup (mem i) m, le_sup_of_le_right nonneg,
        (Finset.forall_mem_cons ..).2 ⟨le_sup_left, fun j hj => le_sup_of_le_right (le j hj)⟩⟩
  choose H int m nonneg le using this
  refine hI.closed.mem_of_tendsto (b := atTop) (f := fun s => c (f ⊓ H s)) ?_
    (.of_forall fun s => hI.lower (c.mono (hf.inf (int s)) (int s) inf_le_right) (m s))
  refine c.tendsto_of_dominated (.of_forall fun s => (hf.inf (int s)).1) hf hf.abs
    (.of_forall fun s => .of_forall fun x => ?_) (cover.mono fun x h => tendsto_order.2 ⟨fun a lt => ?_,
      fun a lt => .of_forall fun s => inf_le_left.trans_lt lt⟩)
  · have : 0 ≤ H s x := nonneg s x
    simp only [Pi.inf_apply]; grind
  · rcases lt_or_ge a 0 with neg | ha
    · exact .of_forall fun s => lt_min lt (neg.trans_le (nonneg s x))
    obtain ⟨b, ab, bf⟩ := exists_between lt
    obtain ⟨i, hi⟩ := h b (ha.trans_lt ab) bf
    exact (eventually_ge_atTop {i}).mono fun s hs => lt_min lt (ab.trans_le (hi.trans (le s i (hs (by simp)) x)))

theorem mem_of_const (hI : Depth.IsClosedIdeal I) [Countable ι] {U : ι → Set X} (hU : ∀ i, MeasurableSet (U i))
    (hf : Integrable f μ) (cover : ∀ᵐ x ∂μ, 0 < f x → ∃ i, x ∈ U i)
    (mem : ∀ i, ∀ a > (0 : ℝ), ∀ A ⊆ U i, MeasurableSet A → μ A ≠ ⊤ → (∀ x ∈ A, a < f x) → c (A.indicator fun _ => a) ∈ I) :
    c f ∈ I := by
  choose A sub hA eq using fun q : {q : ℚ // (0 : ℝ) < q} =>
    (nullMeasurableSet_lt (aemeasurable_const (b := (q.1 : ℝ))) hf.aemeasurable).exists_measurable_subset_ae_eq
  have fin (i q) : μ (U i ∩ A q) ≠ ⊤ :=
    ((measure_mono (inter_subset_right.trans (sub q))).trans_lt (hf.measure_gt_lt_top q.2)).ne
  refine c.mem_of_cover hI (F := fun p : ι × _ => (U p.1 ∩ A p.2).indicator fun _ => (p.2.1 : ℝ))
    (fun p => (integrableOn_const (fin _ _)).integrable_indicator ((hU _).inter (hA _)))
    (fun p => mem p.1 _ p.2.2 _ inter_subset_left ((hU _).inter (hA _)) (fin _ _) fun x h => sub _ h.2) hf ?_
  filter_upwards [cover, ae_all_iff.2 fun q => (eq q).mem_iff] with x h e a pos lt
  obtain ⟨i, hi⟩ := h (pos.trans lt)
  obtain ⟨q, aq, qf⟩ := exists_rat_btwn lt
  exact ⟨(i, ⟨q, pos.trans aq⟩), by rw [indicator_of_mem (mem_inter hi ((e _).2 qf))]; exact aq.le⟩

theorem mem_of_local [TopologicalSpace X] [SecondCountableTopology X] (hI : Depth.IsClosedIdeal I) (hf : Integrable f μ)
    (h : ∀ x a, 0 < a → a < f x → ∃ g, Integrable g μ ∧ c g ∈ I ∧ ∀ᶠ y in 𝓝 x, a ≤ g y) : c f ∈ I := by
  choose! g int mem near using h
  choose t sub count cover using fun q : {q : ℚ // (0 : ℝ) < q} =>
    TopologicalSpace.countable_cover_nhdsWithin (s := {x | q.1 < f x}) (f := fun x => {y | q.1 ≤ g x q.1 y})
      fun x hx => nhdsWithin_le_nhds (near x _ q.2 hx)
  have := fun q => (count q).to_subtype
  refine c.mem_of_cover hI (F := fun p : Σ q, t q => g p.2 p.1.1) (fun p => int _ _ p.1.2 (sub _ p.2.2))
    (fun p => mem _ _ p.1.2 (sub _ p.2.2)) hf (.of_forall fun x a pos lt => ?_)
  obtain ⟨q, aq, qf⟩ := exists_rat_btwn lt
  obtain ⟨y, hy, le⟩ := mem_iUnion₂.1 (cover ⟨q, pos.trans aq⟩ qf)
  exact ⟨⟨_, y, hy⟩, aq.le.trans le⟩

end FontaineMazurTheory.Chart
