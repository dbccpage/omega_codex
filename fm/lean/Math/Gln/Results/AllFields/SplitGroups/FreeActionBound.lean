import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.HeckeNormCriterion

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace SectionsAndComplements.Close.SplitReductiveGroups
open MeasureTheory Filter Topology Set ArthurParameters.Spectrum.Induce
open scoped ENNReal NNReal Pointwise
variable {A H X : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A] [Group H] [MulAction H X] [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [MeasurableConstSMul H X] {π : A →* H} {m : Measure X} [SigmaFinite m] [SMulInvariantMeasure H X m]
  {J : Subgroup A}

namespace Free

theorem fibre (p : A ⧸ J) : ((↑) : A → A ⧸ J) ⁻¹' {p} = (p.out⁻¹ * ·) ⁻¹' (J : Set A) := by
  ext a
  rw [mem_preimage, mem_singleton_iff, mem_preimage, SetLike.mem_coe, ← QuotientGroup.eq, QuotientGroup.out_eq', eq_comm]

theorem isCompact_preimage (c : IsCompact (J : Set A)) {P : Set (A ⧸ J)} (p : P.Finite) : IsCompact (((↑) : A → A ⧸ J) ⁻¹' P) := by
  rw [← biUnion_preimage_singleton]
  exact p.isCompact_biUnion fun q _ => fibre q ▸ (Homeomorph.mulLeft q.out⁻¹).isCompact_preimage.2 c

theorem measure_preimage (ν : Measure A) [ν.IsMulLeftInvariant] (o : IsOpen (J : Set A)) {P : Set (A ⧸ J)} (p : P.Finite) :
    ν (((↑) : A → A ⧸ J) ⁻¹' P) = P.ncard * ν J := by
  lift P to Finset (A ⧸ J) using p
  rw [← sum_measure_preimage_singleton P fun q _ => fibre q ▸ measurable_const_mul _ o.measurableSet]
  simp only [fibre, measure_preimage_mul, Finset.sum_const, ncard_coe_finset, nsmul_eq_mul]

theorem exists_subgroup (c : IsCompact (J : Set A)) (o : IsOpen (J : Set A)) {P : Set (A ⧸ J)} (p : P.Finite) :
    ∃ L : Subgroup A, IsCompact (L : Set A) ∧ IsOpen (L : Set A) ∧ ∀ k ∈ L, ∀ q ∈ P, k • q = q := by
  have := QuotientGroup.discreteTopology o
  have o' : IsOpen ((J ⊓ ⨅ q ∈ P, MulAction.stabilizer A q : Subgroup A) : Set A) := by
    simp only [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact o.inter (p.isOpen_biInter fun q _ => (isOpen_discrete {q}).preimage (f := fun a : A => a • q) (by fun_prop))
  exact ⟨_, c.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ o') fun _ h => h.1, o', fun k h q mem =>
    Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 h.2 q) mem⟩

variable (cont : Continuous fun p : A × X => π p.1 • p.2)
include cont

theorem exists_open (free : ∀ a (x : X), π a • x = x → a = 1) (ne : m ≠ 0) {B : Set A} (c : IsCompact B) (one : 1 ∉ B) :
    ∃ V : Set X, IsOpen V ∧ m V ≠ 0 ∧ ∀ g ∈ B, ∀ ω ∈ V, π g • ω ∉ V := by
  by_contra! h
  refine ne (Measure.measure_univ_eq_zero.1 (measure_null_of_locally_null _ fun x _ => ?_))
  have : ∀ᶠ p : X × X in 𝓝 (x, x), ∀ g ∈ B, π g • p.1 ≠ p.2 := c.eventually_forall_of_forall_eventually fun g k =>
    (isOpen_ne_fun (f := fun z : (X × X) × A => π z.2 • z.1.1) (g := fun z => z.1.2)
      (cont.comp (continuous_snd.prodMk continuous_fst.fst)) continuous_fst.snd).mem_nhds fun e => one (free g x e ▸ k)
  obtain ⟨u, v, ou, xu, ov, xv, sub⟩ := mem_nhds_prod_iff'.1 this
  refine ⟨u ∩ v, mem_nhdsWithin_of_mem_nhds ((ou.inter ov).mem_nhds ⟨xu, xv⟩), by_contra fun z => ?_⟩
  obtain ⟨g, k, ω, a, b⟩ := h _ (ou.inter ov) z
  exact sub (mk_mem_prod a.1 b.2) g k rfl

variable (ν : Measure A) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] (c : IsCompact (J : Set A)) (o : IsOpen (J : Set A))
include c o

variable (m) in
include ν in
theorem exists_average : ∃ h : X → ℝ≥0∞, Measurable h ∧ (∀ ω, h ω ≠ 0) ∧ ∫⁻ ω, h ω ∂m ≠ ⊤ ∧ ∀ k ∈ J, ∀ ω, h (π k • ω) = h ω := by
  obtain ⟨f, pos, mf, fin⟩ := exists_pos_lintegral_lt_of_sigmaFinite m one_ne_zero
  have mF : Measurable fun p : A × X => (f (π p.1 • p.2) : ℝ≥0∞) := (mf.comp cont.measurable).coe_nnreal_ennreal
  refine ⟨fun ω => ∫⁻ k in J, f (π k • ω) ∂ν, mF.lintegral_prod_left', fun ω => ?_, ?_, fun k mem ω => ?_⟩
  · refine ((setLIntegral_pos_iff (mF.comp measurable_prodMk_right)).2 ?_).ne'
    exact (o.measure_pos ν ⟨1, one_mem J⟩).trans_le (measure_mono fun k mem => ⟨ENNReal.coe_ne_zero.2 (pos _).ne', mem⟩)
  · rw [← lintegral_lintegral_swap (f := fun (k : A) (ω : X) => (f (π k • ω) : ℝ≥0∞)) mF.aemeasurable]
    simp only [fun k => (measurePreserving_smul (π k) m).lintegral_comp mf.coe_nnreal_ennreal, setLIntegral_const]
    exact ENNReal.mul_ne_top fin.ne_top c.measure_ne_top
  · simp only [← lintegral_indicator o.measurableSet]
    refine Eq.trans (lintegral_congr fun a => ?_) (lintegral_mul_right_eq_self _ k)
    by_cases h : a ∈ J
    · rw [indicator_of_mem (show a ∈ (J : Set A) from h), indicator_of_mem (show a * k ∈ (J : Set A) from mul_mem h mem), map_mul, mul_smul]
    · rw [indicator_of_notMem (show a ∉ (J : Set A) from h),
        indicator_of_notMem (show a * k ∉ (J : Set A) from fun q => h ((mul_mem_cancel_right mem).1 q))]

include ν in
theorem exists_slice (free : ∀ a (x : X), π a • x = x → a = 1) (ne : m ≠ 0) {Z : Set A} (z : IsCompact Z) :
    ∃ W : Set X, MeasurableSet W ∧ m W ≠ 0 ∧ m W ≠ ⊤ ∧ (∀ k ∈ J, ∀ ω ∈ W, π k • ω ∈ W) ∧
      ∀ a ∈ Z, ∀ b ∈ Z, ∀ ω : X, π a • ω ∈ W → π b • ω ∈ W → a * b⁻¹ ∈ J := by
  obtain ⟨V, oV, pos, far⟩ := exists_open cont free ne (((c.mul (z.mul z.inv)).mul c).diff o) fun h => h.2 (one_mem J)
  obtain ⟨h, mh, h0, fin, inv⟩ := exists_average m cont ν c o
  let U := ⋃ k ∈ J, (π k • ·) ⁻¹' V
  have oU : IsOpen U := isOpen_biUnion fun k _ => oV.preimage (cont.comp (continuous_const.prodMk continuous_id))
  obtain ⟨N, p⟩ := exists_measure_pos_of_not_measure_iUnion_null (μ := m) (s := fun N : ℕ => U ∩ {ω | (N : ℝ≥0∞)⁻¹ ≤ h ω})
    fun e => pos <| measure_mono_null (fun ω mem => by
      obtain ⟨N, lt⟩ := ENNReal.exists_inv_nat_lt (h0 ω)
      exact mem_iUnion.2 ⟨N, mem_biUnion (one_mem J) (by simpa using mem), lt.le⟩) e
  refine ⟨_, oU.measurableSet.inter (measurableSet_le measurable_const mh), p.ne', ?_, fun k mem ω w => ⟨?_, ?_⟩, fun a ha b hb ω s t => ?_⟩
  · refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right)
    exact (ENNReal.lt_top_of_mul_ne_top_right (ne_top_of_le_ne_top fin (mul_meas_ge_le_lintegral mh _)) (by simp)).ne
  · obtain ⟨l, hl, q⟩ := mem_iUnion₂.1 w.1
    exact mem_biUnion (mul_mem hl (inv_mem mem)) (by simpa [mul_smul] using q)
  · exact w.2.trans_eq (inv k mem ω).symm
  obtain ⟨k, hk, s⟩ := mem_iUnion₂.1 s.1
  obtain ⟨l, hl, t⟩ := mem_iUnion₂.1 t.1
  by_contra no
  refine far (k * (a * b⁻¹) * l⁻¹) ⟨mul_mem_mul (mul_mem_mul hk (mul_mem_mul ha (inv_mem_inv.2 hb))) (inv_mem hl), fun q => no ?_⟩ _ t
    (by simpa [mul_smul] using s)
  exact (mul_mem_cancel_left hk).1 ((mul_mem_cancel_right (inv_mem hl)).1 q)

variable (m) in
theorem measure_sweep {W : Set X} (mW : MeasurableSet W) (inv : ∀ k ∈ J, ∀ ω ∈ W, π k • ω ∈ W) {Q : Set A} (mQ : MeasurableSet Q)
    (left : ∀ k ∈ J, ∀ a ∈ Q, k * a ∈ Q) (near : ∀ a ∈ Q, ∀ b ∈ Q, ∀ ω : X, π a • ω ∈ W → π b • ω ∈ W → a * b⁻¹ ∈ J) :
    MeasurableSet {ω : X | ∃ a ∈ Q, π a • ω ∈ W} ∧ ν J * m {ω : X | ∃ a ∈ Q, π a • ω ∈ W} = m W * ν Q := by
  let T : Set (A × X) := {p | p.1 ∈ Q ∧ π p.1 • p.2 ∈ W}
  have mT : MeasurableSet T := (measurable_fst mQ).inter (cont.measurable mW)
  have e : (fun ω => ν ((·, ω) ⁻¹' T)) = {ω : X | ∃ a ∈ Q, π a • ω ∈ W}.indicator fun _ => ν J := funext fun ω => by
    by_cases h : ω ∈ {ω : X | ∃ a ∈ Q, π a • ω ∈ W}
    · rw [indicator_of_mem h]
      obtain ⟨b, hb, w⟩ := h
      rw [← measure_preimage_mul_right ν b⁻¹ J]
      exact congrArg ν (Set.ext fun a => ⟨fun q => near a q.1 b hb ω q.2 w, fun q =>
        ⟨by simpa using left _ q b hb, by simpa [mul_smul] using inv _ q _ w⟩⟩)
    · rw [indicator_of_notMem h]
      exact measure_mono_null (fun a q => (h ⟨a, q⟩).elim) measure_empty
  have e' : (fun a => m (Prod.mk a ⁻¹' T)) = Q.indicator fun _ => m W := funext fun a => by
    by_cases h : a ∈ Q
    · rw [indicator_of_mem h, ← measure_preimage_smul m (π a) W]
      exact congrArg m (Set.ext fun ω => and_iff_right h)
    · rw [indicator_of_notMem h]
      exact measure_mono_null (fun ω q => (h q.1).elim) measure_empty
  have : NeZero (ν J) := ⟨o.measure_ne_zero ν ⟨1, one_mem J⟩⟩
  have mS : MeasurableSet {ω : X | ∃ a ∈ Q, π a • ω ∈ W} :=
    (measurable_indicator_const_iff (ν J)).1 (e ▸ measurable_measure_prodMk_right mT)
  refine ⟨mS, ?_⟩
  rw [← lintegral_indicator_const mS, ← lintegral_indicator_const mQ, ← e, ← e', ← Measure.prod_apply mT, Measure.prod_apply_symm mT]

end Free
open Free

theorem card_bound (compact : IsCompact (J : Set A)) (o : IsOpen (J : Set A)) (uni : ∀ a : A, Measure.modularCharacter a = 1)
    (cont : Continuous fun p : A × X => π p.1 • p.2) (free : ∀ a (x : X), π a • x = x → a = 1) (ne : m ≠ 0)
    {ℓ : (A → ℂ) → ℂ} (h : IsHecke J ℓ) {c : ℝ≥0} (le : NormLe J π m ℓ c) {P P' : Set (A ⧸ J)} (p : P.Finite) (p' : P'.Finite) {s : ℂ}
    (e : ∀ x : A, (x : A ⧸ J) ∈ P' → ℓ (fun y => P.indicator 1 ((x * y : A) : A ⧸ J)) = s) :
    ‖s‖ ^ 2 * P'.ncard ≤ c ^ 2 * P.ncard := by
  let ν : Measure A := .haar
  have : ν.IsMulRightInvariant := ⟨fun g => by
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul, show Measure.modularCharacterFun g = 1 from uni g, one_smul]⟩
  obtain ⟨I, _, z, y, sum⟩ := h.1
  obtain ⟨L, cL, oL, fix⟩ := exists_subgroup compact o (p.union p')
  have q := isCompact_preimage compact p
  have q' := isCompact_preimage compact p'
  obtain ⟨W, mW, w0, fin, inv, near⟩ := exists_slice cont ν cL oL free ne
    ((q.union q').union (isCompact_iUnion fun i => q.image (continuous_mul_const (y i)⁻¹)))
  have left {R : Set (A ⧸ J)} (sub : R ⊆ P ∪ P') : ∀ k ∈ L, ∀ a ∈ ((↑) : A → A ⧸ J) ⁻¹' R, k * a ∈ ((↑) : A → A ⧸ J) ⁻¹' R :=
    fun k mem a r => Set.mem_of_eq_of_mem (s := R) (fix k mem _ (sub r)) r
  obtain ⟨mS, eS⟩ := measure_sweep m cont ν cL oL mW inv q.measurableSet (left subset_union_left)
    fun a r b t => near a (.inl (.inl r)) b (.inl (.inl t))
  obtain ⟨mS', eS'⟩ := measure_sweep m cont ν cL oL mW inv q'.measurableSet (left subset_union_right)
    fun a r b t => near a (.inl (.inr r)) b (.inl (.inr t))
  set S := {ω : X | ∃ a ∈ ((↑) : A → A ⧸ J) ⁻¹' P, π a • ω ∈ W}
  set S' := {ω : X | ∃ a ∈ ((↑) : A → A ⧸ J) ⁻¹' P', π a • ω ∈ W}
  have move (k) (mem : k ∈ J) (ω : X) (r : π k • ω ∈ S) : ω ∈ S := let ⟨a, r, t⟩ := r
    ⟨a * k, Set.mem_of_eq_of_mem (s := P) (QuotientGroup.mk_mul_of_mem a mem) r, by rwa [map_mul, mul_smul]⟩
  have same {Y : Type} {R : Set Y} {u : Y} {ω : X} (i : ω ∈ S ↔ u ∈ R) : S.indicator (1 : X → ℂ) ω = R.indicator 1 u := by
    classical simp only [indicator_apply, i, Pi.one_apply]
  have bound := le (S.indicator 1) ⟨measurable_one.indicator mS, fun k mem ω =>
    same ⟨move k mem ω, fun r => move k⁻¹ (inv_mem mem) _ (by simpa using r)⟩⟩
  have value (ω) (r : ω ∈ S') : act π ℓ (S.indicator 1) ω = s := by
    obtain ⟨x, r, t⟩ := r
    rw [← e x r, act, sum, sum]
    refine Finset.sum_congr rfl fun i _ => congrArg (z i * ·) (same ⟨fun ⟨a, u, v⟩ => ?_, fun u => ⟨_, u, by simpa [mul_smul] using t⟩⟩)
    have := near x (.inl (.inr r)) (a * (y i)⁻¹) (.inr (mem_iUnion.2 ⟨i, a, u, rfl⟩)) ω t (by rwa [map_mul, mul_smul])
    have := left subset_union_left _ this a u
    rwa [show x * (a * (y i)⁻¹)⁻¹ * a = x * y i by group] at this
  have low : ‖s‖ₑ ^ 2 * m S' ≤ ∫⁻ ω, ‖act π ℓ (S.indicator 1) ω‖ₑ ^ 2 ∂m := by
    rw [← lintegral_indicator_const mS']
    exact lintegral_mono fun ω => indicator_apply_le' (fun r => by rw [value ω r]) fun _ => zero_le
  have high : ∫⁻ ω, ‖S.indicator (1 : X → ℂ) ω‖ₑ ^ 2 ∂m = m S := by
    rw [← lintegral_indicator_one mS]
    exact lintegral_congr fun ω => by by_cases r : ω ∈ S <;> simp [r]
  have key := mul_le_mul_right ((low.trans bound).trans_eq (congrArg _ high)) (ν L)
  rw [mul_left_comm, eS', mul_left_comm (ν L), eS, measure_preimage ν o p, measure_preimage ν o p', mul_left_comm, mul_left_comm _ (m W),
    ENNReal.mul_le_mul_iff_right w0 fin, ← mul_assoc, ← mul_assoc,
    ENNReal.mul_le_mul_iff_left (o.measure_ne_zero ν ⟨1, one_mem J⟩) compact.measure_ne_top, enorm_eq_nnnorm] at key
  exact_mod_cast key

end SectionsAndComplements.Close.SplitReductiveGroups
