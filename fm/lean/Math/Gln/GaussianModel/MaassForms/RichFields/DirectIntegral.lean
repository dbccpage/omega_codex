import Gln.GaussianModel.MaassForms.RichFields.Mixture

noncomputable section
open GaussianFoundations GaussianFoundations.Galois Lin.Sub MeasureTheory Filter Topology Set

namespace Maass

section Measurable
variable {α T : Type*} [Lattice α] [OrderBot α] [RankLattice α] [MeasurableSpace T] {A : T → α}

theorem stronglyMeasurable_of_chain (c : ∀ s t, A s ≤ A t ∨ A t ≤ A s) (m : Measurable fun t => rk (A t)) : StronglyMeasurable A := by
  have d s t : dist (A s) (A t) = dist (rk (A s)) (rk (A t)) := by
    obtain l | l := c s t
    · rw [dist_of_le l, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (rk_mono l))]
    · rw [dist_comm, dist_of_le l, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (rk_mono l))]
  have e := apply_rangeSplitting fun t => rk (A t)
  have i : Isometry fun r => A (rangeSplitting (fun t => rk (A t)) r) := .of_dist_eq fun r s => by rw [d, e, e]; rfl
  convert i.continuous.comp_stronglyMeasurable m.rangeFactorization.stronglyMeasurable using 1
  funext t
  rw [← dist_eq_zero, d, e]; exact dist_self _

theorem _root_.Continuous.stronglyMeasurable_of_separable [TopologicalSpace T] [OpensMeasurableSpace T] [TopologicalSpace.SeparableSpace T]
    (c : Continuous A) : StronglyMeasurable A := by
  borelize α
  exact stronglyMeasurable_iff_measurable_separable.2 ⟨c.measurable, TopologicalSpace.isSeparable_range c⟩

theorem _root_.Continuous.stronglyMeasurable_of_sigmaCompact [TopologicalSpace T] [OpensMeasurableSpace T] [SigmaCompactSpace T]
    (c : Continuous A) : StronglyMeasurable A := by
  borelize α
  obtain ⟨K, k, e⟩ := isSigmaCompact_range c
  exact stronglyMeasurable_iff_measurable_separable.2 ⟨c.measurable, e ▸ .iUnion fun n => (k n).isSeparable⟩

variable [TopologicalSpace T] [BorelSpace T] [LinearOrder T] [OrderClosedTopology T]

theorem _root_.Monotone.stronglyMeasurable (h : Monotone A) : StronglyMeasurable A :=
  stronglyMeasurable_of_chain (fun s t => (le_total s t).imp (h ·) (h ·)) (rk_strictMono.monotone.comp h).measurable

theorem _root_.Antitone.stronglyMeasurable (h : Antitone A) : StronglyMeasurable A :=
  stronglyMeasurable_of_chain (fun s t => (le_total t s).imp (h ·) (h ·)) (rk_strictMono.monotone.comp_antitone h).measurable

end Measurable

variable {L : Lin} [Tensor L] {ι : Type} [Finite ι] {T : Type*} [MeasurableSpace T] {A B : T → L.Sub ι} {X Y : L.Sub ι}

theorem exists_on_of_stronglyMeasurable (m : StronglyMeasurable A) : ∃ S : Set Site, S.Countable ∧ ∀ t, On S (A t) :=
  (exists_on_of_separable m.isSeparable_range).imp fun _ h => ⟨h.1, fun t => h.2 _ ⟨t, rfl⟩⟩

theorem integrable_excess₃ {μ : Measure T} [IsFiniteMeasure μ] (a : StronglyMeasurable A) (b : StronglyMeasurable B) :
    Integrable (fun t => exc (A t) (B t)) μ := (integrable_rk (a.sup b)).sub (integrable_rk b)

theorem Partition.In.mul_infDist_le {F : SubField L} {Q : Partition L Bool} (q : Q.In F.toClass) (x : F X) (y : Q.Off Y) :
    rk (Q true) * Metric.infDist Y {Z | F Z} ≤ dist (X ⊓ (Q true).pow ι) (Y ⊓ (Q true).pow ι) := by
  obtain ⟨S, R, s, r, d, o, o'⟩ := Indep.exists_countable (X := Y) (Y := .pi Q) (.symm ((Apart Y).pi fun a => (y a).symm))
  have o' a : On R (Q a) := map_pull_pi Q a ▸ (On R).map o'
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨Z, z, l⟩ := (Metric.infDist_lt_iff (x := Y) (s := {Z | F Z}) ⟨X, x⟩).1 (lt_add_of_pos_right _ e)
  obtain ⟨U, u, d', oz⟩ := exists_on_union S Z
  obtain ⟨g, f, n⟩ := exists_copy s u r d'
  have i : Q.Off (perm g Z) := Partition.In.off_of_disjoint o' (d.union_left n.symm) (On.copy oz f)
  have a := Metric.infDist_le_dist_of_mem (x := Y) (s := {Z | F Z})
    (F.sup (F.inf x (F.pow (q true))) (F.inf (F.perm_mem g z) (F.pow (q false))))
  have b := dist_sup_sup (Y ⊓ (Q true).pow ι) (Y ⊓ (Q false).pow ι) (X ⊓ (Q true).pow ι) (perm g Z ⊓ (Q false).pow ι)
  have c : dist Y (perm g Z) = dist Y Z := by rw [← (perm g).dist_eq Y Z, On.fixed o f]
  rw [dist_inf_pow (y _) (i _), c, dist_comm (Y ⊓ _),
    show Y ⊓ (Q true).pow ι ⊔ Y ⊓ (Q false).pow ι = Y by simpa [Partition.mix] using Q.mix_const y] at b
  have p : rk (Q false) = 1 - rk (Q true) := by linarith [Fintype.sum_bool fun a => rk (Q a), Q.sum_rk]
  have := mul_le_mul_of_nonneg_right l.le (rk_nonneg (Q false))
  rw [p] at this b
  nlinarith [rk_nonneg (Q true)]

end Maass

namespace GaussianFoundations.Galois.Label
open Maass
variable {L L' : Lin} [Tensor L] [Tensor L'] {ι κ : Type} [Finite ι] [Finite κ] {T U α β : Type*} [MeasurableSpace T] [MeasurableSpace U]
  [Fintype α] {S R : Set Site} {A B : T → L.Sub ι} {X Y : L.Sub ι} {u : Label L T} {C P : Class L} {c ε : ℝ}

def Off (u : Label L T) : Class L where
  Mem X := ∀ V, Indep X (u V)
  top _ := .top_left
  inf h h' V := (h V).inf_left (h' V)
  map h V := (Apart _).map (h V)
  comap h V := (Apart _).comap (h V)

theorem In.off (o : u.In (On S)) (h : On Sᶜ X) : u.Off X := fun V => (On.indep_compl (o V) h).symm
theorem In.off_compl (o : u.In (On Sᶜ)) (h : On S X) : u.Off X := fun V => On.indep_compl h (o V)
theorem In.off_of_disjoint (o : u.In (On R)) (d : Disjoint S R) (h : On S X) : u.Off X := fun V => On.indep h (o V) d
theorem off_partition (h : u.Off X) {f : T → α} {m} : (u.partition f m).Off X := fun _ => h _
protected theorem In.partition (h : u.In P) {f : T → α} {m} : (u.partition f m).In P := fun _ => h _

theorem hasIntegral_of_off (m : StronglyMeasurable A) (o : ∀ t, u.Off (A t)) : u.HasIntegral A (u.integral A) := ⟨⟨m, o⟩, rfl⟩
theorem HasIntegral.off (h : u.HasIntegral A X) (t) : u.Off (A t) := h.apart t

def value (u : Label L T) (ξ : PPoint C P L') (h : u.In C) : Label L' T :=
  ⟨fun V => ξ (u V), u.law, u.prob, fun a b => by rw [u.union a b, ξ.map_sup (h _) (h _)], fun a => by rw [ξ.rk_const (h _), u.rk_eq a],
    fun a => by simp [u.junk a]⟩

@[simp] theorem value_apply (ξ : PPoint C P L') (h : u.In C) (V) : u.value ξ h V = ξ (u V) := rfl
@[simp] theorem law_value (ξ : PPoint C P L') (h : u.In C) : (u.value ξ h).law = u.law := rfl

theorem law_eq_of_rk_eq {v : Label L' T} (h : ∀ V, rk (v V) = rk (u V)) : v.law = u.law :=
  Measure.ext fun V m => (measureReal_eq_measureReal_iff).1 (by rw [← u.rk_eq m, ← v.rk_eq m, h])

variable [Complete L] [Complete L']

theorem hasIntegral_mix (f : T → α) (m) {X : α → L.Sub ι} (x : ∀ a, u.Off (X a)) :
    u.HasIntegral (fun t => X (f t)) ((u.partition f m).mix X) := by
  let s : SimpleFunc T α := ⟨f, m, toFinite _⟩
  convert! hasIntegral_sum (u := u) (C := s.map X) fun _ => x _
  rw [sum_map _ _ _ fun _ => inv_of_indep (x _)]
  refine le_antisymm (Finset.sup_le fun a _ => ?_) (Finset.sup_mono (Finset.subset_univ _))
  by_cases h : a ∈ s.range
  · exact Finset.le_sup_of_le h le_rfl
  · simp [show f ⁻¹' {a} = ∅ from (s.preimage_eq_empty_iff a).2 h]

namespace HasIntegral

protected theorem reindex (h : u.HasIntegral A X) (e : ι ≃ κ) : u.HasIntegral (fun t => (A t).reindex e) (X.reindex e) := h.comap _
protected theorem relPreimage {R : T → L.Sub (κ ⊕ ι)} {Z} (k : u.HasIntegral R Z) (h : u.HasIntegral A X) :
    u.HasIntegral (fun t => (R t).relPreimage (A t)) (Z.relPreimage X) := ((h.comap _).inf k).map _
protected theorem pack {Ψ : L.Sub (ι ⊕ κ)} (h : u.HasIntegral A X) (o : u.Off Ψ) : u.HasIntegral (fun t => pack Ψ (A t)) (pack Ψ X) :=
  ((hasIntegral_const o).inf (h.comap _)).map _

protected theorem finsetSup {s : Finset β} {A : T → β → L.Sub ι} {X : β → L.Sub ι} (h : ∀ a ∈ s, u.HasIntegral (A · a) (X a)) :
    u.HasIntegral (fun t => s.sup (A t)) (s.sup X) := by
  induction s using Finset.cons_induction with
  | empty => exact .bot
  | cons a s _ k => simpa only [Finset.sup_cons] using (h a (by simp)).sup (k fun a m => h a (by simp [m]))

theorem rk_inf (h : u.HasIntegral A X) (o : u.Off Y) : rk (X ⊓ Y) = ∫ t, rk (A t ⊓ Y) ∂u.law := (h.inf (hasIntegral_const o)).rk_eq
theorem exc_left_eq_integral (h : u.HasIntegral A X) (o : u.Off Y) : exc X Y = ∫ t, exc (A t) Y ∂u.law := h.exc_eq_integral (hasIntegral_const o)
theorem exc_right_eq_integral (h : u.HasIntegral A X) (o : u.Off Y) : exc Y X = ∫ t, exc Y (A t) ∂u.law := (hasIntegral_const o).exc_eq_integral h
theorem dist_left (h : u.HasIntegral A X) (o : u.Off Y) : dist X Y = ∫ t, dist (A t) Y ∂u.law := h.dist_eq (hasIntegral_const o)

theorem rk_eq_const (h : u.HasIntegral A X) (e : ∀ t, rk (A t) = c) : rk X = c := by simp [h.rk_eq, e]

theorem exc_le_of_ae_le (h : u.HasIntegral A X) (k : u.HasIntegral B Y) (l : ∀ᵐ t ∂u.law, exc (A t) (B t) ≤ c) : exc X Y ≤ c := by
  simpa [h.exc_eq_integral k] using integral_mono_ae (integrable_excess₃ h.measurable k.measurable) (integrable_const c) l

theorem dist_le (h : u.HasIntegral A X) (k : u.HasIntegral B Y) (l : ∀ᵐ t ∂u.law, dist (A t) (B t) ≤ c) : dist X Y ≤ c := by
  simpa [h.dist_eq k] using integral_mono_ae (integrable_dist h.measurable k.measurable) (integrable_const c) l

theorem le_iff (h : u.HasIntegral A X) (k : u.HasIntegral B Y) : X ≤ Y ↔ ∀ᵐ t ∂u.law, A t ≤ B t := by
  rw [← excess_eq_zero₂, h.exc_eq_integral k, integral_eq_zero_iff_of_nonneg (fun _ => exc_nonneg ..) (integrable_excess₃ h.measurable k.measurable)]
  simp [EventuallyEq]

theorem eq_iff (h : u.HasIntegral A X) (k : u.HasIntegral B Y) : X = Y ↔ ∀ᵐ t ∂u.law, A t = B t := by
  simp only [le_antisymm_iff, h.le_iff k, k.le_iff h, eventually_and]

protected theorem continuous [TopologicalSpace β] [SequentialSpace β] {A : β → T → L.Sub ι} {X : β → L.Sub ι}
    (h : ∀ b, u.HasIntegral (A b) (X b)) (c : ∀ t, Continuous (A · t)) : Continuous X :=
  SeqContinuous.continuous fun _ b l => (h b).tendsto (fun _ => h _) fun t => ((c t).tendsto b).comp l

theorem exists_mix (h : u.HasIntegral A X) (e : 0 < ε) : ∃ (n : ℕ) (f : T → Fin n) (m : ∀ a, MeasurableSet (f ⁻¹' {a})) (s : Fin n → T),
    ∫ t, dist (A t) (A (s (f t))) ∂u.law < ε ∧ dist X ((u.partition f m).mix fun a => A (s a)) < ε := by
  obtain ⟨C, c, -, x, r⟩ := h.exists_seq
  obtain ⟨n, l⟩ := (Metric.tendsto_nhds.1 x ε e).exists
  rw [dist_comm, h.dist_eq (hasIntegral_sum (c n))] at l
  choose s e using fun Z : (C n).range => (SimpleFunc.forall_mem_range (p := fun Z => ∃ s, A s = Z)).2 (r n) _ Z.2
  let q := (C n).range.equivFin
  let f t := q ⟨C n t, (C n).mem_range_self t⟩
  have m a : MeasurableSet (f ⁻¹' {a}) := by
    convert (C n).measurableSet_fiber (q.symm a) using 1
    ext t; simp only [mem_preimage, mem_singleton_iff, f, ← q.eq_symm_apply, Subtype.ext_iff]
  refine ⟨_, f, m, fun a => s (q.symm a), ?_⟩
  rw [h.dist_eq (hasIntegral_mix f m fun _ => h.off _)]
  simpa only [and_self, f, Equiv.symm_apply_apply, e] using l

theorem of_mix (h : u.HasIntegral A X) {v : Label L' T} {φ : L.Sub ι → L'.Sub ι} (l : LipschitzOnWith 1 φ {X | P X}) (p : u.In P)
    (a : ∀ t, P (A t)) (x : P X) (e : v.law = u.law) (o : ∀ t, v.Off (φ (A t)))
    (k : ∀ n (f : T → Fin n) m (s : Fin n → T), φ ((u.partition f m).mix fun a => A (s a)) = (v.partition f m).mix fun a => φ (A (s a))) :
    v.HasIntegral (fun t => φ (A t)) (φ X) := by
  have d {X Y} (x : P X) (y : P Y) : dist (φ X) (φ Y) ≤ dist X Y := by simpa using l.dist_le_mul X x Y y
  have m : StronglyMeasurable fun t => (⟨A t, a t⟩ : {X : L.Sub ι | P X}) :=
    (Embedding.comp_stronglyMeasurable_iff IsEmbedding.subtypeVal).1 h.measurable
  have i := hasIntegral_of_off (A := fun t => φ (A t)) (l.to_restrict.continuous.comp_stronglyMeasurable m) o
  refine ⟨i.1, eq_of_forall_dist_le fun ε e0 => ?_⟩
  obtain ⟨n, f, m, s, l₁, l₂⟩ := h.exists_mix (half_pos e0)
  have e₁ := i.dist_eq (hasIntegral_mix f m fun a => o (s a))
  rw [← k, e] at e₁
  have e₂ : ∫ t, dist (φ (A t)) (φ (A (s (f t)))) ∂u.law ≤ _ := integral_mono_of_nonneg (.of_forall fun _ => dist_nonneg)
    (integrable_dist h.measurable (hasIntegral_mix f m fun a => h.off (s a)).measurable) (.of_forall fun _ => d (a _) (a _))
  refine (dist_triangle_right _ _ (φ ((u.partition f m).mix fun a => A (s a)))).trans ?_
  linarith [d x ((p.partition (m := m)).mix fun b => a (s b))]

theorem value' (h : u.HasIntegral A X) (ξ : PPoint C P L') {v : Label L' T} (c : P.Closed) (p : u.In P) (e : ∀ V, ξ (u V) = v V)
    (a : ∀ t, P (A t)) : v.HasIntegral (fun t => ξ (A t)) (ξ X) :=
  h.of_mix ξ.lipschitzOn p a (h.mem c p a) (law_eq_of_rk_eq fun V => e V ▸ ξ.rk_eq (p V)) (fun t V => e V ▸ ξ.indep (a t) (p V) (h.apart t V))
    fun _ _ _ _ => ξ.map_mix' p.partition (fun _ => e _) (fun _ => a _) fun _ => off_partition (h.off _)

protected theorem value (h : u.HasIntegral A X) (ξ : PPoint C P L') (c : P.Closed) (p : u.In C) (a : ∀ t, P (A t)) :
    (u.value ξ p).HasIntegral (fun t => ξ (A t)) (ξ X) := h.value' ξ c (p.mono ξ.le) (fun _ => rfl) a

protected theorem point (h : u.HasIntegral A X) (ξ : Point L L') {v : Label L' T} (e : ∀ V, ξ (u V) = v V) :
    v.HasIntegral (fun t => ξ (A t)) (ξ X) :=
  h.of_mix (P := ⊤) (φ := (ξ ·)) (.mk_one fun _ _ _ _ => ξ.dist_le ..) (fun _ => trivial) (fun _ => trivial) trivial
    (law_eq_of_rk_eq fun V => e V ▸ ξ.rk_eq _) (fun t V => e V ▸ (h.apart t V).imp fun _ => .imp ξ.on ξ.on)
    fun _ _ _ _ => ξ.map_mix (fun _ => e _) fun _ => off_partition (h.off _)

theorem fubini {v : Label L U} {i} {A : T × U → L.Sub ι} (h : (u.prod v i).HasIntegral A X) (o : u.In (On S)) (o' : v.In (On Sᶜ))
    (a : ∀ p, On Sᶜ (A p)) (a' : ∀ p, v.Off (A p)) : u.HasIntegral (fun t => v.integral fun s => A (t, s)) X := by
  classical
  obtain ⟨C, -, l, x, r⟩ := h.exists_seq
  have r n : ∀ Z ∈ (C n).range, On Sᶜ Z ∧ v.Off Z := SimpleFunc.forall_mem_range.2 fun p => let ⟨s, e⟩ := r n p; e ▸ ⟨a s, a' s⟩
  have k t := hasIntegral_of_off (u := v) (A := fun s => A (t, s)) (h.measurable.comp_measurable measurable_prodMk_left) fun _ => a' _
  let Y n t := (C n).range.sup fun Z => Z ⊓ (v (Prod.mk t ⁻¹' C n ⁻¹' {Z})).pow ι
  have outer n : u.HasIntegral (Y n) ((u.prod v i).sum (C n)) :=
    .finsetSup fun Z m => (hasIntegral_on o (r n Z m).1).inf (u.hasIntegral_prod v i ((C n).measurableSet_fiber Z)).pow
  have inner n t : v.HasIntegral (fun s => C n (t, s)) (Y n t) := by
    refine .congr (.finsetSup (A := fun s Z => Z ⊓ if s ∈ Prod.mk t ⁻¹' C n ⁻¹' {Z} then ⊤ else ⊥) fun Z m =>
      (hasIntegral_const (r n Z m).2).inf (v.hasIntegral_event (measurable_prodMk_left ((C n).measurableSet_fiber Z)))) fun s => ?_
    exact le_antisymm (Finset.sup_le fun Z _ => by split_ifs with e; exacts [inf_le_left.trans (ge_of_eq e), by simp])
      (Finset.le_sup_of_le ((C n).mem_range_self (t, s)) (by simp))
  have l t := (k t).tendsto (inner · t) fun _ => l _
  have j := hasIntegral (stronglyMeasurable_of_tendsto _ (fun n => (outer n).measurable) (tendsto_pi_nhds.2 l)) o
    fun t => (k t).mem (On.closed _) o' fun _ => a _
  exact ⟨j.1, tendsto_nhds_unique (j.tendsto outer l) x⟩

theorem mem_of_ae (h : u.HasIntegral A X) (c : P.Closed) (p : u.In P) (a : ∀ᵐ t ∂u.law, P (A t)) : P X := by
  classical
  borelize (L.Sub ι)
  have k := hasIntegral_of_off (u := u) (A := fun t => if P (A t) then A t else ⊥)
    (.ite (h.measurable.measurable (c ι).measurableSet) h.measurable stronglyMeasurable_const) fun t => by split_ifs; exacts [h.off t, Class.bot _]
  rw [(h.eq_iff k).2 (a.mono fun t a => by simp [a])]
  exact k.mem c p fun t => by split_ifs with a; exacts [a, P.bot]

theorem mem_iff {F : SubField L} (h : u.HasIntegral A X) (p : u.In F.toClass) : F X ↔ ∀ᵐ t ∂u.law, F (A t) := by
  classical
  refine ⟨fun x => ?_, h.mem_of_ae F.closed p⟩
  have key s (n : ¬F (A s)) : ∃ ε > 0, u.law {t | dist (A t) (A s) < ε} = 0 := by
    obtain ⟨ε, e0, e⟩ := exists_between (((F.closed ι).notMem_iff_infDist_pos ⟨X, x⟩).1 n)
    have m : MeasurableSet {t | dist (A t) (A s) < ε} := measurableSet_lt (h.measurable.dist stronglyMeasurable_const).measurable measurable_const
    have r : (fun t => decide (dist (A t) (A s) < ε)) ⁻¹' {true} = {t | dist (A t) (A s) < ε} := by ext; simp
    have l := (p.partition (m := fun a => measurable_to_bool (r ▸ m) (measurableSet_singleton a))).mul_infDist_le x (off_partition (h.off s))
    rw [partition_apply, r, u.rk_eq m, h.dist_inf_event (hasIntegral_const (h.off s)) m] at l
    have := l.trans (setIntegral_mono_on (integrable_dist h.measurable stronglyMeasurable_const) (integrable_const ε) m fun _ l => l.out.le)
    rw [setIntegral_const, smul_eq_mul] at this
    exact ⟨ε, e0, (measureReal_eq_zero_iff).1 (le_antisymm (by nlinarith) measureReal_nonneg)⟩
  choose! ε e0 e using key
  have := h.measurable.isSeparable_range.secondCountableTopology
  obtain ⟨I, c, i⟩ := TopologicalSpace.isOpen_iUnion_countable (fun s : {s // ¬F (A s)} => Metric.ball (⟨A s, s, rfl⟩ : range A) (ε s))
    fun _ => Metric.isOpen_ball
  refine measure_mono_null (fun t n => ?_) ((measure_biUnion_null_iff c).2 fun s _ => e s s.2)
  obtain ⟨s, m, l⟩ := mem_iUnion₂.1 (i.ge (mem_iUnion.2 ⟨⟨t, n⟩, Metric.mem_ball_self (e0 t n)⟩))
  exact mem_iUnion₂.2 ⟨s, m, l⟩

theorem mem_iff_of_continuous [TopologicalSpace T] {F : SubField L} (h : u.HasIntegral A X) (p : u.In F.toClass) (c : Continuous A)
    (o : u.law.IsOpenPosMeasure) : F X ↔ ∀ t, F (A t) :=
  ⟨fun x t => ((F.closed ι).preimage c).closure_subset (Measure.dense_of_ae ((h.mem_iff p).1 x) t), h.mem F.closed p⟩

end HasIntegral
end GaussianFoundations.Galois.Label
