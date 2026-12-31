import Gln.GaussianModel.RankTwo.Foundations.TypicalSequences.Defs

namespace RankTwoForms
open GaussianFoundations Filter MeasureTheory Topology
open scoped ENNReal

theorem eventually_forall_pos {α : Type*} {F : Filter α} [CountableInterFilter F] {p : ℝ → α → Prop} (h : ∀ ε > 0, ∀ᶠ x in F, p ε x)
    (mono : ∀ ε δ x, 0 < ε → ε ≤ δ → p ε x → p δ x) : ∀ᶠ x in F, ∀ ε > 0, p ε x := by
  filter_upwards [eventually_countable_forall.2 fun n : ℕ => h (1 / (n + 1)) (by positivity)] with x h ε e
  obtain ⟨n, k⟩ := exists_nat_one_div_lt e
  exact mono _ _ _ (by positivity) k.le (h n)

theorem eventually_tendsto_iff {α β I : Type*} {F : Filter α} [CountableInterFilter F] {l : Filter I} {G : Filter β} [G.IsCountablyGenerated]
    {f : α → I → β} : (∀ᶠ x in F, Tendsto (f x) l G) ↔ ∀ s ∈ G, ∀ᶠ x in F, ∀ᶠ i in l, f x i ∈ s := by
  obtain ⟨b, B⟩ := G.exists_antitone_basis
  exact ⟨fun h s m => h.mono fun _ t => t m, fun h => (eventually_countable_forall.2 fun n => h _ (B.mem n)).mono
    fun _ h => B.1.tendsto_right_iff.2 fun n _ => h n⟩

theorem tendsto_zero_iff_le {I : Type*} {l : Filter I} {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : Tendsto f l (𝓝 0) ↔ ∀ ε > 0, ∀ᶠ i in l, f i ≤ ε := by
  simp [Metric.nhds_basis_closedBall.tendsto_right_iff, abs_of_nonneg (h _)]

variable {I C α : Type*} {P : I → Type*} [∀ i, MeasurableSpace (P i)] {l : Filter I} {𝒰 : Ultrafilter I} {μ : ∀ i, Measure (P i)}
  {q : (∀ i, P i) → Prop} {p : ∀ i, P i → Prop} {c : ℝ}

theorem typical_of_tendsto (h : Tendsto (fun i => μ i {z | ¬p i z}) l (𝓝 0)) : ∀ᶠ x in typical l μ, ∀ᶠ i in l, p i (x i) :=
  fun _ e => ⟨_, h.eventually_le_const e, by simp⟩

theorem typical_of_ae (h : ∀ᶠ i in l, ∀ᵐ z ∂μ i, p i z) : ∀ᶠ x in typical l μ, ∀ᶠ i in l, p i (x i) :=
  typical_of_tendsto (EventuallyEq.tendsto h)

instance [Unbounded l] : CountableInterFilter (typical l μ) where
  countable_sInter_mem S c h ε e := by
    rcases S.eq_empty_or_nonempty with rfl | n
    · exact ⟨fun _ => ∅, by simp⟩
    obtain ⟨s, rfl⟩ := c.exists_eq_range n
    obtain ⟨δ, d, sum⟩ := ENNReal.exists_pos_sum_of_countable' e.ne' ℕ
    choose B b h using fun n => h _ ⟨n, rfl⟩ _ (d n)
    obtain ⟨k, t, b⟩ := exists_slow b
    refine ⟨fun i => ⋃ n ∈ Finset.Iic (k i), B n i, b.mono fun i b => ?_, ?_⟩
    · exact (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun n m => b n (by simpa using m)).trans ((ENNReal.sum_le_tsum _).trans sum.le))
    · rintro x m _ ⟨n, rfl⟩
      refine h n x ?_
      filter_upwards [m, t.eventually_ge_atTop n] with i m k b using m (Set.mem_biUnion (Finset.mem_Iic.2 k) b)

variable [∀ i, IsProbabilityMeasure (μ i)]

theorem typical_iff_real : (∀ᶠ x in typical l μ, q x) ↔
    ∀ ε > (0 : ℝ), ∃ B : ∀ i, Set (P i), (∀ᶠ i in l, (μ i).real (B i) ≤ ε) ∧ ∀ x, (∀ᶠ i in l, x i ∉ B i) → q x := by
  refine ⟨fun h ε e => (h _ (ENNReal.ofReal_pos.2 e)).imp fun _ h => ⟨h.1.mono fun _ => ENNReal.toReal_le_of_le_ofReal e.le, h.2⟩, fun h ε e => ?_⟩
  obtain ⟨r, n, a, b⟩ := ENNReal.lt_iff_exists_real_btwn.1 e
  exact (h r (ENNReal.ofReal_pos.1 a)).imp fun _ h =>
    ⟨h.1.mono fun _ h => ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) n).2 h).trans b.le, h.2⟩

theorem typical_of_small (h : ∀ ε > (0 : ℝ), ∃ p : ∀ i, P i → Prop, (∀ᶠ i in l, (μ i).real {z | ¬p i z} ≤ ε) ∧
    ∀ᶠ x in typical l μ, (∀ᶠ i in l, p i (x i)) → q x) : ∀ᶠ x in typical l μ, q x := by
  refine typical_iff_real.2 fun ε e => ?_
  obtain ⟨p, a, h⟩ := h _ (half_pos e)
  obtain ⟨B, b, h⟩ := typical_iff_real.1 h _ (half_pos e)
  refine ⟨fun i => {z | ¬p i z} ∪ B i, ?_, fun x m => h x (m.mono fun _ n b => n (.inr b)) (m.mono fun _ n => not_not.1 fun b => n (.inl b))⟩
  filter_upwards [a, b] with i a b using (measureReal_union_le _ _).trans (by linarith)

theorem frequently_typical_forall [Unbounded l] [Countable C] {p : C → ∀ i, P i → Prop} (pos : 0 < c)
    (h : ∀ s : Finset C, ∀ᶠ i in l, c ≤ (μ i).real {z | ∀ m ∈ s, p m i z}) : ∃ᶠ x in typical l μ, ∀ m, ∀ᶠ i in l, p m i (x i) := fun k => by
  obtain ⟨B, b, k⟩ := typical_iff_real.1 k _ (half_pos pos)
  have _ i := nonempty_of_isProbabilityMeasure (μ i)
  obtain ⟨x, h⟩ := exists_diagonal (l := l) (p := fun (m : Option C) i z => m.elim (z ∉ B i) (p · i z)) fun s => by
    filter_upwards [b, h s.eraseNone] with i b h
    obtain ⟨z, a, n⟩ := Set.not_subset.1 fun le => (half_lt_self pos).not_ge (h.trans ((measureReal_mono le).trans b))
    exact ⟨z, fun | none, _ => n | some m, k => a m (by simpa)⟩
  exact k x (h none) fun m => h (some m)

theorem frequently_typical (pos : 0 < c) (h : ∀ᶠ i in l, c ≤ (μ i).real {z | p i z}) : ∃ᶠ x in typical l μ, ∀ᶠ i in l, p i (x i) := fun k => by
  obtain ⟨B, b, k⟩ := typical_iff_real.1 k _ (half_pos pos)
  have _ i := nonempty_of_isProbabilityMeasure (μ i)
  obtain ⟨x, h⟩ := skolem.1 <| (b.and h).mono fun i ⟨b, h⟩ =>
    Set.not_subset.1 fun le => (half_lt_self pos).not_ge (h.trans ((measureReal_mono le).trans b))
  exact k x (h.mono fun _ => And.right) (h.mono fun _ => And.left)

instance : (typical l μ).NeBot :=
  (frequently_true_iff_neBot _).1 ((frequently_typical (p := fun _ _ => True) one_pos (by simp)).mono fun _ _ => trivial)

theorem typical_eventually_iff : (∀ᶠ x in typical l μ, ∀ᶠ i in l, p i (x i)) ↔ ∀ ε > 0, ∀ᶠ i in l, (μ i).real {z | ¬p i z} ≤ ε := by
  refine ⟨fun h ε e => ?_, fun h => typical_of_small fun ε e => ⟨p, h ε e, by simp⟩⟩
  obtain ⟨B, b, h⟩ := typical_iff_real.1 h (min ε (1 / 2)) (by positivity)
  have _ i := nonempty_of_isProbabilityMeasure (μ i)
  obtain ⟨x, k⟩ := (skolem (P := fun i z => z ∉ B i ∧ (p i z → {z | ¬p i z} ⊆ B i))).1 <| b.mono fun i b => by
    by_cases s : {z | ¬p i z} ⊆ B i
    · exact ((Set.ne_univ_iff_exists_notMem (B i)).1 fun e => by norm_num [e] at b).imp fun _ n => ⟨n, fun _ => s⟩
    · exact (Set.not_subset.1 s).imp fun _ h => ⟨h.2, fun k => (h.1 k).elim⟩
  filter_upwards [h x (k.mono fun _ => And.left), k, b] with i h k b using (measureReal_mono (k.2 h)).trans (b.trans (min_le_left ..))

theorem typical_iff_tendsto_real : (∀ᶠ x in typical l μ, ∀ᶠ i in l, p i (x i)) ↔ Tendsto (fun i => (μ i).real {z | ¬p i z}) l (𝓝 0) :=
  typical_eventually_iff.trans (tendsto_zero_iff_le fun _ => measureReal_nonneg).symm

theorem typical_iff_tendsto : (∀ᶠ x in typical l μ, ∀ᶠ i in l, p i (x i)) ↔ Tendsto (fun i => μ i {z | ¬p i z}) l (𝓝 0) :=
  typical_iff_tendsto_real.trans (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) ENNReal.zero_ne_top)

theorem frequently_typical_iff : (∃ᶠ x in typical 𝒰 μ, ∀ᶠ i in 𝒰, p i (x i)) ↔ ∃ c > 0, ∀ᶠ i in 𝒰, c ≤ (μ i).real {z | p i z} := by
  refine ⟨fun h => ?_, fun ⟨c, p, h⟩ => frequently_typical p h⟩
  by_contra! k
  refine h (((typical_eventually_iff (p := fun i z => ¬p i z)).2 fun ε e => ?_).mono fun _ => Ultrafilter.eventually_not.1)
  exact (k ε e).mono fun _ h => by simpa using h.le

section Limits
variable [Unbounded l]

theorem typical_tendsto_iff {G : Filter α} [G.IsCountablyGenerated] {f : ∀ i, P i → α} :
    (∀ᶠ x in typical l μ, Tendsto (fun i => f i (x i)) l G) ↔ ∀ s ∈ G, ∀ ε > 0, ∀ᶠ i in l, (μ i).real {z | f i z ∉ s} ≤ ε :=
  eventually_tendsto_iff.trans (forall₂_congr fun s _ => typical_eventually_iff (p := fun i z => f i z ∈ s))

theorem typical_forall_pos_iff {p : ℝ → ∀ i, P i → Prop} (mono : ∀ ε δ i z, 0 < ε → ε ≤ δ → p ε i z → p δ i z) :
    (∀ᶠ x in typical l μ, ∀ ε > 0, ∀ᶠ i in l, p ε i (x i)) ↔ ∀ ε > 0, ∀ᶠ i in l, (μ i).real {z | ¬p ε i z} ≤ ε := by
  refine ⟨fun h ε e => typical_eventually_iff.1 (h.mono fun _ h => h ε e) ε e, fun h => ?_⟩
  refine eventually_forall_pos (fun ε e => typical_eventually_iff.2 fun δ d => ?_) fun ε δ x a b h => h.mono fun _ => mono _ _ _ _ a b
  filter_upwards [h _ (lt_min e d)] with i h
  exact le_trans (measureReal_mono fun z => mt (mono _ _ i z (lt_min e d) (min_le_left ..))) (h.trans (min_le_right ..))

theorem typical_tendsto_nhds_iff [PseudoMetricSpace α] {f : ∀ i, P i → α} {a : α} :
    (∀ᶠ x in typical l μ, Tendsto (fun i => f i (x i)) l (𝓝 a)) ↔ ∀ ε > 0, ∀ᶠ i in l, (μ i).real {z | ε < dist (f i z) a} ≤ ε := by
  simpa [Metric.nhds_basis_closedBall.tendsto_right_iff] using
    typical_forall_pos_iff (l := l) (μ := μ) (p := fun ε i z => dist (f i z) a ≤ ε) fun _ _ _ _ _ a b => b.trans a

theorem typical_tendsto_atTop_iff {f : ∀ i, P i → ℝ} :
    (∀ᶠ x in typical l μ, Tendsto (fun i => f i (x i)) l atTop) ↔ ∀ M, ∀ ε > 0, ∀ᶠ i in l, (μ i).real {z | f i z < M} ≤ ε := by
  refine typical_tendsto_iff.trans ⟨fun h M => by simpa using h _ (Ici_mem_atTop M), fun h s m ε e => ?_⟩
  obtain ⟨M, m⟩ := mem_atTop_sets.1 m
  exact (h M ε e).mono fun i => le_trans (measureReal_mono fun z n => not_le.1 (mt (m _) n))

theorem exists_uniform_of_typical [Countable C] {p : C → ∀ i, P i → Prop} (h : ∀ m, ∀ᶠ x in typical l μ, ∀ᶠ i in l, p m i (x i)) :
    ∃ S : ∀ i, Set (P i), (∀ i, MeasurableSet (S i)) ∧ Tendsto (fun i => (μ i).real (S i)ᶜ) l (𝓝 0) ∧ ∀ m, ∀ᶠ i in l, ∀ z ∈ S i, p m i z := by
  obtain ⟨B, h⟩ := exists_diagonal (l := l) (A := fun i => Set (P i))
    (p := fun (m : C ⊕ ℕ) i B => m.elim (fun m => ∀ z ∉ B, p m i z) fun n => (μ i).real B ≤ 1 / (n + 1)) fun s => by
    have k := (typical_eventually_iff (p := fun i z => ∀ m ∈ s.toLeft, p m i z)).1
      ((eventually_countable_forall.2 h).mono fun x h => (eventually_all_finset _).2 fun m _ => h m)
    filter_upwards [(eventually_all_finset s.toRight).2 fun n _ => k (1 / (n + 1)) (by positivity)] with i k
    exact ⟨{z | ¬∀ m ∈ s.toLeft, p m i z}, fun | .inl m, a => fun z n => not_not.1 n m (by simpa) | .inr n, a => k n (by simpa)⟩
  refine ⟨fun i => (toMeasurable (μ i) (B i))ᶜ, fun _ => (measurableSet_toMeasurable ..).compl, ?_,
    fun m => (h (.inl m)).mono fun i h z n => h z fun b => n (subset_toMeasurable _ _ b)⟩
  refine (tendsto_zero_iff_le fun _ => measureReal_nonneg).2 fun ε e => ?_
  obtain ⟨n, k⟩ := exists_nat_one_div_lt e
  exact (h (.inr n)).mono fun i h => by simpa [Measure.real] using le_trans h k.le

end Limits

variable [Unbounded (𝒰 : Filter I)]

theorem typical_exists_iff [Countable C] {p : C → ∀ i, P i → Prop} : (∀ᶠ x in typical 𝒰 μ, ∃ m, ∀ᶠ i in 𝒰, p m i (x i)) ↔
    ∀ ε > 0, ∃ s : Finset C, ∀ᶠ i in 𝒰, (μ i).real {z | ∀ m ∈ s, ¬p m i z} ≤ ε := by
  refine ⟨fun h ε e => ?_, fun h => typical_iff_real.2 fun ε e => ?_⟩
  · by_contra! k
    obtain ⟨x, a, m, b⟩ := ((frequently_typical_forall (p := fun m i z => ¬p m i z) e fun s =>
      (k s).mono fun _ => le_of_lt).and_eventually h).exists
    exact b.frequently (a m)
  · obtain ⟨s, h⟩ := h ε e
    refine ⟨_, h, fun x h => ?_⟩
    exact ((Ultrafilter.eventually_exists_mem_iff (P := fun m i => p m i (x i)) s.finite_toSet).1 (by simpa using h)).imp fun _ => And.right

theorem typical_exists_mono_iff [SemilatticeSup α] [Nonempty α] [(atTop : Filter α).IsCountablyGenerated] {p : α → ∀ i, P i → Prop}
    (mono : ∀ m n, m ≤ n → ∀ᶠ i in 𝒰, ∀ z, p m i z → p n i z) :
    (∀ᶠ x in typical 𝒰 μ, ∃ m, ∀ᶠ i in 𝒰, p m i (x i)) ↔ ∀ ε > 0, ∃ m, ∀ᶠ i in 𝒰, (μ i).real {z | ¬p m i z} ≤ ε := by
  refine ⟨fun h ε e => ?_, fun h => typical_of_small fun ε e => let ⟨m, h⟩ := h ε e; ⟨p m, h, .of_forall fun _ h => ⟨m, h⟩⟩⟩
  obtain ⟨u, t⟩ := exists_seq_tendsto (atTop : Filter α)
  obtain ⟨s, h⟩ := (typical_exists_iff (p := fun n => p (u n))).1 (h.mono fun x ⟨m, h⟩ =>
    (t.eventually_ge_atTop m).exists.imp fun n le => h.mp ((mono _ _ le).mono fun _ h => h _)) ε e
  obtain ⟨m, le⟩ := ((eventually_all_finset s).2 fun n _ => eventually_ge_atTop (u n)).exists
  use m
  filter_upwards [h, (eventually_all_finset s).2 fun n a => mono _ _ (le n a)] with i h k
  exact le_trans (measureReal_mono fun z b n a c => b (k n a z c)) h

theorem typical_exists_pos_iff {p : ℝ → ∀ i, P i → Prop} (mono : ∀ δ η, 0 < δ → δ ≤ η → ∀ᶠ i in 𝒰, ∀ z, p η i z → p δ i z) :
    (∀ᶠ x in typical 𝒰 μ, ∃ δ > 0, ∀ᶠ i in 𝒰, p δ i (x i)) ↔ ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in 𝒰, (μ i).real {z | ¬p δ i z} ≤ ε := by
  have e (r : ℝ → Prop) : (∃ δ > 0, r δ) ↔ ∃ t, r (Real.exp (-t)) :=
    ⟨fun ⟨δ, d, h⟩ => ⟨-δ.log, by rwa [neg_neg, Real.exp_log d]⟩, fun ⟨t, h⟩ => ⟨_, Real.exp_pos _, h⟩⟩
  simp only [e]
  exact typical_exists_mono_iff (p := fun t => p (Real.exp (-t))) fun m n le => mono _ _ (Real.exp_pos _) (by gcongr)

theorem typical_bounded_iff {f : ∀ i, P i → ℝ} :
    (∀ᶠ x in typical 𝒰 μ, ∃ M, ∀ᶠ i in 𝒰, f i (x i) ≤ M) ↔ ∀ ε > 0, ∃ M, ∀ᶠ i in 𝒰, (μ i).real {z | M < f i z} ≤ ε := by
  simpa using typical_exists_mono_iff (𝒰 := 𝒰) (μ := μ) (p := fun M i z => f i z ≤ M) fun _ _ a => .of_forall fun _ _ b => b.trans a

theorem typical_of_ultrafilter (h : ∀ 𝒱 : Ultrafilter I, ↑𝒱 ≤ l → ∀ᶠ x in typical 𝒱 μ, ∀ᶠ i in 𝒱, p i (x i)) :
    ∀ᶠ x in typical l μ, ∀ᶠ i in l, p i (x i) :=
  typical_iff_tendsto.2 ((tendsto_iff_ultrafilter _ _ _).2 fun 𝒱 le => typical_iff_tendsto.1 (h 𝒱 le))

theorem typical_of_le {l' : Filter I} (le : l' ≤ l) (h : ∀ᶠ x in typical l μ, ∀ᶠ i in l, p i (x i)) : ∀ᶠ x in typical l' μ, ∀ᶠ i in l', p i (x i) :=
  typical_iff_tendsto.2 ((typical_iff_tendsto.1 h).mono_left le)

variable [Unbounded l]

theorem typical_tendsto_of_ultrafilter {G : Filter α} [G.IsCountablyGenerated] {f : ∀ i, P i → α}
    (h : ∀ (𝒱 : Ultrafilter I) [Unbounded (𝒱 : Filter I)], ↑𝒱 ≤ l → ∀ᶠ x in typical 𝒱 μ, Tendsto (fun i => f i (x i)) 𝒱 G) :
    ∀ᶠ x in typical l μ, Tendsto (fun i => f i (x i)) l G :=
  eventually_tendsto_iff.2 fun s m => typical_of_ultrafilter (p := fun i z => f i z ∈ s) fun 𝒱 le =>
    (@h 𝒱 (.of_tendsto (f := id) le) le).mono fun _ t => t m

theorem typical_tendsto_of_le {l' : Filter I} (le : l' ≤ l) {G : Filter α} [G.IsCountablyGenerated] {f : ∀ i, P i → α}
    (h : ∀ᶠ x in typical l μ, Tendsto (fun i => f i (x i)) l G) : ∀ᶠ x in typical l' μ, Tendsto (fun i => f i (x i)) l' G :=
  have : Unbounded l' := .of_tendsto (f := id) le
  typical_tendsto_iff.2 fun s m ε e => le (typical_tendsto_iff.1 h s m ε e)

theorem exists_bound_of_ultrafilter [SemilatticeSup α] [Nonempty α] [(atTop : Filter α).IsCountablyGenerated] {p : α → ∀ i, P i → Prop}
    (mono : ∀ m n, m ≤ n → ∀ᶠ i in l, ∀ z, p m i z → p n i z)
    (h : ∀ (𝒱 : Ultrafilter I) [Unbounded (𝒱 : Filter I)], ↑𝒱 ≤ l → ∀ᶠ x in typical 𝒱 μ, ∃ m, ∀ᶠ i in 𝒱, p m i (x i)) {ε : ℝ} (e : 0 < ε) :
    ∃ m, ∀ᶠ i in l, (μ i).real {z | ¬p m i z} ≤ ε := by
  by_contra! k
  have a : Antitone fun m => l ⊓ 𝓟 {i | ε < (μ i).real {z | ¬p m i z}} := fun m n le => le_inf inf_le_left <| le_principal_iff.2 <|
    mem_inf_principal.2 <| (mono m n le).mono fun i h b => lt_of_lt_of_le b (measureReal_mono fun z => mt (h z))
  have := iInf_neBot_of_directed' a.directed_ge fun m => frequently_iff_neBot.1 (k m)
  obtain ⟨𝒱, le⟩ := @exists_ultrafilter_le _ _ this
  have le' : ↑𝒱 ≤ l := le.trans (iInf_le_of_le (Classical.arbitrary α) inf_le_left)
  have : Unbounded (𝒱 : Filter I) := .of_tendsto (f := id) le'
  obtain ⟨m, h⟩ := (typical_exists_mono_iff fun m n a => le' (mono m n a)).1 (h 𝒱 le') ε e
  obtain ⟨i, a, b⟩ := (h.and (le_principal_iff.1 (le.trans (iInf_le_of_le m inf_le_right)))).exists
  exact a.not_gt b

end RankTwoForms
