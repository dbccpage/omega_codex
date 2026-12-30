import Gln.GaussianModel.SteinbergForms.ConstantLabels.RankOneCompression
import Gln.GaussianModel.Ramanujan.Labels.Digits.Main
import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.Label
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Ultrapower
import Gln.GaussianModel.SteinbergForms.ConstantLabels.RingLabels
import Gln.GaussianModel.Ramanujan.Labels.Symbols.Limit

noncomputable section

namespace SteinbergForms.Labels

open GaussianFoundations Maass RamanujanBound MeasureTheory Filter Topology Set
open GaussianFoundations.Laurent (Op OpField)
open scoped Pointwise symmDiff ProbabilityTheory

variable {R Γ G H T : Type} [Group Γ] [MulAction Γ H] [Group G] [MeasureSpace H] {Z₀ : Set H}

variable [OpField R] {a : Γ → H → G} {x : Set H → R} {u : G → R}

theorem Stage.exists_cut {μ : Measure H} [IsProbabilityMeasure μ] {S} (s : Stage μ a S 0 x u) (apart : ∀ Z, MeasurableSet Z → x Z * x Zᶜ = 0) :
    ∃ e : Laurent.Label R H, e.law = μ ∧ ∀ Z, MeasurableSet Z → x Z = e Z := by
  classical
  have rank (Z) : ‖x Z‖ = μ.real Z := by simpa [sub_eq_zero] using s.rank Z
  have zero {A B} (m : MeasurableSet A) (d : B ⊆ Aᶜ) : x A * x B = 0 := by rw [← s.mono d, ← mul_assoc, apart A m, zero_mul]
  have idem (A) := s.mono (subset_refl A)
  have three {A B} (a : MeasurableSet A) (b : MeasurableSet B) : x (B ∩ A) + x (B \ A) + x Bᶜ = 1 := by
    have p := @zero (B ∩ A); have q := @zero (B \ A); have r := @zero Bᶜ
    simp only [b.inter a, b.diff a, b.compl, true_imp_iff] at p q r
    rw [eq_comm, ← sub_eq_zero, ← norm_eq_zero, Laurent.rank_one_sub, Laurent.rank_add, Laurent.rank_add, rank, rank, rank, measureReal_inter_add_sdiff a,
      probReal_add_probReal_compl b, sub_self]
    all_goals simp only [mul_add, add_mul, idem, p (B := B \ A) fun _ h k => h.2 k.2, add_zero, zero_add,
      q (B := B ∩ A) fun _ h k => k.2 h.2, p (compl_subset_compl.2 inter_subset_left), q (compl_subset_compl.2 sdiff_subset), r (B := B ∩ A) (by simp), r (B := B \ A) (by simp)]
  have compl {A} (a : MeasurableSet A) : x A + x Aᶜ = 1 := by simpa [norm_eq_zero.1 ((rank ∅).trans measureReal_empty)] using three a a
  refine ⟨⟨fun Z => if MeasurableSet Z then x Z else 0, μ, fun {A B} a b => ?_, fun a => by simp [a, ← compl a], fun a => by simp [a, rank], fun a => by simp [a]⟩, rfl,
    fun Z m => by simp [m]⟩
  simp only [a, b, a.inter b, ↓reduceIte]
  rw [← add_right_cancel ((three a b).trans (compl b).symm), mul_add, s.mono inter_subset_right, zero a (sdiff_subset_compl ..), add_zero, inter_comm]

section

variable (e : Laurent.Label R H) [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T] {f : H → T} (m : Measurable f)

include m

theorem exists_glue (c : T → R) : ∃ x, ∀ {t B}, MeasurableSet B → (∀ ω ∈ B, f ω = t) → x * e B = c t * e B := by
  have k (t) := m (.singleton t)
  have s : Summable fun t => c t * e (f ⁻¹' {t}) :=
    .of_norm_bounded (ENNReal.summable_toReal ((measure_iUnion (μ := e.law) (pairwise_disjoint_fiber f) k).symm.trans_ne (measure_ne_top _ _)))
      fun t => (Laurent.rank_mul_le_right ..).trans (e.rank (k t)).le
  refine ⟨∑' t, c t * e (f ⁻¹' {t}), fun {t B} b h => ?_⟩
  rw [← s.tsum_mul_right, tsum_eq_single t, mul_assoc, e.mul (k t) b, inter_eq_right.2 (by exact h)]
  intro r ne; rw [mul_assoc, e.mul (k r) b, show f ⁻¹' {r} ∩ B = ∅ from eq_empty_of_forall_notMem fun ω i => ne (i.1.symm.trans (h ω i.2))]; simp

theorem eq_of_fibres (w : MeasurableSet Z₀) (full : e Z₀ = 1) {x y : R}
    (h : ∀ ω ∈ Z₀, ∀ B ⊆ Z₀, MeasurableSet B → (∀ z ∈ B, f z = f ω) → x * e B = y * e B) : x = y := by
  obtain ⟨j, inj⟩ := Countable.exists_injective_nat T
  have k (n) := w.inter ((measurable_of_countable j).comp m (.singleton n))
  have t := e.tendsto_iUnion k
  rw [← inter_iUnion, ← preimage_iUnion, iUnion_of_singleton, preimage_univ, inter_univ, full] at t
  simpa using (isClosed_eq (continuous_const_mul x) (continuous_const_mul y)).mem_of_tendsto t <| .of_forall fun n => by
    rw [← e.sum (fun i _ => k i) fun _ _ _ _ ne => (pairwise_disjoint_fiber _ ne).mono inter_subset_right inter_subset_right, mem_ofPred_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain z | ⟨ω, z⟩ := (Z₀ ∩ j ∘ f ⁻¹' {i}).eq_empty_or_nonempty
    exacts [by simp [z], h ω z.1 _ inter_subset_left (k i) fun _ l => inj (l.2.trans z.2.symm)]

end

variable [SMulInvariantMeasure Γ H volume] [Countable G]

theorem piece_cond [MeasurableConstSMul Γ H] {γ g B} (b : MeasurableSet B) (l : B ⊆ Z₀) (h : ∀ ω ∈ B, a γ ω = g ∧ γ • ω ∈ Z₀) : Piece volume[|Z₀] a γ g B := by
  refine ⟨b, ?_, fun ω i => (h ω i).1⟩
  simp only [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict_of_subset l,
    Measure.restrict_restrict_of_subset (smul_set_subset_iff.2 fun ω i => (h ω i).2)]
  exact ((measurePreserving_smul γ volume).restrict_image_emb (measurableEmbedding_const_smul γ) B).smul_measure _

theorem Stage.exists_label [MeasurableConstSMul Γ H] (s : Stage volume[|Z₀] a univ 0 x u) (w : MeasurableSet Z₀) (meas : ∀ γ g, MeasurableSet {ω | a γ ω = g})
    (cocycle : ∀ γ δ ω, a (γ * δ) ω = a γ (δ • ω) * a δ ω) {e : Laurent.Label R H} (law : e.law = volume[|Z₀]) (eq : ∀ Z, MeasurableSet Z → x Z = e Z) :
    ∃ 𝓛 : RingLabel Γ Z₀ (norm (E := R)), 𝓛.cut = e := by
  classical
  let : MeasurableSpace G := ⊤
  have full : e Z₀ = 1 := e.univ ▸ (e.eq_iff_ae w .univ).2 (by simpa [law] using ProbabilityTheory.ae_cond_mem w)
  have m (γ : Γ) : Measurable fun ω => (a γ ω, γ • ω ∈ Z₀) := (measurable_to_countable' (meas γ)).prodMk (w.mem.comp (measurable_const_smul γ))
  choose v spec using fun γ => exists_glue e (m γ) fun p => if p.2 then u p.1 else 0
  have move {γ ω B} (l : B ⊆ Z₀) (b : MeasurableSet B) (h : ∀ z ∈ B, (a γ z, γ • z ∈ Z₀) = (a γ ω, γ • ω ∈ Z₀)) : e (γ • B) * (v γ * e B) = v γ * e B := by
    rw [spec γ b h]; by_cases i : γ • ω ∈ Z₀ <;> simp only [i, ↓reduceIte, zero_mul, mul_zero]
    symm; simpa [eq, b, b.const_smul, sub_mul, sub_eq_zero] using s.move trivial (piece_cond (γ := γ) (g := a γ ω) b l (by simpa [i] using h))
  have cut {Z B} {p : Prop} (z : MeasurableSet Z) (b : MeasurableSet B) (h : ∀ ω ∈ B, (ω ∈ Z) = p) : e Z * e B = if p then e B else 0 := by
    rw [e.mul z b, ← e.empty, ← apply_ite]; congr 1; ext ω; have := h ω; simp; tauto
  refine ⟨⟨e, ⟨e.univ, fun a b => (e.mul a b).symm, fun a b d => (e.add a b d).symm, law ▸ e.rank⟩, v, ?_, fun γ Z z => ?_, fun γ δ => ?_⟩, rfl⟩
  · exact eq_of_fibres e (m 1) w full fun ω i B _ b h => by simp [spec 1 b h, i, show a 1 ω = 1 by simpa using cocycle 1 1 ω, s.one]
  · refine eq_of_fibres e ((m γ).prodMk z.mem) w full fun ω _ B l b h => ?_
    have k := move (γ := γ) (ω := ω) l b fun z i => congr(($(h z i)).1)
    rw [mul_assoc, mul_assoc, ← k, ← mul_assoc (e _), cut (p := ω ∈ Z) z b fun z i => congr(($(h z i)).2),
      cut (p := ω ∈ Z) (z.const_smul γ) (b.const_smul γ) (by rintro _ ⟨z, i, rfl⟩; simpa using congr(($(h z i)).2))]
    split_ifs <;> simp [k]
  refine eq_of_fibres e ((m δ).prodMk (((m γ).comp (measurable_const_smul δ)).prodMk (m (γ * δ)))) w full fun ω _ B l b h => ?_
  have k (z) (i : z ∈ B) : (a δ z, δ • z ∈ Z₀) = (a δ ω, δ • ω ∈ Z₀) := congr(($(h z i)).1)
  rw [mul_assoc, ← move l b k, ← mul_assoc, spec γ (t := (a γ (δ • ω), γ • δ • ω ∈ Z₀)) (b.const_smul δ) (by rintro _ ⟨z, i, rfl⟩; exact congr(($(h z i)).2.1)),
    mul_assoc, move l b k, spec δ b k, mul_assoc, cut (p := δ • ω ∈ Z₀) (w.const_smul _) b fun z i => by rw [mem_inv_smul_set_iff]; exact congr(($(k z i)).2)]
  by_cases i : δ • ω ∈ Z₀; swap; · simp [i]
  simp only [i, ↓reduceIte, spec (γ * δ) (t := (a (γ * δ) ω, (γ * δ) • ω ∈ Z₀)) b fun z i => congr(($(h z i)).2.2), mul_smul, cocycle]
  split_ifs; swap; · simp
  symm; simpa [eq, b, sub_eq_zero] using s.mul (g := a γ (δ • ω)) trivial trivial trivial (piece_cond (γ := δ) (g := a δ ω) b l (by simpa [i] using k))

variable (L : Lin) [Tensor L] [Complete L] [IsRich L] [IsGaussian L]

instance instProductsUPowNatHyperfilter : Laurent.Products (FieldUltrapower (hyperfilter ℕ) L) := by
  have e : Families.supported (fun _ : ℕ => L) = ⊤ := by
    unfold Families.supported; congr; ext; exact iff_true_intro Families.supported_of_countable
  obtain ⟨Λ, _⟩ : ∃ Λ : UltraOn (L := fun _ => L) (hyperfilter ℕ) ⊤ (FieldUltrapower (hyperfilter ℕ) L), Λ.Termwise := e ▸ ⟨FieldUltraproduct.ultra _ _, inferInstance⟩
  exact Laurent.products_ultra Λ fun _ => IsRich.out

theorem exists_exact {μ : Measure H} [IsProbabilityMeasure μ] [MeasurableConstSMul Γ H] [MeasurableSpace.CountablyGenerated H] (h : Labels.HasLogarithmicTests L a μ) :
    ∃ (x : Set H → Op (FieldUltrapower (hyperfilter ℕ) L)) (u : _), Stage μ a univ 0 x u ∧ ∀ Z, MeasurableSet Z → x Z * x Zᶜ = 0 := by
  classical
  obtain ⟨S, large⟩ := exists_seq_tendsto (atTop : Filter (Finset G))
  have mem (g) : ∀ᶠ n in hyperfilter ℕ, g ∈ insert 1 (S n) := Nat.hyperfilter_le_atTop ((large.eventually_ge_atTop {g}).mono (by simp +contextual))
  obtain ⟨𝒜, count, dense⟩ := exists_countable_measureDense (μ := μ)
  obtain ⟨d, rfl⟩ := count.exists_eq_range dense.nonempty
  obtain ⟨ε, -, pos, lim⟩ := exists_seq_strictAnti_tendsto' (one_half_pos (α := ℝ))
  replace lim := lim.mono_left Nat.hyperfilter_le_atTop
  have (n : ℕ) : ∃ (x : Set H → Op L) (u : _), Stage μ a ↑(insert 1 (S n)) (2 * ε n) x u ∧ ∀ Z, ∀ i < n, ‖x Z * x Zᶜ‖ ≤ 2 * (2 * μ.real (Z ∆ d i) + 3 * ε n) := by
    obtain ⟨P, e⟩ := RamanujanBound.Labels.exists_step_pi fun i : Fin n => .piecewise (d i) (dense.measurable _ ⟨_, rfl⟩) (.const _ true) (.const _ false)
    obtain ⟨ι, _, m, V, u, s⟩ := exists_spaces h ((S n).mem_insert_self 1) P (div_pos (pos n).1 (by norm_num : (0 : ℝ) < 5))
    rw [mul_div_cancel₀ _ (by norm_num)] at s
    obtain ⟨x, u, s, apart⟩ := s.stage (pos n).1.le (pos n).2.le
    exact ⟨x, u, s, fun Z i l => apart Z _ ⟨({x | x ⟨i, l⟩} : Finset _), by ext; simp [e, Set.piecewise]⟩⟩
  choose x u s apart using this
  obtain ⟨f, norm⟩ := RamanujanBound.Labels.exists_opLim L
  have zero := lim.const_mul 2; rw [mul_zero] at zero
  refine ⟨fun Z => f (x · Z), fun g => f (u · g), ⟨fun l => (map_mul ..).symm.trans (congrArg f (funext fun n => (s n).mono l)),
    fun Z => le_of_tendsto_of_tendsto' ((norm _).sub_const _).abs zero fun n => (s n).rank Z, (congrArg f (funext fun n => (s n).one)).trans f.map_one,
    fun {γ g Z} _ p => ?_, fun {γ g h Z} _ _ _ p => ?_⟩, fun Z m => ?_⟩ <;> simp only [← f.map_one, ← f.map_mul, ← f.map_sub]
  · exact le_of_tendsto_of_tendsto (norm _) zero ((mem g).mono fun n i => (s n).move i p)
  · exact le_of_tendsto_of_tendsto (norm _) zero (by filter_upwards [mem g, mem h, mem (g * h)] with n i j k using (s n).mul i j k p)
  refine norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun δ pos => ?_)
  obtain ⟨_, ⟨j, rfl⟩, l⟩ := dense.approx Z m (measure_ne_top _ _) (δ / 4) (by positivity)
  exact (le_of_tendsto_of_tendsto (norm _) (((lim.const_mul 3).const_add (2 * μ.real (Z ∆ d j))).const_mul 2)
    (Nat.hyperfilter_le_atTop ((eventually_gt_atTop j).mono fun n => apart n Z j))).trans (by linarith [show μ.real _ < _ from ENNReal.toReal_lt_of_lt_ofReal l])

variable (Γ) in
theorem exists_ringLabel [IsAdelic Γ H] (m : MeasurableSet Z₀) [IsProbabilityMeasure volume[|Z₀]] :
    ∃ (𝓛 : RingLabel Γ Z₀ (norm (E := Op (FieldUltrapower (hyperfilter ℕ) L)))) (e : Laurent.Label (Op (FieldUltrapower (hyperfilter ℕ) L)) H), 𝓛.cut = e := by
  obtain ⟨c, apart⟩ := IsAdelic.out (Γ := Γ) (Ω := H)
  obtain ⟨x, u, s, apart⟩ := exists_exact L (RamanujanBound.Labels.hasLogarithmicTests_of_adelic_action L c apart volume[|Z₀])
  obtain ⟨e, law, eq⟩ := s.exists_cut apart
  exact (s.exists_label m c.measurable c.cocycle law eq).imp fun _ h => ⟨e, h⟩

end SteinbergForms.Labels
