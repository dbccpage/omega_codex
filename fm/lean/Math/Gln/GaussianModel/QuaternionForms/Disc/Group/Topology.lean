import Gln.GaussianModel.QuaternionForms.Disc.Group.CompactInclusion
import Gln.GaussianModel.QuaternionForms.Disc.Group.Mass

noncomputable section
namespace QuaternionForms
open Set Function Filter Topology MeasureTheory
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false

variable {D D' : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D'] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {σ τ : D} {a b c ℓ ε : ℝ} {K U V : Set D} {μ ν : Measure D} {A B B' C C' P P' Q Q' : Profile D}

namespace Profile

theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {A : ι → Profile D} : Tendsto A l (𝓝 P) ↔
    (∀ U, IsOpen U → tsupport P ⊆ U → ∀ᶠ i in l, tsupport (A i) ⊆ U) ∧ TendstoUniformly (fun i => A i) P l := by
  rw [nhds_inf (t₁ := .generateFrom _) (t₂ := .induced _ _), tendsto_inf, TopologicalSpace.tendsto_nhds_generateFrom_iff, nhds_induced, tendsto_comap_iff,
    UniformFun.tendsto_iff_tendstoUniformly]
  exact and_congr ⟨fun h U o => h _ ⟨U, o, rfl⟩, fun h _ ⟨U, o, e⟩ => e ▸ h U o⟩ .rfl

theorem eventually_subset (o : IsOpen U) (s : tsupport P ⊆ U) : ∀ᶠ Q : Profile D in 𝓝 P, tsupport Q ⊆ U := (tendsto_nhds_iff.1 tendsto_id).1 U o s

theorem eventually_abs_lt (P : Profile D) (h : 0 < ε) : ∀ᶠ Q : Profile D in 𝓝 P, ∀ σ, |Q σ - P σ| < ε :=
  (Metric.tendstoUniformly_iff.1 (tendsto_nhds_iff.1 tendsto_id).2 ε h).mono fun _ k σ => (abs_sub_comm ..).trans_lt (k σ)

theorem hasBasis_nhds (P : Profile D) : (𝓝 P).HasBasis (fun p : Set D × ℝ => (IsOpen p.1 ∧ tsupport P ⊆ p.1) ∧ 0 < p.2)
    fun p => {Q : Profile D | tsupport Q ⊆ p.1 ∧ ∀ σ, |Q σ - P σ| < p.2} := by
  have b := hasBasis_biInf_principal' (p := fun p : Set D × ℝ => (IsOpen p.1 ∧ tsupport P ⊆ p.1) ∧ 0 < p.2)
    (s := fun p => {Q : Profile D | tsupport Q ⊆ p.1 ∧ ∀ σ, |Q σ - P σ| < p.2})
    (fun p a q b => ⟨(p.1 ∩ q.1, min p.2 q.2), by simp [a, b, IsOpen.inter], by simp +contextual⟩) ⟨(univ, 1), by simp⟩
  convert b
  exact (b.ge_iff.2 fun p h => (eventually_subset h.1.1 h.1.2).and (P.eventually_abs_lt h.2)).antisymm <| (tendsto_nhds_iff (A := id)).2
    ⟨fun U o s => b.eventually_iff.2 ⟨(U, 1), ⟨⟨o, s⟩, one_pos⟩, fun _ => And.left⟩, Metric.tendstoUniformly_iff.2 fun ε p =>
      b.eventually_iff.2 ⟨(univ, ε), by simpa, fun _ k σ => (abs_sub_comm ..).trans_lt (k.2 σ)⟩⟩

instance firstCountable : FirstCountableTopology (Profile D) := ⟨fun P => by
  let := TopologicalSpace.metrizableSpaceMetric D
  refine (P.hasBasis_nhds.to_hasBasis (p' := fun q : ℚ => (0 : ℝ) < q)
    (s' := fun q => {Q : Profile D | tsupport Q ⊆ Metric.thickening q (tsupport P) ∧ ∀ σ, |Q σ - P σ| < q}) (fun p h => ?_)
    fun q h => ⟨(_, q), ⟨⟨Metric.isOpen_thickening, Metric.self_subset_thickening h _⟩, h⟩, le_rfl⟩).isCountablyGenerated
  obtain ⟨δ, d, s⟩ := P.isCompact_tsupport.exists_thickening_subset_open h.1.1 h.1.2
  obtain ⟨q, a, b⟩ := exists_rat_btwn (lt_min d h.2)
  exact ⟨q, a, fun Q k => ⟨k.1.trans ((Metric.thickening_mono (lt_min_iff.1 b).1.le _).trans s), fun σ => (k.2 σ).trans (lt_min_iff.1 b).2⟩⟩⟩

instance continuousEval : ContinuousEval (Profile D) D ℝ := ⟨continuous_iff_continuousAt.2 fun p =>
  (tendsto_nhds_iff.1 (continuous_fst.tendsto p)).2.tendsto_comp p.1.continuous.continuousAt continuousAt_snd⟩

instance orderClosed : OrderClosedTopology (Profile D) := ⟨by
  simp only [le_def, ofPred_forall]; exact isClosed_iInter fun σ => isClosed_le (by fun_prop) (by fun_prop)⟩

section
variable {X : Type*} [TopologicalSpace X] {F : X → Profile D}

theorem isOpen_forall (c : Continuous F) {p : X → D → Prop} (o : IsOpen {z : X × D | p z.1 z.2}) : IsOpen {x | ∀ σ ∈ tsupport (F x), p x σ} := by
  refine isOpen_iff_mem_nhds.2 fun x h => ?_
  obtain ⟨U, V, u, v, a, b, s⟩ := generalized_tube_lemma (isCompact_singleton (x := x)) (F x).compact o fun z m => (m.1 ▸ h _ m.2 : p z.1 z.2)
  filter_upwards [u.mem_nhds (a rfl), (c.tendsto x).eventually (eventually_subset v b)] with y m k σ n using @s (y, σ) ⟨m, k n⟩

theorem continuous_of (c : Continuous fun z : X × D => F z.1 z.2) (o : ∀ U, IsOpen U → IsOpen {x | tsupport (F x) ⊆ U}) : Continuous F := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_nhds_iff.2 ⟨fun U u s => (o U u).mem_nhds s, Metric.tendstoUniformly_iff.2 fun ε p => ?_⟩
  obtain ⟨K, k, s⟩ := exists_compact_superset (F x).compact
  filter_upwards [(o _ isOpen_interior).mem_nhds s, k.eventually_forall_of_forall_eventually (x₀ := x) (P := fun y σ => dist (F x σ) (F y σ) < ε)
    fun σ _ => ContinuousAt.eventually_lt (Continuous.dist (by fun_prop) c).continuousAt continuousAt_const (by simpa)] with y a b σ
  refine (em _).elim (b σ) fun n => ?_
  rwa [eq_zero_of_notMem fun m => n (interior_subset (s m)), eq_zero_of_notMem fun m => n (interior_subset (a m)), dist_self]

theorem continuous_integral (c : Continuous F) {f : X → D → ℝ} (d : Continuous f.uncurry) (h : ∀ x σ, F x σ = 0 → f x σ = 0) :
    Continuous fun x => ∫ σ, f x σ ∂haar D :=
  continuous_iff_continuousAt.2 fun x => let ⟨K, k, s⟩ := exists_compact_superset (F x).compact
    ContinuousOn.continuousAt (s := {x | tsupport (F x) ⊆ interior K}) (hx := (c.tendsto x).eventually (eventually_subset isOpen_interior s)) <|
      continuousOn_integral_of_compact_support k d.continuousOn fun y σ a n => h y σ (eq_zero_of_notMem fun m => n (interior_subset (a m)))

theorem isOpen_subset (c : Continuous F) (o : IsOpen U) : IsOpen {x | tsupport (F x) ⊆ U} := isOpen_forall c (o.preimage continuous_snd)

end

instance continuousAdd : ContinuousAdd (Profile D) := ⟨continuous_of (by dsimp; fun_prop) fun _ o => by
  simp only [tsupport_add, union_subset_iff]; exact (isOpen_subset continuous_fst o).and (isOpen_subset continuous_snd o)⟩

instance continuousSup : ContinuousSup (Profile D) := ⟨continuous_of (by dsimp; fun_prop) fun _ o => by
  simp only [tsupport_sup, union_subset_iff]; exact (isOpen_subset continuous_fst o).and (isOpen_subset continuous_snd o)⟩

theorem tendsto_smul {ι : Type*} {l : Filter ι} {f : ι → ℝ} {A : ι → Profile D} (p : 0 < c) (h : Tendsto f l (𝓝 c)) (k : Tendsto A l (𝓝 P)) :
    Tendsto (fun i => f i • A i) l (𝓝 (c • P)) := by
  have e : Continuous fun p : ℝ × Profile D => p.1.exp • p.2 := continuous_of (by dsimp; fun_prop) fun _ o => by
    simp only [tsupport_smul (Real.exp_pos _)]; exact isOpen_subset continuous_snd o
  rw [← Real.exp_log p]
  exact ((e.tendsto _).comp ((h.log p.ne').prodMk_nhds k)).congr' ((h.eventually_const_lt p).mono fun i p => by simp [Real.exp_log p])

instance continuousConstSMul : ContinuousConstSMul ℝ (Profile D) := ⟨fun c => (le_or_gt c 0).elim (fun p => by simp [smul_of_nonpos p, continuous_const])
  fun p => continuous_iff_continuousAt.2 fun _ => tendsto_smul p tendsto_const_nhds tendsto_id⟩

@[fun_prop] theorem continuous_adj : Continuous (adj : Profile D → _) := continuous_of (by simp only [adj_apply]; fun_prop (disch := simp)) fun _ o => by
  simp only [tsupport_adj, inv_subset]; exact isOpen_subset continuous_id o.inv

@[fun_prop] theorem continuous_shift {X : Type*} [TopologicalSpace X] {A : X → Profile D} {f : X → D} (h : Continuous A) (k : Continuous f) :
    Continuous fun x => (A x).shift (f x) := continuous_of (by dsimp; fun_prop) fun U o => by
  convert isOpen_forall h (p := fun x σ => σ * f x ∈ U) (o.preimage (by fun_prop)) using 3 with x
  exact (mul_right_surjective (f x)).forall.trans (by simp)

@[fun_prop] theorem continuous_sharp {X : Type*} [TopologicalSpace X] {A : X → Profile D} {f : X → D} (h : Continuous A) (k : Continuous f) :
    Continuous fun x => (A x).sharp (f x) := continuous_of (by dsimp; fun_prop) fun U o => by
  convert isOpen_forall h (p := fun x σ => (f x)⁻¹ * σ ∈ U) (o.preimage (by fun_prop)) using 3 with x
  exact (mul_left_surjective (f x)⁻¹).forall.trans (by simp)

@[fun_prop] theorem continuous_mass : Continuous (mass : Profile D → ℝ) := continuous_integral continuous_id (by fun_prop) fun _ _ => id

theorem continuous_mass_sub : Continuous fun p : Profile D × Profile D => (p.1 - p.2).mass :=
  continuous_integral (f := fun p : Profile D × Profile D => fun σ => max (p.1 σ - p.2 σ) 0) continuous_fst (by fun_prop) fun _ _ h => by simp [h]

theorem Inside.eventually (h : P ⋐ Q) : ∀ᶠ p in 𝓝 (P, Q), p.1 ⋐ p.2 :=
  (isOpen_forall continuous_fst (p := fun p : Profile D × Profile D => fun σ => p.1 σ < p.2 σ) (isOpen_lt (by fun_prop) (by fun_prop))).mem_nhds h

theorem Inside.eventually_left (h : P ⋐ Q) : ∀ᶠ P' in 𝓝 P, P' ⋐ Q := h.eventually.curry_nhds.mono fun _ k => k.self_of_nhds
theorem Inside.eventually_right (h : P ⋐ Q) : ∀ᶠ Q' in 𝓝 Q, P ⋐ Q' := h.eventually.curry_nhds.self_of_nhds

theorem FitsInside.eventually (h : FitsInside B C P) : ∀ᶠ p in 𝓝 (B, C, P), FitsInside p.1 p.2.1 p.2.2 :=
  IsOpen.eventually_mem (s := {p : Profile D × Profile D × Profile D | FitsInside p.1 p.2.1 p.2.2})
    (isOpen_forall continuous_fst (isOpen_forall (by fun_prop) (isOpen_lt (by fun_prop (disch := simp)) (by fun_prop)))) h

theorem eventually_le_add (h : ∀ σ ∈ tsupport P, 0 < A σ) : ∀ᶠ Q in 𝓝 P, Q ≤ P + A ∧ P ≤ Q + A := by
  have i : P ⋐ P + A := fun σ m => by simpa using h σ m
  filter_upwards [i.eventually_left, (tendsto_id.add_const A).eventually i.eventually_right] with Q a b using ⟨a.le, b.le⟩

theorem continuousAt_lintegral (o : IsOpen U) (f : ∀ K ⊆ U, IsCompact K → μ K < ⊤) (s : tsupport P ⊆ U) :
    ContinuousAt (fun Q : Profile D => ∫⁻ σ, .ofReal (Q σ) ∂μ) P :=
  let ⟨Q, i, t⟩ := exists_inside_subset o s
  tendsto_lintegral_filter_of_dominated_convergence _ (.of_forall fun _ => by fun_prop)
    (i.eventually_left.mono fun _ k => .of_forall fun σ => ENNReal.ofReal_le_ofReal (k.le σ)) (lintegral_lt_top (f _ t Q.compact)).ne
    (.of_forall fun σ => ENNReal.tendsto_ofReal ((continuous_eval_const σ).tendsto P))

theorem exists_interval {p : Profile D → Prop} (h : ∀ᶠ Q in 𝓝 P, p Q) : ∃ A B, A ⋐ P ∧ P ⋐ B ∧ ∀ Q, A ≤ Q → Q ≤ B → p Q := by
  obtain ⟨⟨U, ε⟩, ⟨⟨o, s⟩, e⟩, h⟩ := P.hasBasis_nhds.eventually_iff.1 h
  obtain ⟨δ, d, e⟩ := exists_between (show 0 < ε from e)
  obtain ⟨C, c, t, l⟩ := exists_bump P.compact o s
  refine ⟨P - δ • C, P + δ • C, fun σ m => ?_, fun σ m => by simp [c σ m, d], fun Q a b => h ⟨(tsupport_mono b).trans ?_, fun σ => ?_⟩⟩
  · have : δ * C σ ≤ P σ := le_on_closure (f := (δ * C ·)) (fun σ m => le_of_lt (by simpa [d.le] using m)) (by fun_prop) (by fun_prop) m
    simp_all [c σ (tsupport_mono tsub_le_self m), d.trans_le]
  · simpa [tsupport_smul d] using And.intro s t
  · have a := a σ; have b := b σ
    simp [d.le] at a b
    exact abs_lt.2 (by constructor <;> nlinarith [l σ])

theorem frequently_inside (P : Profile D) : ∃ᶠ Q in 𝓝 P, Q ⋐ P := frequently_iff.2 fun h => let ⟨A, _, a, b, k⟩ := exists_interval h; ⟨A, k A le_rfl (a.trans b).le, a⟩
theorem frequently_outside (P : Profile D) : ∃ᶠ Q in 𝓝 P, P ⋐ Q := frequently_iff.2 fun h => let ⟨_, B, a, b, k⟩ := exists_interval h; ⟨B, k B (a.trans b).le le_rfl, b⟩
theorem Inside.exists_between (h : P ⋐ Q) : ∃ A, P ⋐ A ∧ A ⋐ Q := (P.frequently_outside.and_eventually h.eventually_left).exists

theorem Inside.exists_smul (h : P ⋐ Q) : ∃ c > (1 : ℝ), c • P ⋐ Q :=
  ((tendsto_smul one_pos tendsto_id (tendsto_const_nhds (x := P))).eventually (Inside.eventually_left (by simpa))).exists_gt

theorem FitsInside.exists_room (h : FitsInside B C P) : ∃ B' C' P', B ⋐ B' ∧ C ⋐ C' ∧ P' ⋐ P ∧ FitsInside B' C' P' := by
  obtain ⟨B', b, h⟩ := (B.frequently_outside.and_eventually h.eventually.curry_nhds).exists
  obtain ⟨C', c, h⟩ := (C.frequently_outside.and_eventually h.curry_nhds).exists
  obtain ⟨P', h⟩ := (P.frequently_inside.and_eventually h).exists
  exact ⟨B', C', P', b, c, h⟩

theorem exists_chain {p : Profile D → Prop} {r : Profile D → Profile D → Prop} (h : ∃ᶠ Q in 𝓝 P, p Q) (k : ∀ A, p A → ∀ᶠ Q in 𝓝 P, r A Q) :
    ∃ A : ℕ → Profile D, (∀ n, r (A n) (A (n + 1))) ∧ (∀ n, p (A n)) ∧ Tendsto A atTop (𝓝 P) := by
  obtain ⟨A, t, a⟩ := exists_seq_forall_of_frequently h
  choose g l e using fun n => ((eventually_gt_atTop n).and (t.eventually (k _ (a n)))).exists
  exact ⟨fun n => A (n.rec 0 fun _ => g), fun _ => e _, fun _ => a _, t.comp (strictMono_nat_of_lt_succ fun _ => l _).tendsto_atTop⟩

theorem exists_seq_inside (P : Profile D) :
    ∃ A : ℕ → Profile D, Monotone A ∧ (∀ n, A n ⋐ A (n + 1)) ∧ (∀ n, A n ⋐ P) ∧ Tendsto A atTop (𝓝 P) :=
  let ⟨A, h⟩ := exists_chain P.frequently_inside fun _ => Inside.eventually_right
  ⟨A, monotone_nat_of_le_succ fun n => (h.1 n).le, h⟩

theorem exists_seq_outside (h : P ⋐ Q) :
    ∃ A : ℕ → Profile D, Antitone A ∧ (∀ n, A (n + 1) ⋐ A n) ∧ (∀ n, P ⋐ A n) ∧ (∀ n, A n ⋐ Q) ∧ Tendsto A atTop (𝓝 P) :=
  let ⟨A, a, b, t⟩ := exists_chain (r := fun A B => B ⋐ A) (P.frequently_outside.and_eventually h.eventually_left) fun _ k => k.1.eventually_left
  ⟨A, antitone_nat_of_succ_le fun n => (a n).le, a, fun n => (b n).1, fun n => (b n).2, t⟩

theorem exists_mass_inside (P : Profile D) (h : a < P.mass) : ∃ Q, Q ⋐ P ∧ a < Q.mass :=
  (P.frequently_inside.and_eventually ((continuous_mass.tendsto P).eventually_const_lt h)).exists

theorem exists_mass_outside (P : Profile D) (h : P.mass < a) : ∃ Q, P ⋐ Q ∧ Q.mass < a :=
  (P.frequently_outside.and_eventually ((continuous_mass.tendsto P).eventually_lt_const h)).exists

theorem lowerSemicontinuous_lintegral (μ : Measure D) : LowerSemicontinuous fun P : Profile D => ∫⁻ σ, .ofReal (P σ) ∂μ := fun P a h => by
  obtain ⟨A, m, -, i, t⟩ := P.exists_seq_inside
  obtain ⟨n, k⟩ := ((lintegral_tendsto_of_tendsto_of_monotone (μ := μ) (f := fun n σ => .ofReal (A n σ)) (fun _ => by fun_prop)
    (.of_forall fun σ _ _ l => ENNReal.ofReal_le_ofReal (m l σ)) (.of_forall fun σ => ENNReal.tendsto_ofReal (t.eval_const σ))).eventually_const_lt h).exists
  exact (i n).eventually_right.mono fun Q q => k.trans_le (lintegral_mono fun σ => ENNReal.ofReal_le_ofReal (q.le σ))

theorem exists_countable : ∃ S : Set (Profile D), S.Countable ∧ Dense S ∧ ∀ P Q, P ⋐ Q → ∃ A ∈ S, P ⋐ A ∧ A ⋐ Q := by
  classical
  obtain ⟨T, c, -, b⟩ := TopologicalSpace.exists_countable_basis D
  have := c.to_subtype
  have e (U V : T) : ∃ A : Profile D, IsCompact (closure V.1) → closure V.1 ⊆ U → (∀ σ ∈ closure V.1, A σ = 1) ∧ tsupport A ⊆ U ∧ ∀ σ, A σ ≤ 1 := by
    by_cases h : IsCompact (closure V.1) ∧ closure V.1 ⊆ U
    exacts [(exists_bump h.1 (b.isOpen U.2) h.2).imp fun _ k _ _ => k, ⟨0, fun a b => (h ⟨a, b⟩).elim⟩]
  choose A a using e
  let F (s : Finset (ℚ × T × T)) := s.sup fun i => (i.1 : ℝ) • A i.2.1 i.2.2
  have key (P Q : Profile D) (h : P ⋐ Q) : ∃ A ∈ range F, P ⋐ A ∧ A ⋐ Q := by
    have : Nonempty {s // F s ⋐ Q} := ⟨∅, zero_inside Q⟩
    refine (exists_inside_of_directed (P := P) (A := fun s : {s // F s ⋐ Q} => F s) (fun s t => ?_) fun σ m => ?_).elim fun s k => ⟨_, ⟨s, rfl⟩, k, s.2⟩
    · exact ⟨⟨s.1 ∪ t.1, by simpa only [F, Finset.sup_union] using s.2.sup t.2⟩, Finset.sup_mono (by simp), Finset.sup_mono (by simp)⟩
    obtain ⟨q, l, r⟩ := exists_rat_btwn (h σ m)
    have p := (P.nonneg σ).trans l.le
    obtain ⟨U, u, n, s⟩ := b.exists_subset_of_mem_open (u := {σ | q < Q σ}) r (isOpen_lt continuous_const Q.continuous)
    obtain ⟨K, n, t, k⟩ := local_compact_nhds (b.mem_nhds u n)
    obtain ⟨V, v, n, w⟩ := b.mem_nhds_iff.1 n
    obtain ⟨e, f, g⟩ := a ⟨U, u⟩ ⟨V, v⟩ (k.closure_of_subset w) ((closure_minimal w k.isClosed).trans t)
    refine ⟨⟨{(q, ⟨U, u⟩, ⟨V, v⟩)}, ?_⟩, by simpa [F, e σ (subset_closure n)] using .inl l⟩
    simp only [F, Finset.sup_singleton]
    exact fun τ m => ((smul_apply_of_nonneg p).trans_le (mul_le_of_le_one_right p (g τ))).trans_lt (s (f (tsupport_smul_subset m)))
  refine ⟨range F, countable_range F, fun P => mem_closure_iff_nhds.2 fun s h => ?_, key⟩
  obtain ⟨A, B, a, b, k⟩ := exists_interval h
  obtain ⟨C, m, c, d⟩ := key P B b
  exact ⟨C, k C (a.trans c).le d.le, m⟩

end Profile
end QuaternionForms
