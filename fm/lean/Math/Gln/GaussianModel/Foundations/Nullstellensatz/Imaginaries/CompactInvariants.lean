import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.EliminationOfImaginaries
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Types

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Imaginaries
open Galois Filter Topology Set

theorem exists_measurable {J : Type} {T : Set (J → ℝ)} (c : IsCompact T) {D : (J → ℝ) → ℝ} (h : ContinuousOn D T) : ∃ D', Measurable D' ∧ EqOn D' D T := by
  have := isCompact_iff_compactSpace.1 c
  let A : Subalgebra ℝ C(T, ℝ) :=
    { carrier := {f | Measurable f}, mul_mem' := Measurable.mul, add_mem' := Measurable.add, algebraMap_mem' := fun _ => measurable_const }
  have d := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A (fun x y n =>
    let ⟨a, n⟩ := Function.ne_iff.1 (Subtype.val_injective.ne n)
    ⟨_, ⟨⟨fun x => x.1 a, (continuous_apply a).comp continuous_subtype_val⟩, show Measurable fun x : T => x.1 a from measurable_subtype_coe.eval, rfl⟩, n⟩) ⟨_, h.domRestrict⟩
  obtain ⟨f, m, t⟩ := mem_closure_iff_seq_limit.1 d
  obtain ⟨D', m, e⟩ := Measurable.exists_eq_measurable_comp (f := (Subtype.val : T → _))
    (measurable_of_tendsto_metrizable (f := fun n => f n) m ((continuous_coeFun.tendsto _).comp t))
  exact ⟨D', m, fun x k => (congrFun e ⟨x, k⟩).symm⟩

theorem exists_most {X Q : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X] {F : Q → Set X} (c : ∀ q, IsClosed (F q)) :
    ∃ x, ∀ y, (∀ q, x ∈ F q → y ∈ F q) → ∀ q, y ∈ F q → x ∈ F q := by
  refine exists_maximal_of_nonempty_chains_bounded (r := fun x y => ∀ q, x ∈ F q → y ∈ F q) (fun s h n => ?_) fun a b q => b q ∘ a q
  have := n.to_subtype
  have cl (x : s) : IsClosed {y | ∀ q, x.1 ∈ F q → y ∈ F q} := by simp only [ofPred_forall]; exact isClosed_iInter fun q => isClosed_iInter fun _ => c q
  obtain ⟨y, m⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ (fun x y => by
    obtain e | e := eq_or_ne x y; · exact ⟨x, .rfl, e ▸ .rfl⟩
    obtain l | l := h x.2 y.2 (Subtype.val_injective.ne e)
    exacts [⟨y, fun _ m q => m q ∘ l q, .rfl⟩, ⟨x, .rfl, fun _ m q => m q ∘ l q⟩]) (fun x => ⟨x.1, by simp⟩) (fun x => (cl x).isCompact) cl
  exact ⟨y, fun x k => mem_iInter.1 m ⟨x, k⟩⟩

variable {V : ℕ → Type} {J : Type} {K L Ω Ω' : Lin} [Sited K] [Sited L] [Sited Ω] [Sited Ω'] {τ : TypeOverField K V} {D D' : TypeOverField K (SumIndex V V) → ℝ}

@[simp] theorem onPair_image (σ : SitedFieldEmbedding Ω Ω') (j : SitedFieldEmbedding K Ω) (B B' : Family V Ω) : onPair D (σ.comp j) (B.image σ) (B'.image σ) = onPair D j B B' := by
  simp [onPair, ← Family.image_join]

def many (C : J → Family V Ω) : Family (J × V ·) Ω := fun n p => C p.1 n p.2

def two (i : SitedFieldEmbedding K L) (a b : J) : TypeOverField L (J × V ·) → TypeOverField K (SumIndex V V) := TermValueList.restrict i fun _ => Sum.elim (a, ·) (b, ·)

def one (i : SitedFieldEmbedding K L) (a : J) : TypeOverField L (J × V ·) → TypeOverField K V := TermValueList.restrict i fun _ => (a, ·)

@[simp] theorem two_many (i : SitedFieldEmbedding K L) (j : SitedFieldEmbedding L Ω) (C : J → Family V Ω) (a b) : two i a b (typeOver j (many C)) = typeOver (j.comp i) ((C a).join (C b)) := by
  rw [two, restrict_typeOver]; congr 1; funext n x; cases x <;> rfl

@[simp] theorem one_many (i : SitedFieldEmbedding K L) (j : SitedFieldEmbedding L Ω) (C : J → Family V Ω) (a) : one i a (typeOver j (many C)) = typeOver (j.comp i) (C a) :=
  restrict_typeOver ..

@[fun_prop] theorem continuous_two (i : SitedFieldEmbedding K L) (a b : J) : Continuous (two (V := V) i a b) := TermValueList.continuous_restrict ..
@[fun_prop] theorem continuous_one (i : SitedFieldEmbedding K L) (a : J) : Continuous (one (V := V) i a) := TermValueList.continuous_restrict ..
@[simp] theorem comp_id (j : SitedFieldEmbedding K L) : j.comp (.id K) = j := rfl

def lists (i : SitedFieldEmbedding K L) (τ : TypeOverField K V) (J : Type) : Set (TypeOverField L (J × V ·)) :=
  {θ | ∃ (E : Extension L) (C : J → Family V E.Ω), (∀ a, typeOver (E.j.comp i) (C a) = τ) ∧ typeOver E.j (many C) = θ}

theorem isCompact_lists (i : SitedFieldEmbedding K L) (τ : TypeOverField K V) (J : Type) : IsCompact (lists i τ J) := by
  obtain e | ⟨_, E₀, C₀, h, -⟩ := (lists i τ J).eq_empty_or_nonempty; · simp [e]
  choose S c o using fun n a => exists_on (many C₀ n a)
  convert (isCompact_types (K := L) S c).inter_right (isClosed_iInter fun a => isClosed_eq (continuous_one i a) (continuous_const (y := τ)))
  ext θ; constructor
  · rintro ⟨E, C, k, rfl⟩
    exact ⟨⟨E, _, fun n a => on_of_typeOver ((h a.1).trans (k a.1).symm) (o n a), rfl⟩, by simpa⟩
  · rintro ⟨⟨E, B, -, rfl⟩, k⟩
    exact ⟨E, fun a n x => B n (a, x), fun a => (restrict_typeOver ..).symm.trans (mem_iInter.1 k a), rfl⟩

theorem isCompact_pairTypes (τ : TypeOverField K V) : IsCompact (pairTypes τ) := by
  convert (isCompact_lists (.id K) τ Bool).image (continuous_two (.id K) true false)
  ext θ; constructor
  · exact fun ⟨E, B, B', a, b, e⟩ => ⟨_, ⟨E, (cond · B B'), by simp [a, b], rfl⟩, by simpa⟩
  · rintro ⟨_, ⟨E, C, h, rfl⟩, rfl⟩; exact ⟨E, _, _, h true, h false, by simp⟩

theorem exists_measurable_invariant (h : IsCompactInvariant τ D) : ∃ D', Measurable D' ∧ EqOn D' D (pairTypes τ) ∧ IsCompactInvariant τ D' := by
  obtain ⟨D', m, e⟩ := exists_measurable (isCompact_pairTypes τ) h.continuous
  have k (E : Extension K) {B B'} (a : typeOver E.j B = τ) (b : typeOver E.j B' = τ) : onPair D' E.j B B' = onPair D E.j B B' := e ⟨E, _, _, a, b, rfl⟩
  exact ⟨D', m, e, h.continuous.congr e, fun E _ a => (k E a a).trans (h.self E a), fun E _ _ a b => by rw [k E a b, k E b a, h.symm E a b],
    fun E _ _ _ a b c => by rw [k E a b, k E a c, k E b c]; exact h.triangle E a b c,
    fun ε e0 => (h.bounded ε e0).imp fun N l E n B a p => l E n B a (p.mono fun x y l => k E (a x) (a y) ▸ l)⟩

theorem nonneg (h : IsCompactInvariant τ D) (E : Extension K) {B B'} (a : typeOver E.j B = τ) (b : typeOver E.j B' = τ) : 0 ≤ onPair D E.j B B' := by
  linarith [h.triangle E a b a, h.self E a, h.symm E a b]

structure IsDense (τ : TypeOverField K V) (D : TypeOverField K (SumIndex V V) → ℝ) (j : SitedFieldEmbedding K Ω) (C : ℕ → Family V Ω) : Prop where
  type (k) : typeOver j (C k) = τ
  net : ∀ ε > 0, ∃ N, ∀ (E : Extension Ω) (B), typeOver (E.j.comp j) B = τ → ∃ k < N, onPair D (E.j.comp j) ((C k).image E.j) B ≤ ε

theorem IsDense.image {j : SitedFieldEmbedding K Ω} {C} (h : IsDense τ D j C) (σ : SitedFieldEmbedding Ω Ω') : IsDense τ D (σ.comp j) fun k => (C k).image σ :=
  ⟨by simp [h.type], fun ε e0 => (h.net ε e0).imp fun _ k E => k ⟨E.Ω, E.j.comp σ⟩⟩

theorem exists_dense (h : IsCompactInvariant τ D) {π} (m : π ∈ pairTypes τ) :
    ∃ (E : Extension K) (C : _) (a b : _), IsDense τ D E.j C ∧ typeOver E.j ((C a).join (C b)) = π := by
  classical
  let J := Bool ⊕ (ℕ × ℕ) × ℕ
  let T := lists (.id K) τ J ∩ {θ | two (.id K) (.inl true) (.inl false) θ = π}
  have : CompactSpace T := isCompact_iff_compactSpace.1 ((isCompact_lists ..).inter_right (isClosed_eq (by fun_prop) (by fun_prop)))
  have : Nonempty T := let ⟨E, B, B', a, b, e⟩ := m
    ⟨_, ⟨E, Sum.elim (cond · B B') fun _ => B, by simp [J, a, b], rfl⟩, (two_many ..).trans e⟩
  have c (a b : J) : Continuous fun θ : T => D (two (.id K) a b θ) := h.continuous.comp_continuous (by fun_prop) (by
    rintro ⟨_, ⟨E, C, h, rfl⟩, _⟩; exact ⟨E, _, _, h a, h b, by simp⟩)
  obtain ⟨⟨_, ⟨E, C, t, rfl⟩, p⟩, most⟩ := exists_most (F := fun q : ℕ × ℕ => {θ : T | ∀ b < q.2, ∀ a < b, 1 / (q.1 + 1) ≤ D (two (.id K) (.inr (q, a)) (.inr (q, b)) θ.1)})
    fun q => by simp only [ofPred_forall]; iterate 4 (apply isClosed_iInter; intro)
                exact isClosed_le continuous_const (c ..)
  obtain ⟨f, onto⟩ := exists_surjective_nat J
  choose g e using onto
  refine ⟨E, (C <| f ·), g (.inl true), g (.inl false), ⟨(t <| f ·), fun ε e0 => ?_⟩, by simpa [e] using p⟩
  obtain ⟨n, l⟩ := exists_nat_one_div_lt e0
  let far N := ∀ b < N, ∀ a < b, 1 / (n + 1) ≤ onPair D E.j (C (.inr ((n, N), a))) (C (.inr ((n, N), b)))
  obtain ⟨N, yes, no⟩ : ∃ N, far N ∧ ¬far (N + 1) := by
    by_contra! k
    obtain ⟨N, b⟩ := h.bounded (1 / (n + 1) / 2) (by positivity)
    have all : far (N + 1) := Nat.rec (motive := far) (by simp [far]) k _
    refine (b E (N + 1) (fun a => C (.inr ((n, N + 1), a))) (fun _ => t _) fun a b ne => (half_lt_self (by positivity)).trans_le ?_).not_gt N.lt_succ_self
    obtain l | l := ne.lt_or_gt
    exacts [all b b.2 a l, (all a a.2 b l).trans_eq (h.symm E (t _) (t _))]
  refine ⟨(Finset.range N).sup (fun a => g (.inr ((n, N), a))) + 1, fun E' B b => ?_⟩
  by_contra! new
  let C' : J → Family V E'.Ω := Sum.elim (fun a => (C (.inl a)).image E'.j) fun x =>
    if x.1 = (n, N + 1) then if x.2 = N then B else (C (.inr ((n, N), x.2))).image E'.j else (C (.inr x)).image E'.j
  have := most ⟨typeOver (E'.j.comp E.j) (many C'), ⟨⟨E'.Ω, E'.j.comp E.j⟩, C', by
    rintro (a | a) <;> dsimp only [C', Sum.elim_inl, Sum.elim_inr, comp_id] <;> (try split_ifs) <;>
      first | exact b | exact (typeOver_image ..).trans (t _), rfl⟩, by simpa [C', ← Family.image_join] using p⟩
  simp only [mem_ofPred_eq, two_many, comp_id] at this
  refine no (this (fun q k => ?_) (n, N + 1) fun b lt a lt' => ?_)
  · have : q ≠ (n, N + 1) := by rintro rfl; exact no k
    simpa [C', this, ← Family.image_join] using k
  obtain rfl | lt := (Nat.le_of_lt_succ lt).eq_or_lt
  · simpa [C', lt'.ne, e, onPair] using (l.trans (new _ (Nat.lt_succ_of_le (Finset.le_sup (f := fun a => g (.inr ((n, b), a))) (Finset.mem_range.2 lt'))))).le
  · simpa [C', lt.ne, (lt'.trans lt).ne, ← Family.image_join, onPair] using yes b lt a lt'

end GaussianFoundations.Nullstellensatz.Imaginaries
