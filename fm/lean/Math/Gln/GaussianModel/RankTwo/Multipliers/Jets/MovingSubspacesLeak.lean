import Gln.GaussianModel.RankTwo.Multipliers.Jets.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Balls.SmallBall.Main

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology SubsystemClass

variable {K L : Ground} {R R' N N' A A' : (Fun K.k).Sub Unit} {S : Set Site}

namespace Jets

theorem eventually_forall {α : Type} [Nonempty α] {l : Filter ℕ} {P : ℕ → α → Prop} : (∀ᶠ n in l, ∀ x, P n x) ↔ ∀ x : ℕ → α, ∀ᶠ n in l, P n (x n) := by
  refine ⟨fun h x => h.mono fun _ h => h _, fun h => ?_⟩
  filter_upwards [h fun n => Classical.epsilon (¬P n ·)] with n h x
  by_contra c
  exact Classical.epsilon_spec (p := (¬P n ·)) ⟨x, c⟩ h

macro "by_sequences" : tactic => `(tactic| simp only [Jets.eventually_forall, Ultrafilter.eventually_imp])

theorem const_map (f : K.Hom L) (c : K.S.V.const N) : L.S.V.const (Fun.map f.emb N) := by
  obtain ⟨⟨_, a⟩, rfl⟩ := f.change; exact a c

theorem field_map (f : K.Hom L) (c : K.S.V.field A) : L.S.V.field (Fun.map f.emb A) := by
  obtain ⟨⟨_, _, a⟩, rfl⟩ := f.change; exact a c

theorem const_const (C : K.k.Sub Unit) : K.S.V.const (Fun.const _ C) := K.S.const_eq ▸ ⟨C, trivial, rfl⟩

end Jets

structure Ground.Moving (K : Ground) (R N A : (Fun K.k).Sub Unit) : Prop where
  part : K.S.V.field R
  source : K.S.V.const N
  kernel : K.S.V.field A
  le : R ≤ N

namespace Ground.Moving

theorem of_le (x : K.Moving R' N A) (r : K.S.V.field R) (l : R ≤ R') : K.Moving R N A := ⟨r, x.source, x.kernel, l.trans x.le⟩

theorem sup (x : K.Moving R N A) (y : K.Moving R' N A) : K.Moving (R ⊔ R') N A := ⟨Class.sup _ x.part y.part, x.source, x.kernel, sup_le x.le y.le⟩

theorem inf (x : K.Moving R N A) (y : K.S.V.field R') : K.Moving (R ⊓ R') N A := x.of_le (Class.inf _ x.part y) inf_le_left

theorem of_const (r : K.S.V.const R) (n : K.S.V.const N) (a : K.S.V.field A) (l : R ≤ N) : K.Moving R N A := ⟨K.S.V.le r, n, a, l⟩

theorem isOver (x : K.Moving R N A) (z : Centre K L) (p : 0 < exc N A) :
    (subsystemClassMk (Fun.const _ (z.value R)) (Fun.map z.emb N) (Fun.map z.emb A)).Over L.S.V.const L.S.V.field :=
  over_subsystemClassMk.2 ⟨Jets.const_const _, z.const_value x.source ▸ (Fun.const _).mono (z.value.mono x.part (K.S.V.le x.source) x.le), Jets.const_map _ x.source,
    Jets.field_map _ x.kernel, by rwa [Emb.excess_hom_eq]⟩

end Ground.Moving

namespace Centre
variable (z : Centre K L)

theorem freeze_subsystemClassMk (r : K.S.V.field R) (N A) : z.freeze (subsystemClassMk R N A) = subsystemClassMk (Fun.const _ (z.value R)) (Fun.map z.emb N) (Fun.map z.emb A) := by
  obtain ⟨g, a, b, c⟩ := SubsystemClass.exists_perm R N A
  rw [freeze, a, b, c, z.value.map_perm g r, SitedFieldEmbedding.map_perm, SitedFieldEmbedding.map_perm, SitedFieldEmbedding.map_perm, subsystemClassMk_perm]

theorem freeze_const (r : K.S.V.const R) (N A) : z.freeze (subsystemClassMk R N A) = z.subsystemClassMap (subsystemClassMk R N A) := by
  rw [z.freeze_subsystemClassMk (K.S.V.le r), z.const_value r, SitedFieldEmbedding.subsystemMap_subsys]

theorem value_atLeast {s : Finset ℕ} {X : ℕ → (Fun K.k).Sub Unit} (h : ∀ i ∈ s, K.S.V.field (X i)) (r) : z.value (atLeast s X r) = atLeast s (fun i => z.value (X i)) r :=
  have k (t) (m : t ∈ s.powersetCard r) (i) (j : i ∈ t) := h i ((Finset.mem_powersetCard.1 m).1 j)
  (z.value.map_finsetSup fun t m => Class.finsetInf _ (k t m)).trans (Finset.sup_congr rfl fun t m => z.value.map_finsetInf (k t m))

theorem on_value (r : K.S.V.field R) (o : On S R) : On S (Fun.const _ (z.value R)) := (Fun.const _).toPoint.on (z.value.toPPoint.on r o)

theorem freeze_mul_full {X : SubsystemClass (Fun K.k)} {P : Sys (Fun K.k)} (x : K.S.V.field X.part) (p : K.S.V.const P.source) :
    z.freeze (X * full P) = z.freeze X * full ((Fun.map z.emb).sysMap P) := by
  obtain ⟨N, A, S, c, n, a, -, n', a', rfl⟩ := P.exists_apart₄ X.part X.source X.kernel ⊥
  rw [Sys.source_mem_sys] at p
  have o {S Y} (h : On S (Y : (Fun K.k).Sub Unit)) : On S (Fun.map z.emb Y) := (Fun.map z.emb).toPoint.on h
  conv_lhs => rw [← X.subsystemClassMk_part]
  rw [SitedFieldEmbedding.sysMap_sys, full_sys, full_sys, subsystemClassMk_mul c n a n' n' a', z.freeze_subsystemClassMk (Class.inf _ x (K.S.V.le p)), freeze,
    subsystemClassMk_mul (z.on_value x c) (o n) (o a) (o n') (o n') (o a'), z.value.map_inf x (K.S.V.le p), Hom.map_inf, Hom.map_inf, Hom.map_sup, z.const_value p]

end Centre

namespace Origin
variable (O : Origin K) (B : Ball) (m : ℕ)

theorem freeze_moving_aux (z : Centre K L) : K.S.V.field (O.moving B m).part ∧ z.freeze (O.moving B m) = O.ham z B m := by
  have e : (O.prod B.members).Over K.S.V.const K.S.V.field := (O.fixed_prod B.members).over.exists.choose_spec
  rw [moving, ham, Centre.vanishing]
  generalize O.prod B.members = E at e
  obtain ⟨g, T, c, -, y, n, a⟩ := exists_copies_three (E.source ⊓ E.kernel) E.source E.kernel
  have s := K.S.V.le e.source
  have f := K.S.V.field.inf s e.kernel
  have o {Y} (h : On T (Y : (Fun K.k).Sub Unit)) : On T (Fun.map z.emb Y) := (Fun.map z.emb).toPoint.on h
  have s' (i) (_ : i ∈ Finset.range m) := K.S.V.field.perm_mem (g i) s
  have f' (i) (_ : i ∈ Finset.range m) := K.S.V.field.perm_mem (g i) f
  have h := K.S.V.field.inf (Class.finsetInf _ s') (Class.atLeast (k := ⌈B.radius * m⌉₊) _ f')
  rw [SubsystemClass.hamming_eq c y n a, SubsystemClass.hamming_eq c (z.on_value f y) (o n) (o a), z.freeze_subsystemClassMk h]
  constructor
  · rw [(SubsystemClass.exists_perm ..).choose_spec.1]; exact K.S.V.field.perm_mem _ h
  · rw [z.value.map_inf (Class.finsetInf _ s') (Class.atLeast _ f'), z.value.map_finsetInf s', z.value_atLeast f']
    simp only [z.value.map_perm _ s, ↓z.value.map_perm _ f, Hom.map_inf, Hom.map_finsetInf, Hom.map_finsetSup, Hom.map_atLeast, SitedFieldEmbedding.map_perm, z.const_value e.source]

theorem freeze_moving (z : Centre K L) : z.freeze (O.moving B m) = O.ham z B m := (O.freeze_moving_aux B m z).2

theorem moving_mem : K.S.V.field (O.moving B m).part := (O.freeze_moving_aux B m K.centre).1

@[simp] theorem whole_moving : (O.moving B m).whole = O.prod B.members ^ m := by simp [moving]

theorem moving_of_eq {P : Sys (Fun K.k)} (p : P.Over K.S.V.const K.S.V.field) (e : subsystemClassMk R N A = O.moving B m * full P) :
    K.Moving R N A ∧ sys N A = O.prod B.members ^ m * P ∧ 0 < exc N A := by
  have o : (O.prod B.members).Over K.S.V.const K.S.V.field := (O.fixed_prod B.members).over.exists.choose_spec
  have w : sys N A = O.prod B.members ^ m * P := by simpa using congr(whole $e)
  have ⟨n, a, q⟩ := Sys.over_sys.1 (w ▸ (o.pow m).mul p)
  have s := K.S.V.le o.source
  have h : (O.moving B m * full P).Over K.S.V.field K.S.V.field :=
    ((over_subsystemClassMk.2 ⟨Class.inf _ s o.kernel, inf_le_left, s, o.kernel, o.pos⟩).hamming _ _).mul (over_full.2 (p.mono K.S.V.le le_rfl))
  have ⟨r, l, _⟩ := over_subsystemClassMk.1 (e ▸ h)
  exact ⟨⟨r, n, a, l⟩, w, q⟩

theorem centreImageRankLeak_def (R N A) : O.centreImageRankLeak B m R N A = exc N A * (O.spot K.centre B m).share (K.centre.freeze (subsystemClassMk R N A)) := by unfold centreImageRankLeak; rfl

theorem centreImageRankLeak_eq (r : K.S.V.field R) (N A) : O.centreImageRankLeak B m R N A = exc N A * (O.spot K.centre B m).share
    (subsystemClassMk (Fun.const _ (K.centre.value R)) (Fun.map K.centre.emb N) (Fun.map K.centre.emb A)) := by rw [centreImageRankLeak_def, Centre.freeze_subsystemClassMk _ r]

theorem centreImageRankLeak_nonneg (R N A) : 0 ≤ O.centreImageRankLeak B m R N A := O.centreImageRankLeak_def .. ▸ mul_nonneg (exc_nonneg ..) (Spot.share_nonneg ..)

theorem centreImageRankLeak_eq_zero_of_excess_eq_zero (h : 0 = exc N A) (R) : O.centreImageRankLeak B m R N A = 0 := by rw [centreImageRankLeak_def, ← h, zero_mul]

theorem centreImageRankLeak_le_excess_of_const (x : K.Moving R N A) (c : K.S.V.const R) : O.centreImageRankLeak B m R N A ≤ exc R A := by
  obtain p | p := (exc_nonneg N A).eq_or_lt
  · simp only [O.centreImageRankLeak_eq_zero_of_excess_eq_zero B m p, exc_nonneg]
  have := (O.spot K.centre B m).share_le (x.isOver K.centre p)
  rw [O.centreImageRankLeak_eq B m x.part, ← le_div_iff₀' p]
  exact this.trans (by rw [share_subsys, K.centre.const_value c, Emb.excess_hom_eq, Emb.excess_hom_eq])

theorem centreImageRankLeak_le_excess (x : K.Moving R N A) : O.centreImageRankLeak B m R N A ≤ exc N A := by
  obtain p | p := (exc_nonneg N A).eq_or_lt
  · simp only [O.centreImageRankLeak_eq_zero_of_excess_eq_zero B m p, exc_nonneg]
  exact (O.centreImageRankLeak_eq B m x.part ..).trans_le (mul_le_of_le_one_right p.le (Spot.share_le_one _ (x.isOver _ p)))

theorem centreImageRankLeak_mono (r : K.S.V.field R) (x : K.Moving R' N A) (l : R ≤ R') : O.centreImageRankLeak B m R N A ≤ O.centreImageRankLeak B m R' N A := by
  obtain p | p := (exc_nonneg N A).eq_or_lt
  · simp only [O.centreImageRankLeak_eq_zero_of_excess_eq_zero B m p, le_rfl]
  rw [O.centreImageRankLeak_eq B m r, O.centreImageRankLeak_eq B m x.part]
  exact mul_le_mul_of_nonneg_left (Spot.share_mono _ ((x.of_le r l).isOver _ p) (x.isOver _ p) (subsystemClassMk_le ((Fun.const _).mono (K.centre.value.mono r x.part l)))) p.le

theorem centreImageRankLeak_submodular (x : K.Moving R N A) (y : K.Moving R' N A) :
    O.centreImageRankLeak B m (R ⊔ R') N A + O.centreImageRankLeak B m (R ⊓ R') N A ≤ O.centreImageRankLeak B m R N A + O.centreImageRankLeak B m R' N A := by
  obtain p | p := (exc_nonneg N A).eq_or_lt
  · simp only [O.centreImageRankLeak_eq_zero_of_excess_eq_zero B m p, le_rfl]
  rw [O.centreImageRankLeak_eq B m (x.sup y).part, O.centreImageRankLeak_eq B m (x.inf y.part).part, O.centreImageRankLeak_eq B m x.part, O.centreImageRankLeak_eq B m y.part, ← mul_add, ← mul_add,
    K.centre.value.map_sup x.part y.part, K.centre.value.map_inf x.part y.part, Hom.map_sup, Hom.map_inf]
  exact mul_le_mul_of_nonneg_left (Spot.share_submodular _ (x.isOver _ p) (y.isOver _ p)) p.le

theorem centreImageRankLeak_sup_le (x : K.Moving R N A) (y : K.Moving R' N A) : O.centreImageRankLeak B m (R ⊔ R') N A ≤ O.centreImageRankLeak B m R N A + O.centreImageRankLeak B m R' N A :=
  (le_add_of_nonneg_right (O.centreImageRankLeak_nonneg ..)).trans (O.centreImageRankLeak_submodular B m x y)

theorem centreImageRankLeak_le_add_excess (x : K.Moving R N A) (a : K.S.V.field A') : O.centreImageRankLeak B m R N A ≤ O.centreImageRankLeak B m R N A' + exc (N ⊓ A') A := by
  obtain p | p := (exc_nonneg N A).eq_or_lt
  · exact (O.centreImageRankLeak_eq_zero_of_excess_eq_zero B m p _).trans_le (add_nonneg (O.centreImageRankLeak_nonneg ..) (exc_nonneg ..))
  obtain q | q := (exc_nonneg N A').eq_or_lt
  · linarith [O.centreImageRankLeak_le_excess B m x, O.centreImageRankLeak_nonneg B m R N A', Hulls.excess_le_add_inf₂ N A A']
  have := (O.spot K.centre B m).share_move (x.isOver K.centre p) (Ground.Moving.isOver ⟨x.part, x.source, a, x.le⟩ K.centre q)
  rwa [← Hom.map_inf, Emb.excess_hom_eq, Emb.excess_hom_eq, Emb.excess_hom_eq, ← O.centreImageRankLeak_eq B m x.part, ← O.centreImageRankLeak_eq B m x.part] at this

theorem centreImageRankLeak_anti (x : K.Moving R N A) (a : K.S.V.field A') (l : N ⊓ A' ≤ A) : O.centreImageRankLeak B m R N A ≤ O.centreImageRankLeak B m R N A' := by
  simpa only [excess_eq_zero₂.2 l, add_zero] using O.centreImageRankLeak_le_add_excess B m x a

theorem centreImageRankLeak_between (x : K.Moving R N' A) (n : K.S.V.const N) (l : N' ≤ N) :
    O.centreImageRankLeak B m R N A ≤ O.centreImageRankLeak B m R N' A ∧ O.centreImageRankLeak B m R N' A ≤ O.centreImageRankLeak B m R N A + (exc N' A - O.centreImageRankLeak B m N' N A) := by
  have y := Ground.Moving.of_const x.source n x.kernel l
  obtain p | p := (exc_nonneg N' A).eq_or_lt
  · constructor <;> linarith [O.centreImageRankLeak_eq_zero_of_excess_eq_zero B m p R, O.centreImageRankLeak_le_excess_of_const B m y x.source, O.centreImageRankLeak_mono B m x.part y x.le, O.centreImageRankLeak_nonneg B m R N A]
  have := (O.spot K.centre B m).share_between (x.isOver K.centre p) (K.centre.const_value x.source ▸ y.isOver K.centre (p.trans_le (excess_mono₃ l le_rfl)))
  rw [Emb.excess_hom_eq, Emb.excess_hom_eq] at this
  rw [O.centreImageRankLeak_eq B m x.part, O.centreImageRankLeak_eq B m x.part, O.centreImageRankLeak_eq B m y.part, K.centre.const_value x.source]
  exact ⟨this.1, by linarith only [this.2]⟩

theorem centreImageRankLeak_mul (x : K.Moving R N A) (c : K.S.V.const N') (f : K.S.V.field A') (r : On S R) (n : On S N) (a : On S A) (n' : On Sᶜ N') (a' : On Sᶜ A') :
    O.centreImageRankLeak B m (R ⊓ N') (N ⊓ N') (A ⊔ A') = O.centreImageRankLeak B m R N A * exc N' A' := by
  rw [centreImageRankLeak_def, centreImageRankLeak_def, excess_inf_sup_of_on_compl₂ n a n' a']
  obtain p | p := (exc_nonneg N A).eq_or_lt
  · simp only [← p, zero_mul]
  obtain q | q := (exc_nonneg N' A').eq_or_lt
  · simp only [← q, zero_mul, mul_zero]
  rw [← subsystemClassMk_mul r n a n' n' a', ← full_sys, Centre.freeze_mul_full _ ?_ (Sys.source_mem_sys.2 c), Centre.freeze_subsystemClassMk _ x.part,
    Spot.share_mul_full _ (x.isOver _ p) (Balls.over_map _ (Sys.over_sys.2 ⟨c, f, q⟩)), mul_right_comm]
  rw [(SubsystemClass.exists_perm ..).choose_spec.1]; exact K.S.V.field.perm_mem _ x.part

theorem centreImageRankLeak_add_le (x : K.Moving R N A) (c : K.S.V.const N') (f : K.S.V.field A') (r : On S R) (n : On S N) (a : On S A) (n' : On Sᶜ N') (a' : On Sᶜ A') :
    O.centreImageRankLeak B m (N ⊓ N' ⊓ (R ⊔ A')) (N ⊓ N') (A ⊔ A') ≤ O.centreImageRankLeak B m R N A * exc N' A' + O.centreImageRankLeak B m (N' ⊓ A') N' A' * exc N A := by
  have y : K.Moving (N' ⊓ A') N' A' := ⟨Class.inf _ (K.S.V.le c) f, c, f, inf_le_left⟩
  rw [kernel_inf_sup n r n' a', inf_of_le_right x.le, ← O.centreImageRankLeak_mul B m x c f r n a n' a',
    ← O.centreImageRankLeak_mul B m y x.source x.kernel (Class.inf _ n' a') n' a' (by rwa [compl_compl]) (by rwa [compl_compl]), inf_comm _ N, inf_comm _ N, sup_comm A']
  exact O.centreImageRankLeak_sup_le B m ⟨Class.inf _ x.part (K.S.V.le c), Class.inf _ x.source c, Class.sup _ x.kernel f, inf_le_inf_right _ x.le⟩
    ⟨Class.inf _ (K.S.V.le x.source) y.part, Class.inf _ x.source c, Class.sup _ x.kernel f, inf_le_inf_left _ y.le⟩

@[simp] theorem centreImageRankLeak_perm (g) (R N A) : O.centreImageRankLeak B m (perm g R) (perm g N) (perm g A) = O.centreImageRankLeak B m R N A := by rw [centreImageRankLeak_def, centreImageRankLeak_def, subsystemClassMk_perm, Emb.excess_hom_eq]

variable {u : ℕ → ℕ} {P : ℕ → Sys (Fun K.k)} {ε : ℝ}

theorem eventually_centreImageRankLeak_kernel_le (p : K.S.V.family.Over P) (h : O.variation B u P < ε) :
    ∀ᶠ n in hyperfilter ℕ, ∀ N A, sys N A = P n → O.centreImageRankLeak B (u n) (N ⊓ A) N A ≤ ε * exc N A := by
  filter_upwards [p, (O.tendsto_error K.centre B u (p.mono fun _ => K.centre.over_vanishing)).eventually_le_const h] with n o h N A e
  have ⟨c, f, _⟩ := Sys.over_sys.1 (e ▸ o)
  rw [← e, Centre.vanishing_sys _ (K.S.V.le c) f] at h
  rw [O.centreImageRankLeak_eq B _ (Class.inf _ (K.S.V.le c) f), mul_comm]
  exact mul_le_mul_of_nonneg_right h (exc_nonneg ..)

theorem variation_le_of_centreImageRankLeak (p : K.S.V.family.Over P) (h : ∀ᶠ n in hyperfilter ℕ, ∃ N A, sys N A = P n ∧ O.centreImageRankLeak B (u n) (N ⊓ A) N A ≤ ε * exc N A) :
    O.variation B u P ≤ ε := by
  refine le_of_tendsto (O.tendsto_error K.centre B u (p.mono fun _ => K.centre.over_vanishing)) ?_
  filter_upwards [p, h] with n o ⟨N, A, e, h⟩
  have ⟨c, f, p⟩ := Sys.over_sys.1 (e ▸ o)
  rw [← e, Centre.vanishing_sys _ (K.S.V.le c) f]
  rw [O.centreImageRankLeak_eq B _ (Class.inf _ (K.S.V.le c) f), mul_comm] at h
  exact le_of_mul_le_mul_right h p

variable {O B} (h : O.Small B) (t : Tendsto u (hyperfilter ℕ) atTop)
include h t

theorem Small.eventually_sub_le_centreImageRankLeak (p : (K.scaled u).Rational P) (e : 0 < ε) :
    ∀ᶠ n in hyperfilter ℕ, ∀ C N A, sys N A = P n → K.S.V.const C → C ≤ N → exc C A - ε * exc N A ≤ O.centreImageRankLeak B (u n) C N A := by
  by_sequences
  intro C N A s c l
  have r := p.congr (s.mono fun _ => Eq.symm)
  have o : K.OverSub fun n => subsystemClassMk (C n) (N n) (A n) := by filter_upwards [r.over, c, l] with n o c l using over_subsystemClassMk.2 ⟨c, l, Sys.over_sys.1 o⟩
  have a := h.tendsto_share K.centre t o (by simpa only [whole_subsystemClassMk] using r)
  have b := O.tendsto_error K.centre B u (X := fun n => K.centre.subsystemClassMap (subsystemClassMk (C n) (N n) (A n))) <| o.mono fun n o => by
    have ⟨c, l, n, a, p⟩ := over_subsystemClassMk.1 o
    simpa only [SitedFieldEmbedding.subsystemMap_subsys, K.centre.const_value c] using (Ground.Moving.of_const c n a l).isOver K.centre p
  filter_upwards [o, (a.sub b).eventually_le_const ((sub_self _).trans_lt e)] with n o h
  have ⟨c, _, _, _, p⟩ := over_subsystemClassMk.1 o
  rw [share_subsys, sub_le_iff_le_add, div_le_iff₀ p] at h
  rw [centreImageRankLeak_def, Centre.freeze_const _ c]
  linarith only [h]

theorem Small.eventually_centreImageRankLeak_moving_mul_le (p : (K.scaled u).Over P) (e : 0 < ε) {m : ℕ} (m0 : 0 < m) :
    ∀ᶠ n in hyperfilter ℕ, ∀ H N A, subsystemClassMk H N A = O.moving B (m * u n) * full (P n) → O.centreImageRankLeak B (u n) H N A ≤ ε * exc N A := by
  have a := O.tendsto_error K.centre B u (X := fun n => O.ham K.centre B (m * u n)) (.of_forall fun _ => (O.fixed_hamming ..).isOver)
  rw [h.error_hamming _ t le_rfl m0] at a
  filter_upwards [p, a.eventually_le_const e] with n o a H N A e
  rw [centreImageRankLeak_def, e, Centre.freeze_mul_full _ (O.moving_mem ..) o.source, freeze_moving, Spot.share_mul_full _ (O.fixed_hamming ..).isOver (Balls.over_map _ o), mul_comm]
  exact mul_le_mul_of_nonneg_right a (exc_nonneg ..)

theorem Small.eventually_centreImageRankLeak_moving_le (p : (K.scaled u).Over P) (e : 0 < ε) :
    ∀ᶠ n in hyperfilter ℕ, ∀ H N A, subsystemClassMk H N A = O.moving B (u n) * full (P n) → O.centreImageRankLeak B (u n) H N A ≤ ε * exc N A := by
  simpa only [one_mul] using h.eventually_centreImageRankLeak_moving_mul_le t p e one_pos

end Origin
end RankTwoForms
