import Gln.GaussianModel.Foundations.Galois.Main
import Gln.GaussianModel.Foundations.Flag.CompleteLattice

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Ordinary
open Galois Lin.Sub Filter Topology

variable {K L M : Lin} [Tensor K] [Tensor L] [Tensor M] {ι κ : Type} [Finite ι] [Finite κ]

def IsDense (e : SitedFieldEmbedding L K) : Prop := ∀ (ι : Type) [Finite ι], DenseRange fun X : L.Sub ι => e X

theorem IsDense.mem {e : SitedFieldEmbedding L K} (d : IsDense e) {P : Class K} (c : P.Closed) (h : ∀ X : L.Sub ι, P (e X)) (X : K.Sub ι) : P X :=
  (d ι).induction_on (p := (P ·)) X (c ι) h

theorem IsDense.ext {e : SitedFieldEmbedding L K} (d : IsDense e) (σ τ : SitedFieldEmbedding K M) (h : ∀ X : L.Sub ι, σ (e X) = τ (e X)) (X : K.Sub ι) : σ X = τ X :=
  d.mem (SubField.equalizer σ τ).closed h X

theorem IsDense.extend [Complete K] [Complete M] {e : SitedFieldEmbedding L K} (d : IsDense e) (σ : SitedFieldEmbedding L M) :
    ∃ τ : SitedFieldEmbedding K M, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), τ (e X) = σ X := by
  obtain ⟨F, τ, h⟩ := exists_partialFieldEmbedding ⟨fun X Y => ∃ Z, e Z = X ∧ σ Z = Y, ⟨⊤, by simp⟩, fun ⟨X, h⟩ ⟨Y, k⟩ => ⟨X ⊓ Y, by simp [h, k]⟩,
    fun f _ _ ⟨X, h⟩ => ⟨X.map f, by simp [h]⟩, fun f _ _ ⟨X, h⟩ => ⟨X.comap f, by simp [h]⟩, fun ⟨X, h, k⟩ => by simp [← h, ← k]⟩
    fun g _ _ ⟨X, h⟩ => ⟨perm g X, by simp [h]⟩
  exact ⟨(τ.restrict (F := ⊤) fun _ _ X _ => d.mem F.closed (fun X => (h ⟨X, rfl, rfl⟩).1) X).total, fun X => (h ⟨X, rfl, rfl⟩).2⟩

variable (L) in
theorem exists_completion : ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (e : SitedFieldEmbedding L K), IsDense e := by
  obtain ⟨Ω, _, _, ⟨j⟩⟩ := exists_complete L
  let F := SubField.ofClass (Class.image j.toHom ⊤) fun g _ ⟨X, _, h⟩ => ⟨perm g X, trivial, by simp [← h]⟩
  obtain ⟨e, h⟩ := F.incl.exists_lift j fun _ _ X => by rw [F.range_incl]; exact subset_closure ⟨X, trivial, rfl⟩
  exact ⟨_, _, inferInstance, e, fun ι _ => F.incl.isometry.isEmbedding.dense_iff.2 fun X =>
    closure_mono (by exact fun _ ⟨Y, _, k⟩ => ⟨_, ⟨Y, rfl⟩, (h Y).trans k⟩) (F.incl_mem X)⟩

structure Partial (k : SubField L) (Ψ : L.Sub (ι ⊕ Unit)) (Q R : L.Sub Unit) : Prop where
  mem : k Ψ ∧ k R
  source : Ψ.map .fst = Q.pow ι
  left : Disjoint Q R
  right : Disjoint (Ψ.map .snd) R
  rk_le : rk Ψ ≤ 1 - rk R
  rk_source : Nat.card ι * rk Q = 1 - rk R
  rk_target : rk (Ψ.map .snd) = 1 - rk R

variable {k : SubField L} {Ψ Ψ' Φ : L.Sub (ι ⊕ Unit)} {Q Q' R R' : L.Sub Unit}

theorem Partial.perm (h : Partial k Ψ Q R) (g) : Partial k (perm g Ψ) (perm g Q) (perm g R) :=
  ⟨by simpa using h.mem, by simpa using congrArg (GaussianFoundations.perm g ·) h.source, disjoint_iff.2 (by simpa using congrArg (GaussianFoundations.perm g ·) h.left.eq_bot),
    disjoint_iff.2 (by simpa using congrArg (GaussianFoundations.perm g ·) h.right.eq_bot), by simpa using h.rk_le, by simpa using h.rk_source,
    by rw [← Hom.map_map, Emb.rk_eq, Emb.rk_eq, h.rk_target]⟩

theorem Partial.step (h : Partial k Ψ Q R) (h' : Partial k Ψ' Q' R') : ∃ Φ ≥ Ψ, ∃ P S, Partial k Φ P S ∧ rk S = rk R' * rk R := by
  obtain ⟨S, c, a, b, d, r⟩ := Site.exists_large ((eventually_on Ψ').and ((eventually_on Q').and ((eventually_on R').and (eventually_on R))))
  obtain ⟨g, f⟩ := Site.exists_disjoint c c
  replace a := On.indep (On.image a g) r f.symm; replace b := On.indep (On.image b g) r f.symm; replace d := On.indep (On.image d g) r f.symm
  replace h' := h'.perm g
  rw [← (GaussianFoundations.perm g).rk_eq R']; generalize GaussianFoundations.perm g Ψ' = Ψ', GaussianFoundations.perm g Q' = Q', GaussianFoundations.perm g R' = R' at *
  have key {A B : L.Sub Unit} (x : Disjoint A R) (y : Disjoint B R') (i : Indep B R) : Disjoint (A ⊔ B ⊓ R) (R' ⊓ R) ∧ rk (A ⊔ B ⊓ R) = rk A + rk B * rk R :=
    ⟨(y.mono inf_le_left inf_le_left).disjoint_sup_left_of_disjoint_sup_right (x.mono_right (by simp)),
      by simpa [(x.inf_right' B).eq_bot, i.rk_inf, rk_bot] using rk_sup_add_inf A (B ⊓ R)⟩
  have t : (Ψ ⊔ Ψ' ⊓ R.pow _).map .snd = Ψ.map .snd ⊔ Ψ'.map .snd ⊓ R := by rw [Lin.Sub.map_sup, map_inf_pow a, pow_unit]
  have p := key h.left h'.left b; have q := key h.right h'.right ((Apart R).map a)
  refine ⟨Ψ ⊔ Ψ' ⊓ R.pow _, le_sup_left, _, _, ⟨⟨k.sup h.1.1 (k.inf h'.1.1 (k.pow h.1.2)), k.inf h'.1.2 h.1.2⟩, ?_, p.1, t ▸ q.1, ?_, ?_, ?_⟩, d.rk_inf⟩
  · rw [Lin.Sub.map_sup, map_inf_pow a, h.source, h'.source, pow_sup, pow_inf]
  · have := rk_nonneg R; linear_combination rk_sup_le Ψ (Ψ' ⊓ R.pow _) + rk_inf_pow a + h.rk_le + rk R * h'.rk_le + d.rk_inf
  · rw [p.2]; linear_combination h.rk_source + rk R * h'.rk_source + d.rk_inf
  · rw [t, q.2, h.rk_target, h'.rk_target, d.rk_inf]; ring

theorem Partial.exists_packing [Complete L] (h : Partial k Ψ Q R) (l : rk R < 1) : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ k Φ := by
  have (n : ℕ) (Φ : L.Sub (ι ⊕ Unit)) : (∃ P S, Partial k Φ P S ∧ rk S = rk R ^ (n + 1)) → ∃ Φ' ≥ Φ, ∃ P S, Partial k Φ' P S ∧ rk S = rk R ^ (n + 2) :=
    fun ⟨_, _, p, e⟩ => by simpa only [e, ← pow_succ'] using p.step h
  choose! f le s using fun n Φ h => (this n Φ h).imp fun _ h => And.intro h.1 (Fact.mk h.2)
  let Φ (n : ℕ) : L.Sub (ι ⊕ Unit) := n.rec Ψ f
  have p (n) : ∃ P S, Partial k (Φ n) P S ∧ rk S = rk R ^ (n + 1) := n.rec ⟨_, _, h, by simp⟩ fun n h => (s n _ h).1
  obtain ⟨Ψ, t⟩ := Flag.exists_tendsto (Y := Φ) (.inl (monotone_nat_of_le_succ fun n => le n _ (p n)))
  choose P S p e using p
  have one : Tendsto (fun n => 1 - rk (S n)) atTop (𝓝 1) := by
    simpa [e, pow_succ] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (rk_nonneg R) l).mul_const (rk R)).const_sub 1
  have key {κ : Type} [Finite κ] (f : Mat (ι ⊕ Unit) κ) (e : ∀ n, rk ((Φ n).map f) = 1 - rk (S n)) : rk (Ψ.map f) = 1 ∧ Ψ ⊓ ker f = ⊥ := by
    have a := tendsto_nhds_unique (((continuous_rk.tendsto _).comp (tendsto_mapSub f t)).congr e) one
    have b := le_of_tendsto_of_tendsto' ((continuous_rk.tendsto _).comp t) one fun n => (p n).rk_le
    exact ⟨a, rk_eq_zero.1 ((rk_nonneg _).antisymm' (by linarith [rk_exact f Ψ]))⟩
  have snd := key _ fun n => (p n).rk_target
  have : Nonempty ι := by by_contra! n; have := h.rk_source; simp at this; linarith
  refine ⟨Ψ, ⟨⟨packBase Ψ, ?_⟩, eq_of_le_of_rk_le le_top (by simp [snd.1]), (key _ fun n => by simp [(p n).source, (p n).rk_source]).2, snd.2⟩,
    (k.closed _).mem_of_tendsto t (.of_forall fun n => (p n).1.1)⟩
  refine (isClosed_eq (f := Lin.Sub.map (L := L) .fst) (g := fun Ψ => (packBase Ψ).pow ι) (by fun_prop) (by unfold packBase; fun_prop)).mem_of_tendsto t (.of_forall fun n => ?_)
  change _ = _; rw [packBase, (p n).source]; congr 1; ext; simp

theorem exists_partial {Φ : L.Sub (κ ⊕ Unit)} (h : IsPacking Φ) (m : k Φ) (e : ι ↪ κ) (i : ι) : ∃ (Ψ : L.Sub (ι ⊕ Unit)) (Q R : _), Partial k Ψ Q R ∧ rk R < 1 := by
  have r {ι : Type} [Finite ι] {e : ι → κ} (j : e.Injective) : rk (pack Φ (map (.extend e) ⊤)) = Nat.card ι / Nat.card κ := by
    rw [h.rk_pack (by indep), rk_map_eq fun x _ z => funext fun i => by simpa [j.extend_apply] using congrFun z (e i), rk_top]
  have r' : rk (pack Φ (ker (.pull e))) = 1 - Nat.card ι / Nat.card κ := by
    have := rk_exact (.pull e) (⊤ : L.Sub κ); have _ := h.nonempty
    rw [show map (.pull e) (⊤ : L.Sub κ) = ⊤ from top_unique fun x _ => ⟨Function.extend e x 0, trivial, by simp [e.injective.extend_apply]⟩] at this
    simp only [top_inf_eq, rk_top] at this
    rw [h.rk_pack (by indep), eq_sub_of_add_eq this, sub_div, div_self (Nat.cast_ne_zero.2 Nat.card_pos.ne')]
  have d {A : L.Sub κ} (z : ∀ x ∈ A, (∀ i, x (e i) = 0) → x = 0) : Disjoint (pack Φ A) (pack Φ (ker (.pull e))) := by
    rw [disjoint_iff_inf_le, ← h.packs.pack_inf, ← h.packs.pack_bot]; exact pack_mono fun x m => z x m.1 (by simpa [funext_iff] using (mem_inf.1 m).2)
  let a : Mat Unit κ := .extend fun _ => e i
  let f : Mat ι ((ι ⊕ Unit) × κ) := ⟨fun p => p.1.elim (fun j => (a.comp (.pull fun _ => j)).row p.2) fun _ => (Mat.extend e).row p.2⟩
  have fl (x : ι → L.M) (j b) : f.app x (.inl j, b) = a.app (fun _ => x j) b := (congrFun (Mat.comp_app a (.pull fun _ => j) x) b).trans (by simp)
  have fr (x : ι → L.M) (j b) : f.app x (.inr j, b) = (Mat.extend e).app x b := rfl
  have t : (pack (packAlong _ Φ) (map f ⊤)).map .snd = pack Φ (map (.extend e) ⊤) := by
    rw [← h.pack_map _ (by indep), ← pow_unit (pack Φ _), ← h.pack_right]; congr 1; ext; simp [Lin.Sub.map_map, fr, funext_iff, Unique.forall_iff]
  refine ⟨pack (packAlong _ Φ) (map f ⊤), pack Φ (map a ⊤), pack Φ (ker (.pull e)),
    ⟨⟨k.pack (k.packAlong m) (k.map k.top), k.pack m (k.comap k.bot)⟩, ?_, d ?_, t ▸ d ?_, ?_, ?_, by simp [t, r e.injective, r']⟩, ?_⟩
  · rw [← h.pack_map _ (by indep), ← h.pack_right]; congr 1; ext
    simp [Lin.Sub.map_map, fl, funext_iff, (Equiv.funUnique Unit L.M).symm.surjective.exists, Classical.skolem]; rfl
  · rintro _ ⟨x, -, rfl⟩ z
    rw [show x = 0 from funext fun _ => by simpa [a, (Function.injective_of_subsingleton fun _ : Unit => e i).extend_apply _ _ ()] using z i, map_zero]
  · rintro _ ⟨x, -, rfl⟩ z; rw [show x = 0 from funext (by simpa [e.injective.extend_apply] using z), map_zero]
  · rw [h.rk_packAlong (by indep), r', sub_sub_cancel]; gcongr; simpa using rk_map_le f (⊤ : L.Sub ι)
  · simp [a, r (Function.injective_of_subsingleton _), r', div_eq_mul_inv]
  · have := h.nonempty; have : Nonempty ι := ⟨i⟩; simp [r']

theorem exists_packing_prod {Φ' : L.Sub (κ ⊕ Unit)} (h : IsPacking Φ) (h' : IsPacking Φ') (m : k Φ) (m' : k Φ') :
    ∃ Ψ : L.Sub (ι × κ ⊕ Unit), IsPacking Ψ ∧ k Ψ := by
  obtain ⟨g, i⟩ := exists_indep Φ Φ'
  replace h' := (h'.perm g).along ι; replace m' := k.packAlong (κ := ι) (k.perm_mem g m')
  replace i := Indep.base ((Apart Φ).packAlong (κ := ι) i.symm)
  generalize packAlong ι (perm g Φ') = Ψ, packBase (perm g Φ') = Q at *
  have mem (x y) : Sum.elim x y ∈ Φ.relComp Ψ ↔ ∃ z, Sum.elim x z ∈ Ψ ∧ Sum.elim z y ∈ Φ := rel_relComp
  have zero {v} (m : v ∈ Φ.relComp Ψ) : v ∘ .inl = 0 ↔ v ∘ .inr = 0 :=
    let ⟨_, a, b⟩ := (mem _ _).1 ((Sum.elim_comp_inl_inr v).symm ▸ m); (h'.zero_iff a).trans (h.packs.zero_iff b)
  refine ⟨Φ.relComp Ψ, ⟨⟨Q ⊓ packBase Φ, ?_⟩, top_unique fun y _ => ?_, bot_unique fun v ⟨m, z⟩ => ?_, bot_unique fun v ⟨m, z⟩ => ?_⟩, k.relComp m m'⟩
  · rw [pow_inf, ← h'.unpack_top, ← h'.unpack_inf_pow i, top_inf_eq]; ext x
    simp only [mem_map_fst, Lin.Sub.Rel, mem, mem_unpack, ← h.packs.source]; grind
  · obtain ⟨z, b⟩ := h.packs.target y; obtain ⟨x, a⟩ := h'.target z; exact ⟨_, (mem x y).2 ⟨z, a, b⟩, by simp⟩
  all_goals replace z := (Mat.pull_app ..).symm.trans z
  exacts [funext (Sum.rec (congrFun z) (congrFun ((zero m).1 z))), funext (Sum.rec (congrFun ((zero m).2 z)) (congrFun z))]

theorem hasPackings_of_packing [Complete L] [Nontrivial ι] (h : IsPacking Φ) (m : k Φ) : k.HasPackings := fun κ _ ⟨i⟩ => by
  have (n : ℕ) : ∃ (B : Type) (_ : Finite B), n < Nat.card B ∧ ∃ Ψ : L.Sub (B ⊕ Unit), IsPacking Ψ ∧ k Ψ := n.rec ⟨ι, ‹_›, Nat.card_pos, Φ, h, m⟩
    fun n ⟨B, _, l, _, p, q⟩ => ⟨ι × B, inferInstance, by rw [Nat.card_prod]; nlinarith [Finite.one_lt_card (α := ι)], exists_packing_prod h p m q⟩
  obtain ⟨B, _, l, Ψ, p, q⟩ := this (Nat.card κ)
  obtain ⟨_, _, _, p, l⟩ := exists_partial p q (((Finite.equivFin κ).toEmbedding.trans (Fin.castLEEmb l.le)).trans (Finite.equivFin B).symm.toEmbedding) i
  exact p.exists_packing l

end GaussianFoundations.Nullstellensatz.Ordinary
