import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Types

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Imaginaries
open Galois MeasureTheory Filter Topology Set Lin.Sub

variable {V : ℕ → Type} {K L F Ω Ω' : Lin} [Tensor K] [Tensor L] [Tensor F] [Tensor Ω] [Tensor Ω']

theorem type_eq_of_le {B : Family V Ω} {B' : Family V Ω'} (h : B.type ≤ B'.type) (r : ∀ n a, rk (B n a) = rk (B' n a)) : B.type = B'.type := by
  have le {n} (e : Term V n) : rk (e.eval B) ≤ rk (e.eval B') := h ⟨n, e⟩
  have sup {n} (e e' : Term V n) : rk (e.eval B ⊔ e'.eval B) ≤ rk (e.eval B' ⊔ e'.eval B') := by
    let u : Mat (Fin (Nat.card (Fin n ⊕ Fin n))) (Fin n ⊕ Fin n) := .pull (Finite.equivFin _)
    have k {Ω : Lin} (X Y : Ω.Sub (Fin n)) : X ⊔ Y = ((X.comap (Mat.fst.comp u)) ⊓ Y.comap (Mat.snd.comp u)).map ((Mat.fst + Mat.snd).comp u) := by
      rw [← Lin.Sub.comap_comap, ← Lin.Sub.comap_comap, ← Lin.Sub.comap_inf, ← Lin.Sub.map_map, Lin.Sub.sup_eq_map]; congr 1
      exact (reindex_toFin _).symm.trans (reindex_eq_map ..)
    rw [k, k]; exact le (((e.comap (Mat.fst.comp u)).inf (e'.comap (Mat.snd.comp u))).map ((Mat.fst + Mat.snd).comp u))
  have inf {n} {e e' : Term V n} (a : rk (e.eval B) = rk (e.eval B')) (b : rk (e'.eval B) = rk (e'.eval B')) :
      rk (e.eval B ⊓ e'.eval B) = rk (e.eval B' ⊓ e'.eval B') := (le (e.inf e')).antisymm (by
    dsimp only [Term.eval]; linarith [sup e e', rk_sup_add_inf (e.eval B) (e'.eval B), rk_sup_add_inf (e.eval B') (e'.eval B')])
  have map {m n} (f : Mat (Fin m) (Fin n)) {e : Term V m} (a : rk (e.eval B) = rk (e.eval B')) : rk ((e.eval B).map f) = rk ((e.eval B').map f) := by
    have z {Ω : Lin} : (⊤ : Ω.Sub (Fin n)).map (0 : Mat (Fin n) (Fin n)) = ⊥ := by ext; simp [eq_comm]
    have k := le (e.inf (.comap f (.map (m := n) 0 .top))); simp only [Term.eval, z] at k
    exact (le (e.map f)).antisymm (by dsimp only [Term.eval]; linarith [rk_exact f (e.eval B), rk_exact f (e.eval B')])
  ext ⟨n, e⟩
  induction e with
  | var a => exact r _ a
  | top => simp [Family.type]
  | inf _ _ a b => exact inf a b
  | map f _ a => exact map f a
  | comap f e a =>
    have t := map f (e := .top) (by simp)
    have k := inf (e := .map f .top) t a
    simp only [Family.type, Term.eval, rk_comap, excess_eq_rank_sub_rank_inf₂] at t k ⊢; rw [t, k]
  | copy g e a => simpa [Family.type] using a

theorem exists_constant {n} (e : Term (SumIndex (ElementIndices L) V) n) : ∃ (ι : Type) (_ : Finite ι) (X : L.Sub ι),
    ∀ (p : ∀ {n}, Term (SumIndex (ElementIndices L) V) n → Prop), (∀ {n} (f : Mat ι (Fin n)), p (.var (.inl (X.map f)))) → (∀ {n} (a : V n), p (.var (.inr a))) →
      (∀ {n}, p (n := n) .top) → (∀ {n} {e e'}, p (n := n) e → p e' → p (e.inf e')) → (∀ {m n} (f : Mat (Fin m) (Fin n)) {e}, p e → p (e.map f)) →
      (∀ {m n} (f : Mat (Fin m) (Fin n)) {e}, p e → p (e.comap f)) → (∀ {n} g {e}, p (n := n) e → p (e.copy g)) → p e := by
  induction e with
  | @var n a =>
    obtain X | a := a
    exacts [⟨_, inferInstance, X, fun p h _ _ _ _ _ _ => by simpa using h (n := n) 1⟩, ⟨Unit, inferInstance, ⊤, fun p _ h _ _ _ _ _ => h a⟩]
  | top => exact ⟨Unit, inferInstance, ⊤, fun p _ _ h _ _ _ _ => h⟩
  | inf _ _ a b =>
    obtain ⟨_, _, X, a⟩ := a; obtain ⟨_, _, Y, b⟩ := b
    exact ⟨_, inferInstance, X.prod Y, fun p h v t i m c g => i (a @p (fun f => by simpa [← Lin.Sub.map_map] using h (f.comp .fst)) v t i m c g)
      (b @p (fun f => by simpa [← Lin.Sub.map_map] using h (f.comp .snd)) v t i m c g)⟩
  | map f _ a => obtain ⟨_, _, X, a⟩ := a; exact ⟨_, ‹_›, X, fun p h v t i m c g => m f (a @p h v t i m c g)⟩
  | comap f _ a => obtain ⟨_, _, X, a⟩ := a; exact ⟨_, ‹_›, X, fun p h v t i m c g => c f (a @p h v t i m c g)⟩
  | copy f _ a => obtain ⟨_, _, X, a⟩ := a; exact ⟨_, ‹_›, X, fun p h v t i m c g => g f (a @p h v t i m c g)⟩

variable [Complete K] [Complete L] [Complete Ω] [Complete Ω'] {T ι κ : Type} [Finite ι] [Finite κ] [MeasurableSpace T]

def Common (σ : SitedFieldEmbedding F Ω) (σ' : SitedFieldEmbedding F Ω') (u : Label Ω T) (u' : Label Ω' T) (A : T → Ω.Sub ι) (A' : T → Ω'.Sub ι) : Prop :=
  ∃ S : Set Site, S.Countable ∧ (∀ t, On S (A t) ∧ On S (A' t)) ∧ ∀ (g : Equiv.Perm Site) U, u.In (On U) → u'.In (On U) → Disjoint S (g '' U) →
    ∃ X, (u.image (perm g)).HasIntegral A (σ X) ∧ (u'.image (perm g)).HasIntegral A' (σ' X)

namespace Common
variable {σ : SitedFieldEmbedding F Ω} {σ' : SitedFieldEmbedding F Ω'} {u : Label Ω T} {u' : Label Ω' T} {A B : T → Ω.Sub ι} {A' B' : T → Ω'.Sub ι}

theorem const (X : F.Sub ι) {Y Y'} (e : σ X = Y) (e' : σ' X = Y') : Common σ σ' u u' (fun _ => Y) fun _ => Y' := by
  subst e e'; obtain ⟨S, c, o⟩ := exists_on X
  exact ⟨S, c, by simp [o], fun g _ a b d => ⟨X, Label.hasIntegral_on (a.copy g) (σ.on (On.compl o d.symm)), Label.hasIntegral_on (b.copy g) (σ'.on (On.compl o d.symm))⟩⟩

protected theorem map (f : Mat ι κ) : Common σ σ' u u' A A' → Common σ σ' u u' (fun t => (A t).map f) fun t => (A' t).map f :=
  fun ⟨S, c, o, h⟩ => ⟨S, c, fun t => ⟨Class.map _ (o t).1, Class.map _ (o t).2⟩, fun g U a b d =>
    let ⟨X, x, y⟩ := h g U a b d; ⟨X.map f, by simpa using x.map f, by simpa using y.map f⟩⟩

protected theorem comap (f : Mat κ ι) : Common σ σ' u u' A A' → Common σ σ' u u' (fun t => (A t).comap f) fun t => (A' t).comap f :=
  fun ⟨S, c, o, h⟩ => ⟨S, c, fun t => ⟨Class.comap _ (o t).1, Class.comap _ (o t).2⟩, fun g U a b d =>
    let ⟨X, x, y⟩ := h g U a b d; ⟨X.comap f, by simpa using x.comap f, by simpa using y.comap f⟩⟩

protected theorem inf : Common σ σ' u u' A A' → Common σ σ' u u' B B' → Common σ σ' u u' (fun t => A t ⊓ B t) fun t => A' t ⊓ B' t :=
  fun ⟨S, c, o, h⟩ ⟨S', c', o', h'⟩ => ⟨S ∪ S', c.union c', fun t => ⟨Class.inf _ (On.inl (o t).1) (On.inr (o' t).1),
    Class.inf _ (On.inl (o t).2) (On.inr (o' t).2)⟩, fun g U a b d =>
    let ⟨X, x, y⟩ := h g U a b (d.mono_left (by simp)); let ⟨Y, x', y'⟩ := h' g U a b (d.mono_left (by simp))
    ⟨X ⊓ Y, by simpa using x.inf x', by simpa using y.inf y'⟩⟩

theorem copy (k : Equiv.Perm Site) : Common σ σ' u u' A A' → Common σ σ' u u' (fun t => perm k (A t)) fun t => perm k (A' t) :=
  fun ⟨S, c, o, h⟩ => ⟨_, c.image k, fun t => ⟨On.image (o t).1 k, On.image (o t).2 k⟩, fun g U a b d =>
    let ⟨X, x, y⟩ := h (k⁻¹ * g) U a b ((disjoint_image_iff k.injective).1 (by simpa [image_image] using d))
    ⟨perm k X, by simpa using x.copy k, by simpa using y.copy k⟩⟩

theorem of_rational {k : SubField L} {v : Label L T} {A : T → L.Sub ι} (j : SitedFieldEmbedding L Ω) (j' : SitedFieldEmbedding L Ω')
    (m : ∀ X : L.Sub ι, k X → ∃ Y, σ Y = j X ∧ σ' Y = j' X) :
    Rational k v A → Common σ σ' (v.image j.toEmb) (v.image j'.toEmb) (fun t => j (A t)) fun t => j' (A t) := by
  refine fun ⟨S, c, o, h⟩ => ⟨S, c, by simp [o], fun g U a _ d => ?_⟩
  obtain ⟨X, x, h⟩ := h g fun W => On.compl (On.image (j.on_iff.1 (a W)) g) d
  obtain ⟨Y, a, b⟩ := m X x
  exact ⟨Y, by rw [a, ← Label.image_perm]; exact h.image j, by rw [b, ← Label.image_perm]; exact h.image j'⟩

end Common

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] (ρ : Galois.Action Γ L)

omit [Complete L] [Complete Ω] in
theorem continuous_twist (j : SitedFieldEmbedding L Ω) (B : Family V Ω) : Continuous fun g => typeOver (j.comp (ρ g)) B :=
  Family.continuous_type.comp (continuous_pi fun _ => continuous_pi (Sum.rec (fun X => j.continuous.comp (ρ.continuous X)) fun _ => continuous_const))

variable [IsTopologicalGroup Γ] [CompactSpace Γ]

theorem exists_twist {i : SitedFieldEmbedding K L} (rich : Rich K) (fix : ρ.fixed = i.range) {j : SitedFieldEmbedding L Ω} {j' : SitedFieldEmbedding L Ω'} {B : Family V Ω} {B' : Family V Ω'}
    (h : typeOver (j.comp i) B = typeOver (j'.comp i) B') : ∃ g, typeOver j B = typeOver (j'.comp (ρ g)) B' := by
  obtain ⟨φ, hK, hB⟩ := exists_partialFieldEmb_over h
  let F := (j.comp i).range ⊔ B.field
  have pack : (⊤ : SubField F.lin).HasPackings := .of_image F.incl ((rich.packings.image (j.comp i)).mono (le_sup_left.trans F.range_incl.ge))
  have lift {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : F X) : ∃ Y, F.incl Y = X ∧ φ.toSitedFieldEmbedding Y = φ X := by
    obtain ⟨Y, rfl⟩ := F.exists_incl x; exact ⟨Y, rfl, rfl⟩
  suffices (⋂ q : _ × Ioi (0 : ℝ), {g | typeOver j B q.1 - q.2 ≤ typeOver (j'.comp (ρ g)) B' q.1}).Nonempty from this.imp fun g m =>
    type_eq_of_le (fun e => le_of_forall_pos_le_add fun ε e0 => sub_le_iff_le_add.1 (mem_iInter.1 m (e, ⟨ε, e0⟩))) fun n =>
      Sum.rec (by simp) fun a => congrFun h ⟨n, .var (.inr a)⟩
  refine CompactSpace.iInter_nonempty (fun q => isClosed_le continuous_const ((continuous_apply _).comp (continuous_twist ρ j' B'))) fun s => ?_
  choose ι _ X ind using fun q : s => exists_constant q.1.1.2
  obtain ⟨p, A, cA, -, rat, ran⟩ := ρ.isRoots (fix ▸ rich.image i) (sigma X)
  choose γ hγ using fun t => ran.le (mem_range_self t)
  obtain ⟨t₀, h₀⟩ := ran.ge ⟨1, ρ.one_apply _⟩
  obtain ⟨U, cU, o⟩ := p.label.exists_on
  let C t := (Family.ofEmb (j.comp (ρ (γ t))).toEmb).join B
  let C' t := (Family.ofEmb (j'.comp (ρ (γ t))).toEmb).join B'
  have key (q : s) := ind q (fun e => Common F.incl φ.toSitedFieldEmbedding (p.label.image j.toEmb) (p.label.image j'.toEmb) (fun t => e.eval (C t)) (fun t => e.eval (C' t)) ∧
      (Continuous fun t => e.eval (C t)) ∧ (Continuous fun t => e.eval (C' t)) ∧ e.eval (C t₀) = e.eval ((Family.ofEmb j.toEmb).join B))
    (fun f => by
      obtain ⟨f, e⟩ : ∃ f', (X q).map f = (sigma X).map f' := ⟨f.comp (.pull (⟨q, ·⟩)), by rw [← Lin.Sub.map_map]; simp⟩
      have k := (Common.of_rational (σ := F.incl) (σ' := φ.toSitedFieldEmbedding) j j' (fun X x => by
        obtain ⟨X, -, rfl⟩ := fix.le x
        exact (lift (SubField.sup_left ((j.comp i).range_self X))).imp fun _ h => ⟨h.1, h.2.trans (hK X)⟩) rat).map f
      simp only [e, Term.eval, C, C', Family.join_inl, Family.ofEmb_apply, SitedFieldEmbedding.comp_apply, Hom.map_map, hγ, h₀]
      exact ⟨k, by fun_prop, by fun_prop, trivial⟩)
    (fun a => ⟨by
      obtain ⟨Y, x, y⟩ := lift (SubField.sup_right (B.mem_field _ a))
      exact Common.const Y x (y.trans (hB _ a)), continuous_const (y := B _ a), continuous_const (y := B' _ a), rfl⟩)
    ⟨Common.const ⊤ F.incl.map_top φ.toSitedFieldEmbedding.map_top, continuous_const (y := ⊤), continuous_const (y := ⊤), rfl⟩
    (fun a b => ⟨a.1.inf b.1, a.2.1.inf b.2.1, a.2.2.1.inf b.2.2.1, congrArg₂ _ a.2.2.2 b.2.2.2⟩)
    (fun f _ a => ⟨a.1.map f, (continuous_map f).comp a.2.1, (continuous_map f).comp a.2.2.1, congrArg _ a.2.2.2⟩)
    (fun f _ a => ⟨a.1.comap f, (continuous_comap f).comp a.2.1, (continuous_comap f).comp a.2.2.1, congrArg _ a.2.2.2⟩)
    fun g _ a => ⟨a.1.copy g, (perm g).continuous.comp a.2.1, (perm g).continuous.comp a.2.2.1, congrArg (perm g ·) a.2.2.2⟩
  choose S cS oS int using fun q => (key q).1
  obtain ⟨g, d⟩ := Site.exists_disjoint cU (countable_iUnion cS)
  replace d q := d.mono_left (subset_iUnion S q)
  choose Y x y using fun q => int q g U (o.emb j) (o.emb j') (d q)
  choose E a b using fun q : s => Label.exists_event pack F.incl φ.toSitedFieldEmbedding (x q) (y q) (cU.image g) ((o.emb j).copy g) ((o.emb j').copy g)
    (fun t => On.compl (oS q t).1 (d q).symm) (fun t => On.compl (oS q t).2 (d q).symm) (typeOver j B q.1.1 - q.1.2)
  have inter {Ω : Lin} [Tensor Ω] (u : Label Ω p.T) {W : s → Set p.T} (m : ∀ q, IsOpen (W q)) (r : Finset s) : r.inf (fun q => u (W q)) = u (⋂ q ∈ r, W q) := by
    classical induction r using Finset.induction with
    | empty => simp
    | insert q r _ k => rw [Finset.inf_insert, k, Finset.set_biInter_insert, u.inter (m q).measurableSet (isOpen_biInter_finset fun q _ => m q).measurableSet]
  have op (q : s) := isOpen_lt (continuous_const (y := typeOver j B q.1.1 - q.1.2)) (continuous_rk.comp (key q).2.1)
  have op' (q : s) := isOpen_lt (continuous_const (y := typeOver j B q.1.1 - q.1.2)) (continuous_rk.comp (key q).2.2.1)
  have e := (F.incl.rk_eq (Finset.univ.inf E)).trans (φ.toSitedFieldEmbedding.rk_eq _).symm
  simp only [Hom.map_finsetInf, a, b] at e
  erw [inter _ op, inter _ op', Label.rk_eq _ (isOpen_biInter_finset fun q _ => op q).measurableSet,
    Label.rk_eq _ (isOpen_biInter_finset fun q _ => op' q).measurableSet] at e
  obtain ⟨t, m⟩ := nonempty_of_measureReal_ne_zero (e.symm.trans_ne ((measureReal_ne_zero_iff).2
    ((isOpen_biInter_finset fun q _ => op q).measure_ne_zero p.label.law ⟨t₀, mem_iInter₂.2 fun q _ =>
      (sub_lt_self _ q.1.2.2).trans_eq (congrArg rk (key q).2.2.2.symm)⟩)))
  exact ⟨γ t, mem_iInter₂.2 fun q k => le_of_lt (α := ℝ) (mem_iInter₂.1 m ⟨q, k⟩ (Finset.mem_univ _))⟩

end GaussianFoundations.Nullstellensatz.Imaginaries
