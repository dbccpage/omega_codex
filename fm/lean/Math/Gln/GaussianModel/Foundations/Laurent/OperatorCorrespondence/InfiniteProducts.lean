import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Homomorphisms
import Gln.GaussianModel.Foundations.Galois.Main

noncomputable section
namespace GaussianFoundations.Laurent
open Lin.Sub Function Op Set
open Galois (SubField SitedFieldEmbedding turn GalExt IsGaloisExt IsAlgebraicExt)
variable {L L' : Lin} [Tensor L] [Tensor L'] {ι : Type} [Finite ι] {k K N : SubField L} {X : L.Sub ι}

structure Elem (L : Lin) where
  {ι : Type}
  [finite : Finite ι]
  X : L.Sub ι

attribute [instance] Elem.finite
variable {s t : Set (Elem L)} {P : Class L}

def elems (P : Class L) : Set (Elem L) := {e | P e.X}

def hull (s : Set (Elem L)) : Class L := Class.span ⊥ fun e : s => e.1.X

theorem closed_hull : (hull s).Closed := Class.closed_span _ _
theorem hull_le (c : P.Closed) : hull s ≤ P ↔ s ⊆ elems P := by simp [hull, c.span_le, elems, subset_def]
theorem subset_hull : s ⊆ elems (hull s) := (hull_le closed_hull).1 le_rfl

theorem exists_countable_hull (h : t ⊆ elems (hull s)) (c : t.Countable) : ∃ r ⊆ s, r.Countable ∧ t ⊆ elems (hull r) := by
  have := c.to_subtype
  choose r c m using fun e : t => Class.span_countable (h e.2)
  refine ⟨Subtype.val '' ⋃ e, r e, by simp, (countable_iUnion c).image _, fun e h => closed_hull.span_le.2 ⟨bot_le, fun x => ?_⟩ (m ⟨e, h⟩)⟩
  exact subset_hull (mem_image_of_mem _ (mem_iUnion_of_mem _ x.2))

def Exchanges (k : SubField L) (s : Set (Elem L)) : Prop := ∀ t ⊆ s, t.Countable → ∀ (g : Sym) (R : Set Site), R.Countable → (∀ s ∈ R, g s = s) →
  ∃ θ : Op L, k θ.graph ∧ IsUnit θ ∧ Lies Rᶜ θ ∧ ∀ e ∈ t, turn θ.graph e.X = perm g e.X

theorem Exchanges.mono (h : Exchanges k s) (l : k ≤ K) (m : t ⊆ s) : Exchanges K t :=
  fun r a c g R d f => (h r (a.trans m) c g R d f).imp fun _ h => ⟨l h.1, h.2⟩

theorem hasProducts_iff : HasProducts K ↔ K.HasPackings ∧ Exchanges K (elems K.toClass) := by
  refine ⟨fun h => ⟨h.1, fun t l c g R d f => ?_⟩, fun h => ⟨h.1, fun g R _ _ X c f m => ?_⟩⟩
  · obtain ⟨x, e⟩ := (c.insert ⟨(⊤ : L.Sub Unit)⟩).exists_eq_range (insert_nonempty ..)
    obtain ⟨_, m, o, p, q⟩ := h.swaps g R (fun n => (x n).X) d f fun n => insert_subset (t := elems _) K.top l (e.ge (mem_range_self n))
    obtain ⟨θ, u, rfl⟩ := exists_unit p
    exact ⟨θ, m, u, Op.lies_iff.2 o, fun _ m => let ⟨n, e⟩ := e.le (.inr m); e ▸ q n⟩
  · obtain ⟨θ, m, u, l, e⟩ := h.2 (Set.range fun n => ⟨X n⟩) (range_subset_iff.2 m) (countable_range _) g R c f
    exact ⟨_, m, Op.lies_iff.1 l, isPacking_graph.2 u, forall_mem_range.1 e⟩

theorem turn_hull {θ : Op L} (u : IsUnit θ) {g : Sym} (h : ∀ e ∈ s, turn θ.graph e.X = perm g e.X) (x : hull s X) : turn θ.graph X = perm g X :=
  (hull_le (Class.closed_equalizer (turnEmb u) (perm g))).2 h x

theorem Exchanges.hull (h : Exchanges k s) : Exchanges k (elems (hull s)) := fun _ l c g R d f =>
  let ⟨r, l, c, m⟩ := exists_countable_hull l c; (h r l c g R d f).imp fun _ ⟨a, u, b, e⟩ => ⟨a, u, b, fun _ x => turn_hull u e (m x)⟩

def reach (K : SubField L) : SubField L :=
  core (⨅ A : {A : Set Site // A.Countable}, hull (elems K.toClass ∪ elems (On Aᶜ))) (Class.closed_iInf fun _ => closed_hull)

theorem reach_apply : reach K X ↔ ∀ g (A : Set Site), A.Countable → hull (elems K.toClass ∪ elems (On Aᶜ)) (perm g X) := by simp [reach]
theorem le_reach : K ≤ reach K := fun _ _ _ h => reach_apply.2 fun g _ _ => subset_hull (a := ⟨_⟩) (.inl (K.perm_mem g h))
theorem reach_of_fixed (h : On ∅ X) : reach K X := reach_apply.2 fun g _ _ => subset_hull (a := ⟨_⟩) (.inr (On.mono (On.image h g) (by simp)))

theorem Exchanges.reach (h : Exchanges k (elems K.toClass)) : Exchanges k (elems (reach K).toClass) := by
  intro t l c g R d f
  have := c.to_subtype
  obtain ⟨S, cS, oS⟩ := exists_on_family fun e : t => e.1.X
  let A := S ∪ R ∪ g '' (S ∪ R)
  obtain ⟨r, l, c, m⟩ := exists_countable_hull (s := elems K.toClass ∪ elems (On Aᶜ))
    (fun _ x => by simpa [elems] using reach_apply.1 (l x) 1 A ((cS.union d).union ((cS.union d).image g))) c
  have := (c.mono (inter_subset_left (t := elems (On Aᶜ)))).to_subtype
  obtain ⟨T, s, cT, oT⟩ := On.exists_countable_family fun e : ↥(r ∩ elems (On Aᶜ)) => e.2.2
  obtain ⟨d₁, d₂⟩ := disjoint_union_left.1 (subset_compl_iff_disjoint_left.1 s)
  obtain ⟨π, e, e'⟩ := Site.exists_glue₂ (cS.union d) cT g 1 d₁ (by simpa using d₂)
  obtain ⟨θ, a, u, o, q⟩ := h (r ∩ _) inter_subset_right (c.mono inter_subset_left) π _ (d.union cT)
    fun s m => m.elim (fun m => (e s (.inr m)).trans (f s m)) (e' s)
  refine ⟨θ, a, u, o.mono (by simp), fun x i => (turn_hull u (fun y j => ?_) (m i)).trans (On.congr (On.inl (oS ⟨x, i⟩)) e)⟩
  refine (l j).elim (fun k => q y ⟨j, k⟩) fun k => ?_
  have p := oT ⟨y, j, k⟩
  exact ((isPacking_graph.2 u).pack_left (On.indep_compl (On.inr p) (Op.lies_iff.1 o))).trans (On.fixed p e').symm

theorem HasProducts.exchanges (h : HasProducts K) : Exchanges K (elems K.toClass) := (hasProducts_iff.1 h).2

theorem HasProducts.of_reach (h : HasProducts K) (l : K ≤ N) (r : N ≤ reach K) : HasProducts N :=
  hasProducts_iff.2 ⟨h.1.mono l, h.exchanges.reach.mono l fun _ x => r x⟩

theorem reach_of_solves {G : Type*} [MeasurableSpace G] [Mul G] [MeasurableMul₂ G] {u c : Galois.Label L G} {S g} (h : u.Solves c S g)
    (n : S.Countable) (d : Disjoint S (g '' S)) (m : c.In K.toClass) : u.In (reach K).toClass := fun V => reach_apply.2 fun k A a => by
  obtain ⟨p, f, q⟩ := exists_copy n (n.image g) (a.preimage k.injective) d
  obtain ⟨o, w, rfl, e, rfl⟩ := h
  rw [← On.fixed (o V) f, ← perm_mul]
  refine (w.in_of_coordinates (closed_hull.preimage (perm (k * p))) (fun V => subset_hull (a := ⟨_⟩) (.inl (K.perm_mem _ (m V)))) fun V => ?_).map V
  refine subset_hull (a := ⟨_⟩) (.inr (On.mono (On.image (e ▸ o.copy g V) (k * p)) ?_))
  rintro _ ⟨s, h, rfl⟩; exact q.notMem_of_mem_right ⟨s, h, rfl⟩

variable [Complete L]

theorem le_reach_of_galois (h : IsGaloisExt K N) (r : K.Rich) : N ≤ reach K := by
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := h
  refine N.range_incl.ge.trans ((SubField.gc _ _ _).2 (Galois.generated_by_lie E.action E.faithful_action fun M H _ _ _ _ _ D => ?_).ge)
  borelize H
  obtain ⟨c, u, S, g, m, k, s, -, e⟩ := D.action.exists_cocycle D.faithful_action (D.rich_action_fixed (E.rich_action_fixed r))
  simp only [D.fixed_action, E.fixed_action] at m e
  refine M.range_incl.ge.trans ((SubField.gc _ _ _).2 (e.ge.trans (sup_le (fun _ _ _ h => le_reach (K := K) h) (Galois.Label.field_le.2 ?_))))
  exact reach_of_solves (s.image (N.incl.comp M.incl)) k.countable k.disjoint m

theorem HasProducts.of_galois {F : SubField L} (h : HasProducts K) (g : IsGaloisExt K N) (l : K ≤ F) (m : F ≤ N) : HasProducts F :=
  h.of_reach l (m.trans (le_reach_of_galois g h.rich))

@[simp] theorem hasProducts_image (σ : SitedFieldEmbedding L L') : HasProducts (K.image σ) ↔ HasProducts K := by
  refine ⟨fun h => ⟨h.1.of_image σ, fun g R _ _ X c f m => ?_⟩, fun h => ⟨h.1.image σ, fun g R _ _ Y c f m => ?_⟩⟩
  · obtain ⟨_, ⟨Θ, m, rfl⟩, o, q, e⟩ := h.swaps g R (fun n => σ (X n)) c f fun n => ⟨_, m n, rfl⟩
    exact ⟨Θ, m, σ.on_iff.1 o, SubField.isPacking_of_emb σ q, fun n => σ.eq_iff.1 (by simp [e])⟩
  · choose X m y using m
    obtain ⟨Θ, m, o, q, e⟩ := h.swaps g R X c f m
    exact ⟨σ Θ, ⟨Θ, m, rfl⟩, σ.on o, q.hom σ.toHom, fun n => by simpa [y] using congrArg (σ ·) (e n)⟩

theorem hasProducts_range (σ : SitedFieldEmbedding L L') : HasProducts σ.range ↔ Products L := (hasProducts_image σ).trans ⟨.mk, (·.1)⟩
theorem HasProducts.lin (h : HasProducts K) : Products K.lin := (hasProducts_range K.incl).1 (by simpa)

theorem HasProducts.of_algebraic (h : HasProducts K) : IsAlgebraicExt K N → HasProducts N := fun ⟨l, _, _, _, j, _, g, m⟩ =>
  (hasProducts_image j).1 (((hasProducts_image j).2 h).of_galois g (by simpa) m)

theorem Products.of_galois [Complete L'] [Products L] (σ : SitedFieldEmbedding L L') (g : σ.range.IsGalois) : Products L' :=
  ⟨((hasProducts_range σ).2 ‹_›).of_galois g.top le_top le_rfl⟩

omit [Complete L] in
theorem exchanges_generated {I : Type*} [Nonempty I] {x : I → Op L} (c : ∀ (g : Sym) i, g • x i ∈ Set.range x)
    (h : ∀ (g : Sym) (T : Set Site) (i : ℕ → I), T.Countable → (∀ s ∈ T, g s = s) →
      ∃ θ : Op L, k θ.graph ∧ IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ n, θ * x (i n) = g • x (i n) * θ) : Exchanges k (elems (generated x).toClass) := by
  refine (Exchanges.hull (s := Set.range fun i => ⟨(x i).graph⟩) fun t l c g R d f => ?_).mono le_rfl fun _ m =>
    generated_le_class closed_hull (fun g i => subset_hull (a := ⟨(g • x i).graph⟩) ((c g i).imp fun _ e => by simp [e])) m
  obtain ⟨i, e⟩ := countable_iff_exists_subset_range.1 (c.image (invFun fun i => (⟨(x i).graph⟩ : Elem L)))
  refine (h g R i d f).imp fun θ ⟨a, u, b, q⟩ => ⟨a, u, b, fun y m => ?_⟩
  obtain ⟨n, e⟩ := e ⟨y, m, rfl⟩
  rw [← invFun_eq (l m), ← e, ← graph_smul, turn_graph u, q]

omit [Complete L] in
theorem hasProducts_generated {I : Type*} [Nonempty I] {x : I → Op L} (p : k.HasPackings) (l : k ≤ generated x) (c : ∀ (g : Sym) i, g • x i ∈ Set.range x)
    (h : ∀ (g : Sym) (T : Set Site) (i : ℕ → I), T.Countable → (∀ s ∈ T, g s = s) →
      ∃ θ : Op L, k θ.graph ∧ IsUnit θ ∧ Lies Tᶜ θ ∧ ∀ n, θ * x (i n) = g • x (i n) * θ) : HasProducts (generated x) :=
  hasProducts_iff.2 ⟨p.mono l, (exchanges_generated c h).mono l .rfl⟩

end GaussianFoundations.Laurent
