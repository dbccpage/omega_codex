import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.StepProfileDiagonal
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.InclusionExclusion

noncomputable section

namespace SteinbergRankThree.Picard.Wild.TestTree

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Bundles Function Finset Equiv
open scoped Classical Pointwise

variable [Datum] {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor Ω] {ι κ κ' : Type} {𝒯 : TestTree K} {j : SitedFieldEmbedding K Ω}
  (𝒱 : 𝒯.Values j) {π a a' b b' : Perm Site} {I : Finset (Curve 𝒯.B)}

theorem smul_curve (k : ∀ x ∈ 𝒯.B, π (b x) = b' x) (s) : π • 𝒯.curve b s = 𝒯.curve b' s := Curve.ext (Embedding.ext fun x => k x x.2) rfl

@[simp] theorem V_curve (g s) : 𝒯.V (𝒯.curve g s) = perm g 𝒯.W.source.space := by rw [curve, 𝒯.V_smul, V_eq]

theorem on_frames (I : Finset (Curve 𝒯.B)) : On (Curve.sites I) (I.inf 𝒯.V) := inf_induction (On _).top (fun _ a _ => (On _).inf a) fun c m =>
  have := 𝒯.countable.to_subtype
  ⟨_, fun _ r => ⟨c, m, r⟩, Set.countable_range c.emb, fun g h => by
    rw [← 𝒯.V_smul, show g • c = c from Curve.ext (Embedding.ext fun x => h _ ⟨x, rfl⟩) rfl]⟩

theorem apart_singleton (c : Curve 𝒯.B) : Curve.Apart {c} := by simp [Curve.Apart]

variable (𝒯) in
def size (s : ℤˣ) : ℝ := 𝒯.ν {𝒯.curve 1 s} 𝒯.W.source.space

theorem size_pos (s) : 0 < 𝒯.size s := by simpa [size] using 𝒯.pos (apart_singleton (𝒯.curve 1 s))

theorem ν_frames (a : Curve.Apart I) : 𝒯.ν I (I.inf 𝒯.V) = ∏ c ∈ I, 𝒯.size c.sign := by
  have mul {I J} (a : Curve.Apart I) (b : Curve.Apart J) (d : Curve.sites J ⊆ (Curve.sites I)ᶜ) :=
    (𝒯.mul (𝒯.frames a) (𝒯.frames b) le_rfl d (on_frames I) (on_frames I) (On.mono (on_frames J) d)).2.2
  induction I using Finset.induction with
  | empty => exact (left_eq_mul₀ (𝒯.pos a).ne').1 (by simpa using mul a a (by simp [Curve.sites]))
  | insert c I n i =>
    have b : Curve.Apart I := fun c m d n => a c (mem_insert_of_mem m) d (mem_insert_of_mem n)
    have := 𝒯.countable.to_subtype
    obtain ⟨g, e⟩ := Site.exists_perm (u := Subtype.val) (v := c.emb) (by simp)
    have k := (𝒯.copy g (𝒯.frames (apart_singleton (𝒯.curve 1 c.sign)))).2
    rw [inf_singleton, ← 𝒯.V_smul, smul_finset_singleton, show g • 𝒯.curve 1 c.sign = c from Curve.ext (Embedding.ext e) rfl] at k
    rw [prod_insert n, ← i b]
    simpa [k, size] using mul (apart_singleton c) b fun _ ⟨d, m, x, p⟩ ⟨e, l, y, q⟩ => by
      cases mem_singleton.1 l; exact n (a d (mem_insert_of_mem m) c (mem_insert_self ..) x y (p.trans q.symm) ▸ m)

def value (F : Framing K) (g : Perm Site) (s : ℤˣ) (S : Set Gt) : Ω.Sub Unit :=
  letI P := edge F (𝒯.W.copy g) (𝒯.profile S); if 𝒯.Mem {𝒯.curve g s} P then 𝒱.Φ {𝒯.curve g s} P else ⊤

@[simp] theorem value_copy_one (F : Framing K) : value 𝒱 (F.copy 1) = value 𝒱 F := by unfold value; simp

theorem perm_value {F : Framing K} (h : ∀ x ∈ F.source.sites, π (a x) = a' x) (k : ∀ x ∈ 𝒯.B, π (b x) = b' x) (s S) :
    perm π (value 𝒱 (F.copy a) b s S) = value 𝒱 (F.copy a') b' s S := by
  have e {I P} : 𝒯.Mem (π • I) (perm π P) ↔ 𝒯.Mem I P := ⟨fun h => by simpa using (𝒯.copy π⁻¹ h).1, fun h => (𝒯.copy π h).1⟩
  simp only [value, ← perm_edge F 𝒯.W h fun x m => k x (𝒯.subset m), ← smul_curve k, ← smul_finset_singleton, e]
  split
  exacts [(𝒱.copy π ‹_›).symm, by simp]

theorem perm_value_of_fix {F : Framing K} (h : ∀ x ∈ F.source.sites, π x = x) (k : ∀ x ∈ 𝒯.B, π (b x) = b' x) (s S) :
    perm π (value 𝒱 F b s S) = value 𝒱 F b' s S := by simpa using perm_value 𝒱 (a := 1) (a' := 1) h k s S

theorem on_value (F) (g : Perm Site) (s S) : On (F.source.sites ∪ g '' 𝒯.B) (value 𝒱 F g s S) := (on_iff (F.source.countable.union (𝒯.countable.image _))).2 fun _ h =>
  perm_value_of_fix 𝒱 (fun x m => h x (.inl m)) (fun x m => h _ (.inr ⟨x, m, rfl⟩)) ..

namespace Star.Tree

variable [Fintype ι] [Fintype κ] {X : 𝒯.Star ι} (T : X.Tree κ) (s : κ → ℤˣ) {P Q : K.Sub Unit} {S : Set Gt}

@[simp] def comap (e : κ' → κ) (i : Injective e) : X.Tree κ' where
  up a := T.up (e a)
  copy a := T.copy (e a)
  S a := T.S (e a)
  measurable _ := T.measurable _
  bounded _ := T.bounded _
  sparse _ := T.sparse _
  root_apart _ := T.root_apart _
  leaf_apart _ _ := T.leaf_apart ..
  apart _ _ n := T.apart (i.ne n)
  wide a := (T.wide a).trans' <| by
    have := 𝒯.C_pos
    gcongr; exact Nat.card_le_card_of_injective (Subtype.map e fun _ => id) (Subtype.map_injective _ i)

@[simp] def part (S : κ → Set Gt) (m : ∀ a, MeasurableSet (S a)) (l : ∀ a, S a ⊆ T.S a) : X.Tree κ :=
  { T with
    S, measurable := m
    bounded a := (T.bounded a).closure_of_subset ((l a).trans subset_closure)
    sparse a := (T.sparse a).mono le_rfl (l a) }

theorem curve_injective : Injective fun a => 𝒯.curve (T.copy a) (s a) := fun _ _ e => T.apart.eq <|
  have ⟨x, m⟩ := 𝒯.nonempty
  Set.not_disjoint_iff.2 ⟨_, ⟨x, m, congr($(e).emb ⟨x, m⟩)⟩, x, m, rfl⟩

theorem inf_curves : (T.curves s).inf 𝒯.V = T.top := by simp [curves, top, comp_def]

theorem mem_sites {x} : x ∈ Curve.sites (T.curves s) ↔ ∃ a, x ∈ T.copy a '' 𝒯.B := by
  have e (g s b) : (𝒯.curve g s).emb b = g b := rfl
  simp [curves, Curve.sites, e, -Set.mem_image_equiv]

def values : Set (Ω.Sub Unit) := 𝒱.Φ (T.curves s) '' {P | T.Poly P}

abbrev tip (a : κ) (S : Set Gt := T.S a) : Ω.Sub Unit := value 𝒱 (X.leaf (T.up a)) (T.copy a) (s a) S

variable (h : 𝒯.Lattices)
include h

theorem Φ_const (p : T.Poly (P ⊓ T.top)) (o : On (Curve.sites (T.curves s))ᶜ P) : 𝒱.Φ (T.curves s) (P ⊓ T.top) = j P := by
  have := h.pair T s p p
  rw [← T.inf_curves s] at this ⊢; exact 𝒱.const this o

theorem Φ_top : 𝒱.Φ (T.curves s) T.top = ⊤ := by simpa using T.Φ_const 𝒱 s h (by simpa using .top) (On _).top

theorem Φ_edge (i) : 𝒱.Φ (T.curves s) (edge X.root (X.leaf i) (X.α i) ⊓ T.top) = j (edge X.root (X.leaf i) (X.α i)) :=
  T.Φ_const 𝒱 s h (.edge i) <| On.mono (on_edge ..) fun _ m k =>
    have ⟨a, k⟩ := (T.mem_sites s).1 k; ((T.root_apart a).union_left (T.leaf_apart i a)).notMem_of_mem_left m k

theorem Phi_leaf_inf_top_eq_tip (a) (m : MeasurableSet S) (l : S ⊆ T.S a) : 𝒱.Φ (T.curves s) (T.curveEdgePart a S ⊓ T.top) = T.tip 𝒱 s a S := by
  let T' := T.comap (fun _ : Unit => a) fun _ _ _ => rfl
  have p := h.pair T' (fun _ => s a) (.twig () m l) (.twig () m l)
  rw [curveEdgePart, inf_eq_left.2 ((edge_le ..).trans (by simp [top, T', Framing.copy])), show T'.curves (fun _ => s a) = {𝒯.curve (T.copy a) (s a)} by simp [curves, T']] at p
  rw [← T.inf_curves s]
  refine (𝒱.extend p (by simp [curves]) (𝒯.apart (h.pair T s .top .top)) (On.mono (on_edge ..) ?_)).trans (ite_eq_left p).symm
  rintro _ k ⟨c, m, x, rfl⟩
  obtain ⟨b, -, rfl⟩ := mem_image.1 (mem_sdiff.1 m).1
  exact ((T.leaf_apart _ b).union_left (T.apart (i := a) (by rintro rfl; simp at m))).notMem_of_mem_left
    (k.imp_right (Set.image_mono 𝒯.subset ·)) ⟨x, x.2, rfl⟩

theorem Φ_sup {P : κ' → K.Sub Unit} (p : ∀ a, T.Poly (P a)) (r : Finset κ') :
    T.Poly (r.sup P) ∧ 𝒱.Φ (T.curves s) (r.sup P) = r.sup fun a => 𝒱.Φ (T.curves s) (P a) := by
  induction r using cons_induction with
  | empty => exact ⟨.bot, by simpa using T.Φ_const 𝒱 s h (by simpa using .bot) (On _).bot⟩
  | cons a r n i => rw [sup_cons, sup_cons, 𝒱.sup (h.pair T s (p a) i.1), i.2]; exact ⟨(p a).sup i.1, rfl⟩

theorem Phi_sup_edges_eq_relations : 𝒱.Φ (T.curves s) (univ.sup fun i => edge X.root (X.leaf i) (X.α i) ⊓ T.top) = j X.treeEdgeSum := by
  simp [(T.Φ_sup 𝒱 s h .edge _).2, T.Φ_edge 𝒱 s h, treeEdgeSum]

theorem relations_mem₂ : j X.treeEdgeSum ∈ T.values 𝒱 s := ⟨_, (T.Φ_sup 𝒱 s h .edge _).1, T.Phi_sup_edges_eq_relations 𝒱 s h⟩

theorem tip_mem_values (a) (m : MeasurableSet S) (l : S ⊆ T.S a) : T.tip 𝒱 s a S ∈ T.values 𝒱 s := ⟨_, .twig a m l, T.Phi_leaf_inf_top_eq_tip 𝒱 s h a m l⟩

theorem isDistrib : IsDistrib (T.values 𝒱 s) := by
  have inf {P Q} (p : T.Poly P) (q : T.Poly Q) := 𝒱.inf (h.pair T s p q)
  have sup {P Q} (p : T.Poly P) (q : T.Poly Q) := 𝒱.sup (h.pair T s p q)
  refine ⟨⟨_, .top, T.Φ_top 𝒱 s h⟩, ?_, ?_, ?_⟩
  · rintro _ _ ⟨_, p, rfl⟩ ⟨_, q, rfl⟩; exact ⟨_, .inf p q, inf p q⟩
  · rintro _ _ ⟨_, p, rfl⟩ ⟨_, q, rfl⟩; exact ⟨_, .sup p q, sup p q⟩
  rintro _ _ _ ⟨_, p, rfl⟩ ⟨_, q, rfl⟩ ⟨_, r, rfl⟩
  rw [← sup q r, ← inf p (.sup q r), ← inf p q, ← inf p r, ← sup (.inf p q) (.inf p r), (h.distrib T p q r).antisymm le_inf_sup]

theorem number_eq : T.number s = (∏ a, 𝒯.size (s a)) * corank (j X.treeEdgeSum ⊔ univ.sup (T.tip 𝒱 s ·)) := by
  obtain ⟨q, e⟩ := T.Φ_sup 𝒱 s h (fun a => .twig a (T.measurable a) le_rfl) univ
  have p := (T.Φ_sup 𝒱 s h .edge univ).1
  have r := 𝒱.rk_eq (h.pair T s (p.sup q) (p.sup q))
  have a := 𝒯.apart (h.pair T s p q)
  have k := ν_frames a
  rw [eq_div_iff (𝒯.pos a).ne', 𝒱.sup (h.pair T s p q), e, T.Phi_sup_edges_eq_relations 𝒱 s h] at r
  simp only [T.Phi_leaf_inf_top_eq_tip 𝒱 s h _ (T.measurable _) le_rfl, inf_curves] at r k
  rw [number, ← r, k, curves, prod_image (T.curve_injective s).injOn, corank, mul_one_sub, mul_comm]; rfl

theorem corank_split (a) (m : MeasurableSet S) {Z} (z : Z ∈ T.values 𝒱 s) :
    corank (Z ⊔ T.tip 𝒱 s a) = corank (Z ⊔ T.tip 𝒱 s a (T.S a ∩ S)) + corank (Z ⊔ T.tip 𝒱 s a (T.S a \ S)) := by
  have m₁ := (T.measurable a).inter m; have m₂ := (T.measurable a).diff m
  have p := h.pair T s (.twig a m₁ Set.inter_subset_left) (.twig a m₂ Set.sdiff_subset)
  have k {S} (m : MeasurableSet S) : Measurable (𝒯.profile S) := measurable_const.indicator m
  have inf := 𝒱.inf p; have sup := 𝒱.sup p
  rw [T.Phi_leaf_inf_top_eq_tip 𝒱 s h a m₁ Set.inter_subset_left, T.Phi_leaf_inf_top_eq_tip 𝒱 s h a m₂ Set.sdiff_subset] at inf sup
  rw [← (h.coprime T a m).antisymm (by simp), T.Φ_top 𝒱 s h] at sup
  rw [← inf_inf_distrib_right, curveEdgePart, curveEdgePart, ← edge_sup _ _ (k m₁) (k m₂),
    show 𝒯.profile (T.S a ∩ S) ⊔ 𝒯.profile (T.S a \ S) = 𝒯.profile (T.S a) by
      ext u; by_cases x : u ∈ T.S a <;> by_cases y : u ∈ S <;> simp [profile, x, y, 𝒯.τ_pos.le],
    ← curveEdgePart, T.Phi_leaf_inf_top_eq_tip 𝒱 s h a (T.measurable a) le_rfl] at inf
  rw [inf, (T.isDistrib 𝒱 s h).corank_inf z (T.tip_mem_values 𝒱 s h a m₁ Set.inter_subset_left) (T.tip_mem_values 𝒱 s h a m₂ Set.sdiff_subset), sup_assoc, ← sup]
  simp [corank]

include 𝒱 in
theorem number_congr (T' : X.Tree κ) (up : ∀ a, T.up a = T'.up a) (e : ∀ a, T.S a = T'.S a) : T.number s = T'.number s := by
  let Z := X.root.source.sites ∪ ⋃ i, (X.leaf i).source.sites
  have d (T : X.Tree κ) : Disjoint Z (⋃ a, T.copy a '' 𝒯.B) := by simp [Z, T.root_apart, T.leaf_apart]
  obtain ⟨g, k⟩ := Site.exists_glue (fun a => 𝒯.countable.image (T.copy a)) (fun a => T'.copy a * (T.copy a)⁻¹) T.apart
    (by simpa [Set.image_image] using T'.apart)
  replace k (a x) (m : x ∈ 𝒯.B) : g (T.copy a x) = T'.copy a x := by simpa using k a _ ⟨x, m, rfl⟩
  obtain ⟨π, fix, move⟩ := Site.exists_glue₂ (S := Z) (X.root.source.countable.union (Set.countable_iUnion fun i => (X.leaf i).source.countable))
    (Set.countable_iUnion fun a => 𝒯.countable.image (T.copy a)) 1 g (d T)
    (by simpa only [Set.image_iUnion, Set.image_image, Set.image_congr (k _), Perm.coe_one, Set.image_id] using d T')
  have leaf (i) : (X.leaf i).source.sites ⊆ Z := fun x m => .inr (Set.mem_iUnion.2 ⟨i, m⟩)
  have o : On Z X.treeEdgeSum := sup_induction (On _).bot (fun _ a _ => (On _).sup a) fun i _ => On.mono (on_edge ..) (Set.union_subset Set.subset_union_left (leaf i))
  have t (a) : perm π (T.tip 𝒱 s a) = T'.tip 𝒱 s a := by
    simp only [tip, up, e]
    exact perm_value_of_fix 𝒱 (fun x m => fix x (leaf _ m)) (fun x m => (move _ (Set.mem_iUnion.2 ⟨a, x, m, rfl⟩)).trans (k a x m)) ..
  rw [T.number_eq 𝒱 s h, T'.number_eq 𝒱 s h, corank, ← (perm π).rk_eq]
  simp [-Emb.rk_eq, t, On.fixed (j.on o) fix, corank]

end Star.Tree

end SteinbergRankThree.Picard.Wild.TestTree
