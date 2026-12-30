import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.Flags

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {ι I m n : Type} [Fintype ι] [Finite m] [Finite n] {ε δ η : ℝ} {U V T : Set Site} {k : SubField Ω}
  {X R W A B W' A' B' C : Ω.Sub Unit}
set_option linter.unusedSectionVars false

theorem nearly_image {f : Ω.Map m n} {X Y} (h : exc (f.image X) Y ≤ ε) : Nearly ε fun x => x ∈ X → f x ∈ Y :=
  ((nearly h).comp f).mono fun x p l => p (Lin.Map.mem_image.2 ⟨x, l, rfl⟩)

theorem image_le_self {f : Ω.Map Unit Unit} (i : Indep f.graph X) : f.image X ≤ X := Lin.Map.image_le_iff.2 fun _ h => Lin.Map.mem_preimage.2 (apply_mem i h)

theorem apply_mem_of_range {f : Ω.Map m n} {Y} (h : f.range ≤ Y) (x) : f x ∈ Y := h (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩)

theorem exists_move_map {f : Ω.Map m n} (c : k f.graph) (u : ¬U.Countable) (v : V.Countable) (l : V ⊆ U) : ∃ g : Ω.Map m n, (zone k U).HasMap g ∧
    (∀ T ⊆ V, On Tᶜ f.graph → On Tᶜ g.graph) ∧ ∀ {X Y}, On V X → On V Y → exc (g.image X) Y = exc (f.image X) Y ∧ exc Y (g.image X) = exc Y (f.image X) := by
  obtain ⟨S, s, o⟩ := exists_on f.graph
  obtain ⟨g, fix, e⟩ := exists_perm_into u v s l
  refine ⟨(perm g : Emb Ω Ω).onMap f, ?_, fun T t p => ?_, fun {X Y} x y => ?_⟩
  · rw [Class.HasMap, ← Hom.map_graph]; exact ⟨k.perm_mem g c, On.mono (On.image o g) e⟩
  · simpa [Set.image_compl_eq g.bijective, Site.image_of_fix fun s h => fix s (t h)] using On.image p g
  rw [← (perm g : Emb Ω Ω).excess_hom_eq (f.image X), ← (perm g : Emb Ω Ω).excess_hom_eq Y (f.image X), Hom.map_image, On.fixed x fix, On.fixed y fix]; simp

theorem exists_map_onto (h : k.Rich) (u : ¬U.Countable) {X : Ω.Sub m} {Y : Ω.Sub n} (x : zone k U X) (y : zone k U Y) (l : rk Y ≤ rk X) :
    ∃ f : Ω.Map m n, (zone k U).HasMap f ∧ f.range ≤ Y ∧ f.image X = Y := by
  obtain ⟨f, c, r, e⟩ := h.exists_general_map (Y := fun _ : Unit => X) (fun _ => le_baseConstantPart x.1) y.1
  obtain ⟨S, a, s, p⟩ := On.exists_countable x.2; obtain ⟨T, b, t, q⟩ := On.exists_countable y.2
  obtain ⟨g, z, -, eq⟩ := exists_move_map c u (s.union t) (Set.union_subset a b)
  have := eq_of_le_of_rk_le ((f.image_mono (le_top (a := X))).trans r) (by simpa [e ()])
  have r : g.range ≤ Y := by rwa [← excess_eq_zero₂, (eq (Class.top _) (On.inr q)).1, excess_eq_zero₂]
  exact ⟨g, z, r, ((g.image_mono le_top).trans r).antisymm (by rw [← excess_eq_zero₂, (eq (On.inl p) (On.inr q)).2, this, excess_self₃])⟩

theorem rk_finset {Z : ι → Set Site} {W : ι → Ω.Sub Unit} (d : Pairwise fun i j => Disjoint (Z i) (Z j)) (w : ∀ i, On (Z i) (W i)) (s : Finset ι) :
    rk (s.inf W) = ∏ i ∈ s, rk (W i) := by simpa using quotRank_inf_sup_eq_prod d w (fun _ => Class.bot _) s

theorem exists_product {Z : ι → Set Site} {θ : ι → Ω.Map Unit Unit} {W : ι → Ω.Sub Unit} (d : Pairwise fun i j => Disjoint (Z i) (Z j))
    (o : ∀ i, (On (Z i)).HasMap (θ i)) (w : ∀ i, On (Z i) (W i)) (r : ∀ i, (θ i).range ≤ W i) : ∃ f : Ω.Map Unit Unit,
      (∀ K : Class Ω, (∀ i, K.HasMap (θ i)) → K.HasMap f) ∧ f.range ≤ univ.inf W ∧
      (∀ {i X Y η}, On (Z i) X → On (Z i) Y → exc ((θ i).image X) Y ≤ η * rk (W i) → exc (f.image X) Y ≤ η * rk (univ.inf W)) ∧
      ∀ {X : ι → Ω.Sub Unit} {η}, (∀ i, On (Z i) (X i)) → (∀ i, exc (W i) ((θ i).image (X i)) ≤ η * rk (W i)) →
        exc (univ.inf W) (f.image (univ.inf X)) ≤ Fintype.card ι * (η * rk (univ.inf W)) := by
  classical
  have key (s : Finset ι) : ∃ f : Ω.Map Unit Unit, (∀ K : Class Ω, (∀ i ∈ s, K.HasMap (θ i)) → K.HasMap f) ∧
      ∀ X : ι → Ω.Sub Unit, (∀ i, On (Z i) (X i)) → f.image (s.inf X) = s.inf fun i => (θ i).image (X i) := by
    induction s using cons_induction with
    | empty => exact ⟨1, by simp, by simp⟩
    | cons i s n ih =>
      obtain ⟨f, c, e⟩ := ih
      refine ⟨θ i * f, fun K h => .comp (h i (by simp)) (c K fun j l => h j (by simp [l])), fun X x => ?_⟩
      rw [inf_cons, inf_cons, ← e X x, image_mul (o i) (x i) (c _ fun j l => On.compl (o j) (d (by grind)))
        (Class.finsetInf _ fun j l => On.compl (x j) (d (by grind)))]
  obtain ⟨f, c, e⟩ := key univ
  have one {i X Y η} (x : On (Z i) X) (y : On (Z i) Y) (h : exc X Y ≤ η * rk (W i)) : exc (X ⊓ (univ.erase i).inf W) Y ≤ η * rk (univ.inf W) := by
    rw [excess_inf_eq_mul_rank x y (Class.finsetInf _ fun j l => On.compl (w j) (d (by grind))), rk_finset d w univ, ← mul_prod_erase _ _ (mem_univ i), ← rk_finset d w, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by simp)
  have into (i X) := ((θ i).image_mono (le_top (a := X))).trans (r i)
  refine ⟨f, fun K h => c K fun i _ => h i, by simpa using (e _ fun _ => Class.top _).trans_le (inf_mono_fun fun i _ => into i _), fun {i X Y η} x y h => ?_,
    fun x h => ?_⟩
  · refine (excess_mono₃ (.trans (f.image_mono (Finset.le_inf (by aesop))) ((e (fun j => if j = i then X else ⊤) (by aesop)).trans_le (le_inf
      ((inf_le (mem_univ i)).trans (by simp)) (Finset.le_inf fun j _ => (inf_le (mem_univ j)).trans (into ..))))) le_rfl).trans (one ((o i).image x) y h)
  rw [e _ x]
  exact (Nearly.all fun i => nearly (one (w i) ((o i).image (x i)) (h i))).excess_le_of_nearly (by simp +contextual [-Lin.Map.mem_image])

theorem exists_product_off {Z : ι → Set Site} {θ : ι → Ω.Map Unit Unit} {W : ι → Ω.Sub Unit} (d : Pairwise fun i j => Disjoint (Z i) (Z j))
    (z : ∀ i, (Z i).Countable) (u : U.Countable) (o : ∀ i, (zone k (Z i ∩ U)ᶜ).HasMap (θ i)) (w : ∀ i, On (Z i) (W i)) (r : ∀ i, (θ i).range ≤ W i) :
    ∃ f : Ω.Map Unit Unit, (zone k Uᶜ).HasMap f ∧ f.range ≤ univ.inf W ∧
      (∀ {i X Y η}, On (Z i) X → On (Z i) Y → exc ((θ i).image X) Y ≤ η * rk (W i) → exc (f.image X) Y ≤ η * rk (univ.inf W)) ∧
      ∀ {X : ι → Ω.Sub Unit} {η}, (∀ i, On (Z i) (X i)) → (∀ i, exc (W i) ((θ i).image (X i)) ≤ η * rk (W i)) →
        exc (univ.inf W) (f.image (univ.inf X)) ≤ Fintype.card ι * (η * rk (univ.inf W)) := by
  obtain ⟨H, big, dis⟩ := exists_zones (V := (Z · \ U)) u (fun i => (z i).mono Set.sdiff_subset) (fun _ => Set.disjoint_sdiff_right)
    fun i j n => (d n).mono Set.sdiff_subset Set.sdiff_subset
  choose g a b e using fun i => exists_move_map (U := Z i ∪ H i) (o i).1 (fun h => (big i).2.1 (h.mono (by simp))) (z i) (by simp)
  obtain ⟨f, cl, range, one, all⟩ := exists_product (θ := g) (W := W) (fun i j n => by
    have a := d n; have b := dis n; have c := (big i).1; have e := (big i).2.2; have f := (big j).1; have g := (big j).2.2; clear * - a b c e f g; sites)
    (a · |>.2) (fun i => On.inl (w i)) fun i => by rw [← excess_eq_zero₂, (e i (Class.top _) (w i)).1, excess_eq_zero₂]; exact r i
  exact ⟨f, cl _ fun i => ⟨(a i).1, On.mono (On.inter (a i).2 (b i _ (by simp) (o i).2)) (by have := (big i).2.2; clear * - this; sites)⟩, range,
    fun x y h => one (On.inl x) (On.inl y) ((e _ x y).1.trans_le h), fun x h => all (On.inl <| x ·) fun i => (e i (x i) (w i)).2.trans_le (h i)⟩

theorem quotRank_image_sup_le {f : Ω.Map Unit Unit} {A A' : ι → Ω.Sub Unit} (h : ∀ i, exc (f.image (A i)) (A' i) ≤ ε) :
    exc (f.image (univ.sup A)) (univ.sup A') ≤ Fintype.card ι * ε := by
  suffices ∀ s : Finset ι, exc (f.image (s.sup A)) (s.sup A') ≤ #s * ε from this _
  intro s
  induction s using cons_induction with
  | empty => simp
  | cons i s _ ih => grw [sup_cons, sup_cons, f.image_sup, excess_sup_sup, h, ih]; simp [add_mul, add_comm]

def Sends (k : SubField Ω) (T : Set Site) (C W A B W' A' B' : Ω.Sub Unit) (ε : ℝ) : Prop := ∃ f : Ω.Map Unit Unit, (zone k Tᶜ).HasMap f ∧ f.range ≤ C ∧
  exc W' (f.image W) ≤ ε ∧ exc (f.image A) A' ≤ ε ∧ exc (f.image B) B' ≤ ε

theorem Sends.trans {W₁ A₁ B₁} : Sends k T X W A B W₁ A₁ B₁ ε → Sends k T C W₁ A₁ B₁ W' A' B' δ → Sends k T C W A B W' A' B' (ε + δ)
  | ⟨f, c, _, w, a, b⟩, ⟨g, c', r, w', a', b'⟩ => by
    refine ⟨g.comp f, c'.comp c, ?_⟩
    simp only [Lin.Map.range, Lin.Map.image_comp]
    exact ⟨(g.image_mono le_top).trans r, by grw [excess_triangle₄ _ (g.image W₁), g.excess_image_le₄, w, w', add_comm],
      by grw [excess_triangle₄ _ (g.image A₁), g.excess_image_le₄, a, a'], by grw [excess_triangle₄ _ (g.image B₁), g.excess_image_le₄, b, b']⟩

def Formula (k : SubField Ω) (T : Set Site) (X R W A B : Ω.Sub Unit) (ε : ℝ) : Prop :=
  ∃ q : Ω.Map Unit Unit, (zone k Tᶜ).HasMap q ∧ exc ((1 - q).image (W ⊓ X)) A ≤ ε ∧ exc (q.image (W ⊓ R)) B ≤ ε

namespace Formula

theorem mono (w : W' ≤ W) (a : A ≤ A') (b : B ≤ B') (e : ε ≤ δ) : Formula k T X R W A B ε → Formula k T X R W' A' B' δ
  | ⟨q, c, x, y⟩ => ⟨q, c, by grw [w, ← a, x, e], by grw [w, ← b, y, e]⟩

theorem le (h : Formula k T X R W A B ε) (e : ε ≤ δ) : Formula k T X R W A B δ := h.mono le_rfl le_rfl le_rfl e

theorem mul (h : Formula k T X R W A B ε) (u : U.Countable) (t : T ⊆ U) (o : On U X ∧ On U R ∧ On U W ∧ On U A ∧ On U B) (c : On Uᶜ C) :
    Formula k T X R (W ⊓ C) A B (ε * rk C) := by
  obtain ⟨q, z, x, y⟩ := h
  obtain ⟨V, l, v, c⟩ := On.exists_countable c
  obtain ⟨S, s, p⟩ := exists_on q.graph
  obtain ⟨g, fix, e⟩ := exists_perm_into (not_countable_compl v) u s (Set.subset_compl_comm.1 l)
  obtain ⟨ox, or, ow, oa, ob⟩ := o
  have key {q : Ω.Map Unit Unit} {X A} (p : (On S).HasMap q) (x : On U X) (a : On U A) (h : exc (q.image (W ⊓ X)) A ≤ ε) :
      exc (((perm g : Emb Ω Ω).onMap q).image (W ⊓ C ⊓ X)) A ≤ ε * rk C := by
    have := On.mono (On.image p g) e
    rw [Hom.map_graph] at this
    rw [← (perm g : Emb Ω Ω).excess_hom_eq, Hom.map_image, On.fixed a fix, On.fixed (Class.inf _ ow x) fix] at h
    rw [inf_right_comm, image_inf (by sites) (by sites), excess_inf_eq_mul_rank (U := Vᶜ) (by sites) (by sites) (by sites)]
    exact mul_le_mul_of_nonneg_right h (by simp)
  refine ⟨_, ?_, by simpa using key (.sub .one p) ox oa x, key p or ob y⟩
  rw [Class.HasMap, ← Hom.map_graph]
  exact ⟨k.perm_mem g z.1, by simpa [Set.image_compl_eq g.bijective, Site.image_of_fix fun s h => fix s (t h)] using On.image z.2 g⟩

variable (rich : k.Rich) (u : U.Countable) (t : T ⊆ U) (x : On U X) (r : On U R)
include rich u t x r

theorem sup (w : zone k Uᶜ W) (w' : zone k Uᶜ W') : Formula k T X R W A B ε → Formula k T X R W' A B δ → Formula k T X R (W ⊔ W') A B (ε + δ)
  | ⟨p, c, a, b⟩, ⟨q, c', a', b'⟩ => by
    obtain ⟨s, z, i, -, j⟩ := (roomy_zone rich (not_countable_compl u)).exists_section .one w' w
    have cs := z.mono (zone_mono (Set.compl_subset_compl.2 t))
    have key {p q : Ω.Map Unit Unit} {X A} (x : On U X) (a : exc (p.image (W ⊓ X)) A ≤ ε) (b : exc (q.image (W' ⊓ X)) A ≤ δ) :
        exc ((p * (1 - s) + q * s).image ((W ⊔ W') ⊓ X)) A ≤ ε + δ := (((nearly_image a).comp (1 - s)).and ((nearly_image b).comp s)).excess_image_le_of_nearly fun y h ⟨a, b⟩ =>
      have := apply_mem (On.indep_compl x z.2).symm h.2; add_mem (a ⟨j y (by simpa using h.1), sub_mem (H := X) h.2 this⟩) (b ⟨i y, this⟩)
    exact ⟨_, .add (c.comp (.sub .one cs)) (c'.comp cs), by convert key x a a' using 3; simp only [← Lin.Map.mul_eq_comp]; noncomm_ring, key r b b'⟩

theorem finsetSup {W : I → Ω.Sub Unit} (w : ∀ i, zone k Uᶜ (W i)) (h : ∀ i, Formula k T X R (W i) A B ε) (s : Finset I) :
    Formula k T X R (s.sup W) A B (#s * ε) := by
  induction s using cons_induction with
  | empty => exact ⟨0, .zero, by simp [excess_eq_zero₂.2]⟩
  | cons i s _ ih => simpa [add_mul, add_comm] using (h i).sup rich u t x r (w i) (Class.finsetSup _ fun i _ => w i) ih

theorem push {f : Ω.Map Unit Unit} (c : (zone k Uᶜ).HasMap f) (w : zone k Uᶜ W) (onto : exc W' (f.image W) ≤ δ) (fa : exc (f.image A) A' ≤ δ)
    (fb : exc (f.image B) B' ≤ δ) : Formula k T X R W A B ε → Formula k T X R W' A' B' (ε + 2 * δ)
  | ⟨q, z, a, b⟩ => by
    obtain ⟨s, cs, i, -, j⟩ := (roomy_zone rich (not_countable_compl u)).exists_section c w (Class.bot _)
    have l := zone_mono (k := k) (Set.compl_subset_compl.2 t)
    have key {q : Ω.Map Unit Unit} {X A A'} (x : On U X) (a : exc (q.image (W ⊓ X)) A ≤ ε) (b : exc (f.image A) A' ≤ δ) :
        Nearly (ε + 2 * δ) fun y => y ∈ W' ⊓ X → y = f (s y) ∧ f (q (s y)) ∈ A' :=
      (((((nearly_image a).and ((nearly_image b).comp q)).comp s).and (nearly onto)).le (le_of_eq (by ring))).mono fun y ⟨⟨a, b⟩, c⟩ h =>
        ⟨by simpa [sub_eq_zero] using j y (inr (c h.1)), b (a ⟨i y, apply_mem (On.indep_compl x cs.2).symm h.2⟩)⟩
    exact ⟨f * q * s, ((c.mono l).comp z).comp (cs.mono l), (key x a fa).excess_image_le_of_nearly fun y h p => by simpa [← (p h).1] using (p h).2,
      (key r b fb).excess_image_le_of_nearly fun y h p => (p h).2⟩

theorem sends {Z Q : ι → Set Site} {W A B W' A' B' : ι → Ω.Sub Unit} (d : Pairwise fun i j => Disjoint (Z i) (Z j)) (z : ∀ i, (Z i).Countable)
    (q : ∀ i, Z i ∩ U ⊆ Q i) (c : On U C) (w : ∀ i, zone k Uᶜ (W i))
    (o : ∀ i, On (Z i) (W i) ∧ On (Z i) (A i) ∧ On (Z i) (B i) ∧ On (Z i) (W' i) ∧ On (Z i) (A' i) ∧ On (Z i) (B' i))
    (s : ∀ i, Sends k (Q i) (W' i) (W i) (A i) (B i) (W' i) (A' i) (B' i) (η * rk (W' i))) (h : Formula k T X R (univ.inf W) (C ⊔ univ.sup A) (univ.sup B) ε) :
    Formula k T X R (univ.inf W') (C ⊔ univ.sup A') (univ.sup B') (ε + 2 * (Fintype.card ι * (η * rk (univ.inf W')))) := by
  choose θ mem range onto a b using s
  obtain ⟨f, cl, -, one, all⟩ := exists_product_off d z u (fun i => (mem i).mono (zone_mono (Set.compl_subset_compl.2 (q i)))) (o · |>.2.2.2.1) range
  refine h.push rich u t x r cl (Class.finsetInf _ fun i _ => w i) (all (o · |>.1) onto) ?_ (quotRank_image_sup_le fun i => one (o i).2.2.1 (o i).2.2.2.2.2 (b i))
  grw [f.image_sup, excess_sup_sup, excess_eq_zero₂.2 (image_le_self (On.indep_compl c cl.2).symm), zero_add]
  exact quotRank_image_sup_le fun i => one (o i).2.1 (o i).2.2.2.2.1 (a i)

end Formula
end SteinbergForms.Cycle.Split
