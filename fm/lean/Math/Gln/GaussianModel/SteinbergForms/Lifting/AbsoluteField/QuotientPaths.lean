import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.TwoPathTests
import Gln.GaussianModel.SteinbergForms.Cycles.PathPairs

noncomputable section

namespace SteinbergForms.Lifting.Field
open Finset GaussianFoundations GaussianFoundations.Galois Maass SteinbergForms.Cycle Factors
open RankTwoForms (ValuedField)
open scoped Classical

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {α β : Type} {U V : Set Site} {v : ℝ}

variable (Ω G P α) in
structure Arm where
  stop : Stop Ω G P Unit
  path : List (Stop Ω G P Unit)
  (source rel : α)

theorem exists_take (l : List α) (s : Finset α) (h : ∀ x ∈ s, x ∈ l) : ∃ k ≤ #s, (∀ x ∈ l.take k, x ∈ s) ∧ ∀ x ∈ s, x ∈ l.take k ∨ x ∈ l.drop (k + 1) := by
  induction l generalizing s with
  | nil => exact ⟨0, by simp, by simp, by simpa using h⟩
  | cons a l ih =>
    by_cases m : a ∈ s; swap; exact ⟨0, by simp, by simp, by grind⟩
    obtain ⟨k, le, p, q⟩ := ih (s.erase a) (by grind)
    exact ⟨k + 1, le.trans_lt (card_erase_lt_of_mem m), by grind, by grind⟩

namespace Arm
variable (a b : Arm Ω G P α) (M : Tuple Ω G P Unit) (g g' : G)

@[simps] def map (f : α → β) : Arm Ω G P β := ⟨a.stop, a.path, f a.source, f a.rel⟩

def pathDiagonals : List (Ω.Sub Unit) := edges a.stop a.path ++ [(a.path.getLastD a.stop).edgeDiagonal M id fun _ => g]
abbrev sites : Set Site := sitesOf (a.stop :: a.path)
abbrev take (k : ℕ) : Arm Ω G P α := { a with path := a.path.take k }

theorem take_eq_edges_and_drop_on_sites {k} (l : k ≤ a.path.length) : (a.pathDiagonals M g).take k = edges a.stop (a.path.take k) ∧
    ∀ x ∈ (a.pathDiagonals M g).drop k, On (sitesOf ((a.stop :: a.path).drop k) ∪ M.sites) x := by
  obtain ⟨T, p, s, r⟩ := a
  induction p generalizing T k with
  | nil => obtain rfl : k = 0 := by simpa using l
           simpa [pathDiagonals] using T.on_path_relations ..
  | cons T' p h =>
    obtain _ | k := k; swap
    · simpa [pathDiagonals, -List.getLastD_eq_getLast?, List.getLastD_cons] using h T' (k := k) (by simpa using l)
    refine ⟨rfl, List.forall_mem_cons.2 ⟨On.mono (T.on_path_relations ..) (by simp; grind), fun x m => On.mono ((h T' (k := 0) (by simp)).2 x ?_) (by simp; grind)⟩⟩
    rwa [List.getLastD_cons] at m

theorem const_starRelations (p : IsPath F v M.sites (a.stop :: a.path)) (m : ∀ i, M.frame i ∈ F.frames) (w : ∀ i k, 1 ≤ (M.frame i).width k) :
    ∀ x ∈ a.pathDiagonals M g, F.const x := by
  obtain ⟨T, l, s, r⟩ := a
  induction l generalizing T with
  | nil => simpa [pathDiagonals] using T.const_starRelations _ _ _ p.1.mem m p.2.1.symm (p.1.fits p.1) fun i => p.1.fits_of i (m _) (w _)
  | cons T' l h =>
    refine List.forall_mem_cons.2 ⟨T.const_starRelations _ _ _ p.1.mem p.2.2.1.mem (p.2.2.2.1.mono_left le_sup_right) (p.1.fits p.1) (p.1.fits p.2.2.1), ?_⟩
    rw [List.getLastD_cons]; exact h T' (p.2.2.anti le_sup_left)

theorem const_spaces {l : List (Stop Ω G P Unit)} (p : IsPath F v U l) : F.const (spaces l) := by
  induction l generalizing U with
  | nil => exact F.const.top
  | cons T l h => exact F.const.inf (T.const_space p.1.mem) (h p.2.2)

section
variable [Lattice α] (φ : Ω.Sub Unit → α)

def top : α := a.source ⊓ φ (spaces (a.stop :: a.path))
def marks : Finset α := (a.rel :: (a.pathDiagonals M g).map φ).toFinset

def inner : Finset α := (a.rel :: (edges a.stop a.path).map φ).toFinset

def whole : α := a.top φ ⊓ φ M.space ⊓ b.top φ

def both : Finset α := a.marks M 1 φ ∪ b.marks M g φ

def Flat (E ξ : α) : Prop := Distributes ((a.top φ ⊓ (φ M.space ⊓ E) ⊓ ·) '' (insert ξ (a.marks M 1 φ) : Finset α))
def ends [OrderBot α] (E ξ : α) : α := (insert ξ (a.marks M 1 φ)).sup (a.top φ ⊓ (φ M.space ⊓ E) ⊓ ·)

def Flat₂ : Prop := Distributes ((a.whole b M φ ⊓ ·) '' (a.both b M g φ : Set α))

def null [OrderBot α] : α := (a.both b M g φ).sup (a.whole b M φ ⊓ ·)

omit [Lattice α] in
theorem marks_map (f : α → β) {ψ} (h : ∀ x ∈ a.pathDiagonals M g, f (φ x) = ψ x) : (a.map f).marks M g ψ = (a.marks M g φ).image f := by
  change ∀ x ∈ (a.map f).pathDiagonals M g, _ at h
  rw [marks, ← List.map_congr_left h]; ext; simp [marks, pathDiagonals, or_and_right, exists_or, eq_comm]

end
end Arm

variable {n : ℕ} [NeZero n] {K K' : Lin} [Tensor K] [ValuedField K] [Tensor K'] {κ I : Type} (𝒰 : Ultrafilter I) (R : Factors n K κ) (w : κ → ℝ)
  (j : PartialFieldEmb F.const K)

abbrev steady (X : Ω.Sub Unit) : I → Family K κ := fun _ _ => j X

structure Leg (Z : Set Site) (j' : PartialFieldEmb F.const K') extends Values 𝒰 R w K' where
  site : Site ↪ Site
  fix : ∀ s ∉ Z, site s = s
  lies {U : Set Site} {X : I → Family K κ} : R.Reg 𝒰 w U X → On (site '' U) (Φ X)
  emb : SitedFieldEmbedding (FieldUltrapower 𝒰 K) K'
  agrees {ι : Type} [Finite ι] {X : Ω.Sub ι} : F.const X → emb (udiag 𝒰 K (j X)) = j' X
  plain {X : I → K.Sub Unit} : (∀ i, On Zᶜ (X i)) → Φ (fun i _ => X i) = emb (ulim 𝒰 X)

variable {𝒰 R w j} in
theorem Leg.const {Z} {j' : PartialFieldEmb F.const K'} (L : Leg 𝒰 R w j Z j') {X : Ω.Sub Unit} (c : F.const X) (o : On Zᶜ X) : L.Φ (steady j X) = j' X :=
  (L.plain fun _ => j.on c o).trans (by simpa using L.agrees c)

namespace Arm
variable (a b : Arm Ω G P (I → Family K κ)) {M : Tuple Ω G P Unit} {g : G} {Z : Set Site} {x : ℝ}

structure Sound (U : Set Site) (v : ℝ) : Prop where
  path : IsPath F v U (a.stop :: a.path)
  plain : R.Plain a.sites
  long : n < a.path.length
  source : R.Reg 𝒰 w U a.source
  le : a.rel ≤ a.source ⊓ steady j a.stop.space
  short : ∀ k ≤ n, R.Reg 𝒰 w (U ∪ (a.take k).sites) (((a.take k).inner (steady j)).sup ((a.take k).top (steady j) ⊓ ·))

variable (M g) in
def Pairs (x : ℝ) : Prop := ∃ U y z, R.Test (𝒰 : Filter I) w U (a.whole b M (steady j)) y ∧ R.Test (𝒰 : Filter I) w U (a.null b M g (steady j)) z ∧ x = (y - z) / M.unit

variable (M) in
def Meets (E ξ : I → K.Sub Unit) (x : ℝ) : Prop := ∃ U y z, R.Test (𝒰 : Filter I) w U (a.top (steady j) ⊓ (steady j M.space ⊓ fun i _ => E i)) y ∧
  R.Test (𝒰 : Filter I) w U (a.ends M (steady j) (fun i _ => E i) fun i _ => ξ i) z ∧ x = (y - z) / M.unit

variable {𝒰 R w j a b} (h : a.Sound 𝒰 R w j U v) (r : R.Regular (𝒰 : Filter I) w)

theorem _root_.SteinbergForms.Lifting.Field.Factors.Side.mono {W X s} (h : R.Side 𝒰 w U V X s) (l : V ⊆ W) : R.Side 𝒰 w U W X s := ⟨h.1, fun t k c =>
  let ⟨U, a, b, X, Y, e, o, u, s, q, z⟩ := h.2 t k c; ⟨U, a, b, X, Y, e, o, u, s, q, fun P m n i => (z P m n i).imp_left (On.mono · (Set.union_subset_union_right _ l))⟩⟩

theorem const_steady {X : Ω.Sub Unit} (c : F.const X) (o : On U X) : Const U (steady j X : I → Family K κ) := fun _ => ⟨j.on c o, fun _ => rfl⟩

namespace Sound
include h

theorem countable : U.Countable := h.source.elim fun _ h => h.countable
theorem rel : R.Reg 𝒰 w (U ∪ a.stop.sites) a.rel := by simpa [inner, top, sites, inf_eq_right.2 h.le] using h.short 0 (by simp)

variable (m : ∀ i, M.frame i ∈ F.frames) (wide : ∀ i k, 1 ≤ (M.frame i).width k) (d : Disjoint a.sites M.sites)
include r m wide d

theorem side (g) : R.Side 𝒰 w (U ∪ a.sites) M.sites (a.top (steady j)) (a.marks M g (steady j)) := by
  refine ⟨h.countable.union (countable_sitesOf _), fun t l few => ?_⟩
  obtain ⟨k, le, sub, rest⟩ := exists_take _ t fun _ m => List.mem_toFinset.1 (l m)
  have len : k ≤ a.path.length := by have := h.long; omega
  have c := a.const_starRelations M g (h.path.off d.symm) m wide
  have e := List.take_append_drop k (a.stop :: a.path)
  obtain ⟨p, q⟩ := isPath_append.1 (e.symm ▸ h.path)
  have all : a.sites = _ := (congrArg sitesOf e).symm.trans sitesOf_append
  have diff : (U ∪ a.sites) \ (U ∪ sitesOf ((a.stop :: a.path).take k)) = sitesOf ((a.stop :: a.path).drop k) := by
    rw [all, ← Set.union_assoc, Set.union_sdiff_cancel_left q.disjoint.le_bot]
  refine ⟨U ∪ sitesOf ((a.stop :: a.path).take k), all ▸ Set.union_subset_union_right _ le_sup_left, ?_⟩
  rw [diff]
  refine ⟨fun c => (h.plain c).mono_left (all ▸ le_sup_right), a.source ⊓ steady j (spaces ((a.stop :: a.path).take k)), _, ?_,
    const_steady (j := j) (const_spaces q) (on_spaces _), ((a.rel :: (a.pathDiagonals M g).map (steady j)).take k).toFinset, fun _ m => sub _ (List.mem_toFinset.1 m), ?_,
      fun X m z => ?_⟩
  · rw [inf_assoc]; exact congrArg _ (funext₂ fun _ _ => .trans (by rw [← spaces_append, e]) (j.map_inf (const_spaces p) (const_spaces q)))
  · obtain _ | k := k
    · refine ⟨by convert h.source using 1 <;> simp [Pi.le_def], ?_, by simp⟩
      simpa [Pi.inf_def, Pi.bot_def] using h.source.apart r (reg_const (S := ∅) (X := fun _ => ⊥) (by simp) (fun _ => by simp) fun _ => Class.bot _) (by simp)
    have take := (a.take_eq_edges_and_drop_on_sites M g (k := k) (by omega)).1
    simp only [List.take_succ_cons, ← List.map_take, take] at p ⊢
    refine ⟨h.source.apart r (reg_const (countable_sitesOf _) (fun c => (h.plain c).mono_left (all ▸ le_sup_left)) fun _ => j.on (const_spaces p) (on_spaces _))
      p.disjoint, by convert! h.short k (by omega), ?_⟩
    simp only [List.mem_toFinset, List.forall_mem_cons, List.forall_mem_map]
    exact ⟨fun _ _ => On.mono (h.rel.lies ..) (Set.union_subset_union_right _ le_sup_left),
      fun X m _ _ => On.inr (j.on (c X (List.mem_of_mem_take (take ▸ m))) (on_edges m))⟩
  obtain ⟨X, x, rfl⟩ := List.mem_map.1 (List.map_drop .. ▸ (rest X m).resolve_left (z ∘ List.mem_toFinset.2))
  exact const_steady (c X (List.mem_of_mem_drop x)) ((a.take_eq_edges_and_drop_on_sites M g len).2 X x)

variable [Countable I] {j' : PartialFieldEmb F.const K'} (L : Leg 𝒰 R w j Z j') (z : Disjoint Z a.sites)

theorem reg_marks {W X} (k : R.Reg 𝒰 w W X) (l : U ∪ a.sites ∪ M.sites ⊆ W) (p : R.Plain M.sites) : ∀ X ∈ a.marks M g (steady j), R.Reg 𝒰 w W X := by
  simp only [marks, List.mem_toFinset, List.forall_mem_cons, List.forall_mem_map]
  exact ⟨h.rel.mono r k (.trans (by simp [sites]; grind) l), fun X x => (reg_const ((countable_sitesOf _).union M.countable) (fun c => (h.plain c).union_left (p c))
    fun _ => j.on (a.const_starRelations M g (h.path.off d.symm) m wide X x) ((a.take_eq_edges_and_drop_on_sites M g (k := 0) (by simp)).2 X x)).mono r k (.trans (by simp [sites]; grind) l)⟩

include z in
omit r in
theorem marks_map (off : Disjoint Z M.sites) (g) : (a.map L.Φ).marks M g (j' ·) = (a.marks M g (steady j)).image L.Φ := by
  convert a.marks_map M g _ L.Φ fun X x => L.const (a.const_starRelations M g (h.path.off d.symm) m wide X x)
    (On.compl ((a.take_eq_edges_and_drop_on_sites M g (k := 0) (by simp)).2 X x) (z.union_right off))

end Sound
end Arm

variable {𝒰 R w j} [Countable I] (r : R.Regular (𝒰 : Filter I) w) {Z : Set Site} {j' : PartialFieldEmb F.const K'} {X Y : I → Family K κ} {s : Finset (I → Family K κ)}
include r

theorem Values.map_apart (L : Values 𝒰 R w K') (h : R.Reg 𝒰 w U X) (k : R.Reg 𝒰 w V Y) (d : Disjoint U V) : L.Φ (X ⊓ Y) = L.Φ X ⊓ L.Φ Y :=
  have m := h.apart r k d; (L.map_pair r (h.mono r m le_sup_left) (k.mono r m le_sup_right) m).1

theorem reg_all (q : ∀ u ⊆ s, #u ≤ n + 1 → R.Quot 𝒰 w U X u) (d : Distributes ((limit 𝒰 X ⊓ ·) '' (limit 𝒰 '' (s : Set (I → Family K κ))))) :
    ∀ Y ∈ latticeClosure (s.image (X ⊓ ·) : Set (I → Family K κ)), R.Reg 𝒰 w U Y :=
  reg_closure r _ (by simpa only [coe_image, Set.image_image, InfHomClass.map_inf] using d) fun t l c => by
    obtain ⟨t, k, i, rfl⟩ := exists_subset_injOn_image_eq_of_surjOn (f := (X ⊓ ·)) s t (by simpa [Set.SurjOn] using coe_subset.2 l)
    simpa using (q t k (card_image_of_injOn i ▸ c)).rel

theorem reg_sup (ne : s.Nonempty) (q : ∀ u ⊆ s, #u ≤ n + 1 → R.Quot 𝒰 w U X u) (d : Distributes ((limit 𝒰 X ⊓ ·) '' (limit 𝒰 '' (s : Set (I → Family K κ))))) :
    R.Reg 𝒰 w U X ∧ R.Reg 𝒰 w U (s.sup (X ⊓ ·)) := ⟨(q ∅ (by simp) (by simp)).top,
  reg_all r q d _ (isSublattice_latticeClosure.supClosed.finsetSup_mem ne fun _ m => subset_latticeClosure (mem_image_of_mem _ m))⟩

theorem Values.spec (L : Values 𝒰 R w K') (ne : s.Nonempty) (q : ∀ u ⊆ s, #u ≤ n + 1 → R.Quot 𝒰 w U X u) (reg : ∀ Y ∈ s, R.Reg 𝒰 w U Y)
    (d : Distributes ((limit 𝒰 X ⊓ ·) '' (limit 𝒰 '' (s : Set (I → Family K κ))))) :
    Distributes ((L.Φ X ⊓ ·) '' (L.Φ '' s)) ∧ R.Reg 𝒰 w U (s.sup (X ⊓ ·)) ∧ L.Φ (s.sup (X ⊓ ·)) = s.sup (L.Φ X ⊓ L.Φ ·) := by
  have all := reg_all r q d
  replace d : Distributes (limit 𝒰 '' (s.image (X ⊓ ·) : Set (I → Family K κ))) := by simpa only [coe_image, Set.image_image, InfHomClass.map_inf] using d
  have e Y (m : Y ∈ s) := (L.map_pair r (q ∅ (by simp) (by simp)).top (reg Y m) (all _ (subset_latticeClosure (mem_image_of_mem _ m)))).1
  have sup : s.sup (X ⊓ ·) = (s.image (X ⊓ ·)).sup id := by simp
  refine ⟨?_, all _ (isSublattice_latticeClosure.supClosed.finsetSup_mem ne fun _ m => subset_latticeClosure (mem_image_of_mem _ m)), ?_⟩
  · simpa only [coe_image, Set.image_image, Set.image_congr fun Y m => e Y (mem_coe.1 m)] using L.distributes r all d
  rw [sup, L.map_sup r all (ne.image _), sup_image]; exact sup_congr rfl e

namespace Arm.Sound
variable {a b : Arm Ω G P (I → Family K κ)} {M : Tuple Ω G P Unit} {g : G} (h : a.Sound 𝒰 R w j U v) (L : Leg 𝒰 R w j Z j') (z : Disjoint Z a.sites)
include h z

theorem top : R.Reg 𝒰 w (U ∪ a.sites) (a.top (steady j)) ∧ L.Φ (a.top (steady j)) = (a.map L.Φ).top (j' ·) :=
  have k : R.Reg 𝒰 w _ (steady j _) := reg_const (countable_sitesOf _) h.plain fun _ => j.on (const_spaces h.path) (on_spaces _)
  ⟨h.source.apart r k h.path.disjoint, (L.map_apart r h.source k h.path.disjoint).trans (congrArg _ (L.const (const_spaces h.path) (On.compl (on_spaces _) z)))⟩

variable (m : ∀ i, M.frame i ∈ F.frames) (wide : ∀ i k, 1 ≤ (M.frame i).width k) (p : R.Plain M.sites) (off : Disjoint Z M.sites) (d : Disjoint (U ∪ a.sites) M.sites)
include m wide p off d

omit z off in
theorem quot {E ξ : I → K.Sub Unit} (c : V.Countable) (plain : R.Plain V) (d' : Disjoint (U ∪ a.sites) V) (o : ∀ i, On V (E i)) (o' : ∀ i, On (M.sites ∪ V) (ξ i)) :
    ∀ u ⊆ insert (fun i _ => ξ i) (a.marks M 1 (steady j)), #u ≤ n + 1 →
      R.Quot 𝒰 w (U ∪ a.sites ∪ (M.sites ∪ V)) (a.top (steady j) ⊓ (steady j M.space ⊓ fun i _ => E i)) u := by
  have e := d.mono_left le_sup_right
  have pl : R.Plain (M.sites ∪ V) := fun c => (p c).union_left (plain c)
  have zero {X} (o : On ∅ X) : R.Reg 𝒰 w ∅ fun _ _ => X := reg_const (by simp) (fun _ => by simp) fun _ => o
  have q u (l : u ⊆ insert (fun i _ => ξ i) (a.marks M 1 (steady j))) := ((h.side r m wide e 1).mono (le_sup_left (b := V))).quot r (T := ∅) (Z' := ⊤)
    (t := {fun i _ => ξ i}) (A := steady j M.space ⊓ fun i _ => E i) ⟨by simp, fun t l _ => ⟨∅, le_rfl, fun _ => by simp, ⊤, ⊤, by simp,
      fun _ => ⟨Class.top _, fun _ => rfl⟩, ∅, by simp, ⟨zero (Class.top _), zero (Class.bot _), by simp⟩, fun _ m _ i => mem_singleton.1 (l m) ▸ ⟨On.inr (o' i), fun _ => rfl⟩⟩⟩
      (by simp) (by simpa only [Set.union_empty] using! d.union_right d') (M.countable.union c) pl (fun i => ⟨Class.inf _ (On.inl (j.on (M.const_space m) M.on_space)) (On.inr (o i)), fun _ => rfl⟩) (u := u) (l.trans (by simp [subset_iff]))
  simpa only [inf_top_eq, Set.union_empty] using! q

omit z off in
theorem reg_ends {E ξ : I → K.Sub Unit} (c : V.Countable) (plain : R.Plain V) (d' : Disjoint (U ∪ a.sites) V) (o : ∀ i, On V (E i)) (o' : ∀ i, On (M.sites ∪ V) (ξ i))
    (f : (a.map (limit 𝒰)).Flat M (fun X => limit 𝒰 (steady j X)) (fun _ => ulim 𝒰 E) fun _ => ulim 𝒰 ξ) :
    R.Reg 𝒰 w (U ∪ a.sites ∪ (M.sites ∪ V)) (a.top (steady j) ⊓ (steady j M.space ⊓ fun i _ => E i)) ∧
      R.Reg 𝒰 w (U ∪ a.sites ∪ (M.sites ∪ V)) (a.ends M (steady j) (fun i _ => E i) fun i _ => ξ i) := by
  rw [Flat, a.marks_map M 1 (steady j) _ fun _ _ => rfl] at f
  exact reg_sup r (insert_nonempty ..) (h.quot r m wide p d c plain d' o o') (by simpa [Arm.top, Set.image_insert_eq] using! f)

omit z off in
theorem reg_null {v'} (k : b.Sound 𝒰 R w j V v') (d' : Disjoint (V ∪ b.sites) M.sites) (apart : Disjoint (U ∪ a.sites) (V ∪ b.sites))
    (f : (a.map (limit 𝒰)).Flat₂ (b.map (limit 𝒰)) M g fun X => limit 𝒰 (steady j X)) :
    R.Reg 𝒰 w (U ∪ a.sites ∪ (V ∪ b.sites) ∪ M.sites) (a.whole b M (steady j)) ∧ R.Reg 𝒰 w (U ∪ a.sites ∪ (V ∪ b.sites) ∪ M.sites) (a.null b M g (steady j)) := by
  rw [Flat₂, both, a.marks_map M 1 (steady j) _ fun _ _ => rfl, b.marks_map M g (steady j) _ fun _ _ => rfl] at f
  exact reg_sup r (X := a.whole b M (steady j)) (s := a.both b M g (steady j)) ⟨a.rel, by simp [both, marks]⟩ (fun u l =>
    (h.side r m wide (d.mono_left le_sup_right) 1).quot r (k.side r m wide (d'.mono_left le_sup_right) g) apart (d.union_left d') M.countable p
      (const_steady (j := j) (M.const_space m) M.on_space) (u := u) (by convert! l)) (by simpa [Arm.top, Arm.whole, both, Set.image_union] using f)

theorem flat {E ξ : I → K.Sub Unit} (c : V.Countable) (plain : R.Plain V) (z' : Disjoint Z V) (d' : Disjoint (U ∪ a.sites) V) (o : ∀ i, On V (E i))
    (o' : ∀ i, On (M.sites ∪ V) (ξ i)) (f : (a.map (limit 𝒰)).Flat M (fun X => limit 𝒰 (steady j X)) (fun _ => ulim 𝒰 E) fun _ => ulim 𝒰 ξ) :
    (a.map L.Φ).Flat M (j' ·) (L.emb (ulim 𝒰 E)) (L.emb (ulim 𝒰 ξ)) ∧ Meets 𝒰 R w j a M E ξ
      ((rk ((a.map L.Φ).top (j' ·) ⊓ (j' M.space ⊓ L.emb (ulim 𝒰 E))) - rk ((a.map L.Φ).ends M (j' ·) (L.emb (ulim 𝒰 E)) (L.emb (ulim 𝒰 ξ)))) / M.unit) := by
  have e := d.mono_left le_sup_right
  have pl : R.Plain (M.sites ∪ V) := fun c => (p c).union_left (plain c)
  have x : R.Reg 𝒰 w _ (steady j _) := reg_const M.countable p fun _ => j.on (M.const_space m) M.on_space
  have y : R.Reg 𝒰 w (M.sites ∪ V) (steady j M.space ⊓ fun i _ => E i) := reg_const (M.countable.union c) pl fun i => Class.inf _ (On.inl (x.lies i 0)) (On.inr (o i))
  have q := h.quot r m wide p d c plain d' o o'
  have t := (q ∅ (by simp) (by simp)).top
  rw [Flat, a.marks_map M 1 (steady j) _ fun _ _ => rfl] at f
  obtain ⟨flat, ⟨_, test⟩, sup⟩ := L.spec r (insert_nonempty ..) q ((forall_mem_insert ..).2 ⟨(reg_const (M.countable.union c) pl o').mono r t le_sup_right,
    h.reg_marks r m wide e t (Set.union_subset_union_right _ le_sup_left) p⟩) (by simpa [Arm.top, Set.image_insert_eq] using! f)
  have whole : (a.map L.Φ).top (j' ·) ⊓ (j' M.space ⊓ L.emb (ulim 𝒰 E)) = L.Φ (a.top (steady j) ⊓ (steady j M.space ⊓ fun i _ => E i)) := by
    rw [L.map_apart r (h.top r L z).1 y (d.union_right d'), (h.top r L z).2, (L.map_pair r (x.mono r y le_sup_left) ((reg_const c plain o).mono r y le_sup_right) y).1,
      L.const (M.const_space m) (On.compl M.on_space off), L.plain fun i => On.compl (o i) z']
  obtain ⟨_, t⟩ := t
  rw [Flat, ends, whole, h.marks_map m wide e L z off, ← L.plain fun i => On.compl (o' i) (off.union_right z')]
  exact ⟨by simpa [Set.image_insert_eq] using flat, _, _, _, t, test, by rw [← L.rk_eq t, ← L.rk_eq test, sup]; simp only [sup_insert, sup_image]; rfl⟩

theorem flat₂ {v'} (k : b.Sound 𝒰 R w j V v') (z' : Disjoint Z b.sites) (d' : Disjoint (V ∪ b.sites) M.sites) (apart : Disjoint (U ∪ a.sites) (V ∪ b.sites))
    (f : (a.map (limit 𝒰)).Flat₂ (b.map (limit 𝒰)) M g fun X => limit 𝒰 (steady j X)) : (a.map L.Φ).Flat₂ (b.map L.Φ) M g (j' ·) ∧
      Pairs 𝒰 R w j a b M g ((rk ((a.map L.Φ).whole (b.map L.Φ) M (j' ·)) - rk ((a.map L.Φ).null (b.map L.Φ) M g (j' ·))) / M.unit) := by
  have e := d.mono_left le_sup_right
  have e' := d'.mono_left le_sup_right
  have c : R.Reg 𝒰 w _ (steady j _) := reg_const M.countable p fun _ => j.on (M.const_space m) M.on_space
  have q u (l : u ⊆ a.both b M g (steady j)) := (h.side r m wide e 1).quot r (k.side r m wide e' g) apart (d.union_left d') M.countable p
    (const_steady (j := j) (M.const_space m) M.on_space) (u := u) (by convert! l)
  have t := (q ∅ (by simp) (by simp)).top
  have whole : (a.map L.Φ).whole (b.map L.Φ) M (j' ·) = L.Φ (a.whole b M (steady j)) := by
    rw [whole, whole, L.map_apart r ((h.top r L z).1.apart r c d) (k.top r L z').1 (apart.union_left d'.symm), L.map_apart r (h.top r L z).1 c d,
      (h.top r L z).2, (k.top r L z').2, L.const (M.const_space m) (On.compl M.on_space off)]
  have eq : (a.map L.Φ).both (b.map L.Φ) M g (j' ·) = (a.both b M g (steady j)).image L.Φ := by
    rw [both, h.marks_map m wide e L z off, k.marks_map m wide e' L z' off]; ext; simp [both, or_and_right, exists_or]
  rw [Flat₂, both, a.marks_map M 1 (steady j) _ fun _ _ => rfl, b.marks_map M g (steady j) _ fun _ _ => rfl] at f
  obtain ⟨flat, ⟨y, test⟩, sup⟩ := L.spec r (X := a.whole b M (steady j)) (s := a.both b M g (steady j)) ⟨a.rel, by simp [both, marks]⟩ q
    (by simp only [both, mem_union]; exact fun X x => x.elim (h.reg_marks r m wide e t (by grind) p X) (k.reg_marks r m wide e' t (by grind) p X))
    (by simpa [Arm.top, Arm.whole, both, Set.image_union] using f)
  obtain ⟨x, t⟩ := t
  rw [Flat₂, null, whole, eq, coe_image, sup_image]
  exact ⟨flat, _, x, y, t, test, by rw [← L.rk_eq t, ← L.rk_eq test, sup]; rfl⟩

end Arm.Sound
end SteinbergForms.Lifting.Field
