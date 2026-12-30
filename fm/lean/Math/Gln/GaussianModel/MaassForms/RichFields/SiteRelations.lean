import Gln.GaussianModel.MaassForms.RichFields.Cancellation
import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice

namespace Maass.Sites
open GaussianFoundations Lin.Sub Equiv
variable {L : Lin} [Sited L] {ι κ α β : Type} [Finite ι] [Finite κ] [Finite α] {S T : Set Site} {X X' : L.Sub ι} {Y : L.Sub κ} {R : L.Sub (ι ⊕ κ)}
  {u : Ultrafilter Site} {g : Perm Site}

def Test (_ : Ultrafilter Site) : Prop := True

def Root (_ : Ultrafilter Site) : Prop := True

theorem test_root : Test u := trivial
grind_pattern test_root => Root u

def Hits (u : Ultrafilter Site) (S : Set Site) : Prop := S ∈ u

def avoiding (u : Ultrafilter Site) : Class L where
  Mem X := ∃ S ∉ u, On S X
  top := ⟨∅, by simp⟩
  inf := fun ⟨S, s, h⟩ ⟨T, t, h'⟩ => ⟨S ∪ T, by simp [s, t], (On _).inf (On.inl h) (On.inr h')⟩
  map := fun ⟨S, s, h⟩ => ⟨S, s, (On _).map h⟩
  comap := fun ⟨S, s, h⟩ => ⟨S, s, (On _).comap h⟩

def Avoids (u : Ultrafilter Site) (X : L.Sub ι) : Prop := avoiding u X

def back (g : Perm Site) (u : Ultrafilter Site) : Ultrafilter Site := u.map g.symm

def supports (X : L.Sub ι) : Filter Site := ⟨{S | On S X}, on_univ X, On.mono, On.inter⟩

private theorem not_avoids (l : u ≤ supports X) : ¬Avoids u X := fun ⟨_, n, o⟩ => n (l o)

theorem on_of_test (h : ∀ u, Root u → ¬Hits u S → Avoids u X) : On S X :=
  (Filter.mem_iff_ultrafilter (f := supports X)).2 fun u l => by_contra fun n => not_avoids l (h u trivial n)

theorem indep_of_test (h : ∀ u, Root u → ¬Avoids u X → Avoids u Y) : Indep X Y := by
  have : Disjoint (supports X) (supports Y) := disjoint_iff.2 <| by_contra fun n =>
    let ⟨u, l⟩ := @Ultrafilter.exists_le _ _ ⟨n⟩
    not_avoids (l.trans inf_le_right) (h u trivial (not_avoids (l.trans inf_le_left)))
  obtain ⟨S, s, T, t, d⟩ := Filter.disjoint_iff.1 this
  exact On.indep s t d

theorem subset_of_test (h : ∀ u, Root u → Hits u S → Hits u T) : S ⊆ T := fun s => h (pure s) trivial
theorem disjoint_of_test (h : ∀ u, Root u → Hits u S → ¬Hits u T) : Disjoint S T := Set.disjoint_left.2 fun s => h (pure s) trivial

theorem hits_or_avoids_of_on (h : On S X) : Hits u S ∨ Avoids u X := or_iff_not_imp_left.2 fun n => ⟨S, n, h⟩
grind_pattern hits_or_avoids_of_on => (On S).Mem X, Avoids u X
theorem avoids_or_avoids_of_indep (_ : Test u) : Indep X Y → Avoids u X ∨ Avoids u Y := fun ⟨S, x, y⟩ =>
  (em' (S ∈ u)).imp (⟨S, ·, x⟩) fun m => ⟨Sᶜ, u.compl_notMem_iff.2 m, y⟩
grind_pattern avoids_or_avoids_of_indep => Indep X Y, Test u
theorem hits_of_subset (_ : Test u) (h : S ⊆ T) (s : Hits u S) : Hits u T := Filter.mem_of_superset s h
grind_pattern hits_of_subset => S ⊆ T, Test u
theorem not_hits_of_disjoint (t : Test u) (h : Disjoint S T) (s : Hits u S) : ¬Hits u T := u.compl_mem_iff_notMem.1 (hits_of_subset t h.subset_compl_right s)
grind_pattern not_hits_of_disjoint => Disjoint S T, Test u

theorem pairwise {R : β → Set Site} (h : Pairwise fun a b => Disjoint (R a) (R b)) (u a b) (s : Hits u (R a)) (t : Hits u (R b)) : a = b :=
  by_contra fun n => not_hits_of_disjoint trivial (h n) s t

theorem hits_empty : ¬Hits u ∅ := u.empty_notMem
grind_pattern hits_empty => Hits u ∅
theorem hits_univ : Hits u .univ := Filter.univ_mem
grind_pattern hits_univ => Hits u .univ
theorem hits_compl : Hits u Sᶜ ↔ ¬Hits u S := u.compl_mem_iff_notMem
theorem hits_union : Hits u (S ∪ T) ↔ Hits u S ∨ Hits u T := u.union_mem_iff
theorem hits_inter : Hits u (S ∩ T) ↔ Hits u S ∧ Hits u T := Filter.inter_mem_iff
theorem hits_diff : Hits u (S \ T) ↔ Hits u S ∧ ¬Hits u T := hits_inter.trans (and_congr_right' hits_compl)

theorem test_back : Test (back g u) := trivial
grind_pattern test_back => back g u
theorem hits_image : Hits u (g '' S) ↔ Hits (back g u) S := by rw [g.image_eq_preimage_symm]; rfl
theorem avoids_perm : Avoids (back g u) X → Avoids u (perm g X) := fun ⟨_, n, o⟩ => ⟨_, mt hits_image.1 n, On.image o g⟩
grind_pattern avoids_perm => Avoids u (perm g X)
theorem not_hits_of_copies {g : β → Perm Site} (t : Test u) (c : Copies S T g) : Hits u S → ¬Hits u T := not_hits_of_disjoint t c.disjoint
grind_pattern not_hits_of_copies => Copies S T g, Test u
theorem hits_back_of_copies {g : β → Perm Site} (_ : Root u) (c : Copies S T g) :
    (∀ a, Hits (back (g a) u) S ↔ Hits u S) ∧ ∀ a b, a ≠ b → Hits (back (g a) u) T → ¬Hits (back (g b) u) T :=
  ⟨fun a => by rw [← hits_image, Site.image_of_fix (c.fix a)], fun _ _ n => by simpa only [hits_image] using not_hits_of_disjoint (u := u) trivial (c.pairwise n)⟩
grind_pattern hits_back_of_copies => Copies S T g, Root u

theorem avoids_top : Avoids u (⊤ : L.Sub ι) := (avoiding u).top
grind_pattern avoids_top => Avoids u (⊤ : L.Sub ι)
theorem avoids_bot : Avoids u (⊥ : L.Sub ι) := (avoiding u).bot
grind_pattern avoids_bot => Avoids u (⊥ : L.Sub ι)
theorem avoids_map (f : Mat ι κ) (h : Avoids u X) : Avoids u (X.map f) := (avoiding u).map h
grind_pattern avoids_map => Avoids u (X.map f)
theorem avoids_comap (f : Mat κ ι) (h : Avoids u X) : Avoids u (X.comap f) := (avoiding u).comap h
grind_pattern avoids_comap => Avoids u (X.comap f)
theorem avoids_reindex (e : ι ≃ κ) (h : Avoids u X) : Avoids u (X.reindex e) := (avoiding u).reindex h
grind_pattern avoids_reindex => Avoids u (X.reindex e)
theorem avoids_left (h : Avoids u X) : Avoids u (X.left κ) := (avoiding u).left h
grind_pattern avoids_left => Avoids u (X.left κ)
theorem avoids_right (h : Avoids u X) : Avoids u (X.right κ) := (avoiding u).right h
grind_pattern avoids_right => Avoids u (X.right κ)
theorem avoids_pow {Q : L.Sub Unit} (h : Avoids u Q) : Avoids u (Q.pow ι) := (avoiding u).pow h
grind_pattern avoids_pow => Avoids u (Q.pow ι)
theorem avoids_inf (h : Avoids u X) (h' : Avoids u X') : Avoids u (X ⊓ X') := (avoiding u).inf h h'
grind_pattern avoids_inf => Avoids u (X ⊓ X')
theorem avoids_sup (h : Avoids u X) (h' : Avoids u X') : Avoids u (X ⊔ X') := (avoiding u).sup h h'
grind_pattern avoids_sup => Avoids u (X ⊔ X')
theorem avoids_prod (h : Avoids u X) (h' : Avoids u Y) : Avoids u (X.prod Y) := (avoiding u).prod h h'
grind_pattern avoids_prod => Avoids u (X.prod Y)
theorem avoids_tens (h : Avoids u X) (h' : Avoids u Y) : Avoids u (X.tens Y) := (avoiding u).tens h h'
grind_pattern avoids_tens => Avoids u (X.tens Y)
theorem avoids_inter {X : α → L.Sub ι} (h : ∀ a, Avoids u (X a)) : Avoids u (Lin.Sub.inter X) := (avoiding u).inter h
grind_pattern avoids_inter => Avoids u (Lin.Sub.inter X)
theorem avoids_pi {X : α → L.Sub ι} (h : ∀ a, Avoids u (X a)) : Avoids u (Lin.Sub.pi X) := (avoiding u).pi h
grind_pattern avoids_pi => Avoids u (Lin.Sub.pi X)
theorem avoids_finsetInf {s : Finset β} {X : β → L.Sub ι} (h : ∀ a ∈ s, Avoids u (X a)) : Avoids u (s.inf X) := (avoiding u).finsetInf h
grind_pattern avoids_finsetInf => Avoids u (s.inf X)
theorem avoids_finsetSup {s : Finset β} {X : β → L.Sub ι} (h : ∀ a ∈ s, Avoids u (X a)) : Avoids u (s.sup X) := (avoiding u).finsetSup h
grind_pattern avoids_finsetSup => Avoids u (s.sup X)
theorem avoids_relImage (r : Avoids u R) (h : Avoids u X) : Avoids u (R.relImage X) := (avoiding u).relImage r h
grind_pattern avoids_relImage => Avoids u (R.relImage X)
theorem avoids_relPreimage (r : Avoids u R) (h : Avoids u Y) : Avoids u (R.relPreimage Y) := (avoiding u).relPreimage r h
grind_pattern avoids_relPreimage => Avoids u (R.relPreimage Y)
theorem avoids_pack (r : Avoids u R) (h : Avoids u X) : Avoids u (pack R X) := (avoiding u).pack r h
grind_pattern avoids_pack => Avoids u (pack R X)
theorem avoids_image {f : L.Map ι κ} (r : Avoids u f.graph) (h : Avoids u X) : Avoids u (f.image X) := (avoiding u).relImage r h
grind_pattern avoids_image => Avoids u (f.image X)
theorem avoids_preimage {f : L.Map ι κ} (r : Avoids u f.graph) (h : Avoids u Y) : Avoids u (f.preimage Y) := (avoiding u).relPreimage r h
grind_pattern avoids_preimage => Avoids u (f.preimage Y)
theorem avoids_down {L : Lin} [Tensor L] {E' E : L.Sub Unit} {c : Cancel S E' E} {X : L.Sub ι} (s : ¬Hits u S) (n : ¬Hits u c.new) :
    Avoids u X → Avoids u (c.down X) := fun ⟨_, t, o⟩ => ⟨_, by simpa using ⟨⟨s, n⟩, t⟩, c.on_down o⟩
grind_pattern avoids_down => Avoids u (c.down X)
theorem disjoint_and_on_of_cancel {L : Lin} [Tensor L] {E' E : L.Sub Unit} {c : Cancel S E' E} (_ : Test u) : Disjoint S c.new ∧ On S E' ∧ On S E :=
  ⟨c.disjoint, c.on_bot, c.on_top⟩
grind_pattern disjoint_and_on_of_cancel => c.new, Test u

syntax &"sites" (" [" term,* "]")? (" using " "[" Lean.Parser.Tactic.grindParam,* "]")? : tactic

macro_rules
  | `(tactic| sites [$ts,*] $[using [$ls,*]]?) => `(tactic| (($[have := $ts:term];*); sites $[using [$ls,*]]?))
  | `(tactic| sites) => `(tactic| sites using [])
  | `(tactic| sites using [$ls,*]) => `(tactic| (
    try with_reducible intros
    first
    | with_reducible assumption
    | (with_reducible first | apply on_of_test | apply indep_of_test | apply disjoint_of_test | apply subset_of_test)
      try have := pairwise ‹_›
      grind -ring -linarith -ac -order -ext -funext -mbtc -verbose (ematch := 30) (gen := 30) (splits := 30) only [
        usr test_root, usr hits_or_avoids_of_on, usr avoids_or_avoids_of_indep, usr hits_of_subset, usr not_hits_of_disjoint, usr hits_empty, usr hits_univ, usr test_back,
        usr avoids_perm, usr not_hits_of_copies, usr hits_back_of_copies, usr avoids_top, usr avoids_bot, usr avoids_map,
        usr avoids_comap, usr avoids_reindex, usr avoids_left, usr avoids_right, usr avoids_pow, usr avoids_inf, usr avoids_sup,
        usr avoids_prod, usr avoids_tens, usr avoids_inter, usr avoids_pi, usr avoids_finsetInf, usr avoids_finsetSup, usr avoids_relImage,
        usr avoids_relPreimage, usr avoids_pack, usr avoids_image, usr avoids_preimage, usr avoids_down, usr disjoint_and_on_of_cancel, = hits_compl,
        = hits_union, = hits_inter, = hits_diff, = hits_image, $ls,*]))

end Maass.Sites
