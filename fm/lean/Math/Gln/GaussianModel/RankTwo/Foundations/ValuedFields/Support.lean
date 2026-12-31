import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Basic

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Set Function Filter Equiv

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {α : Type*} {S T : Set Site} {g h : Perm Site} {A : K.Sub ι}
  {X Y : K.Mod ι} {Z : K.Mod κ} {t : ℝ}

@[simp] theorem lies_sub : Lies S (sub A) ↔ On S A := by simp [Lies, On]
@[simp] theorem lies_lat : Lies S (lat A) ↔ On S A := by simp [Lies, On]
@[simp] theorem lies_twist : Lies S (twist t X) ↔ Lies S X := by simp [Lies]
@[simp] theorem lies_ball (S t) : Lies S (ball t : K.Mod ι) := ⟨∅, by simp⟩
@[simp] theorem lies_integers (S) : Lies S (integers : K.Mod Unit) := ⟨∅, by simp⟩

namespace Lies

theorem mono (hX : Lies S X) (h : S ⊆ T) : Lies T X := let ⟨A, hA, e⟩ := hX; ⟨A, hA.trans h, e⟩
theorem inl (hX : Lies S X) : Lies (S ∪ T) X := mono hX subset_union_left
theorem inr (hX : Lies T X) : Lies (S ∪ T) X := mono hX subset_union_right
theorem compl (hX : Lies T X) (h : Disjoint S T) : Lies Sᶜ X := mono hX h.subset_compl_left

theorem fixed (hX : Lies S X) (hg : ∀ s ∈ S, g s = s) : move g X = X := let ⟨_, hA, _, e⟩ := hX; e g fun s h => hg s (hA h)

theorem congr (hX : Lies S X) (e : ∀ s ∈ S, g s = h s) : move g X = move h X := by
  simpa [move_mul] using congrArg (move h ·) (fixed hX (g := h⁻¹ * g) fun s hs => by simp [e s hs])

theorem image (hX : Lies S X) (g : Perm Site) : Lies (g '' S) (move g X) := by
  obtain ⟨A, hA, c, e⟩ := hX
  refine ⟨g '' A, image_mono hA, c.image _, fun k hk => ?_⟩
  rw [← move_mul]; exact congr (S := A) ⟨A, le_rfl, c, e⟩ fun s hs => hk _ ⟨s, hs, rfl⟩

theorem copy (hX : Lies (S ∪ T) X) (hg : ∀ s ∈ S, g s = s) : Lies (S ∪ g '' T) (move g X) := by
  simpa only [image_union, Site.image_of_fix hg] using image hX g

theorem exists_countable (hX : Lies S X) : ∃ T ⊆ S, T.Countable ∧ Lies T X := let ⟨A, hA, c, e⟩ := hX; ⟨A, hA, c, A, le_rfl, c, e⟩

theorem exists_countable_family [Countable α] {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, K.Mod (ι a)} (hX : ∀ a, Lies S (X a)) :
    ∃ T ⊆ S, T.Countable ∧ ∀ a, Lies T (X a) := by
  choose T hT c h using fun a => exists_countable (hX a)
  exact ⟨⋃ a, T a, iUnion_subset hT, countable_iUnion c, fun a => mono (h a) (subset_iUnion T a)⟩

theorem inter (hS : Lies S X) (hT : Lies T X) : Lies (S ∩ T) X := by
  obtain ⟨A, hA, cA, oA⟩ := exists_countable hS
  obtain ⟨B, hB, cB, oB⟩ := exists_countable hT
  refine ⟨A ∩ B, inter_subset_inter hA hB, cA.mono inter_subset_left, fun g hg => ?_⟩
  have cD : (B \ A).Countable := cB.mono fun _ h => h.1
  obtain ⟨h, fix, d⟩ := exists_copy cA cD (cA.union (cA.image g)) disjoint_sdiff_right
  rw [disjoint_union_left] at d
  obtain ⟨k, k1, k2⟩ := Site.exists_glue₂ cA (cD.image h) g 1 d.1 (by simpa using d.2)
  rw [← congr oA k1]
  refine fixed (fixed oA fix ▸ image oB h) ?_
  rintro _ ⟨s, hs, rfl⟩
  by_cases m : s ∈ A
  · rw [fix s m, k1 s m, hg s ⟨m, hs⟩]
  · exact k2 _ ⟨s, ⟨hs, m⟩, rfl⟩

theorem of_copy (hX : Lies (S ∪ T) X) (hg : ∀ s ∈ S, g s = s) (hd : Disjoint T (g '' T)) (e : move g X = X) : Lies S X := by
  have := inter hX (e ▸ copy hX hg)
  rwa [← union_inter_distrib_left, hd.inter_eq, union_empty] at this

theorem of_copies (hX : Lies (S ∪ T) X) (hg : ∀ s ∈ S, g s = s) (hh : ∀ s ∈ S, h s = s) (hd : Disjoint (g '' T) (h '' T))
    (e : move g X = move h X) : Lies S X := by
  have := inter (copy hX hg) (e ▸ copy hX hh)
  rw [← union_inter_distrib_left, hd.inter_eq, union_empty] at this
  rwa [move_inj.1 (fixed this hg)] at this

protected theorem twist (hX : Lies S X) (t) : Lies S (twist t X) := by simpa
protected theorem span : Lies S X → On S (span X) := fun ⟨T, l, c, e⟩ => ⟨T, l, c, fun g f => by rw [← span_move, e g f]⟩
protected theorem fib : Lies S X → On S (fib X) := fun ⟨T, l, c, e⟩ => ⟨T, l, c, fun g f => by rw [← fib_move, e g f]⟩
protected theorem lead (hX : Lies S X) (t) : On S (lead t X) := Lies.fib (by simpa)

end Lies

theorem lies_iff (hS : S.Countable) : Lies S X ↔ ∀ g : Perm Site, (∀ s ∈ S, g s = s) → move g X = X :=
  ⟨fun h _ => Lies.fixed h, fun h => ⟨S, le_rfl, hS, h⟩⟩

@[simp] theorem lies_image_move : Lies (g '' S) (move g X) ↔ Lies S X :=
  ⟨fun h => by simpa [image_image] using Lies.image h g⁻¹, fun h => Lies.image h g⟩

theorem lies_move : Lies S (move g X) ↔ Lies (g ⁻¹' S) X := by rw [← lies_image_move (g := g) (X := X), g.image_preimage]

theorem exists_lies (X : K.Mod ι) : ∃ S : Set Site, S.Countable ∧ Lies S X := by
  obtain ⟨R, rfl⟩ := exists_image X
  obtain ⟨S, c, o⟩ := exists_on R
  exact ⟨S, c, (Lies S).relImage (by simpa) (by simp)⟩

@[simp] theorem lies_univ (X : K.Mod ι) : Lies univ X := let ⟨_, _, h⟩ := exists_lies X; Lies.mono h (subset_univ _)
theorem eventually_lies (X : K.Mod ι) : ∀ᶠ S in Site.large, Lies S X := let ⟨A, c, h⟩ := exists_lies X; ⟨A, c, fun _ l _ => Lies.mono h l⟩

theorem exists_lies_family [Countable α] {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ a, K.Mod (ι a)) :
    ∃ S : Set Site, S.Countable ∧ ∀ a, Lies S (X a) := Site.exists_large (eventually_countable_forall.2 fun _ => eventually_lies _)

theorem exists_lies_union (S : Set Site) (X : K.Mod ι) : ∃ T : Set Site, T.Countable ∧ Disjoint S T ∧ Lies (S ∪ T) X :=
  let ⟨A, c, h⟩ := exists_lies X; ⟨A \ S, c.mono fun _ h => h.1, disjoint_sdiff_right, Lies.mono h (by simp)⟩

theorem lies_of_move_le (hS : S.Countable) (l : ∀ g : Perm Site, (∀ s ∈ S, g s = s) → move g X ≤ X) : Lies S X :=
  (lies_iff hS).2 fun g f => (l g f).antisymm <| by simpa using (move g).mono (l g⁻¹ fun s m => Perm.inv_eq_iff_eq.2 (f s m).symm)

theorem lies_of_le_move (hS : S.Countable) (l : ∀ g : Perm Site, (∀ s ∈ S, g s = s) → X ≤ move g X) : Lies S X :=
  lies_of_move_le hS fun g f => by simpa using (move g).mono (l g⁻¹ fun s m => Perm.inv_eq_iff_eq.2 (f s m).symm)

def Apart (X : K.Mod ι) (Z : K.Mod κ) : Prop := ∃ S, Lies S X ∧ Lies Sᶜ Z

theorem Lies.apart (hX : Lies S X) (hZ : Lies T Z) (d : Disjoint S T) : Apart X Z := ⟨S, hX, Lies.compl hZ d⟩
@[symm] theorem Apart.symm : Apart X Z → Apart Z X := fun ⟨S, x, z⟩ => ⟨Sᶜ, z, by simpa⟩
@[simp] theorem apart_sub {B : K.Sub κ} : Apart (sub A) (sub B) ↔ Indep A B := by simp [Apart, GaussianFoundations.Indep]
@[simp] theorem apart_lat {B : K.Sub κ} : Apart (lat A) (lat B) ↔ Indep A B := by simp [Apart, GaussianFoundations.Indep]

namespace Lies
open Maass.Sites
variable {u : Ultrafilter Site}

def missing (u : Ultrafilter Site) : Class (Data.lin K) where
  Mem X := ∃ S ∉ u, Lies S X
  top := ⟨∅, by simp⟩
  inf := fun ⟨S, s, h⟩ ⟨T, t, h'⟩ => ⟨S ∪ T, by simp [s, t], (Lies _).inf (inl h) (inr h')⟩
  map := fun ⟨S, s, h⟩ => ⟨S, s, (Lies _).map h⟩
  comap := fun ⟨S, s, h⟩ => ⟨S, s, (Lies _).comap h⟩

def Misses (u : Ultrafilter Site) (X : K.Mod ι) : Prop := missing u X

private def filter (X : K.Mod ι) : Filter Site := ⟨{S | Lies S X}, lies_univ X, mono, inter⟩
private theorem not_misses (l : u ≤ filter X) : ¬Misses u X := fun ⟨_, n, o⟩ => n (l o)

theorem of_test (h : ∀ u, Root u → ¬Hits u S → Misses u X) : Lies S X :=
  (Filter.mem_iff_ultrafilter (f := filter X)).2 fun u l => by_contra fun n => not_misses l (h u trivial n)

theorem apart_of_test (h : ∀ u, Root u → ¬Misses u X → Misses u Z) : Apart X Z := by
  have : Disjoint (filter X) (filter Z) := _root_.disjoint_iff.2 <| by_contra fun n =>
    let ⟨u, l⟩ := @Ultrafilter.exists_le _ _ ⟨n⟩
    not_misses (l.trans inf_le_right) (h u trivial (not_misses (l.trans inf_le_left)))
  obtain ⟨S, s, T, t, d⟩ := Filter.disjoint_iff.1 this
  exact apart s t d

theorem hits_or_misses_of_lies (h : Lies S X) : Hits u S ∨ Misses u X := or_iff_not_imp_left.2 fun n => ⟨S, n, h⟩
grind_pattern hits_or_misses_of_lies => (Lies S).Mem X, Misses u X
theorem misses_or_misses_of_apart (_ : Test u) : Apart X Z → Misses u X ∨ Misses u Z := fun ⟨S, x, y⟩ =>
  (em' (S ∈ u)).imp (⟨S, ·, x⟩) fun m => ⟨Sᶜ, u.compl_notMem_iff.2 m, y⟩
grind_pattern misses_or_misses_of_apart => Apart X Z, Test u
theorem misses_top : Misses u (⊤ : K.Mod ι) := (missing u).top
grind_pattern misses_top => Misses u (⊤ : K.Mod ι)
theorem misses_bot : Misses u (⊥ : K.Mod ι) := (missing u).bot
grind_pattern misses_bot => Misses u (⊥ : K.Mod ι)
theorem misses_map (f : Mat ι κ) (h : Misses u X) : Misses u (X.map f) := (missing u).map h
grind_pattern misses_map => Misses u (X.map f)
theorem misses_comap (f : Mat κ ι) (h : Misses u X) : Misses u (X.comap f) := (missing u).comap h
grind_pattern misses_comap => Misses u (X.comap f)
theorem misses_reindex (e : ι ≃ κ) (h : Misses u X) : Misses u (X.reindex e) := (missing u).reindex h
grind_pattern misses_reindex => Misses u (X.reindex e)
theorem misses_left (h : Misses u X) : Misses u (X.left κ) := (missing u).left h
grind_pattern misses_left => Misses u (X.left κ)
theorem misses_right (h : Misses u X) : Misses u (X.right κ) := (missing u).right h
grind_pattern misses_right => Misses u (X.right κ)
theorem misses_pow {Q : K.Mod Unit} (h : Misses u Q) : Misses u (Q.pow ι) := (missing u).pow h
grind_pattern misses_pow => Misses u (Q.pow ι)
theorem misses_inf (h : Misses u X) (h' : Misses u Y) : Misses u (X ⊓ Y) := (missing u).inf h h'
grind_pattern misses_inf => Misses u (X ⊓ Y)
theorem misses_sup (h : Misses u X) (h' : Misses u Y) : Misses u (X ⊔ Y) := (missing u).sup h h'
grind_pattern misses_sup => Misses u (X ⊔ Y)
theorem misses_prod (h : Misses u X) (h' : Misses u Z) : Misses u (X.prod Z) := (missing u).prod h h'
grind_pattern misses_prod => Misses u (X.prod Z)
theorem misses_tens (h : Misses u X) (h' : Misses u Z) : Misses u (X.tens Z) := (missing u).tens h h'
grind_pattern misses_tens => Misses u (X.tens Z)
theorem misses_inter {α : Type} [Finite α] {X : α → K.Mod ι} (h : ∀ a, Misses u (X a)) : Misses u (Lin.Sub.inter X) := (missing u).inter h
grind_pattern misses_inter => Misses u (Lin.Sub.inter X)
theorem misses_pi {α : Type} [Finite α] {X : α → K.Mod ι} (h : ∀ a, Misses u (X a)) : Misses u (Lin.Sub.pi X) := (missing u).pi h
grind_pattern misses_pi => Misses u (Lin.Sub.pi X)
theorem misses_finsetInf {s : Finset α} {X : α → K.Mod ι} (h : ∀ a ∈ s, Misses u (X a)) : Misses u (s.inf X) := (missing u).finsetInf h
grind_pattern misses_finsetInf => Misses u (s.inf X)
theorem misses_finsetSup {s : Finset α} {X : α → K.Mod ι} (h : ∀ a ∈ s, Misses u (X a)) : Misses u (s.sup X) := (missing u).finsetSup h
grind_pattern misses_finsetSup => Misses u (s.sup X)
theorem misses_relImage {R : K.Mod (ι ⊕ κ)} (r : Misses u R) (h : Misses u X) : Misses u (R.relImage X) := (missing u).relImage r h
grind_pattern misses_relImage => Misses u (R.relImage X)
theorem misses_relPreimage {R : K.Mod (κ ⊕ ι)} (r : Misses u R) (h : Misses u X) : Misses u (R.relPreimage X) := (missing u).relPreimage r h
grind_pattern misses_relPreimage => Misses u (R.relPreimage X)
theorem misses_sub : Avoids u A → Misses u (sub A) := fun ⟨S, n, o⟩ => ⟨S, n, by simpa⟩
grind_pattern misses_sub => Misses u (sub A)
theorem misses_lat : Avoids u A → Misses u (lat A) := fun ⟨S, n, o⟩ => ⟨S, n, by simpa⟩
grind_pattern misses_lat => Misses u (lat A)
theorem misses_twist : Misses u X → Misses u (twist t X) := fun ⟨S, n, o⟩ => ⟨S, n, by simpa⟩
grind_pattern misses_twist => Misses u (twist t X)
theorem misses_ball : Misses u (ball t : K.Mod ι) := ⟨∅, by simp⟩
grind_pattern misses_ball => Misses u (ball t : K.Mod ι)
theorem misses_integers : Misses u (integers : K.Mod Unit) := ⟨∅, by simp⟩
grind_pattern misses_integers => Misses u (integers : K.Mod Unit)
theorem misses_move : Misses (back g u) X → Misses u (move g X) := fun ⟨_, n, o⟩ => ⟨_, mt hits_image.1 n, Lies.image o g⟩
grind_pattern misses_move => Misses u (move g X)
theorem avoids_span : Misses u X → Avoids u (span X) := fun ⟨S, n, o⟩ => ⟨S, n, Lies.span o⟩
grind_pattern avoids_span => Avoids u (span X)
theorem avoids_fib : Misses u X → Avoids u (fib X) := fun ⟨S, n, o⟩ => ⟨S, n, Lies.fib o⟩
grind_pattern avoids_fib => Avoids u (fib X)
theorem avoids_lead : Misses u X → Avoids u (lead t X) := fun ⟨S, n, o⟩ => ⟨S, n, Lies.lead o t⟩
grind_pattern avoids_lead => Avoids u (lead t X)
theorem avoids_red : Avoids u A → Avoids u (red A) := fun ⟨S, n, o⟩ => ⟨S, n, red.on o⟩
grind_pattern avoids_red => Avoids u (red A)
theorem of_misses_sub : Misses u (sub A) → Avoids u A := fun ⟨S, n, o⟩ => ⟨S, n, lies_sub.1 o⟩
grind_pattern of_misses_sub => Misses u (sub A)
theorem of_misses_lat : Misses u (lat A) → Avoids u A := fun ⟨S, n, o⟩ => ⟨S, n, lies_lat.1 o⟩
grind_pattern of_misses_lat => Misses u (lat A)
theorem of_misses_twist : Misses u (twist t X) → Misses u X := fun ⟨S, n, o⟩ => ⟨S, n, lies_twist.1 o⟩
grind_pattern of_misses_twist => Misses u (twist t X)
theorem of_misses_move : Misses u (move g X) → Misses (back g u) X := fun ⟨S, n, o⟩ => ⟨_, by simpa [back] using n, lies_move.1 o⟩
grind_pattern of_misses_move => Misses u (move g X)

macro_rules
  | `(tactic| sites using [$ls,*]) => `(tactic| (
    try with_reducible intros
    first
    | with_reducible assumption
    | (with_reducible first
        | apply on_of_test | apply of_test | apply indep_of_test | apply apart_of_test | apply disjoint_of_test | apply subset_of_test)
      try have := Maass.Sites.pairwise ‹_›
      grind -ring -linarith -ac -order -ext -funext -mbtc -verbose (ematch := 30) (gen := 30) (splits := 30) only [
        usr test_root, usr hits_or_avoids_of_on, usr avoids_or_avoids_of_indep, usr hits_of_subset, usr not_hits_of_disjoint, usr hits_empty, usr hits_univ, usr test_back,
        usr avoids_perm, usr not_hits_of_copies, usr hits_back_of_copies, usr avoids_top, usr avoids_bot, usr avoids_map, usr avoids_comap,
        usr avoids_reindex, usr avoids_left, usr avoids_right, usr avoids_pow, usr avoids_inf, usr avoids_sup, usr avoids_prod,
        usr avoids_tens, usr avoids_inter, usr avoids_pi, usr avoids_finsetInf, usr avoids_finsetSup, usr avoids_relImage,
        usr avoids_relPreimage, usr avoids_pack, usr avoids_image, usr avoids_preimage, usr avoids_down, usr disjoint_and_on_of_cancel, usr hits_or_misses_of_lies,
        usr misses_or_misses_of_apart, usr misses_top, usr misses_bot, usr misses_map, usr misses_comap, usr misses_reindex, usr misses_left,
        usr misses_right, usr misses_pow, usr misses_inf, usr misses_sup, usr misses_prod, usr misses_tens, usr misses_inter,
        usr misses_pi, usr misses_finsetInf, usr misses_finsetSup, usr misses_relImage, usr misses_relPreimage, usr misses_sub,
        usr misses_lat, usr misses_twist, usr misses_ball, usr misses_integers, usr misses_move, usr avoids_span, usr avoids_fib,
        usr avoids_lead, usr avoids_red,
        usr of_misses_sub, usr of_misses_lat, usr of_misses_twist, usr of_misses_move,
        = hits_compl, = hits_union, = hits_inter, = hits_diff, = hits_image, $ls,*]))

end Lies

example (hX : Lies S X) (hA : On T A) (d : Disjoint S (g '' T)) : Apart (twist t X ⊔ ball 0) (move g (lat A)) := by sites
example (hX : Lies S X) (hA : On T A) : On (S ∪ T) (lead t (X ⊓ sub A) ⊔ red A) := by sites
example (a : Apart (sub A) (twist t Z)) : Apart Z (lat A) := by sites
example (a : Apart X Z) : Indep (fib X) (red (span Z)) := by sites

end RankTwoForms.ValuedField
