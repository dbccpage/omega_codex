import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.GradedFlagDegree.SubquotientProduct
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Links

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds.Loss
open Finset hiding mem_inf mem_pow
open Lin.Sub Recording GaussianFoundations.Flag
variable {L : Lin} [World L] {C : ℝ} {n R : ℕ} {ι Λ α β : Type} [Finite ι] [Fintype Λ] [DecidableEq Λ] [Finite α] [Finite β] {h : HardFlag L C n}

def keptAt (r : Finset (Option Λ × Fin R)) (i : Fin R) : Finset Λ := {ℓ | (some ℓ, i) ∈ r}

variable (Λ) in
def others (i : Fin R) : Finset (Option Λ × Fin R) := {a | ∀ ℓ, a ≠ (some ℓ, i)}

theorem cases (i : Fin R) (a) : a ∈ others Λ i ∨ ∃ ℓ, a = (some ℓ, i) := by simp only [others, mem_filter, mem_univ, true_and]; exact forall_or_exists_not _ |>.imp id (by simp)

theorem sum_split (i : Fin R) (f : Finset (Option Λ × Fin R) → ℝ) (g : Finset Λ → ℝ) :
    ∑ r, f (others Λ i ∩ r) * g (keptAt r i) = (∑ r ∈ (others Λ i).powerset, f r) * ∑ a, g a := by
  rw [sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun r => (others Λ i ∩ r, keptAt r i)) (fun p => p.1 ∪ p.2.image fun ℓ => (some ℓ, i)) (by simp) (by simp) (fun r _ => ?_) (fun p m => ?_) (by simp)
  · ext a; simp only [others, keptAt]; grind
  · have m := mem_powerset.1 (mem_product.1 m).1
    simp only [subset_iff, others, mem_filter] at m
    ext a <;> simp only [others, keptAt] <;> grind

variable (Z : Links h ι Λ α β) (π : Equiv.Perm (Fin h.R)) (r : Finset (Option Λ × Fin h.R)) (i j : Fin h.R) (a : Finset Λ)

def place : Set Site := ⋃ ℓ, Z.sites (false, some ℓ, i) ∪ Z.sites (true, some ℓ, π i)

def hi : L.Sub Unit := a.inf fun ℓ => Z.bond ℓ i (π i)

def lo : L.Sub Unit := aᶜ.sup fun ℓ => Z.bond ℓ i (π i) ⊓ hi Z π i a

def coHi : L.Sub ι := (others Λ i ∩ r).inf fun a => Z.link a.1 a.2 (π a.2)

def coLo : L.Sub ι := (others Λ i \ r).sup fun a => Z.link a.1 a.2 (π a.2) ⊓ coHi Z π r i

variable {Z π r i j a} {P : Class L}

theorem mem_hi (m : ∀ ℓ, P (Z.bond ℓ i (π i))) : P (hi Z π i a) := P.finsetInf fun ℓ _ => m ℓ
theorem mem_lo (m : ∀ ℓ, P (Z.bond ℓ i (π i))) : P (lo Z π i a) := P.finsetSup fun ℓ _ => P.inf (m ℓ) (mem_hi m)
theorem mem_coHi (m : ∀ a ∈ others Λ i, P (Z.link a.1 a.2 (π a.2))) : P (coHi Z π r i) := P.finsetInf fun a k => m a (mem_inter.1 k).1

theorem mem_coLo (m : ∀ a ∈ others Λ i, P (Z.link a.1 a.2 (π a.2))) : P (coLo Z π r i) :=
  P.finsetSup fun a k => P.inf (m a (mem_sdiff.1 k).1) (mem_coHi m)

theorem place_subset : place Z π i ⊆ Z.Sᶜ := Disjoint.subset_compl_left (by simp [place, Z.apart])

theorem place_subset_compl (e : j ≠ i) : place Z π j ⊆ (place Z π i)ᶜ := Disjoint.subset_compl_right <| by
  simp only [place, Set.disjoint_iUnion_left, Set.disjoint_iUnion_right, Set.disjoint_union_left, Set.disjoint_union_right]
  repeat' first | exact Z.disjoint (by simp [e]) | constructor | intro

variable (Z π r i j a)

theorem pair_on : PairOn (place Z π i) (lo Z π i a) (hi Z π i a) :=
  have o (ℓ) : On (place Z π i) (Z.bond ℓ i (π i)) := On.mono (Z.on_bond ..) (Set.subset_iUnion_of_subset ℓ le_rfl)
  ⟨mem_lo o, mem_hi o, Finset.sup_le fun _ _ => inf_le_right⟩

theorem co_on : PairOn (place Z π i)ᶜ (coLo Z π r i) (coHi Z π r i) :=
  have o (a) (m : a ∈ others Λ i) : On (place Z π i)ᶜ (Z.link a.1 a.2 (π a.2)) := On.mono (Z.on_link ..) <| Disjoint.subset_compl_right <| by
    simp only [place, Set.disjoint_iUnion_right, Set.disjoint_union_left, Set.disjoint_union_right]
    have := (mem_filter.1 m).2
    repeat' first | exact Z.disjoint (by simp only [ne_eq, Prod.mk.injEq, π.apply_eq_iff_eq]; grind) | constructor | intro
  ⟨mem_coLo o, mem_coHi o, Finset.sup_le fun _ _ => inf_le_right⟩

theorem word_eq : Z.layout.word π r = coHi Z π r i ⊓ (hi Z π i (keptAt r i)).pow ι := by
  ext x
  simp only [Layout.word, coHi, hi, Lin.Sub.mem_inf, mem_pow, mem_finsetInf, Finset.mem_inter, keptAt, mem_filter, mem_univ, true_and, Links.layout_link]
  refine ⟨fun k => ⟨fun a m => k a m.2, fun j ℓ m => mem_pow.1 (k (some ℓ, i) m) j⟩, fun k a m => ?_⟩
  obtain o | ⟨ℓ, rfl⟩ := cases i a
  exacts [k.1 a ⟨o, m⟩, mem_pow.2 fun j => k.2 j ℓ m]

theorem rest_eq : Z.layout.rest π r = stairs (coLo Z π r i) (coHi Z π r i) (lo Z π i (keptAt r i)) (hi Z π i (keptAt r i)) := by
  have p := pair_on Z π i
  have q (r) := co_on Z π r i
  rw [stairs, coLo, lo, finsetSup_inf_pow fun a m => (On.indep_compl (p _).right (by simpa [coHi, (mem_sdiff.1 m).1] using (q (insert a r)).right)).symm,
    inf_pow_finsetSup fun ℓ _ => (On.indep_compl (by simpa [hi] using (p (insert ℓ (keptAt r i))).right) (q r).right).symm]
  simp only [Layout.rest, Layout.word, inf_insert, pow_inf, inf_assoc, inf_left_comm (coHi Z π r i), ← word_eq]
  refine eq_of_forall_ge_iff fun X => ?_
  simp only [_root_.sup_le_iff, Finset.sup_le_iff, mem_compl, mem_sdiff, keptAt, mem_filter, mem_univ, true_and]
  refine ⟨fun k => ⟨fun a m => k a m.2, fun ℓ m => k _ m⟩, fun k a m => ?_⟩
  obtain o | ⟨ℓ, rfl⟩ := cases i a
  exacts [k.1 a ⟨o, m⟩, k.2 ℓ m]

abbrev Local := Between (lo Z π i a) (hi Z π i a)

abbrev Part := Between (Z.layout.rest π r) (Z.layout.word π r)

def lift : Flag.Map (Local Z π i (keptAt r i)) (Part Z π r) :=
  let f := (induce (Z.layout.rest π r) (Z.layout.word π r)).comp (powMap ι)
  { toFun X := f X.1
    mono' _ _ l := f.mono l
    bot' := Between.ext <| sup_eq_right.2 <| le_inf (by
      rw [rest_eq Z π r i, word_eq Z π r i]
      exact le_sup_of_le_right (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans (pow_mono inf_le_left)))) inf_le_right
    top' := top_unique (Between.le_def.2 (le_sup_of_le_left (le_inf ((word_eq Z π r i).le.trans inf_le_right) le_rfl)))
    bound' := f.bound'.imp fun _ k X Y l => by rw [Between.rk_def Y, Between.rk_def X, sub_sub_sub_cancel_right]; exact k _ _ l }

theorem val_lift' (X) : (lift Z π r i X).1 = X.1.pow ι ⊓ Z.layout.word π r ⊔ Z.layout.rest π r := by
  simp [lift, Z.layout.rest_le]

variable {Z π i a} in
theorem lo_le (X : Local Z π i a) : lo Z π i a ≤ X.1 := (inf_eq_left.2 (pair_on ..).le).ge.trans X.ge

theorem val_lift (X) : (lift Z π r i X).1 = stairs (coLo Z π r i) (coHi Z π r i) X.1 (hi Z π i (keptAt r i)) := by
  rw [val_lift', rest_eq Z π r i, word_eq Z π r i, inf_left_comm, (inf_eq_left (a := X.1.pow ι)).2 (pow_mono X.le), stairs, sup_left_comm,
    sup_of_le_left (inf_le_inf_left (coHi Z π r i) (pow_mono (lo_le X))), stairs]

def coRank : ℝ := rk (coHi Z π r i) - rk (coLo Z π r i)

def Other (X : Part Z π r) : Prop :=
  ∃ Y, PairOn (place Z π i)ᶜ Y (coHi Z π r i) ∧ coLo Z π r i ≤ Y ∧ X.1 = stairs Y (coHi Z π r i) (lo Z π i (keptAt r i)) (hi Z π i (keptAt r i))

theorem isLat_other : IsLat (Other Z π r i) := by
  have p := pair_on Z π i (keptAt r i)
  have q := co_on Z π r i
  refine ⟨⟨_, q, le_rfl, (inf_eq_left.2 (Z.layout.rest_le π r)).trans (rest_eq ..)⟩,
    ⟨_, ⟨q.2, q.2, le_rfl⟩, q.le, (word_eq Z π r i).trans (sup_eq_left.2 (inf_le_inf_left _ (pow_mono p.le))).symm⟩, ?_, ?_⟩ <;>
    rintro X X' ⟨Y, y, l, e⟩ ⟨Y', y', l', e'⟩
  · exact ⟨Y ⊓ Y', ⟨Class.inf _ y.1 y'.1, q.2, inf_le_left.trans y.le⟩, le_inf l l', by simp [stairs_inf y y' p, e, e']⟩
  · exact ⟨Y ⊔ Y', ⟨Class.sup _ y.1 y'.1, q.2, sup_le y.le y'.le⟩, l.trans le_sup_left, by simp [stairs_sup y.1 y'.1 p.2, e, e']⟩

variable {Z π r i j}

theorem rk_part (X : Part Z π r) (i) : rk X = rk X.1 - rk (stairs (coLo Z π r i) (coHi Z π r i) (lo Z π i (keptAt r i)) (hi Z π i (keptAt r i))) := by
  rw [Between.rk_def, inf_eq_left.2 (Z.layout.rest_le π r), ← rest_eq]

variable {X : Local Z π i (keptAt r i)} (o : On (place Z π i) X.1)
include o

theorem rk_lift : rk (lift Z π r i X) = coRank Z π r i * rk X := by
  have p := pair_on Z π i (keptAt r i)
  rw [rk_part _ i, val_lift, rk_stairs (co_on ..) p, rk_stairs (co_on ..) ⟨o, p.2, X.le⟩, Between.rk_def, inf_eq_left.2 p.le, coRank]; ring

theorem off_lift : On Z.Sᶜ (lift Z π r i X).1 :=
  val_lift' Z π r i X ▸ Class.sup _ (Class.inf _ (Class.pow _ (On.mono o place_subset)) (Z.fibre.on_word π r)) (Z.fibre.on_rest π r)

theorem other_lift (e : i ≠ j) : Other Z π r j (lift Z π r i X) := by
  have q := co_on Z π r j
  have k := Class.inf _ (Class.pow _ (On.mono o (place_subset_compl e))) q.2
  refine ⟨_, ⟨Class.sup _ k q.1, q.2, sup_le inf_le_right q.le⟩, le_sup_right, ?_⟩
  rw [val_lift', stairs_sup k q.1 (pair_on ..).2, word_eq Z π r j, rest_eq Z π r j]
  simp only [stairs, ← sup_sup_distrib_right, inf_assoc]; exact (sup_assoc ..).symm

theorem rk_inf_lift {Y} (m : Y ∈ closure {Y | Other Z π r i Y}) : rk (⊤ : Local Z π i (keptAt r i)) * rk (lift Z π r i X ⊓ Y) = rk X * rk Y := by
  have c (A : Part Z π r) (a b : ℝ) : IsClosed {Y | a * rk (A ⊓ Y) = b * rk Y} := isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ (c (lift Z π r i X) (rk (⊤ : Local Z π i (keptAt r i))) (rk X)) m
  rintro Y ⟨Q, y, l, e⟩
  have p := pair_on Z π i (keptAt r i)
  have q := co_on Z π r i
  rw [Set.mem_setOf, rk_part _ i, rk_part _ i, Between.val_inf, val_lift, e, inf_comm, rk_stairs_inf ⟨q.1, y.1, l⟩ y ⟨p.1, o, lo_le X⟩ ⟨o, p.2, X.le⟩,
    rk_stairs y p, rk_stairs q p]
  simp only [Between.rk_def, Between.val_top, inf_eq_left.2 p.le]; ring

end GaussianFoundations.Points.Construction.GaussianMixingBounds.Loss
