import Gln.GaussianModel.Foundations.Lines.LatticeModel.Defs
import Gln.GaussianModel.Foundations.Lines.Calculus.Main

noncomputable section
namespace GaussianFoundations.Lines.Model
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {S T : Set Λ} {X Y : L} {σ : Sort*}

variable (Λ L) in
structure Layers where
  (bot top : Λ → L)
  lt (i) : bot i < top i
  lies_bot (i) : Lies {i} (bot i)
  lies_top (i) : Lies {i} (top i)

namespace Layers
variable (P : Layers Λ L)

def upper (S : Set Λ) : L := ⨅ i ∈ S, P.top i
def null (S : Set Λ) : L := ⨆ i ∈ S, P.bot i
def lower (S : Set Λ) : L := (⨆ i ∈ S, P.bot i) ⊓ P.upper S

theorem lower_eq (S) : P.lower S = P.null S ⊓ P.upper S := rfl
theorem lies_upper (S) : Lies S (P.upper S) := lies_iInf fun i => lies_iInf fun m => (P.lies_top i).mono' (Set.singleton_subset_iff.2 m)
theorem lies_null (S) : Lies S (P.null S) := lies_iSup fun i => lies_iSup fun m => (P.lies_bot i).mono' (Set.singleton_subset_iff.2 m)
theorem lies_lower (S) : Lies S (P.lower S) := (P.lies_null S).inf (P.lies_upper S)

scoped macro_rules | `(tactic| lies_atom) => `(tactic| first | apply lies_upper | apply lies_null | apply lies_lower)

theorem upper_singleton (i) : P.upper {i} = P.top i := iInf_singleton
theorem null_singleton (i) : P.null {i} = P.bot i := iSup_singleton
theorem lower_singleton (i) : P.lower {i} = P.bot i := by rw [lower_eq, upper_singleton, null_singleton, inf_eq_left.2 (P.lt i).le]
theorem upper_union (S T) : P.upper (S ∪ T) = P.upper S ⊓ P.upper T := iInf_union
theorem null_union (S T) : P.null (S ∪ T) = P.null S ⊔ P.null T := iSup_union
theorem upper_univ (S) : P.upper .univ = P.upper S ⊓ P.upper Sᶜ := by rw [← upper_union, S.union_compl_self]
theorem null_univ (S) : P.null .univ = P.null S ⊔ P.null Sᶜ := by rw [← null_union, S.union_compl_self]
theorem upper_le (S) : P.upper .univ ≤ P.upper S := (P.upper_univ S).trans_le inf_le_left
theorem null_le (S) : P.null S ≤ P.null .univ := le_sup_left.trans (P.null_univ S).ge

theorem lower_union (d : Disjoint S T) : P.lower (S ∪ T) = P.lower S ⊓ P.upper T ⊔ P.upper S ⊓ P.lower T := by
  rw [lower_eq, inf_comm, upper_union, null_union, Exact.prod_inf_sup S, lower_eq, lower_eq]; ac_rfl

theorem not_upper_le (S) : ¬P.upper S ≤ P.null S := by
  have := Legs.finite (L := L)
  induction S, S.toFinite using Set.Finite.induction_on with
  | empty => rw [upper, null, iInf_emptyset, iSup_emptyset, ← excess_eq_zero ∅, Legs.excess_empty]; exact one_ne_zero
  | @insert i S n _ ih =>
    rw [Set.insert_eq, upper_union, null_union, Exact.inf_le_sup_iff {i}, upper_singleton, null_singleton]
    exact not_or.2 ⟨(P.lt i).not_ge, ih⟩

@[implicit_reducible] protected def Sub : Type := Set.Icc (P.lower .univ) (P.upper .univ)

instance : CompleteLattice P.Sub :=
  have : Fact (P.lower .univ ≤ P.upper .univ) := ⟨inf_le_right⟩; inferInstanceAs (CompleteLattice (Set.Icc (P.lower .univ) (P.upper .univ)))

def induce (X : L) : P.Sub := ⟨P.lower .univ ⊔ X ⊓ P.upper .univ, le_sup_left, sup_le inf_le_right inf_le_right⟩

def cut (X : L) : P.Sub := ⟨(X ⊔ P.null .univ) ⊓ P.upper .univ, inf_le_inf_right _ le_sup_right, inf_le_right⟩

variable {Z : P.Sub}

theorem induce_le_iff : P.induce X ≤ Z ↔ X ⊓ P.upper .univ ≤ Z.1 := (sup_le_iff (α := L)).trans (and_iff_right Z.2.1)
theorem le_cut_iff : Z ≤ P.cut X ↔ Z.1 ≤ X ⊔ P.null .univ := (le_inf_iff (α := L)).trans (and_iff_left Z.2.2)

theorem induce_le_cut : P.induce X ≤ P.cut Y ↔ X ⊓ P.upper .univ ≤ Y ⊔ P.null .univ :=
  P.induce_le_iff.trans (le_inf_iff.trans (and_iff_left inf_le_right))

theorem induce_mono : Monotone P.induce := fun _ _ h => sup_le_sup_left (α := L) (inf_le_inf_right _ h) _
theorem cut_le_cut (h : X ≤ Y ⊔ P.null S) : P.cut X ≤ P.cut Y :=
  P.le_cut_iff.2 (inf_le_left.trans (sup_le (h.trans (sup_le_sup_left (P.null_le S) _)) le_sup_right))
theorem cut_mono : Monotone P.cut := fun _ _ h => P.cut_le_cut (S := ∅) (le_sup_of_le_left h)

theorem induce_val (Z : P.Sub) : P.induce Z.1 = Z :=
  le_antisymm (P.induce_le_iff.2 inf_le_left) (le_sup_of_le_right (α := L) (le_inf le_rfl Z.2.2))
theorem induce_upper (S) : P.induce (P.upper S) = ⊤ := top_unique (le_sup_of_le_right (α := L) (le_inf (P.upper_le S) le_rfl))
theorem cut_bot : P.cut ⊥ = ⊥ := Subtype.ext (congrArg (· ⊓ _) (bot_sup_eq _))

theorem inf_upper (l : X ≤ P.upper S) : X ⊓ P.upper .univ = X ⊓ P.upper Sᶜ := by rw [P.upper_univ S, ← inf_assoc, inf_eq_left.2 l]

theorem induce_le_cut_iff (h : Lies S X) (l : X ≤ P.upper S) (k : Lies S Y) : P.induce X ≤ P.cut Y ↔ X ≤ Y ⊔ P.null S := by
  rw [induce_le_cut, P.inf_upper l, P.null_univ S, ← sup_assoc, Exact.inf_le_sup_iff S, or_iff_left (P.not_upper_le _)]

theorem cut_sup_le (h : Lies S X) (k : Lies Sᶜ Y) (a : (X ⊔ P.null S) ⊓ P.upper .univ ≤ Z.1)
    (b : (Y ⊔ P.null Sᶜ) ⊓ P.upper .univ ≤ Z.1) : P.cut (X ⊔ Y) ≤ Z := by
  change (X ⊔ Y ⊔ P.null .univ) ⊓ P.upper .univ ≤ Z.1
  generalize Z.1 = Z at *
  rw [P.upper_univ S] at a b ⊢
  rw [P.null_univ S, sup_sup_sup_comm, inf_comm, Exact.prod_inf_sup S]
  exact sup_le (le_of_eq_of_le (by ac_rfl) a) (le_of_eq_of_le (by ac_rfl) b)

theorem cut_sup (d : Disjoint S T) (h : Lies S X) (k : Lies T Y) : P.cut (X ⊔ Y) = P.cut X ⊔ P.cut Y :=
  le_antisymm (P.cut_sup_le h k.mono (le_sup_of_le_left (α := L) (inf_le_inf_right _ (sup_le_sup_left (P.null_le _) _)))
    (le_sup_of_le_right (α := L) (inf_le_inf_right _ (sup_le_sup_left (P.null_le _) _)))) (P.cut_mono.le_map_sup ..)

structure Within (S : Set Λ) (X : L) : Prop where
  lies : Lies S X
  lower : P.lower S ≤ X
  upper : X ≤ P.upper S

theorem within_cut (h : Lies S X) : P.Within S ((X ⊔ P.null S) ⊓ P.upper S) := ⟨by legs, inf_le_inf_right _ le_sup_right, inf_le_right⟩

theorem cut_eq (h : Lies S X) : P.cut X = P.induce ((X ⊔ P.null S) ⊓ P.upper S) := by
  refine le_antisymm ((P.cut_mono le_sup_left).trans (P.cut_sup_le (Y := ⊥) h Lines.lies_bot ?_ ?_)) ?_
  · exact le_sup_of_le_right (le_inf (inf_le_inf_left _ (P.upper_le S)) inf_le_right)
  · exact le_sup_of_le_left (inf_le_inf_right _ (sup_le bot_le (P.null_le _)))
  · exact (P.induce_le_cut_iff (P.within_cut h).lies inf_le_right h).2 inf_le_left

theorem induce_iSup {X : σ → L} (h : ∀ a, Lies S (X a)) (l : ∀ a, X a ≤ P.upper S) : P.induce (⨆ a, X a) = ⨆ a, P.induce (X a) :=
  eq_of_forall_ge_iff fun Z => by
    rw [induce_le_iff, P.inf_upper (iSup_le l), Exact.iSup_inf S]; simp only [iSup_le_iff, induce_le_iff, P.inf_upper (l _)]

theorem induce_sup (h : Lies S X) (l : X ≤ P.upper S) (k : Lies S Y) (m : Y ≤ P.upper S) : P.induce (X ⊔ Y) = P.induce X ⊔ P.induce Y :=
  eq_of_forall_ge_iff fun Z => by
    rw [induce_le_iff, P.inf_upper (sup_le l m), Exact.sup_inf S]; simp only [sup_le_iff, induce_le_iff, P.inf_upper l, P.inf_upper m]

theorem induce_lower (S) : P.induce (P.lower S) = ⊥ :=
  bot_unique (P.induce_le_iff.2 (inf_le_inf_right _ (inf_le_left.trans (P.null_le S))))

theorem induce_lower_sup (h : Lies S X) (l : X ≤ P.upper S) : P.induce (P.lower S ⊔ X) = P.induce X := by
  rw [P.induce_sup (P.lies_lower S) inf_le_right h l, induce_lower, bot_sup_eq]

theorem cut_eq_induce (h : Lies S X) (l : X ≤ P.upper S) : P.cut X = P.induce X := by
  rw [P.cut_eq h, sup_inf_assoc_of_le _ l, sup_comm, ← lower_eq, P.induce_lower_sup h l]

variable {P}

namespace Within
variable (h : P.Within S X) (k : P.Within S Y)
include h

theorem cut : P.cut X = P.induce X := P.cut_eq_induce h.lies h.upper

theorem eq : (X ⊔ P.null S) ⊓ P.upper S = X := by rw [sup_inf_assoc_of_le _ h.upper]; exact sup_eq_left.2 h.lower

theorem le_induce_iff : Z ≤ P.induce X ↔ Z.1 ≤ X ⊔ P.null Sᶜ := by
  have := h.lies
  conv_rhs => rw [← h.eq, Exact.inf_sup S, le_inf_iff, sup_assoc, ← null_univ]
  rw [← h.cut, le_cut_iff, and_iff_left (le_sup_of_le_left (Z.2.2.trans (P.upper_le S)))]

include k

theorem sup : P.Within S (X ⊔ Y) := ⟨h.lies.sup k.lies, le_sup_of_le_left h.lower, sup_le h.upper k.upper⟩
theorem inf : P.Within S (X ⊓ Y) := ⟨h.lies.inf k.lies, le_inf h.lower k.lower, inf_le_of_left_le h.upper⟩

theorem le_iff : P.induce X ≤ P.induce Y ↔ X ≤ Y := by
  rw [← k.cut, P.induce_le_cut_iff h.lies h.upper k.lies, ← and_iff_left (a := X ≤ Y ⊔ _) h.upper, ← le_inf_iff, k.eq]

theorem induce_inf : P.induce (X ⊓ Y) = P.induce X ⊓ P.induce Y := eq_of_forall_le_iff fun Z => by
  rw [(h.inf k).le_induce_iff, Exact.inf_sup S h.lies k.lies, le_inf_iff, le_inf_iff, h.le_induce_iff, k.le_induce_iff]

end Within

variable (P)

theorem within_iInf {X : σ → L} (h : ∀ a, P.Within S (X a)) : P.Within S (P.upper S ⊓ ⨅ a, X a) :=
  ⟨(P.lies_upper S).inf (lies_iInf fun a => (h a).lies), le_inf inf_le_right (le_iInf fun a => (h a).lower), inf_le_left⟩

theorem induce_iInf {X : σ → L} (h : ∀ a, P.Within S (X a)) : P.induce (P.upper S ⊓ ⨅ a, X a) = ⨅ a, P.induce (X a) :=
  eq_of_forall_le_iff fun Z => by
    have l a := (h a).lies
    rw [(P.within_iInf h).le_induce_iff, Exact.inf_sup S, Exact.iInf_sup S]
    simp only [le_inf_iff, le_iInf_iff, (h _).le_induce_iff, le_sup_of_le_left (Z.2.2.trans (P.upper_le S)), true_and]

theorem induce_mul (d : Disjoint S T) (h : P.Within S X) (k : P.Within T Y) : P.induce (X ⊓ Y) = P.induce X ⊓ P.induce Y := by
  have := h.lies; have : Lies Sᶜ Y := k.lies.mono
  refine le_antisymm (P.induce_mono.map_inf_le ..) ?_
  rw [← P.cut_eq_induce (S := S ∪ T) (X := X ⊓ Y) (.inf h.lies.mono k.lies.mono) (P.upper_union S T ▸ inf_le_inf h.upper k.upper), le_cut_iff]
  calc _ ≤ (X ⊔ P.null Sᶜ) ⊓ (Y ⊔ P.null .univ) := inf_le_inf (h.le_induce_iff.1 le_rfl) (P.le_cut_iff.1 k.cut.ge)
    _ ≤ _ := by rw [P.null_univ S, sup_left_comm Y, Exact.grid S, inf_comm X (Y ⊔ _), Exact.sup_inf Sᶜ]; order

theorem induce_prod (d : Disjoint S T) (h : P.Within S X) (k : P.Within T Y) :
    P.induce (P.lower (S ∪ T) ⊔ X ⊓ Y) = P.induce X ⊓ P.induce Y := by
  rw [P.induce_lower_sup (.inf h.lies.mono k.lies.mono) (P.upper_union S T ▸ inf_le_inf h.upper k.upper), P.induce_mul d h k]

theorem exists_cut_inter (h : Lies S X) (k : Lies T Y) (e : P.cut X = P.cut Y) : ∃ W, Lies (S ∩ T) W ∧ P.cut W = P.cut Y := by
  rw [P.cut_eq h] at e
  obtain ⟨a, -, u⟩ := P.within_cut h
  generalize (X ⊔ P.null S) ⊓ P.upper S = V at *
  have w : Lies (S ∩ T) (span (S \ T) (P.null (S \ T)) V) := lies_span (P.lies_null _) (by rwa [Set.inter_union_sdiff])
  have l : span (S \ T) (P.null (S \ T)) V ≤ P.upper (S ∩ T) := span_le (le_sup_of_le_left (u.trans (biInf_mono fun _ => And.left)))
  refine ⟨_, w, le_antisymm ?_ (e ▸ P.induce_le_cut.2 ?_)⟩
  · have := P.induce_le_cut.1 e.le
    rw [P.inf_upper u, P.null_univ (S \ T), sup_comm (P.null _), ← sup_assoc] at this
    have := span_le (S := S \ T) this
    rw [span_inf Sᶜ] at this
    rw [P.cut_eq_induce w l, induce_le_cut]
    grw [P.upper_le Sᶜ, this, P.null_le]
  · exact inf_le_left.trans ((le_span_sup (S \ T) (P.null (S \ T)) V).trans (sup_le_sup_left (P.null_le _) _))

end Layers
end GaussianFoundations.Lines.Model
