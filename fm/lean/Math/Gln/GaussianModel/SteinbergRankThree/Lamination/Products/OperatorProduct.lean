import Gln.GaussianModel.SteinbergRankThree.Adic.BoundedOperators

noncomputable section

namespace SteinbergRankThree.Bop

open GaussianFoundations Maass RankTwoForms Function Finset

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} {F : Finset ι} {x y : ι → Bop K} {S : ι → Set Site} {a : ι} {c : Bop K}

def prod (F : Finset ι) (x : ι → Bop K) : Bop K := (F.toList.map x).prod

@[simp] theorem prod_empty : prod ∅ x = 1 := by simp [prod]

theorem prod_congr (e : ∀ a ∈ F, x a = y a) : prod F x = prod F y := congrArg List.prod (List.map_congr_left (by simpa))

theorem prod_induction (p : Bop K → Prop) (one : p 1) (mul : ∀ a b, p a → p b → p (a * b)) (h : ∀ a ∈ F, p (x a)) : p (prod F x) :=
  List.prod_induction p mul one (by simpa)

theorem on_prod (o : ∀ a, (x a).On (S a)) : (prod F x).On (⋃ a ∈ F, S a) :=
  prod_induction _ .one (fun _ _ => .mul) fun a m => (o a).mono (Set.subset_biUnion_of_mem (u := S) m)

theorem on_prod_iUnion (o : ∀ a, (x a).On (S a)) : (prod F x).On (⋃ a, S a) := (on_prod o).mono (Set.iUnion₂_subset_iUnion ..)

theorem commute_prod (h : ∀ a ∈ F, Commute c (x a)) : Commute c (prod F x) := prod_induction _ (.one_right _) (fun _ _ => .mul_right) h

theorem norm_prod_le_one [Datum] (h : ∀ a, ‖x a‖ ≤ 1) : ‖prod F x‖ ≤ 1 :=
  prod_induction (‖·‖ ≤ 1) norm_one.le (fun a b h k => by grw [norm_mul_le, h, k, one_mul]) fun a _ => h a

variable (d : Pairwise fun a b => Disjoint (S a) (S b))

include d

theorem prod_insert [DecidableEq ι] (o : ∀ a, (x a).On (S a)) (n : a ∉ F) : prod (insert a F) x = x a * prod F x :=
  ((toList_insert n).map x).prod_eq' (List.pairwise_map.2 ((nodup_toList _).imp fun n => (o _).commute (o _) (d n)))

theorem prod_mul (o : ∀ a, (x a).On (S a)) (p : ∀ a, (y a).On (S a)) : prod F x * prod F y = prod F fun a => x a * y a := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | insert a F n h =>
    rw [prod_insert d o n, prod_insert d p n, prod_insert d (fun a => (o a).mul (p a)) n, ← h]
    exact (commute_prod fun b m => (p a).commute (o b) (d (by grind))).symm.mul_mul_mul_comm ..

theorem rank_prod (o : ∀ a, (x a).On (S a)) : (prod F x).rank = ∏ a ∈ F, (x a).rank := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | insert a F n h =>
    rw [prod_insert d o n, Finset.prod_insert n, ← h, (o a).rank_mul (on_prod o) (Set.disjoint_iUnion₂_right.2 fun b m => d (by grind))]

theorem prod_map (o : ∀ a, (x a).On (S a)) (e : κ ↪ ι) (F : Finset κ) : prod (F.map e) x = prod F fun b => x (e b) := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | insert a F n h => rw [map_insert, prod_insert d o (by simpa), h, prod_insert (d.comp_of_injective e.injective) (fun b => o (e b)) n]

variable [Fintype ι] [DecidableEq ι]

theorem prod_split (o : ∀ a, (x a).On (S a)) (a) : prod univ x = x a * prod univ fun b : {b // b ≠ a} => x b := by
  refine .trans ?_ (congrArg _ (prod_map d o (.subtype _) univ))
  rw [← prod_insert d o (by simp)]; congr; ext b; simp [em]

omit d in
theorem card_ne_lt (a : ι) : Fintype.card {b // b ≠ a} < Fintype.card ι := Fintype.card_subtype_lt (x := a) (by simp)

omit d in
theorem prod_sum {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Set Site} (d : Pairwise fun a b => Disjoint (S a) (S b)) {P : ι → Type}
    {x : ∀ a, P a → Bop K} (o : ∀ a z, (x a z).On (S a)) (A : ∀ a, Finset (P a)) :
    (prod univ fun a => ∑ z ∈ A a, x a z) = ∑ z ∈ Fintype.piFinset A, prod univ fun a => x a (z a) := by
  obtain _ | ⟨⟨a⟩⟩ := isEmpty_or_nonempty ι
  · simp
  rw [prod_split d (fun a => .sum fun z _ => o a z) a, prod_sum (ι := {b // b ≠ a}) (d.comp_of_injective Subtype.val_injective) (fun b => o b),
    sum_mul_sum, ← sum_product']
  refine (sum_equiv (Equiv.piSplitAt a P) (fun z => ?_) fun z _ => prod_split d (fun a => o a _) a).symm
  simp only [Fintype.mem_piFinset, Equiv.piSplitAt_apply, mem_product, Subtype.forall]; grind
termination_by Fintype.card ι
decreasing_by exact card_ne_lt a

end SteinbergRankThree.Bop
