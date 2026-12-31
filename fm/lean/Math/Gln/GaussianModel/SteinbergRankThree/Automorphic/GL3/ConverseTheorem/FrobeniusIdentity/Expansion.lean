import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.FrobeniusIdentity.Defs

namespace AutomorphicGLn.Converse
open Finset

variable {ι A R : Type*} [LinearOrder ι] [AddCommMonoid A] [CommRing R] {s c : Finset ι} {P : List (Finset ι)} {a : ι}

def cycleList : List ι → Multiset (List (Finset ι))
  | [] => {[]}
  | a :: L => (cycleList L).map ({a} :: ·) + ∑ i ∈ L.toFinset, (cycleList L).map (List.map (follow a i))

def cycles (s : Finset ι) : Multiset (List (Finset ι)) := cycleList (s.sort (· ≥ ·))

@[simp] theorem cycles_empty : cycles (∅ : Finset ι) = {[]} := by simp [cycles, cycleList]

theorem cycles_insert (h : ∀ i ∈ s, i < a) :
    cycles (insert a s) = (cycles s).map ({a} :: ·) + ∑ i ∈ s, (cycles s).map (List.map (follow a i)) := by
  rw [cycles, sort_insert (· ≥ ·) (fun i hi => (h i hi).le) (notMem_of_lt h)]
  simp [cycleList, cycles]

structure IsPartition (s : Finset ι) (P : List (Finset ι)) : Prop where
  nonempty : ∀ c ∈ P, c.Nonempty
  subset : ∀ c ∈ P, c ⊆ s
  sum {B : Type} [AddCommMonoid B] (x : ι → B) : (P.map fun c => ∑ i ∈ c, x i).sum = ∑ i ∈ s, x i

theorem isPartition_of_mem_cycles (hP : P ∈ cycles s) : IsPartition s P := by
  induction s using Finset.induction_on_max generalizing P with
  | empty => constructor <;> simp_all
  | insert a s h ih =>
    have ha := notMem_of_lt h
    simp only [cycles_insert h, Multiset.mem_add, Multiset.mem_sum, Multiset.mem_map] at hP
    obtain ⟨P, hP, rfl⟩ | ⟨i, hi, P, hP, rfl⟩ := hP
    · exact ⟨by simpa using (ih hP).1, List.forall_mem_cons.2 ⟨by simp, fun c hc => ((ih hP).2 c hc).trans (subset_insert _ _)⟩,
        fun x => by simp [(ih hP).sum, ha]⟩
    refine ⟨List.forall_mem_map.2 fun c hc => follow_nonempty ((ih hP).1 c hc) i,
      List.forall_mem_map.2 fun c hc => follow_subset ((ih hP).2 c hc) i, fun x => ?_⟩
    rw [show insert a s = follow a i s by simp [follow, hi], ← sum_follow _ ha, ← (ih hP).sum, List.map_map]
    exact congrArg _ (List.map_congr_left fun c hc => (sum_follow x (fun m => ha ((ih hP).2 c hc m)) i).symm)

theorem Fr_eq_sum_cycles (g : A → R) (s : Finset ι) (x : ι → A) :
    Fr g s x = (-1) ^ #s * ((cycles s).map fun P => (P.map fun c => -g (∑ i ∈ c, x i)).prod).sum := by
  induction s using Finset.induction_on_max generalizing x with
  | empty => simp
  | insert a s h ih =>
    have ha := notMem_of_lt h
    have e (m : ι → Multiset (List (Finset ι))) (f : List (Finset ι) → R) :
        ((∑ i ∈ s, m i).map f).sum = ∑ i ∈ s, ((m i).map f).sum :=
      map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom f)) m s
    rw [Fr_insert _ _ h, cycles_insert h, Multiset.map_add, Multiset.sum_add, e, card_insert_of_notMem ha, mul_add, mul_sum,
      sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · simp only [ih, Multiset.map_map, Function.comp_def, List.map_cons, List.prod_cons, Multiset.sum_map_mul_left, sum_singleton]
      ring
    refine sum_congr rfl fun i _ => ?_
    rw [ih, pow_succ, mul_neg_one, neg_mul, Multiset.map_map]
    congr 3
    refine Multiset.map_congr rfl fun P hP => ?_
    rw [Function.comp, List.map_map]
    refine congrArg _ (List.map_congr_left fun c hc => ?_)
    rw [sum_follow x fun m => ha ((isPartition_of_mem_cycles hP).2 c hc m), Function.comp]

def partitions (s : Finset ι) : Finset (List (Finset ι)) := (cycles s).toFinset

def frCoef (s : Finset ι) (P : List (Finset ι)) : ℤ := (-1) ^ (#s + P.length) * (cycles s).count P

theorem isPartition (h : P ∈ partitions s) : IsPartition s P := isPartition_of_mem_cycles (Multiset.mem_toFinset.1 h)

theorem frCoef_ne_zero (h : P ∈ partitions s) : frCoef s P ≠ 0 := by simpa [frCoef, partitions] using h

theorem Fr_eq_sum (g : A → R) (s : Finset ι) (x : ι → A) :
    Fr g s x = ∑ P ∈ partitions s, frCoef s P * (P.map fun c => g (∑ i ∈ c, x i)).prod := by
  rw [Fr_eq_sum_cycles, sum_multiset_map_count, mul_sum]
  refine sum_congr rfl fun P _ => ?_
  have := List.prod_map_neg (P.map fun c => g (∑ i ∈ c, x i))
  simp only [List.map_map, Function.comp_def, List.length_map] at this
  simp [this, frCoef]; ring

theorem singleton_mem_partitions (ne : s.Nonempty) : [s] ∈ partitions s := by
  rw [partitions, Multiset.mem_toFinset]
  induction s using Finset.induction_on_max with
  | empty => simp at ne
  | insert a s h ih =>
    simp only [cycles_insert h, Multiset.mem_add, Multiset.mem_sum, Multiset.mem_map]
    obtain rfl | ⟨i, hi⟩ := s.eq_empty_or_nonempty
    exacts [by simp, .inr ⟨i, hi, [s], ih ⟨i, hi⟩, by simp [follow, hi]⟩]

namespace IsPartition
variable (h : IsPartition s P)
include h
omit [LinearOrder ι]

theorem sum_card : (P.map card).sum = #s := by simpa using h.sum fun _ => (1 : ℕ)

theorem length_le : P.length ≤ #s := by
  simpa [h.sum_card] using List.length_le_sum_of_one_le (P.map card) (by simpa using h.nonempty)

theorem two_le (ne : s.Nonempty) (hP : P ≠ [s]) : 2 ≤ P.length ∧ ∀ c ∈ P, #c < #s := by
  have e := h.sum_card
  match P with
  | [] => exact (ne.card_pos.ne e).elim
  | [c] => exact (hP (by rw [eq_of_subset_of_card_le (h.subset c (by simp)) (by simpa using e.ge)])).elim
  | c :: d :: P =>
    have := (h.nonempty c (by simp)).card_pos
    have := (h.nonempty d (by simp)).card_pos
    simp only [List.map_cons, List.sum_cons] at e
    refine ⟨by simp, List.forall_mem_cons.2 ⟨by omega, List.forall_mem_cons.2 ⟨by omega, fun b hb => ?_⟩⟩⟩
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := card) hb)
    omega

end IsPartition

variable {g g' : A → ℂ} {x : ι → A} {B δ : ℝ}

theorem norm_Fr_le (hB : 1 ≤ B) (H : ∀ c ⊆ s, c.Nonempty → ‖g (∑ i ∈ c, x i)‖ ≤ B) :
    ‖Fr g s x‖ ≤ (#s).factorial * B ^ #s := by
  induction s using Finset.induction_on_max generalizing x with
  | empty => simp
  | insert a s h ih =>
    have ha := notMem_of_lt h
    have h₁ : ‖g (x a)‖ ≤ B := by simpa using H {a} (by simp)
    have h₂ (i) := ih (x := x + Pi.single i (x a)) fun c hc ne => by
      rw [sum_follow _ fun m => ha (hc m)]; exact H _ (follow_subset hc i) (follow_nonempty ne i)
    grw [Fr_insert _ _ h, norm_sub_le, norm_mul, norm_sum_le_of_le _ fun i _ => h₂ i, h₁,
      ih fun c hc => H c (hc.trans (subset_insert _ _)), sum_const, nsmul_eq_mul, card_insert_of_notMem ha, Nat.factorial_succ]
    have : 0 ≤ #s * ((#s).factorial * B ^ #s) * (B - 1) := mul_nonneg (by positivity) (by linarith)
    push_cast; rw [pow_succ]; linarith

theorem norm_Fr_sub_le (hB : 1 ≤ B) (hδ : 0 ≤ δ) (H : ∀ c ⊆ s, c.Nonempty →
    ‖g (∑ i ∈ c, x i)‖ ≤ B ∧ ‖g' (∑ i ∈ c, x i)‖ ≤ B ∧ ‖g (∑ i ∈ c, x i) - g' (∑ i ∈ c, x i)‖ ≤ δ) :
    ‖Fr g s x - Fr g' s x‖ ≤ #s * (#s).factorial * B ^ #s * δ := by
  induction s using Finset.induction_on_max generalizing x with
  | empty => simp
  | insert a s h ih =>
    have ha := notMem_of_lt h
    have h₁ := H {a} (by simp) (by simp)
    rw [sum_singleton] at h₁
    have h₂ (i) := ih (x := x + Pi.single i (x a)) fun c hc ne => by
      rw [sum_follow _ fun m => ha (hc m)]; exact H _ (follow_subset hc i) (follow_nonempty ne i)
    have H' (c) (hc : c ⊆ s) := H c (hc.trans (subset_insert _ _))
    have e : Fr g (insert a s) x - Fr g' (insert a s) x = (g (x a) - g' (x a)) * Fr g s x + g' (x a) * (Fr g s x - Fr g' s x) -
        ∑ i ∈ s, (Fr g s (x + Pi.single i (x a)) - Fr g' s (x + Pi.single i (x a))) := by
      simp only [Fr_insert _ _ h, sum_sub_distrib]; ring
    grw [e, norm_sub_le, norm_add_le, norm_mul, norm_mul, norm_sum_le_of_le _ fun i _ => h₂ i, h₁.2.2, h₁.2.1, ih H',
      norm_Fr_le hB fun c hc ne => (H' c hc ne).1, sum_const, nsmul_eq_mul, card_insert_of_notMem ha, Nat.factorial_succ]
    have : 0 ≤ #s * ((#s).factorial * B ^ #s * δ) * B := by positivity
    have : 0 ≤ (#s ^ 2 + 1) * ((#s).factorial * B ^ #s * δ) * (B - 1) := mul_nonneg (by positivity) (by linarith)
    push_cast; rw [pow_succ]; linarith

end AutomorphicGLn.Converse
