import Mathlib

namespace AutomorphicGLn.Converse
open Finset

variable {ι A A' R R' : Type*} [LinearOrder ι] [AddCommMonoid A] [AddCommMonoid A'] [CommRing R] [CommRing R']

def frList (g : A → R) : List ι → (ι → A) → R
  | [], _ => 1
  | a :: L, x => g (x a) * frList g L x - ∑ i ∈ L.toFinset, frList g L (x + Pi.single i (x a))

def Fr (g : A → R) (s : Finset ι) (x : ι → A) : R := frList g (s.sort (· ≥ ·)) x

variable (g g' : A → R) (s : Finset ι) (x : ι → A) {a : ι}

@[simp] theorem Fr_empty : Fr g ∅ x = 1 := by simp [Fr, frList]

variable {s} in
theorem notMem_of_lt (h : ∀ i ∈ s, i < a) : a ∉ s := fun m => (h a m).false

variable {s} in
theorem Fr_insert (h : ∀ i ∈ s, i < a) :
    Fr g (insert a s) x = g (x a) * Fr g s x - ∑ i ∈ s, Fr g s (x + Pi.single i (x a)) := by
  rw [Fr, sort_insert (· ≥ ·) (fun i hi => (h i hi).le) (notMem_of_lt h)]
  simp [frList, Fr]

@[simp] theorem Fr_singleton : Fr g {a} x = g (x a) := by simpa using Fr_insert g x (s := ∅) (a := a) (by simp)

def follow (a i : ι) (c : Finset ι) : Finset ι := if i ∈ c then insert a c else c

theorem sum_follow {c : Finset ι} (h : a ∉ c) (i : ι) :
    ∑ j ∈ c, (x + Pi.single i (x a) : ι → A) j = ∑ j ∈ follow a i c, x j := by
  unfold follow; split_ifs with m <;> simp [sum_add_distrib, m, h, add_comm]

theorem follow_subset {c s : Finset ι} (h : c ⊆ s) (i : ι) : follow a i c ⊆ insert a s := by
  unfold follow; split_ifs; exacts [insert_subset_insert _ h, h.trans (subset_insert _ _)]

theorem follow_nonempty {c : Finset ι} (h : c.Nonempty) (i : ι) : (follow a i c).Nonempty := by
  unfold follow; split_ifs <;> simp [h]

variable {g s x} in
theorem Fr_congr {g' : A' → R} {x' : ι → A'} (H : ∀ c ⊆ s, c.Nonempty → g (∑ i ∈ c, x i) = g' (∑ i ∈ c, x' i)) :
    Fr g s x = Fr g' s x' := by
  induction s using Finset.induction_on_max generalizing x x' with
  | empty => simp
  | insert a s h ih =>
    rw [Fr_insert _ _ h, Fr_insert _ _ h, ih fun c hc => H c (hc.trans (subset_insert _ _)),
      show g (x a) = g' (x' a) by simpa using H {a} (by simp)]
    refine congrArg _ (sum_congr rfl fun i _ => ih fun c hc ne => ?_)
    have : a ∉ c := fun m => notMem_of_lt h (hc m)
    rw [sum_follow _ this, sum_follow _ this, H _ (follow_subset hc i) (follow_nonempty ne i)]

theorem map_Fr {Φ : Type*} [FunLike Φ R R'] [RingHomClass Φ R R'] (f : Φ) :
    f (Fr g s x) = Fr (fun ξ => f (g ξ)) s x := by
  induction s using Finset.induction_on_max generalizing x with
  | empty => simp
  | insert a s h ih => simp [Fr_insert _ _ h, ih]

theorem Fr_scale {χ : A → R} (zero : χ 0 = 1) (add : ∀ a b, χ (a + b) = χ a * χ b) :
    Fr (fun ξ => χ ξ * g ξ) s x = χ (∑ i ∈ s, x i) * Fr g s x := by
  induction s using Finset.induction_on_max generalizing x with
  | empty => simp [zero]
  | insert a s h ih =>
    simp only [Fr_insert _ _ h, ih, mul_sub, mul_sum, sum_follow _ (notMem_of_lt h)]
    congr 1
    · rw [sum_insert (notMem_of_lt h), add]; ring
    · exact sum_congr rfl fun i hi => by simp [follow, hi]

theorem Fr_const (m : R) : Fr (fun _ => m) s x = ∏ i ∈ range #s, (m - i) := by
  induction s using Finset.induction_on_max generalizing x with
  | empty => simp
  | insert a s h ih => simp [Fr_insert _ _ h, ih, notMem_of_lt h, prod_range_succ]; ring

variable {s} in
theorem Fr_add_single {i : ι} (h : i ∉ s) (y : A) : Fr g s (x + Pi.single i y) = Fr g s x :=
  Fr_congr fun c hc _ => by simp [sum_add_distrib, show i ∉ c from fun m => h (hc m)]

theorem Fr_add : Fr (fun ξ => g ξ + g' ξ) s x = ∑ J ∈ s.powerset, Fr g (s \ J) x * Fr g' J x := by
  induction s using Finset.induction_on_max generalizing x with
  | empty => simp
  | insert a s h ih =>
    have ha := notMem_of_lt h
    simp only [Fr_insert _ _ h, ih]
    rw [sum_powerset_insert ha, sum_comm, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun J hJ => ?_
    rw [mem_powerset] at hJ
    rw [insert_sdiff_of_notMem _ fun m => ha (hJ m), insert_sdiff_insert, sdiff_insert_of_notMem ha,
      Fr_insert _ _ fun i hi => h i (sdiff_subset hi), Fr_insert _ _ fun i hi => h i (hJ hi), ← sum_sdiff hJ,
      sum_congr (s₁ := s \ J) rfl fun i hi => by rw [Fr_add_single g' x (mem_sdiff.1 hi).2],
      sum_congr (s₁ := J) rfl fun i hi => by rw [Fr_add_single g x (notMem_sdiff_of_mem_right hi)],
      ← sum_mul, ← mul_sum]
    ring

theorem Fr_eq_zero {Z : Type*} {χ : Z → A → R} (zero : ∀ z, χ z 0 = 1) (add : ∀ z a b, χ z (a + b) = χ z a * χ z b)
    (l : Multiset Z) (h : l.card < #s) : Fr (fun ξ => (l.map (χ · ξ)).sum) s x = 0 := by
  induction l using Multiset.induction generalizing s with
  | empty => exact (Fr_const s x 0).trans (prod_eq_zero (mem_range.2 h) (by simp))
  | cons z l ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Fr_add]
    refine sum_eq_zero fun J hJ => ?_
    by_cases lt : l.card < #J
    · rw [ih J lt, mul_zero]
    have two : 1 < #(s \ J) := by rw [card_sdiff_of_subset (mem_powerset.1 hJ)]; rw [Multiset.card_cons] at h; omega
    have := Fr_scale (fun _ => 1) (s \ J) x (zero z) (add z)
    rw [Fr_const, prod_eq_zero (mem_range.2 two) (by simp)] at this
    simp only [mul_one, mul_zero] at this
    rw [this, zero_mul]

end AutomorphicGLn.Converse
