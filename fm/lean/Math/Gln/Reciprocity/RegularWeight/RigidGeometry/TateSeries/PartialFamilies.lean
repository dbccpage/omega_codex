import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.AdicSum
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ChangeOfWeight.TateRestrictedSeries

variable {A : Type*} [CommRing A] {ι : Type*} [DecidableEq ι]

open Classical in
noncomputable def partialEvalFamily (c : (ι →₀ ℕ) → A) (V : Finset ι) (a : ι → A) (j0 : ι →₀ ℕ) :
    (ι →₀ ℕ) → A := fun j =>
  if ∀ i, i ∉ V → j i = j0 i then c j * ∏ i ∈ V, a i ^ j i else 0

open Classical in
noncomputable def shiftedPartialEvalFamily (c : (ι →₀ ℕ) → A) (V : Finset ι) (s : ι) (a : ι → A) (x : A)
    (j0 : ι →₀ ℕ) (e : ℕ) : (ι →₀ ℕ) → A := fun j =>
  if (∀ i, i ∉ insert s V → j i = j0 i) ∧ e ≤ j s then
    c j * x ^ (j s - e) * ∏ i ∈ V, a i ^ j i else 0

variable {I : Ideal A}

omit [DecidableEq ι] in
theorem isNull_partialEvalFamily {c : (ι →₀ ℕ) → A} (hc : IsNull I c) (V : Finset ι) (a : ι → A)
    (j0 : ι →₀ ℕ) : IsNull I (partialEvalFamily c V a j0) :=
  hc.mono fun k j h => by
    unfold partialEvalFamily
    split_ifs
    · exact Ideal.mul_mem_right _ _ h
    · exact zero_mem _

theorem isNull_shiftedPartialEvalFamily {c : (ι →₀ ℕ) → A} (hc : IsNull I c) (V : Finset ι) (s : ι) (a : ι → A)
    (x : A) (j0 : ι →₀ ℕ) (e : ℕ) : IsNull I (shiftedPartialEvalFamily c V s a x j0 e) :=
  hc.mono fun k j h => by
    unfold shiftedPartialEvalFamily
    split_ifs
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h)
    · exact zero_mem _

theorem shiftedPartialEvalFamily_zero (c : (ι →₀ ℕ) → A) {V : Finset ι} {s : ι} (hs : s ∉ V) (a : ι → A) (x : A)
    (j0 : ι →₀ ℕ) :
    shiftedPartialEvalFamily c V s a x j0 0 = partialEvalFamily c (insert s V) (Function.update a s x) j0 := by
  classical
  funext j
  unfold shiftedPartialEvalFamily partialEvalFamily
  simp only [zero_le, and_true, Nat.sub_zero]
  split_ifs
  · rw [Finset.prod_insert hs, Function.update_self, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (fun h => hs (by rw [← h]; exact hi))]
  · rfl

theorem shiftedPartialEvalFamily_eq_add_succ (c : (ι →₀ ℕ) → A) (V : Finset ι) {s : ι} (hs : s ∉ V) (a : ι → A) (x : A)
    (j0 : ι →₀ ℕ) (e : ℕ) :
    shiftedPartialEvalFamily c V s a x j0 e =
      partialEvalFamily c V a (Finsupp.update j0 s e) + fun j => x * shiftedPartialEvalFamily c V s a x j0 (e + 1) j := by
  funext j
  simp only [Pi.add_apply]
  unfold shiftedPartialEvalFamily partialEvalFamily
  by_cases hQ : ∀ i, i ∉ insert s V → j i = j0 i
  · have hV : (∀ i, i ∉ V → j i = (Finsupp.update j0 s e) i) ↔ j s = e := by
      constructor
      · intro h; simpa [Finsupp.update_apply] using h s hs
      · intro h i hi
        rw [Finsupp.update_apply]
        by_cases his : i = s
        · subst his; simpa using h
        · rw [if_neg his]
          exact hQ i (by simp [his, hi])
    rcases lt_trichotomy (j s) e with hlt | heq | hgt
    · rw [if_neg (fun h => absurd h.2 (by omega)), if_neg (fun h => absurd (hV.mp h) (by omega)),
        if_neg (fun h => absurd h.2 (by omega))]
      ring
    · rw [if_pos ⟨hQ, heq.ge⟩, if_pos (hV.mpr heq), if_neg (fun h => absurd h.2 (by omega)),
        heq, Nat.sub_self]
      ring
    · rw [if_pos ⟨hQ, hgt.le⟩, if_neg (fun h => absurd (hV.mp h) (by omega)), if_pos ⟨hQ, hgt⟩]
      obtain ⟨d, hd⟩ : ∃ d, j s - e = d + 1 := ⟨j s - e - 1, by omega⟩
      rw [hd, show j s - (e + 1) = d by omega, pow_succ]
      ring
  · have hV : ¬ ∀ i, i ∉ V → j i = (Finsupp.update j0 s e) i := by
      intro h; apply hQ; intro i hi
      have hiV : i ∉ V := fun h' => hi (Finset.mem_insert_of_mem h')
      have his : i ≠ s := fun h' => hi (h' ▸ Finset.mem_insert_self _ _)
      rw [h i hiV, Finsupp.update_apply, if_neg his]
    rw [if_neg (fun h => hQ h.1), if_neg hV, if_neg (fun h => hQ h.1)]
    ring

end ChangeOfWeight.TateRestrictedSeries
