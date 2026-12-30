import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.PartialFamilies
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.EvaluationHom

namespace ChangeOfWeight.TateRestrictedSeries

variable {A : Type*} [CommRing A] {I : Ideal A} {ι : Type*}
  [IsDomain A] [IsAdicComplete I A]

theorem adicSum_partialEvalFamily_eq_zero_of_insert [DecidableEq ι] {c : (ι →₀ ℕ) → A} (hc : IsNull I c) {P : Set A}
    (hP : ∀ k : ℕ, ∃ x ∈ P, x ≠ 0 ∧ x ∈ I ^ k) {V : Finset ι} {s : ι} (hs : s ∉ V)
    (H : ∀ a : ι → A, (∀ i ∈ insert s V, a i ∈ P) → ∀ j0, adicSum₂ I (partialEvalFamily c (insert s V) a j0) = 0) :
    ∀ a : ι → A, (∀ i ∈ V, a i ∈ P) → ∀ j0, adicSum₂ I (partialEvalFamily c V a j0) = 0 := by
  intro a ha j0
  have Z : ∀ x ∈ P, x ≠ 0 → ∀ e : ℕ,
      (∀ e' < e, adicSum₂ I (partialEvalFamily c V a (Finsupp.update j0 s e')) = 0) →
      adicSum₂ I (shiftedPartialEvalFamily c V s a x j0 e) = 0 := by
    intro x hxP hx0 e
    induction e with
    | zero =>
      intro _
      rw [shiftedPartialEvalFamily_zero c hs a x j0]
      apply H
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiV
      · rw [Function.update_self]; exact hxP
      · rw [Function.update_of_ne (fun h => hs (by rw [← h]; exact hiV))]; exact ha i hiV
    | succ e ih =>
      intro hB
      have h1 := ih (fun e' he' => hB e' (by omega))
      rw [shiftedPartialEvalFamily_eq_add_succ c V hs a x j0 e,
        nsum_add_of_isNull (isNull_partialEvalFamily hc V a _) ((isNull_shiftedPartialEvalFamily hc V s a x j0 (e + 1)).mul_left x),
        nsum_mul_left_of_isNull (isNull_shiftedPartialEvalFamily hc V s a x j0 (e + 1)) x, hB e (by omega), zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_left hx0
  have B : ∀ e : ℕ, adicSum₂ I (partialEvalFamily c V a (Finsupp.update j0 s e)) = 0 := by
    intro e
    induction e using Nat.strong_induction_on with
    | _ e ih =>
      apply eq_zero_of_forall_mem I
      intro k
      obtain ⟨x, hxP, hx0, hxk⟩ := hP k
      have h0 := Z x hxP hx0 e ih
      have hd := nsum_sub_nsum_mem_pow (isNull_shiftedPartialEvalFamily hc V s a x j0 e)
        (isNull_partialEvalFamily hc V a (Finsupp.update j0 s e)) (k := k) (fun j => by
          rw [shiftedPartialEvalFamily_eq_add_succ c V hs a x j0 e]
          simp only [Pi.add_apply, add_sub_cancel_left]
          exact Ideal.mul_mem_right _ _ hxk)
      rw [h0, zero_sub] at hd
      exact neg_mem_iff.mp hd
  have := B (j0 s)
  rwa [Finsupp.update_self] at this

end ChangeOfWeight.TateRestrictedSeries
