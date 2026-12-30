import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.IdentityTheoremInduction
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.Units

namespace ChangeOfWeight.TateRestrictedSeries

variable {A : Type*} [CommRing A] {I : Ideal A} {ι : Type*}
  [IsDomain A] [IsAdicComplete I A]

theorem eq_zero_of_restricted_eval_eq_zero [Finite ι] {f : MvPowerSeries ι A} (hf : IsRes I f) {P : Set A}
    (hP : ∀ k : ℕ, ∃ x ∈ P, x ≠ 0 ∧ x ∈ I ^ k)
    (h : ∀ a : ι → A, (∀ i, a i ∈ P) → evF I f a = 0) : f = 0 := by
  classical
  have := Fintype.ofFinite ι
  set c : (ι →₀ ℕ) → A := fun j => MvPowerSeries.coeff j f with hcdef
  have hc : IsNull I c := hf
  have claim : ∀ W : Finset ι, ∀ a : ι → A, (∀ i ∈ Finset.univ \ W, a i ∈ P) →
      ∀ j0, adicSum₂ I (partialEvalFamily c (Finset.univ \ W) a j0) = 0 := by
    intro W
    refine Finset.induction_on W ?_ ?_
    · intro a ha j0
      rw [Finset.sdiff_empty]
      have e : partialEvalFamily c Finset.univ a j0 = fun j => MvPowerSeries.coeff j f * monomialValue₄ a j := by
        funext j
        unfold partialEvalFamily
        rw [if_pos (fun i hi => absurd (Finset.mem_univ i) hi), monomialValue₄,
          Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      rw [e]
      exact h a (fun i => ha i (by simp))
    · intro s W hsW ih
      have hV : s ∉ Finset.univ \ insert s W := by simp
      have hins : insert s (Finset.univ \ insert s W) = Finset.univ \ W := by
        ext i
        by_cases his : i = s
        · subst his; simp [hsW]
        · simp [his]
      exact adicSum_partialEvalFamily_eq_zero_of_insert hc hP hV (by rw [hins]; exact ih)
  ext j0
  have h0 := claim Finset.univ (fun _ => 0) (by simp) j0
  rw [Finset.sdiff_self, nsum_eq_sum_of_support_subset {j0} (fun j hj => ?_)] at h0
  · simpa [partialEvalFamily] using h0
  · unfold partialEvalFamily
    rw [if_neg]
    intro hj'
    exact hj (Finset.mem_singleton.mpr (Finsupp.ext fun i => hj' i (Finset.notMem_empty i)))

theorem restricted_ext_of_evalHom_eq [Finite ι] {P : Set A} (hP : ∀ k : ℕ, ∃ x ∈ P, x ≠ 0 ∧ x ∈ I ^ k)
    (f g : RestrictedSeriesSubalgebra I ι) (h : ∀ a : ι → A, (∀ i, a i ∈ P) → evI I a f = evI I a g) : f = g := by
  rw [← sub_eq_zero]
  apply Subtype.ext
  refine eq_zero_of_restricted_eval_eq_zero (f := ((f - g : RestrictedSeriesSubalgebra I ι) : MvPowerSeries ι A)) (f - g).2 hP fun a ha => ?_
  have := h a ha
  rw [← sub_eq_zero, ← map_sub] at this
  exact this

theorem ev_ext {R : Type*} [CommRing R] [IsLocalRing R] [IsDomain R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] {σ : Type*} [Finite σ] {P : Set R}
    (hP : ∀ k : ℕ, ∃ x ∈ P, x ≠ 0 ∧ x ∈ IsLocalRing.maximalIdeal R ^ k)
    (f g : Res R σ) (h : ∀ a : σ → R, (∀ i, a i ∈ P) → ev a f = ev a g) : f = g :=
  restricted_ext_of_evalHom_eq hP f g h

end ChangeOfWeight.TateRestrictedSeries
