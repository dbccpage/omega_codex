import Mathlib

noncomputable section

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Induction

theorem exists_lift {R L K : Type} [CommRing R] [Field L] [Field K] (ι : L →+* K) (φ : R →+* K)
    (h : ∀ x, ∃ y, ι y = φ x) : ∃ j : R →+* L, ∀ x, ι (j x) = φ x := by
  choose f hf using h
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hf⟩
  · exact ι.injective (by simp [hf])
  · exact fun x y => ι.injective (by simp [hf])
  · exact ι.injective (by simp [hf])
  · exact fun x y => ι.injective (by simp [hf])

theorem exists_equiv {L K : Type} [Field L] [Field K] (ι : L →+* K) (g : K ≃+* K)
    (h : ∀ x, ∃ y, ι y = g (ι x)) (h' : ∀ x, ∃ y, ι y = g.symm (ι x)) : ∃ γ : L ≃+* L, ∀ x, ι (γ x) = g (ι x) := by
  obtain ⟨j, hj⟩ := exists_lift ι ((g : K →+* K).comp ι) h
  refine ⟨RingEquiv.ofBijective j ⟨j.injective, fun x => ?_⟩, hj⟩
  obtain ⟨y, hy⟩ := h' x
  exact ⟨y, ι.injective (by simp [hj, hy])⟩

theorem mem_range_of_isAlgebraic {L K : Type} [Field L] [IsAlgClosed L] [Field K] [Algebra L K] {x : K}
    (hx : IsAlgebraic L x) : ∃ y, algebraMap L K y = x :=
  minpoly.mem_range_of_degree_eq_one L x
    (IsAlgClosed.degree_eq_one_of_irreducible L (minpoly.irreducible hx.isIntegral))

theorem range_rat {Q K : Type} [Field Q] [IsAlgClosed Q] [CharZero Q] [Algebra.IsAlgebraic ℚ Q] [Field K] [CharZero K]
    (ε φ : Q →+* K) (x : Q) : ∃ y, ε y = φ x := by
  letI := ε.toAlgebra
  haveI : IsScalarTower ℚ Q K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h : IsAlgebraic ℚ (φ x) := (Algebra.IsAlgebraic.isAlgebraic x).algHom φ.toRatAlgHom
  exact mem_range_of_isAlgebraic (h.tower_top Q)

def algOver {K : Type} [Field K] (S : Set K) : Subfield K := (algebraicClosure (Subfield.closure S) K).toSubfield

theorem mem_algOver {K : Type} [Field K] {S : Set K} {x : K} : x ∈ algOver S ↔ IsAlgebraic (Subfield.closure S) x :=
  mem_algebraicClosure_iff

instance {K : Type} [Field K] [IsAlgClosed K] (S : Set K) : IsAlgClosed (algOver S) :=
  (algebraicClosure.isAlgClosure (Subfield.closure S) K).isAlgClosed

theorem isAlgebraic_of_mem {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] (ι : Ω →+* K) {S : Set K}
    (hS : ∀ s ∈ S, ∃ y : L, ι (algebraMap L Ω y) = s) {x : Ω} (hx : ι x ∈ algOver S) : IsAlgebraic L x := by
  have hle : Subfield.closure S ≤ (ι.comp (algebraMap L Ω)).fieldRange := Subfield.closure_le.2 fun s hs => hS s hs
  obtain ⟨j, hj⟩ := exists_lift (ι.comp (algebraMap L Ω)) (Subfield.closure S).subtype fun x => hle x.2
  letI := ι.toAlgebra
  letI : Algebra L K := (ι.comp (algebraMap L Ω)).toAlgebra
  letI := j.toAlgebra
  haveI : IsScalarTower L Ω K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (Subfield.closure S) L K := IsScalarTower.of_algebraMap_eq fun y => (hj y).symm
  have h : IsAlgebraic L (algebraMap Ω K x) := (mem_algOver.1 hx).tower_top L
  exact (isAlgebraic_algebraMap_iff ι.injective).1 h

theorem subset_algOver {K : Type} [Field K] {S : Set K} {x : K} (hx : x ∈ S) : x ∈ algOver S :=
  mem_algOver.2 (isAlgebraic_algebraMap (⟨x, Subfield.subset_closure hx⟩ : Subfield.closure S))

theorem algOver_mono {K : Type} [Field K] {S S' : Set K} (h : S ⊆ S') : algOver S ≤ algOver S' := fun _ hx =>
  mem_algOver.2 (isAlgebraic_of_mem (RingHom.id K) (fun s hs => ⟨⟨s, Subfield.subset_closure (h hs)⟩, rfl⟩) hx)

theorem map_mem_algOver {K : Type} [Field K] {S : Set K} (g : K ≃+* K) (hg : ∀ s ∈ S, g s = s) {x : K}
    (hx : x ∈ algOver S) : g.symm x ∈ algOver S :=
  mem_algOver.2 (isAlgebraic_of_mem (g : K →+* K) (fun s hs => ⟨⟨s, Subfield.subset_closure hs⟩, hg s hs⟩)
    (by simpa using hx))

theorem exists_mem_algOver {F K : Type} [Field F] [Field K] [Algebra F K] {x : K} (hx : IsAlgebraic F x) :
    ∃ s : Finset F, x ∈ algOver (algebraMap F K '' s) := by
  obtain ⟨P, hP, hx⟩ := hx
  refine ⟨P.coeffs, mem_algOver.2 ?_⟩
  have hl : P.map (algebraMap F K) ∈
      Polynomial.lifts (algebraMap (Subfield.closure (algebraMap F K '' (P.coeffs : Set F))) K) := by
    refine (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ?_
    rw [Polynomial.coeff_map]
    by_cases h : P.coeff n = 0
    · exact ⟨0, by rw [h, map_zero, map_zero]⟩
    · exact ⟨⟨_, Subfield.subset_closure ⟨_, Polynomial.coeff_mem_coeffs h, rfl⟩⟩, rfl⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).1 hl
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    rw [Polynomial.map_zero] at hq
    exact Polynomial.map_ne_zero hP hq.symm
  · rw [← Polynomial.eval_map_algebraMap, hq, Polynomial.eval_map_algebraMap, hx]

theorem exists_range_le {A F K : Type} [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A] [Field F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (a : A →+* K) : ∃ s : Finset F, ∀ x, a x ∈ algOver (algebraMap F K '' s) := by
  classical
  obtain ⟨t, ht⟩ := Algebra.FiniteType.out (R := ℚ) (A := A)
  choose f hf using fun x : A => exists_mem_algOver (F := F) (Algebra.IsAlgebraic.isAlgebraic (a x))
  refine ⟨t.biUnion f, fun x => ?_⟩
  have hx : x ∈ Algebra.adjoin ℚ (t : Set A) := ht ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact algOver_mono (Set.image_mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem f hx))) (hf x)
  | algebraMap r =>
    have : a (algebraMap ℚ A r) = (r : K) := eq_ratCast (a.comp (algebraMap ℚ A)) r
    rw [this]
    exact SubfieldClass.ratCast_mem _ r
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Induction
