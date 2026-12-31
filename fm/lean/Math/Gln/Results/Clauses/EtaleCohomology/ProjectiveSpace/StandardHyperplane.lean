import Gln.Results.Clauses.Motives.Correspondences.GeometricSteps
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties MvPolynomial
open UnitarySimilitudeShimura (Sp spectrumMap₂)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace MainClauses.ArithmeticGeometry.Chow.SpaceAux

variable {R : Type} [CommRing R] {n : ℕ} {ι : Space R n ⟶ Space R (n + 1)}

theorem mono_of_standard (h : IsStandard ι) : Mono ι := by
  refine ⟨fun {T} f g e => ?_⟩
  have base : f ≫ Space.π R n = g ≫ Space.π R n := by
    rw [← h.1, ← Category.assoc, e, Category.assoc]
  refine ProjectiveSpaceGluing.ext_near fun x => ?_
  obtain ⟨B, j, a, hj, ⟨y, rfl⟩, ha⟩ := exists_coords_near f x
  obtain ⟨C, k, b, hk, ⟨z, rfl⟩, hb⟩ := exists_coords_near (j ≫ g) y
  obtain ⟨φ, rfl⟩ := Spec.map_surjective k
  refine ⟨C, Spec.map φ ≫ j, inferInstance, ⟨z, by simp⟩, ?_⟩
  have ha' := ha.comp φ
  have h₁ := h.2 _ _ _ ha'
  have h₂ := h.2 _ _ _ hb
  have e' : (Spec.map φ ≫ j ≫ g) ≫ ι = (Spec.map φ ≫ j ≫ f) ≫ ι := by
    simp only [Category.assoc, e]
  rw [e'] at h₂
  obtain ⟨u, hu, hl⟩ := h₁.exists_unit h₂
  have hb' : b = fun l => u * φ.hom (a l) := by
    funext l
    simpa using hl l.castSucc
  rw [hb'] at hb
  rw [Category.assoc, Category.assoc]
  refine (ha'.scale hu).ext hb ?_
  simp only [Category.assoc, base]

theorem closed_of_standard (h : IsStandard ι) : IsClosedImmersion ι := by
  have := Space.isProper R n
  have := Space.isProper R (n + 1)
  have : IsProper (ι ≫ Space.π R (n + 1)) := by rw [h.1]; infer_instance
  exact (IsClosedImmersion.iff_isProper_and_mono ι).2 ⟨IsProper.of_comp ι (Space.π R (n + 1)), mono_of_standard h⟩

theorem mem_range (h : IsStandard ι) (x : Space R (n + 1)) :
    x ∈ Set.range ι ↔ x ∉ Proj.basicOpen (homogeneousSubmodule (Fin (n + 1 + 1)) R) (X (Fin.last (n + 1))) := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨B, j, a, -, ⟨z, rfl⟩, ha⟩ := exists_coords_near (𝟙 (Space R n)) y
    rw [Category.comp_id] at ha
    obtain ⟨ρ, hρ⟩ := HomogeneousCoordinates.exists_base ((j ≫ ι) ≫ Space.π R (n + 1))
    have := (h.2 _ _ _ ha).mem_basicOpen hρ (isHomogeneous_X R (Fin.last (n + 1))) one_pos z
    rw [← Scheme.Hom.comp_apply, this]
    simp
  · intro hx
    let g : Spec (.of ((Space R (n + 1)).residueField x)) ⟶ Space R (n + 1) := (Space R (n + 1)).fromSpecResidueField x
    let z : Spec (.of ((Space R (n + 1)).residueField x)) := IsLocalRing.closedPoint _
    have hz : g z = x := Scheme.fromSpecResidueField_apply _ _
    obtain ⟨a, ha⟩ := exists_coords_field g
    obtain ⟨ρ, hρ⟩ := HomogeneousCoordinates.exists_base (g ≫ Space.π R (n + 1))
    have hm := ha.mem_basicOpen hρ (isHomogeneous_X R (Fin.last (n + 1))) one_pos z
    rw [hz, eval₂_X] at hm
    have h0 : a (Fin.last (n + 1)) = 0 := by
      by_contra h0
      exact hx (hm.2 fun hh => z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hh (Ne.isUnit h0)))
    obtain ⟨i, hi⟩ := ha.unit
    obtain ⟨i, rfl⟩ : ∃ i' : Fin (n + 1), i'.castSucc = i := by
      refine Fin.exists_castSucc_eq.2 ?_
      rintro rfl
      exact hi.ne_zero h0
    obtain ⟨s, hs, hb⟩ := exists_of_coords (R := R) (a := Fin.init a) (g ≫ Space.π R (n + 1)) (i := i) hi
    have h1 := h.2 _ _ _ hs
    rw [← h0, Fin.snoc_init_self] at h1
    have e : s ≫ ι = g := h1.ext ha (by rw [Category.assoc, h.1, hb])
    exact ⟨s z, by rw [← Scheme.Hom.comp_apply, e, hz]⟩

theorem exists_chart (h : IsStandard ι) : ∃ j : Sp (MvPolynomial (Fin (n + 1)) R) ⟶ Space R (n + 1),
    IsOpenImmersion j ∧ Set.range j = (Set.range ι)ᶜ := by
  let e := (RingEquiv.ofBijective _ (DeRhamComparison.ProjectiveSpaceSmooth.bijective_chart R (Fin.last (n + 1)))).toCommRingCatIso
  refine ⟨Spec.map e.inv ≫ Proj.awayι _ (X (Fin.last (n + 1))) (X_mem _) one_pos, inferInstance, ?_⟩
  ext x
  rw [Set.mem_compl_iff, mem_range h, not_not, ← Proj.opensRange_awayι _ _ (X_mem _) one_pos]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨w, rfl⟩ := (Spec.map e.inv).surjective y
    exact ⟨w, Scheme.Hom.comp_apply _ _ _⟩

end MainClauses.ArithmeticGeometry.Chow.SpaceAux
