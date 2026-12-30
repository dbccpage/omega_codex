import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.PullbackExists

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace FineModuliGoodLocus

theorem exists_geometric {S : Type} [CommRing S] (p : PrimeSpectrum S) :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (φ : S →+* k), RingHom.ker φ = p.asIdeal := by
  refine ⟨AlgebraicClosure p.asIdeal.ResidueField, inferInstance, inferInstance,
    (algebraMap p.asIdeal.ResidueField _).comp (algebraMap S p.asIdeal.ResidueField), ?_⟩
  ext a
  rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero, Ideal.algebraMap_residueField_eq_zero]

theorem le_preimage_iff {S : Type} [CommRing S] {H : Scheme.{0}} (u : Spec (.of S) ⟶ H) (V : H.Opens) :
    ⊤ ≤ u ⁻¹ᵁ V ↔ ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : S →+* k), ⊤ ≤ (sp φ ≫ u) ⁻¹ᵁ V := by
  constructor
  · intro h k _ _ φ x _
    exact h (x := sp φ x) trivial
  · intro h p _
    obtain ⟨k, _, _, φ, hφ⟩ := exists_geometric p
    have h₁ : u (sp φ (⊥ : PrimeSpectrum k)) ∈ V := h k φ (x := (⊥ : PrimeSpectrum k)) trivial
    have h₂ : sp φ (⊥ : PrimeSpectrum k) = p := PrimeSpectrum.ext hφ
    rw [h₂] at h₁
    exact h₁

theorem isUnit_of_geometric {S : Type} [CommRing S] (d : ℕ)
    (h : ∀ (k : Type) [Field k] [IsAlgClosed k], (S →+* k) → (d : k) ≠ 0) : IsUnit (d : S) := by
  by_contra hd
  obtain ⟨m, hm, hdm⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.2 hd)
  obtain ⟨k, _, _, φ, hφ⟩ := exists_geometric (⟨m, hm.isPrime⟩ : PrimeSpectrum S)
  apply h k φ
  rw [← map_natCast φ, ← RingHom.mem_ker, hφ]
  exact hdm

theorem exists_lift {R k : Type} [CommRing R] [Field k] {H : Scheme.{0}} (j : Spec (.of R) ⟶ H) [IsOpenImmersion j]
    (u : Spec (.of k) ⟶ H) (hu : Set.range u ⊆ Set.range j) : ∃ φ : R →+* k, sp φ ≫ j = u := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift j u hu)
  refine ⟨φ.hom, ?_⟩
  rw [← IsOpenImmersion.lift_fac j u hu, ← hφ]
  rfl

theorem exists_chart {k : Type} [Field k] {H : Scheme.{0}} [IsLocallyNoetherian H] (d : ℕ) (hd : (d : k) ≠ 0) (u : Spec (.of k) ⟶ H) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsNoetherianRing R) (j : Spec (.of R) ⟶ H) (_ : IsOpenImmersion j) (φ : R →+* k),
      IsUnit (d : R) ∧ sp φ ≫ j = u := by
  obtain ⟨R, j, hj, hx, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (x := u default) (U := ⊤) trivial
  obtain ⟨φ, hφ⟩ := exists_lift (R := R) j u (by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y default]
    exact hx)
  have hu : IsUnit (φ (d : R)) := by
    rw [map_natCast]
    exact hd.isUnit
  have hn : IsLocallyNoetherian (Spec (.of (Localization.Away (d : R)))) :=
    isLocallyNoetherian_of_isOpenImmersion (sp (algebraMap R (Localization.Away (d : R))) ≫ j)
  refine ⟨Localization.Away (d : R), inferInstance, isLocallyNoetherian_Spec.1 hn,
    sp (algebraMap R (Localization.Away (d : R))) ≫ j, inferInstance, IsLocalization.Away.lift (d : R) hu, ?_, ?_⟩
  · rw [← map_natCast (algebraMap R (Localization.Away (d : R)))]
    exact IsLocalization.Away.algebraMap_isUnit _
  · rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp, hφ]

end FineModuliGoodLocus

open FineModuliGoodLocus in
theorem locus (hO : GoodLocusOpen₂) (hI : LInvariant) : LLocus := by
  intro g N d H π pt hN hd fine lfp
  have hH : IsLocallyNoetherian H := LocallyOfFiniteType.isLocallyNoetherian π
  have key : ∀ (R k : Type) [CommRing R] [Field k] (X : Framed g N R) (φ : R →+* k) (Y : Framed g N k),
      sp φ ≫ pt.cl X = pt.cl Y → (GoodAt d Y (RingHom.id k) ↔ GoodAt d X φ) := by
    intro R k _ _ X φ Y h
    obtain ⟨Z, hZ⟩ := FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback φ X
    have h₁ : pt.cl Z = sp φ ≫ pt.cl X := fine.pt_pullback R k φ _ _ (specZIsTerminal.hom_ext _ _) X Z hZ
    have h₂ : Y.Iso Z := fine.pt_injective k _ Y Z (Subtype.ext (h₁.trans h).symm)
    exact (hI g N d R X).1 k k φ Y (RingHom.id k) ((hI g N d R X).2.2 k φ Z Y hZ h₂)
  have surj : ∀ (R : Type) [CommRing R] (u : Spec (.of R) ⟶ H), ∃ X : Framed g N R, pt.cl X = u := by
    intro R _ u
    obtain ⟨X, hX⟩ := fine.pt_surjective R (sp (Int.castRingHom R)) ⟨u, specZIsTerminal.hom_ext _ _⟩
    exact ⟨X, congrArg Subtype.val hX⟩
  let 𝒱 : Set H.Opens := {U | ∀ (k : Type) [Field k] [IsAlgClosed k] (Y : Framed g N k),
    ⊤ ≤ pt.cl Y ⁻¹ᵁ U → (d : k) ≠ 0 ∧ GoodAt d Y (RingHom.id k)}
  have point : ∀ (k : Type) [Field k] [IsAlgClosed k] (Y : Framed g N k),
      ⊤ ≤ pt.cl Y ⁻¹ᵁ sSup 𝒱 ↔ (d : k) ≠ 0 ∧ GoodAt d Y (RingHom.id k) := by
    intro k _ _ Y
    constructor
    · intro h
      have h₁ : pt.cl Y default ∈ sSup 𝒱 := h (x := default) trivial
      obtain ⟨U, hU, hx⟩ := TopologicalSpace.Opens.mem_sSup.1 h₁
      refine hU k Y fun y _ => ?_
      rw [Subsingleton.elim y default]
      exact hx
    · rintro ⟨h₀, hY⟩
      obtain ⟨R, _, _, j, _, φ, hu, hφ⟩ := exists_chart d h₀ (pt.cl Y)
      obtain ⟨X, hX⟩ := surj R j
      obtain ⟨W, hW⟩ := hO g N d R X hN hu hd
      have hpre : ∀ (k' : Type) [Field k'] (ψ : R →+* k'), (sp ψ ≫ j) ⁻¹ᵁ (j ''ᵁ W) = sp ψ ⁻¹ᵁ W := by
        intro k' _ ψ
        rw [Scheme.Hom.comp_preimage, Scheme.Hom.preimage_image_eq]
      have hmem : j ''ᵁ W ∈ 𝒱 := by
        intro k' _ _ Y' h'
        obtain ⟨ψ, hψ⟩ := exists_lift j (pt.cl Y') (by
          rintro _ ⟨y, rfl⟩
          obtain ⟨z, -, hz⟩ : pt.cl Y' y ∈ j ''ᵁ W := h' (x := y) trivial
          exact ⟨z, hz⟩)
        rw [← hψ, hpre] at h'
        refine ⟨?_, (key R k' X ψ Y' (by rw [hX, hψ])).2 ((hW k' ψ).1 h')⟩
        rw [← map_natCast ψ]
        exact (hu.map ψ).ne_zero
      have h₂ : ⊤ ≤ pt.cl Y ⁻¹ᵁ (j ''ᵁ W) := by
        rw [← hφ, hpre]
        exact (hW k φ).2 ((key R k X φ Y (by rw [hX, hφ])).1 hY)
      exact fun y hy => le_sSup hmem (h₂ hy)
  refine ⟨sSup 𝒱, fun S _ X => ?_⟩
  have geo : ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : S →+* k),
      ⊤ ≤ (sp φ ≫ pt.cl X) ⁻¹ᵁ sSup 𝒱 ↔ (d : k) ≠ 0 ∧ GoodAt d X φ := by
    intro k _ _ φ
    obtain ⟨Y, hY⟩ := surj k (sp φ ≫ pt.cl X)
    rw [← key S k X φ Y hY.symm, ← hY]
    exact point k Y
  rw [le_preimage_iff]
  constructor
  · intro h
    exact ⟨isUnit_of_geometric d fun k _ _ φ => ((geo k φ).1 (h k φ)).1, fun k _ _ φ => ((geo k φ).1 (h k φ)).2⟩
  · rintro ⟨hu, h⟩ k _ _ φ
    refine (geo k φ).2 ⟨?_, h k φ⟩
    rw [← map_natCast φ]
    exact (hu.map φ).ne_zero

end AbelianMotives.ClassicalResults₂.VersalFamily
