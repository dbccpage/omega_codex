import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.StepStatements
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.TorsionPointsShort
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.LatticeCoordinates
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.GaloisDescent

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NumberField MainClauses.AbelianCuspForms Filter Topology

namespace SplitAux

section tower
variable (K L Ω : Type) [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]

theorem spA_comp : spA L Ω ≫ spA K L = spA K Ω := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

def down : specOver K Ω ⟶ specOver K L := Over.homMk (spA L Ω) (spA_comp K L Ω)

variable {K L Ω}

theorem descend [IsGalois L Ω] (X : Over (Spec (.of K))) [IsSeparated X.hom] (y : specOver K Ω ⟶ X)
    (h : ∀ σ : Gal(Ω/L), specAut (σ.restrictScalars K) ≫ y = y) : ∃ z : specOver K L ⟶ X, down K L Ω ≫ z = y := by
  let y₀ : Spec (.of Ω) ⟶ X.left := y.left
  have w : y₀ ≫ X.hom = spA L Ω ≫ spA K L := (Over.w y).trans (spA_comp K L Ω).symm
  have H : IsPullback (spA L Ω) (𝟙 _) (𝟙 _) (spA L Ω) := IsPullback.id_vert _
  obtain ⟨z, z₁, z₂⟩ := HomomorphismGaloisDescent.descend H (pullback.snd X.hom (spA K L)) (pullback.lift y₀ (spA L Ω) w)
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _).symm) fun σ s hs' hs => by
      rw [Category.comp_id, Category.id_comp] at hs
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, hs]
        exact congrArg (·.left) (h σ)
      · rw [Category.assoc, pullback.lift_snd, hs']
  have w' : (z ≫ pullback.fst X.hom (spA K L)) ≫ X.hom = spA K L := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, z₂, Category.id_comp]
  have e : spA L Ω ≫ z ≫ pullback.fst X.hom (spA K L) = y₀ := by rw [← Category.assoc, z₁, pullback.lift_fst]
  exact ⟨Over.homMk (z ≫ pullback.fst X.hom (spA K L)) w', Over.OverMorphism.ext e⟩

theorem encard_le [IsGalois L Ω] (A : AbelianVariety K) (n : ℕ)
    (h : ∀ y : specOver K Ω ⟶ A.X, y ^ n = 1 → ∀ σ : Gal(Ω/L), specAut (σ.restrictScalars K) ≫ y = y) :
    {y : specOver K Ω ⟶ A.X | y ^ n = 1}.encard ≤ {y : specOver K L ⟶ A.X | y ^ n = 1}.encard := by
  have : Epi (spA L Ω) := Flat.epi_of_flat_of_surjective _
  refine le_trans (Set.encard_le_encard fun y hy => ?_) (Set.encard_image_le (fun z => down K L Ω ≫ z) _)
  obtain ⟨z, hz⟩ := descend A.X y (h y hy)
  have e : down K L Ω ≫ z ^ n = down K L Ω ≫ 1 := by rw [MonObj.comp_pow, hz, MonObj.comp_one]; exact hy
  exact ⟨z, Over.OverMorphism.ext ((cancel_epi (spA L Ω)).1 (congrArg (·.left) e)), hz⟩
end tower

section fixer
variable {K : Type} [Field K] (A : AbelianVariety K) (n : ℕ)

def torsionFixingSubgroup : Subgroup (GaloisGroup K) where
  carrier := {σ | ∀ y : A.BarPt, y ^ n = 1 → TateLatticeCoordinates.specGal σ ≫ y = y}
  one_mem' y _ := by rw [TateLatticeCoordinates.specGal_one, Category.id_comp]
  mul_mem' {σ τ} hσ hτ y hy := by rw [TateLatticeCoordinates.specGal_mul, Category.assoc, hτ y hy, hσ y hy]
  inv_mem' {σ} hσ y hy := by
    conv_lhs => rw [← hσ y hy]
    rw [← Category.assoc, ← TateLatticeCoordinates.specGal_mul, inv_mul_cancel, TateLatticeCoordinates.specGal_one, Category.id_comp]

theorem fixer_normal : (torsionFixingSubgroup A n).Normal := ⟨fun σ hσ τ y hy => by
  rw [TateLatticeCoordinates.specGal_mul, TateLatticeCoordinates.specGal_mul, Category.assoc, Category.assoc,
    hσ (TateLatticeCoordinates.specGal τ⁻¹ ≫ y) (by rw [← MonObj.comp_pow, hy, MonObj.comp_one]),
    ← Category.assoc, ← TateLatticeCoordinates.specGal_mul, mul_inv_cancel, TateLatticeCoordinates.specGal_one, Category.id_comp]⟩

theorem torsionFixingSubgroup_isOpen (hf : {y : A.BarPt | y ^ n = 1}.Finite) : IsOpen (torsionFixingSubgroup A n : Set (GaloisGroup K)) :=
  (torsionFixingSubgroup A n).isOpen_of_mem_nhds (g := 1) ((eventually_all_finite hf).2 fun y _ => TateLatticeCoordinates.stabiliser_nhds A.X y)
end fixer

theorem cover (R K L : Type) [CommRing R] [IsDomain R] [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [Algebra.IsAlgebraic K L] [Algebra.Etale R (integralClosure R L)] :
    Module.FaithfullyFlat R (integralClosure R L) ∧ Algebra.IsPushout R (integralClosure R L) K L := by
  have : Module.IsTorsionFree R L := .trans_faithfulSMul R K L
  have : Module.IsTorsionFree R (integralClosure R L) := IsIntegralClosure.isTorsionFree R L
  have := IsIntegralClosure.isLocalization R K L (integralClosure R L)
  exact ⟨inferInstance, Algebra.isPushout_of_isLocalization (nonZeroDivisors R) _ _ _⟩

end SplitAux

theorem split (h : LEtale) : LSplit := by
  intro K _ _ A v g n hg hn hu
  have hc := count K (AlgebraicClosure K) (algebraMap K _) A g n hg (Nat.cast_ne_zero.2 hn)
  have hf : {y : A.BarPt | y ^ n = 1}.Finite := Nat.finite_of_card_ne_zero (hc.trans_ne (pow_ne_zero _ hn))
  have ho := SplitAux.torsionFixingSubgroup_isOpen A n hf
  let L : IntermediateField K (AlgebraicClosure K) := IntermediateField.fixedField (SplitAux.torsionFixingSubgroup A n)
  have hL : L.fixingSubgroup = SplitAux.torsionFixingSubgroup A n :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨SplitAux.torsionFixingSubgroup A n, (SplitAux.torsionFixingSubgroup A n).isClosed_of_isOpen ho⟩
  obtain ⟨h₁, h₂⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).1 (by rw [hL]; exact ⟨ho, SplitAux.fixer_normal A n⟩)
  have he := h K v L fun σ hσ => by rw [hL]; exact fun y hy => hu σ hσ y hy
  obtain ⟨h₃, h₄⟩ := SplitAux.cover (ringAt v) K L
  refine ⟨integralClosure (ringAt v) L, L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, he, h₃, h₄, le_trans (le_of_eq ?_) (SplitAux.encard_le (Ω := AlgebraicClosure K) A n fun y hy σ => ?_)⟩
  · rw [← hc]
    exact hf.cast_ncard_eq
  · have : σ.restrictScalars K ∈ SplitAux.torsionFixingSubgroup A n := by
      rw [← hL, IntermediateField.mem_fixingSubgroup_iff]
      exact fun x hx => σ.commutes ⟨x, hx⟩
    exact this y hy

end AbelianMotives.ClassicalResults₂.NeronOggShafarevich₂
