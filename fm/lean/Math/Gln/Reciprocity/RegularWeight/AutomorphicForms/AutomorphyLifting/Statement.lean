import Gln.Reciprocity.RegularWeight.Statements.WeightChange.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.WeightChangeLifting
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.CohomologicalTriviality

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (CyclotomicTowerGroup)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
namespace C
def LiftPhiY : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K] (μ μ' : HodgeTateWeightFamily p)
  (R R' : Rep n (Ol p)) (π' : Cusp K (Fin n)) (B₀ : Finset ℕ) (Z₀ : Fld) (lo hi : ℕ → ℤ) (rad : ℕ → ℝ → ℝ → ℝ)
  (Φ : ∀ (L' : Fld) [NumberField L'], Cusp L' (Fin n) → Prop), 1 < n → Fd K → DeRhamReciprocity.ContainsTwoPRootsOfUnity p K → DeRhamReciprocity.IsAvoidField K Y → IsRep (Gal K) R →
  AutomorphyLifting.UnrAe K R → DeRhamReciprocity.IsAttachedToUnitaryCuspForm False K ι (hf n) μ' R' π' → DeRhamReciprocity.IsSphericalOverP p π' → (∀ g ∈ Gal K, red R g = red R' g) → DeRhamReciprocity.RegularElementsSpan₂ K R R' →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → DeRhamReciprocity.MonEq K P R R' ∧ DeRhamReciprocity.IsPotentiallyGenericAt K P R') →
  DeRhamReciprocity.IsPotCrystallineWithWeights K μ R → DworkFamily.IsRegularHodgeTate n μ → DeRhamReciprocity.IsPotCrystallineWithWeights K μ' R' → DeRhamReciprocity.IsBreakFreeDiagonalisable R → DeRhamReciprocity.IsBreakFreeDiagonalisable R' →
  (∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P → ∃ H w, SemistableCompatibility.IsWeilDelignePure ι w H (PadicHodge.localPullbackRep j R')) →
  FiniteDimensional ℚ Z₀ →
  (∀ A, lo A ≤ hi A) → (∀ a δ₀ ε, 0 < δ₀ → 0 < ε → 0 < rad a δ₀ ε) →
  (∀ (L' : Fld) [NumberField L'] [IsCMField L'] (E₀ : Fld) (B : Finset ℕ) (π₁ : Cusp L' (Fin n))
    (wt : (L' →+* ℂ) → Fin n → ℤ) (S : Finset (Pl L')) (a : ℕ), K ≤ L' → B₀ ⊆ B → p ∈ B → (∃ b ∈ B, b.Prime ∧ b ≠ p ∧ b ∉ B₀) →
    DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L' ι (hf n) μ' R' π₁ → (∀ P : Ideal Zb, P.IsMaximal → Off B P ∨ (p : Zb) ∈ P → Sph π₁ P) → π₁.Wt wt →
    Irr (Gal L') (gen R') → (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal Z₀) →
    (∀ w P, TameTaylorWilesSystems.Ov w P → (Off B P ↔ w ∉ S)) → AdmissibleFieldData p n L' E₀ S →
    (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L' P R' (UnitaryTraceFormula.NormalizedHeckePolynomial n w (AutomorphicTensorProduct.sat (π₁.loc w)))) → ChangeOfWeight.CyclotomicGramBound L' a R' →
    ∃ J : LvJ L' n, IsHyperspecialOutsideLevel p J S ∧ HasLocalFixedVectors π₁ J ∧ (∀ w ∈ UnitaryTraceFormula.ovP L' p, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin n)) ∧
      (∀ δ₀ : ℝ, 0 < δ₀ → ChangeOfWeight.DegreeShiftingAllWeights ι J S E₀ (fun A => torBox p n (lo A) (hi A)) R' δ₀ (rad a δ₀)) ∧
      ∀ π : Cusp L' (Fin n), HasLocalFixedVectors π J → Φ L' π) →
  ∃ (L : Fld) (_ : NumberField L) (π : Cusp L (Fin n)) (wt : (L →+* ℂ) → Fin n → ℤ), DeRhamReciprocity.Ext K L Y ∧ IsAttachedHalfExponent π ι (hf n) R ∧
    π.Wt wt ∧ WtNu ι L μ wt ∧ Φ L π
def SemistableSeedAboveL : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) (μ' : HodgeTateWeightFamily p) (R' : Rep n (Ol p)), Fd K →
  IsRep (Gal K) R' → DeRhamReciprocity.IsPotCrystallineWithWeights K μ' R' →
  (∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P → ∃ H w, SemistableCompatibility.IsWeilDelignePure ι w H (PadicHodge.localPullbackRep j R')) →
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ L' : Fld, K ≤ L' → FiniteDimensional ℚ L' →
    (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → AutomorphyLiftingStatement.loc L' P ≤ Gal N) →
    ∃ E₃ : Cf p, FiniteDimensional ℚ_[p] E₃ ∧ ChangeOfWeight.IsSemistableInitialPoint L' R' False E₃
def SeedPureOffS : Prop := ∀ (l m : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (μ : HodgeTateWeightFamily l) (L : Fld) [NumberField L] [IsCMField L]
  (R' : Rep m (Ol l)) (π' : Cusp L (Fin m)) (S : Finset (Pl L)), 0 < m → DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι (hf m) μ R' π' →
  (∀ w ∉ S, (π'.loc w).Sph ∧ ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P R' (UnitaryTraceFormula.NormalizedHeckePolynomial m w (AutomorphicTensorProduct.sat (π'.loc w)))) → ChangeOfWeight.SeedPure ι L S R'
def DegreeShiftingAllWeightsFromSublevel : Prop := AllG fun L _ _ m l _ ι => ∀ (J J' : LvJ L m) S (E₀ : Fld) (box : ℕ → TorsionLocalCondition l (Fin m)) (R' : Rep m (Ol l))
  (δ₀ : ℝ) (ε' : ℝ → ℝ), Fd L → IsHyperspecialOutsideLevel l J S → IsHyperspecialOutsideLevel l J' S →
  (∀ w, J w ≤ J' w ∧ ∀ g ∈ J' w, ∀ k ∈ J w, g * k * g⁻¹ ∈ J w) → (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = J' w) →
  ChangeOfWeight.DegreeShiftingAllWeights ι J S E₀ box R' δ₀ ε' → ChangeOfWeight.DegreeShiftingAllWeights ι J' S E₀ box R' δ₀ ε'
end C
end NormFunctor
