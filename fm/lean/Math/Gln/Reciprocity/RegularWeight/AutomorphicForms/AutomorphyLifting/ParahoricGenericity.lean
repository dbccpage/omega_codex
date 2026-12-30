import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.CompatibilityFromGenericity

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
def IsGenericAt {p n : ℕ} [Fact p.Prime] (L : Fld) (P : Ideal Zb) (r : Rep n (Ol p)) : Prop :=
  ∀ T : Matrix (Fin n) (Fin n) (Ql p), (∀ g ∈ AutomorphyLiftingStatement.loc L P, T * (gen r g).val = eps p g • ((gen r g).val * T)) → T = 0
namespace C
def DegreeShiftingFromNormalSublevel : Prop := AllG fun L _ _ m l _ ι => ∀ wt (J J' : LvJ L m) S (E₀ : Fld) (𝒯 : TorsionLocalCondition l (Fin m)) (R' : Rep m (Ol l)),
  Fd L → IsHyperspecialOutsideLevel l J S → IsHyperspecialOutsideLevel l J' S → (∀ w, J w ≤ J' w ∧ ∀ g ∈ J' w, ∀ k ∈ J w, g * k * g⁻¹ ∈ J w) →
  (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = J' w) → DegreeShiftingLocalGlobal₂ ι wt J S E₀ 𝒯 R' → DegreeShiftingLocalGlobal₂ ι wt J' S E₀ 𝒯 R'
def ExistsLevelWithGivenLocalSubgroup : Prop := AllG fun L _ _ m l _ ι => ∀ (π : Cusp L (Fin m)) (B : Finset ℕ) (S : Finset (Pl L)) (w₀ : Pl L)
  (K₀ : Subgroup (GL (Fin m) (Fv L w₀))), l ∈ B → (∃ b ∈ B, b.Prime ∧ b ≠ l ∧ (b : 𝓞 L) ∉ w₀.asIdeal) →
  (∀ P : Ideal Zb, P.IsMaximal → Off B P ∨ (l : Zb) ∈ P → Sph π P) → (∀ w P, TameTaylorWilesSystems.Ov w P → (Off B P ↔ w ∉ S)) →
  w₀ ∈ S → w₀ ∉ UnitaryTraceFormula.ovP L l → IsOpen (K₀ : Set (GL (Fin m) (Fv L w₀))) → K₀ ≤ SymplecticTransfer.IntegralGLSubgroup w₀ (Fin m) →
  (∃ y : (π.loc w₀).Y, y ≠ 0 ∧ ∀ z ∈ K₀, (π.loc w₀).π z y = y) →
  ∃ J J' : LvJ L m, IsHyperspecialOutsideLevel l J S ∧ IsHyperspecialOutsideLevel l J' S ∧ HasLocalFixedVectors π J ∧ HasLocalFixedVectors π J' ∧ IsPrincipalCongruenceLevel l J ∧ J' w₀ = K₀ ∧
    (∀ w, J w ≤ J' w ∧ ∀ g ∈ J' w, ∀ k ∈ J w, g * k * g⁻¹ ∈ J w) ∧
    (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin m) ∧ J' w = SymplecticTransfer.IntegralGLSubgroup w (Fin m))
def LiftG : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K] (μ : HodgeTateWeightFamily p)
  (R R' : Rep n (Ol p)) (π' : Cusp K (Fin n)) (P₀ : Ideal Zb), 1 < n → Fd K → DeRhamReciprocity.ContainsTwoPRootsOfUnity p K → DeRhamReciprocity.IsAvoidField K Y → IsRep (Gal K) R →
  AutomorphyLifting.UnrAe K R → DeRhamReciprocity.Aut K ι (hf n) μ R' π' → DeRhamReciprocity.IsSphericalOverP p π' → DeRhamReciprocity.ResiduallyCongruentWithPairings False K (hf n) R R' → DeRhamReciprocity.RegularElementsSpan₂ K R R' →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → DeRhamReciprocity.MonEq K P R R' ∧ DeRhamReciprocity.IsPotentiallyGenericAt K P R') → DeRhamReciprocity.IsConnectedOverP R' R →
  P₀.IsMaximal → (p : Zb) ∉ P₀ → IsGenericAt K P₀ R
def FillerGenericity : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ : HodgeTateWeightFamily p)
  (ρ B : Rep n (Ol p)) (π : Cusp K (Fin n)) (P₀ : Ideal Zb), 1 < n → Fd K → DeRhamReciprocity.ContainsTwoPRootsOfUnity p K →
  DeRhamReciprocity.MatchG DeRhamReciprocity.potCrystallineLocalTheory K ι (hf n) μ ρ B π → P₀.IsMaximal → (p : Zb) ∉ P₀ → IsGenericAt K P₀ ρ
end C
end NormFunctor
