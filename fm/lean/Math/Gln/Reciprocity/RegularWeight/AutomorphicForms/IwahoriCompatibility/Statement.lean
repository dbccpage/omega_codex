import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriCompatibility.ProductGroupAlgebras
open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Polynomial
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open scoped Classical Matrix Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.X
open RegularReciprocity RegularReciprocity.St RegularReciprocity.World
def ForallIwahoriUnitaryForms (Φ : ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsCMField F] (ι : Ql p ≃+* ℂ) (n : ℕ) (w : ℤ) (ρ : DworkFamily.St.Rep p n)
    (u : AdelicSymplecticBasics.Pl F), UnitarySimilitudeShimura.Over F u → (Fin n → ℂ) → Prop) : Prop :=
  UnitaryTraceFormula.AllL fun F _ _ p _ ι => ∀ (n : ℕ) (f : Cusp F (Fin n)) (hn : 0 < n) (hu : f.Unitary) (w : ℤ) (ρ : DworkFamily.St.Rep p n) (u : AdelicSymplecticBasics.Pl F)
    (v : UnitarySimilitudeShimura.Over F u) (a a' : Fin n → ℂ), 2 ≤ n → Alg (W := W0) {ofUnitaryCuspForm f hn hu} w → Reg (W := W0) {ofUnitaryCuspForm f hn hu} → DworkFamily.St.IsRep F ρ →
    IsSemisimpleOver F ρ → IsUnramifiedAlmostEverywhere F ρ → FrobeniusSatakeMatch (W := W0) ι {ofUnitaryCuspForm f hn hu} w ρ → u ∈ UnitaryTraceFormula.ovP F p → cP u ≠ u → HasIwahoriEigenvector (f.loc u) a → HasIwahoriEigenvector (f.loc (cP u)) a' →
    (∀ Q : Ideal Zb, Q.IsMaximal → (∃ g ∈ GalP F, Q = g • v.P) → 2 * n ≤ PerfectRingCohomology.deg p F Q) → Φ p F ι n w ρ u v a
def SemistableRefinementFlag : Prop := ForallIwahoriUnitaryForms fun p _ F _ _ ι n w ρ u v a => ∀ (j : Qb →+* Ql p) (f : ℕ), PadicHodge.Ind j v.P → UnitarySimilitudeShimura.qw u = p ^ f →
  SemistableCompatibility.IsStableFlagFrobeniusEigenvalues (DworkFamily.St.localGaloisSubgroup j F v.P) f (DworkFamily.St.pullbackToLocalGalois j ρ) fun i => ι.symm ((Real.sqrt (SymplecticTransfer.qv u) : ℂ) ^ w * a i)
def IwahoriSplitBaseChangeExists : Prop := RegularAlgebraicCMIrreducible → ForallIwahoriUnitaryForms fun p _ F _ _ ι n w ρ u v a =>
  ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K) (E₀ : Fld) (Pi : Cusp K (Fin n)) (wt : (K →+* ℂ) → Fin n → ℤ) (S : Finset (AdelicSymplecticBasics.Pl K))
    (α : AdelicSymplecticBasics.Pl K → Fin n → ℂ) (r : Rep n (Ol p)) (u' : AdelicSymplecticBasics.Pl K) (v' : UnitarySimilitudeShimura.Over K u'), F ≤ K ∧ Dat ι E₀ Pi wt S α r ∧
    GoodN (F := K) ι False (2 * n) ∧ UnitaryTraceFormula.SphIn Pi ∧ AtN ι Pi r ∧ Iso K (gen r) ρ ∧ v'.P = v.P ∧ loc F v.P ≤ Gal K ∧
    ∀ i, (SymplecticTransfer.qv u' : ℂ) ^ (((n : ℂ) - 1) / 2) * α u' i = (Real.sqrt (SymplecticTransfer.qv u) : ℂ) ^ w * a i
def IwahoriSemistableRefinementFlagOfLaws : Prop := (∀ (p : ℕ) [Fact p.Prime], SemistableCompatibility.T.SemistableRepLaws p ∧ SemistableCompatibility.T.WeilDeligneLaws p) → RegularAlgebraicCMIrreducible → IwahoriSplitBaseChangeExists → J.GeoB0 False → IwahoriLocalGlobalCompat → SemistableRefinementFlag
end NonPolarizableAndCovers.X
