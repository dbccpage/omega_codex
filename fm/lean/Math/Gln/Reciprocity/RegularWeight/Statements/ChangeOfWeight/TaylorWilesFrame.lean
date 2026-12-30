import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.Statement
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower

open ChangeOfWeight Classicality Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.A
def iwahoriAtResidueCharLevel [Rank] {L : Fld} [NumberField L] (l : ℕ) (J : LvJ L Rank.r) : LvJ L Rank.r :=
  fun w => if w ∈ UnitaryTraceFormula.ovP L l then AutomorphicRepresentationsGL.Iw w Rank.r else J w

structure ZFrame [Rank] (l : ℕ) [Fact l.Prime] (L : Fld) [NumberField L] [IsCMField L] (J : LvJ L Rank.r)
    (S : Finset (AdelicSymplecticBasics.Pl L)) (E₀ : Fld) (R' : AutomorphyLiftingStatement.Rep Rank.r (Ol l)) (Θ : ThD l L Rank.r) (N₀ : ℕ) (Mf : Fld) (cx : G) : Prop where
  isComplexConjugation₈ : AutomorphicRepresentationsGL.IsCx cx
  thd : Θ.Ok S N₀ Mf E₀ cx
  res : ResidualHeckeRootsOfUnity l L (iwahoriAtResidueCharLevel l J) N₀
  n0 : 0 < N₀ ∧ (l - 1) ∣ N₀
  fld : ∀ g ∈ Gal L, ∀ x ∈ eig (AutomorphyLiftingStatement.gen R' g).val, ‖x ^ N₀ - 1‖ < 1

structure TaylorWilesFrameConditions [Rank] {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} (E₀ : Fld) (Θ : ThD l L Rank.r)
    (cx : G) (Q : ℕ → TaylorWilesPrimes q) : Prop where
  dec : ∀ n i, Dec ((Q n).P i) ≤ Gal L
  spl : ∀ n i (w : AdelicSymplecticBasics.Pl L), TameTaylorWilesSystems.Ov w ((Q n).P i) → UnitarySimilitudeShimura.SplitE E₀ w
  q2 : ∀ n i (w : AdelicSymplecticBasics.Pl L) (r : ℕ), TameTaylorWilesSystems.Ov w ((Q n).P i) → r.Prime → (r : 𝓞 L) ∈ Θ.q₂.asIdeal → (r : 𝓞 L) ∉ w.asIdeal
  thetaFrobeniusValues : ∀ i, ∃ z₁ z₂ : (Ol l)ˣ, z₁ * z₂ ≠ 1 ∧ ∀ n (w : AdelicSymplecticBasics.Pl L) φ, TameTaylorWilesSystems.Ov w ((Q n).P i) → FrAt w φ →
    Θ.θ φ = z₁ ∧ Θ.θ (cx * φ * cx⁻¹) = z₂

end ReciprocityAssembly.A
