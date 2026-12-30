import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.CohomologyWithOperators
import Gln.Reciprocity.AllWeights.RigidGeometry.ClosedSubspaces.StronglyZariskiClosed
import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.ProjectiveSpaceSmooth
import Gln.Reciprocity.AllWeights.RigidGeometry.ClosedSubspaces.LeftAdjointGeneralBase
import Gln.Functoriality.SmallRank.EtaleCohomology.SheavesToFunctors.LocallyConstantFunctions

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

theorem ker_closed {c c' : PerfectTestObject p} (a : c ⟶ c') (𝔞 : Ideal c.A) (surj : Function.Surjective a.f.f)
    (h : ∀ x, a.f.f x = 0 → ∀ m : ℕ, ∃ ε : c.T, IsIdempotentElem ε ∧ (∃ j : ℕ, (p : c.A) ^ j * c.sh ε ∈ 𝔞) ∧ c.t ^ m ∣ (1 - ε) * x)
    (k n : ℕ) (w : WittVector p c.T) (hw : WittVector.map a.f.f w ∈ WittIdealKerThetaPowSupPPow c' k n) :
    ∃ ε : c.T, IsIdempotentElem ε ∧ (∃ j : ℕ, (p : c.A) ^ j * c.sh ε ∈ 𝔞) ∧ (1 - WittVector.teichmuller p ε) * w ∈ WittIdealKerThetaPowSupPPow c k n :=
  Inclusion.ker_closed a 𝔞 surj h k n w hw

variable {X P : Scheme.{0}} {π : P ⟶ Spec (.of ℤ_[p])} {f : X ⟶ Spec (.of ℤ_[p])} {e : X ⟶ P}

theorem over_id (he : e ≫ π = f) : e ≫ π = f ≫ UnitarySimilitudeShimura.spectrumMap₂ (RingHom.id ℤ_[p]) :=
  he.trans ((Category.comp_id f).symm.trans (congrArg (f ≫ ·) (Spec.map_id _).symm))

def ClosedSubschemeFunctor (he : e ≫ π = f) : TestObjectOverScheme (io p) f ⥤ TestObjectOverScheme (io p) π := EtaleSheafToFunctor.EtalePullbackFunctoriality.ptG (RingHom.id ℤ_[p]) e (RingHom.comp_id _) (over_id he)

variable (e) in
def Off (c : TestObjectOverScheme (io p) π) : Prop := ∀ q : PrimeSpectrum c.1.A, (p : c.1.A) ∉ q.asIdeal → c.2.1 q ∉ Set.range e

theorem exists_adj [IsClosedImmersion e] (he : e ≫ π = f) : ∃ (L : TestObjectOverScheme (io p) π ⥤ TestObjectOverScheme (io p) f) (adj : L ⊣ ClosedSubschemeFunctor he), ∀ c,
    Function.Surjective (adj.unit.app c).1.f.f ∧ ∀ (k n : ℕ) (w : WittVector p c.1.T),
      WittVector.map (adj.unit.app c).1.f.f w ∈ WittIdealKerThetaPowSupPPow (L.obj c).1 k n → ∃ ε : c.1.T, IsIdempotentElem ε ∧
        (∀ (c' : TestObjectOverScheme (io p) π) (u : c ⟶ c'), u.1.g (c.1.sh ε) = 1 → Off e c') ∧
        (1 - WittVector.teichmuller p ε) * w ∈ WittIdealKerThetaPowSupPPow c.1 k n :=
  Inclusion.adj he (RingHom.comp_id _) (over_id he)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
