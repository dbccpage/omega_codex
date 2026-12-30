import Gln.Reciprocity.RegularWeight.Statements.WeightChange.FullComponents
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements

open Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing
open scoped Classical

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace ChangeOfWeight
def PatchedPointsInternal {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} (Z : PatchedRingCoordinates D q k) (U : Ultrafilter ℕ)
    (Q : ℕ → TaylorWilesPrimes q) : Prop :=
  ∀ ψ : Pt Z.R, (∃ E' : Cf l, FiniteDimensional ℚ_[l] E' ∧ ∀ a, ψ a ∈ OE E') ∧ ∀ K : ℕ, ∃ ρ : ℕ → G → BlockMatrix₃ m (Ol l),
    (∀ᶠ n in (U : Filter ℕ), (∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ Gal D.F, ∀ h ∈ Gal D.F ⊓ Gal M, ∀ i j,
        ‖((ρ n (g * h) i j : Ol l) : Ql l) - (ρ n g i j : Ol l)‖ ≤ ‖(l : Ql l)‖ ^ K) ∧
      ∀ P : Ideal Zb, P.IsMaximal → GreenbergWilesCohomology.Out D.F D.T P → (∀ i, ¬ Same D.F ((Q n).P i) P) → ∀ g ∈ Gal D.F,
        ∀ h ∈ Ine P ⊓ Gal D.F, ∀ i j, ‖((ρ n (g * h) i j : Ol l) : Ql l) - (ρ n g i j : Ol l)‖ ≤ ‖(l : Ql l)‖ ^ K) ∧
    ∀ a, IsSequenceInSubgroup (Gal D.F) a → ∀ᶠ n in (U : Filter ℕ), ∀ i j,
      ‖((ρ n (a n) i j : Ol l) : Ql l) - ψ (Z.r a i j)‖ ≤ ‖(l : Ql l)‖ ^ K
namespace T
def PatchedRingHasInternalPoints : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (W : Raw D U ex Q), D.Ok → PatchedPointsInternal W.pat U Q
end T
end ChangeOfWeight
