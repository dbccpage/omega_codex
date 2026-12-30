import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.DepthAssociatedPrimes
import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.BaseAndSteps

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open FramedDeformation.GlobalPatchedRing (PatchedRingCoordinates Raw IsUltrafilterLimit IsSequenceInSubgroup)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight
variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
abbrev PatchingInputRecord.x (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r) (e : ℕ)
    (hc : letI := I.rk; ∀ g ∈ Gal I.D.L, b.cx * g * b.cx⁻¹ ∈ Gal I.D.L) : Cx I.D I.Λ :=
  letI := I.rk; chainNumbersOf I e (I.q - AutomorphicCohomology.lz L (n₀ * mC)) b.cx hc I.ε₀

namespace T
def PreEx : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (n₀ mC l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (I : PatchingInputRecord L n₀ mC l ι E), ∃ cP L₁ gd gs, I.Pre cP L₁ gd gs
def WeightStepsThroughBasePlaces : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (n₀ mC l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (I : PatchingInputRecord L n₀ mC l ι E), ∃ (e : ℕ) (j₀ : I.D.T → Bool → Qb →+* Ql l), (∃ w : (OE E)ˣ, (l : OE E) = I.ϖ ^ e * w) ∧
    (∀ (P : I.D.T) s, (l : Zb) ∈ P.1 → PadicHodge.Ind (j₀ P s) P.1) ∧ ∀ (r : ℕ) (b : I.Base r), I.Std b e → letI := I.rk
      (∀ v, b.Pd.j v = j₀ (b.eV v).1.1 (b.eV v).2) → ∃ T, WeightChangeCompatibility I b T e
def ForallBaseChoices (Φ : ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
    (I : PatchingInputRecord L n₀ mC l ι E) {r : ℕ}, I.Base r → Cx I.D I.Λ → Prop) : Prop :=
  ∀ (n₀ mC l : ℕ) [Fact l.Prime] (δ₁ δ₀ : ℝ), 0 < δ₁ → 0 < δ₀ → ∃ ε₁ > (0 : ℝ), ∀ (L : Fld) [NumberField L] [IsCMField L]
    (ι : Ql l ≃+* ℂ) (E : Cf l) (I : PatchingInputRecord L n₀ mC l ι E), I.δ₁ = δ₁ → I.δ₀ = δ₀ → I.ε₀ ≤ ε₁ → ∃ n₁ : ℕ → ℕ,
    ∀ (r : ℕ) (b : I.Base r) (e : ℕ) hc, I.Std b e → (letI := I.rk; Classicality.T.Slow b.Λ n₁) → Φ I b (I.x b e hc)
def NeedAOf : Prop := ForallBaseChoices fun I _ b x => letI := I.rk; RingAndLocalBaseConditions b x
def NeedHOf : Prop := ForallBaseChoices fun I _ b x => letI := I.rk; AutomorphicDatumConditions b x
def NeedGOf : Prop := ForallBaseChoices fun I _ b x => letI := I.rk; RingAndLocalBaseConditions b x → AutomorphicDatumConditions b x → GaloisTangentConditions b x
def NeedEOf : Prop := ∀ (n₀ mC l : ℕ) [Fact l.Prime] (δ₁ δ₀ : ℝ), 0 < δ₁ → 0 < δ₀ → ∃ ε₁ > (0 : ℝ),
  ∀ (L : Fld) [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ) (E : Cf l) (I : PatchingInputRecord L n₀ mC l ι E),
    I.δ₁ = δ₁ → I.δ₀ = δ₀ → I.ε₀ ≤ ε₁ → ∃ n₁ : ℕ → ℕ, ∀ (r : ℕ) (b : I.Base r) (e : ℕ) hc, I.Std b e → letI := I.rk
      Classicality.T.Slow b.Λ n₁ → RingAndLocalBaseConditions b (I.x b e hc) → AutomorphicDatumConditions b (I.x b e hc) → WeightChangeData.ExtraBaseRequirements b (I.x b e hc) I.a₁
end T
end ChangeOfWeight
