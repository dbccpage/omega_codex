import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatum
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ}

structure AutInP (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ) (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G)
    (Z : PatchedRingCoordinates D q k) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin k → B.R) (X : (ℕ → G) → B.R) (z₀ : OPt B) (ξ₀ : OPt Z.R)
    (D₀ : ℕ) (ε₀ : ℝ) : Prop where
  free : (U : Filter ℕ) ≤ atTop
  den : ∀ n, Dn n ⊆ Gal D.L ∧ (Gal D.L : Set G) ⊆ closure (Dn n)
  dom : IsDomain B.R
  dim : (D₀ + 1 : ℕ) ≤ quotientKrullDim B ⊥
  eta : ∀ i b, z₀ (η i b) = ξ₀ (Z.η i b)
  tr : ∀ γ, (∀ n, γ n ∈ Dn n) → z₀ (X γ) = ξ₀ (Z.r γ).toBlocks₁₁.trace
  iso : ∀ P : Ideal B.R, P.IsPrime → P ≤ RingHom.ker z₀ → (∀ i b, η i b - algebraMap _ _ (z₀ (η i b)) ∈ P) →
    (∀ γ, (∀ n, γ n ∈ Dn n) → X γ - algebraMap _ _ (z₀ (X γ)) ∈ P) → P = RingHom.ker z₀
  gal : ∃ g : B.R, g ≠ 0 ∧ ∃ ε' > (0 : ℝ), ∀ z : Pt B, (∀ s, z₀ s = 0 → ‖z s‖ ≤ ε') → z g ≠ 0 →
    GalPt D U ex Q Dn ε₀ (fun i b => z (η i b)) fun γ => z (X γ)

namespace T
def FullComponentAtRigidPoint : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k D₀ : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Z : PatchedRingCoordinates D q k) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin k → B.R)
  (X : (ℕ → G) → B.R) (z₀ : OPt B) (ξ₀ : OPt Z.R) (ε₀ : ℝ) (c₀ : G) (h : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L)
  (a : (ℕ → G) → OE E), D.Ok → Z.A U → Z.C U ex Q → AutInP D U ex Q Dn Z B η X z₀ ξ₀ D₀ ε₀ → 0 < ε₀ → ε₀ < 1 →
  Gal D.L ≤ Gal D.F → c₀ ∈ Gal D.F → c₀ ∉ Gal D.L → c₀ * c₀ = 1 → (D.pol → D.a c₀ = 1) →
  (∀ γ, IsUltrafilterLimit U (fun n => D.a (γ n)) (a γ)) →
  RigAt D.pol (thC D c₀ h) (fun γ => a γ.1) (tP Z ξ₀) (valueAtConstant Z c₀ ξ₀) (2 * ε₀) →
  Spans (fun γ : GaloisSequenceSubgroup₂ D => (tP Z ξ₀ γ).toBlocks₁₁) → HasRegularElement (fun γ : GaloisSequenceSubgroup₂ D => (tP Z ξ₀ γ).toBlocks₁₁) →
  (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j (s : OE E), IsUltrafilterLimit U (fun n => D.R' (γ n) i j) s → ‖(ξ₀ (Z.r γ i j) : Ql l) - s‖ ≤ ε₀) →
  (∀ v, (Z.α v).map ξ₀ = 1) →
  ∃ (Ω : CompleteNoetherianLocalAlgebra E) (ψ : Z.R.R →ₐ[OE E] Ω.R) (ι : B.R →ₐ[OE E] Ω.R), IsDomain Ω.R ∧ Function.Injective ι ∧
    D.J.map Z.f ≤ RingHom.ker ψ ∧ RingHom.ker ψ ≤ RingHom.ker ξ₀ ∧
    (∀ D₁ : ℕ, D₁ + (if D.pol then 0 else 1) ≤ D₀ + Nat.card (Omg m D.pol) * (Nat.card (FramedPlace D.F D.T) + 1) →
      (D₁ + 1 : ℕ) ≤ quotientKrullDim Z.R (RingHom.ker ψ)) ∧
    (∀ i b, ψ (Z.η i b) = ι (η i b)) ∧
    ∀ γ, (∀ n, γ n ∈ Dn n) → ψ (Z.r γ).toBlocks₁₁.trace = ι (X γ)
end T

def DilAt (ϖ : OE E) (M D₀ : ℕ) (B B' : CompleteNoetherianLocalAlgebra E) (ι : B.R →ₐ[OE E] B'.R) (z₀ : OPt B) (z' : OPt B') : Prop :=
  IsDomain B'.R ∧ z'.comp ι = z₀ ∧ Function.Injective ι ∧ (D₀ + 1 : ℕ) ≤ quotientKrullDim B' ⊥ ∧
    (∀ b, z₀ b = 0 → ι b ∈ spanAlgebraMapPow ϖ M B'.R) ∧
    ∀ P : Ideal B'.R, P.IsPrime → P ≤ RingHom.ker z' → (RingHom.ker z₀).map ι ≤ P → P = RingHom.ker z'

def GaloisPointsArePatchedPoints {D : GlobalLiftingData l E m} (Z : PatchedRingCoordinates D q k) (U : Ultrafilter ℕ) (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) : Prop :=
  ∀ (J' : Ideal D.R₀.R) (Dn : ℕ → Set G) (ε : ℝ) (η : Fin q → Fin k → Ql l) (x : (ℕ → G) → Ql l)
    (th : (ℕ → G) → ℕ → Ql l) (y : Pt D.R₀), ε < 1 → (∀ i b, ‖η i b‖ < 1) →
    GalPtY { D with J := J' } U ex Q Dn ε η x th y →
    ∃ ψ : Pt Z.R, (∀ v, (Z.α v).map ψ = 1) ∧ (∀ i b, ψ (Z.η i b) = η i b) ∧ ψ.comp Z.f = y ∧
      (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j (s : OE E), IsUltrafilterLimit U (fun n => D.R' (γ n) i j) s → ‖ψ (Z.r γ i j) - s‖ ≤ ε) ∧
      ∀ γ, (∀ n, γ n ∈ Dn n) → IsSequenceInSubgroup (Gal D.L) γ → ψ (Z.r γ).toBlocks₁₁.trace = x γ ∧
        ∀ i, ψ ((Z.r γ).toBlocks₁₁.charpoly.coeff i) = th γ i

def PatchedClosureApproximation {D : GlobalLiftingData l E m} (Z : PatchedRingCoordinates D q k) : Prop :=
  ∀ (Dn : ℕ → Set G) (γ : ℕ → G), (∀ n, Dn n ⊆ Gal D.L ∧ γ n ∈ closure (Dn n)) → IsSequenceInSubgroup (Gal D.L) γ →
    ∃ γ', (∀ n, γ' n ∈ Dn n) ∧ Z.r γ' = Z.r γ
structure FrobeniusSetsDense (D : GlobalLiftingData l E m) (L₁ : Fld) (Dn : ℕ → Set G) : Prop where
  fin : FiniteDimensional ℚ L₁
  norm : GalOver D.L L₁
  three : ∀ γ ∈ Gal D.L, ∃ σ ∈ Gal D.L, σ ∉ Gal L₁ ∧ σ * γ ∉ Gal L₁
  den : ∀ n, Dn n ⊆ Gal D.L ∧ (Gal D.L : Set G) \ Gal L₁ ⊆ closure (Dn n)
def SpansOn {D : GlobalLiftingData l E m} (Z : PatchedRingCoordinates D q k) (L₁ : Fld) (ξ₀ : OPt Z.R) : Prop :=
  Submodule.span (Ql l) {Y | ∃ γ, IsSequenceInSubgroup (Gal L₁) γ ∧
    Y = ((Z.r γ).map ξ₀).toBlocks₁₁.map ((↑) : OE E → Ql l)} = ⊤

namespace T
def PatchedRingHasApproximation : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (W : Raw D U ex Q), D.Ok → (U : Filter ℕ) ≤ atTop → PatchedClosureApproximation W.pat
def PatchedRingHasGaloisPoints : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (W : Raw D U ex Q), D.Ok → GaloisPointsArePatchedPoints W.pat U ex Q

def DilatedTraceCore : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k D₀ K : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Z : PatchedRingCoordinates D q k) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin k → B.R)
  (z₀ : OPt B) (ξ₀ : OPt Z.R) (ϖ : OE E) (ε₀ : ℝ) (c₀ : G)
  (h : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (Φ : Pt B → Pt Z.R → Prop),
  D.Ok → Z.A U → Z.C U ex Q → (U : Filter ℕ) ≤ atTop →
  Unif ϖ → 0 < ε₀ → ε₀ < 1 →
  Gal D.L ≤ Gal D.F → c₀ ∈ Gal D.F → c₀ ∉ Gal D.L → c₀ * c₀ = 1 → (D.pol → D.a c₀ = 1) →
  (∀ γ, IsUltrafilterLimit U (fun n => D.a (γ n)) (a γ)) →
  RigAt D.pol (thC D c₀ h) (fun γ => a γ.1) (tP Z ξ₀) (valueAtConstant Z c₀ ξ₀) ε₀ →
  Spans (fun γ : GaloisSequenceSubgroup₂ D => (tP Z ξ₀ γ).toBlocks₁₁) → HasRegularElement (fun γ : GaloisSequenceSubgroup₂ D => (tP Z ξ₀ γ).toBlocks₁₁) →
  IsDomain B.R → (∀ i b, z₀ (η i b) = ξ₀ (Z.η i b)) →
  (∀ M : ℕ, ∃ (B' : CompleteNoetherianLocalAlgebra E) (ι' : B.R →ₐ[OE E] B'.R) (z' : OPt B') (X' : (ℕ → G) → B'.R),
    DilAt ϖ M D₀ B B' ι' z₀ z' ∧
    (∀ γ, IsSequenceInSubgroup (Gal D.L) γ → X' γ - algebraMap _ _ (ξ₀ (Z.r γ).toBlocks₁₁.trace) ∈ spanAlgebraMapPow ϖ M B'.R ∧
      z' (X' γ) = ξ₀ (Z.r γ).toBlocks₁₁.trace) ∧
    ∀ x : B'.R, x ≠ 0 → ∃ (w : Pt B') (ψw : Pt Z.R), w x ≠ 0 ∧ Φ (w.comp ι') ψw ∧ (∀ v, (Z.α v).map ψw = 1) ∧
      (∀ i b, ψw (Z.η i b) = w (ι' (η i b))) ∧
      (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → Nr ε₀ ((Z.r γ).map ψw) ((Z.r γ).map ξ₀)) ∧
      ∀ γ, IsSequenceInSubgroup (Gal D.L) γ → ψw (Z.r γ).toBlocks₁₁.trace = w (X' γ)) →
  ∃ (Ω : CompleteNoetherianLocalAlgebra E) (ψ : Z.R.R →ₐ[OE E] Ω.R) (ι : B.R →ₐ[OE E] Ω.R) (y₀ : OPt Ω), IsDomain Ω.R ∧
    Function.Injective ι ∧ y₀.comp ι = z₀ ∧ y₀.comp ψ = ξ₀ ∧
    (∀ x, ψ x - algebraMap _ _ (ξ₀ x) ∈ spanAlgebraMapPow ϖ K Ω.R) ∧ (∀ b, ι b - algebraMap _ _ (z₀ b) ∈ spanAlgebraMapPow ϖ K Ω.R) ∧
    (∀ D₁ : ℕ, D₁ + (if D.pol then 0 else 1) ≤ D₀ + Nat.card (Omg m D.pol) * (Nat.card (FramedPlace D.F D.T) + 1) →
      (D₁ + 1 : ℕ) ≤ quotientKrullDim Ω ⊥) ∧
    (∀ 𝔓 : Ideal Ω.R, 𝔓.IsPrime → 𝔓 ≤ RingHom.ker y₀ → (RingHom.ker ξ₀).map ψ ≤ 𝔓 →
      (RingHom.ker z₀).map ι ≤ 𝔓 → 𝔓 = RingHom.ker y₀) ∧
    (∀ i b, ψ (Z.η i b) = ι (η i b)) ∧
    ∀ x : Ω.R, x ≠ 0 → ∃ (y : Pt Ω) (ψw : Pt Z.R) (g : BlockMatrix₃ m (Ql l)), y x ≠ 0 ∧ Φ (y.comp ι) ψw ∧
      (∀ v, (Z.α v).map ψw = 1) ∧ IsIdentityComponentMultiplierOne D.pol g ∧ (∀ i j, ‖(g - 1) i j‖ < 1) ∧
      ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → (Z.r γ).map (y.comp ψ) * g = g * (Z.r γ).map ψw

def FullComponentCore : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k D₀ K : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Z : PatchedRingCoordinates D q k) (Dn : ℕ → Set G) (B : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin k → B.R)
  (X : (ℕ → G) → B.R) (z₀ : OPt B) (ξ₀ : OPt Z.R) (ϖ : OE E) (ε₀ : ℝ) (c₀ : G)
  (h : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (Φ : Pt B → Pt Z.R → Prop) (L₁ : Fld),
  D.Ok → Z.A U → Z.C U ex Q → (U : Filter ℕ) ≤ atTop →
  PatchedClosureApproximation Z → FrobeniusSetsDense D L₁ Dn → SpansOn Z L₁ ξ₀ → Unif ϖ → 0 < ε₀ → ε₀ < 1 →
  Gal D.L ≤ Gal D.F → c₀ ∈ Gal D.F → c₀ ∉ Gal D.L → c₀ * c₀ = 1 → (D.pol → D.a c₀ = 1) →
  (∀ γ, IsUltrafilterLimit U (fun n => D.a (γ n)) (a γ)) →
  RigAt D.pol (thC D c₀ h) (fun γ => a γ.1) (tP Z ξ₀) (valueAtConstant Z c₀ ξ₀) ε₀ →
  Spans (fun γ : GaloisSequenceSubgroup₂ D => (tP Z ξ₀ γ).toBlocks₁₁) → HasRegularElement (fun γ : GaloisSequenceSubgroup₂ D => (tP Z ξ₀ γ).toBlocks₁₁) →
  IsDomain B.R → (∀ i b, z₀ (η i b) = ξ₀ (Z.η i b)) →
  (∀ γ, (∀ n, γ n ∈ Dn n) → z₀ (X γ) = ξ₀ (Z.r γ).toBlocks₁₁.trace) →
  (∀ M : ℕ, ∃ (B' : CompleteNoetherianLocalAlgebra E) (ι' : B.R →ₐ[OE E] B'.R) (z' : OPt B'), DilAt ϖ M D₀ B B' ι' z₀ z' ∧
    ∀ x : B'.R, x ≠ 0 → ∃ (w : Pt B') (ψw : Pt Z.R), w x ≠ 0 ∧ Φ (w.comp ι') ψw ∧ (∀ v, (Z.α v).map ψw = 1) ∧
      (∀ i b, ψw (Z.η i b) = w (ι' (η i b))) ∧
      (∀ γ, IsSequenceInSubgroup (Gal D.F) γ → Nr ε₀ ((Z.r γ).map ψw) ((Z.r γ).map ξ₀)) ∧
      ∀ γ, (∀ n, γ n ∈ Dn n) → ψw (Z.r γ).toBlocks₁₁.trace = w (ι' (X γ))) →
  ∃ (Ω : CompleteNoetherianLocalAlgebra E) (ψ : Z.R.R →ₐ[OE E] Ω.R) (ι : B.R →ₐ[OE E] Ω.R) (y₀ : OPt Ω), IsDomain Ω.R ∧
    Function.Injective ι ∧ y₀.comp ι = z₀ ∧ y₀.comp ψ = ξ₀ ∧
    (∀ x, ψ x - algebraMap _ _ (ξ₀ x) ∈ spanAlgebraMapPow ϖ K Ω.R) ∧ (∀ b, ι b - algebraMap _ _ (z₀ b) ∈ spanAlgebraMapPow ϖ K Ω.R) ∧
    (∀ D₁ : ℕ, D₁ + (if D.pol then 0 else 1) ≤ D₀ + Nat.card (Omg m D.pol) * (Nat.card (FramedPlace D.F D.T) + 1) →
      (D₁ + 1 : ℕ) ≤ quotientKrullDim Ω ⊥) ∧
    (∀ 𝔓 : Ideal Ω.R, 𝔓.IsPrime → 𝔓 ≤ RingHom.ker y₀ → (RingHom.ker ξ₀).map ψ ≤ 𝔓 →
      (RingHom.ker z₀).map ι ≤ 𝔓 → 𝔓 = RingHom.ker y₀) ∧
    (∀ i b, ψ (Z.η i b) = ι (η i b)) ∧
    (∀ γ, (∀ n, γ n ∈ Dn n) → ψ (Z.r γ).toBlocks₁₁.trace = ι (X γ)) ∧
    ∀ x : Ω.R, x ≠ 0 → ∃ (y : Pt Ω) (ψw : Pt Z.R) (g : BlockMatrix₃ m (Ql l)), y x ≠ 0 ∧ Φ (y.comp ι) ψw ∧
      (∀ v, (Z.α v).map ψw = 1) ∧ IsIdentityComponentMultiplierOne D.pol g ∧ (∀ i j, ‖(g - 1) i j‖ < 1) ∧
      ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → (Z.r γ).map (y.comp ψ) * g = g * (Z.r γ).map ψw

def ParameterRescaling : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (B : CompleteNoetherianLocalAlgebra E) (z₀ : OPt B) (k d M : ℕ)
  (x : Fin k → B.R), FiniteDimensional ℚ_[l] E → Unif ϖ → IsDomain B.R → (k + d + 1 : ℕ) ≤ quotientKrullDim B ⊥ →
  (∀ i, z₀ (x i) = 0) →
  (∀ P : Ideal B.R, P.IsPrime → P ≤ RingHom.ker z₀ → (∀ i, x i ∈ P) → quotientKrullDim B P ≤ (d + 1 : ℕ)) →
  ∃ (M' : ℕ) (B' : CompleteNoetherianLocalAlgebra E) (ι : B.R →ₐ[OE E] B'.R) (z' : OPt B') (φ : PolarisedDeformation.PS E (k + d) →ₐ[OE E] B'.R),
    DilAt ϖ M (k + d) B B' ι z₀ z' ∧ Function.Injective φ ∧ RingHom.Finite (φ : PolarisedDeformation.PS E (k + d) →+* B'.R) ∧
    ∀ i, ι (x i) = algebraMap _ _ ϖ ^ M' * φ (MvPowerSeries.X (Fin.castAdd d i))

def DensityOverDenseParameters : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (k d : ℕ) (B : CompleteNoetherianLocalAlgebra E) (φ : PolarisedDeformation.PS E (k + d) →ₐ[OE E] B.R)
  (S : Set (PolarisedDeformation.PS E k →ₐ[OE E] OE E)), FiniteDimensional ℚ_[l] E → IsDomain B.R → Function.Injective φ →
  RingHom.Finite (φ : PolarisedDeformation.PS E (k + d) →+* B.R) → (∀ f : PolarisedDeformation.PS E k, f ≠ 0 → ∃ y ∈ S, y f ≠ 0) →
  ∀ x : B.R, x ≠ 0 → ∃ w : Pt B, w x ≠ 0 ∧ ∃ y ∈ S, ∀ i,
    w (φ (MvPowerSeries.X (Fin.castAdd d i))) = ((y (MvPowerSeries.X i) : OE E) : Ql l)

def IterDens : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ϖ : OE E) (d M : ℕ) (sq : (Fin d → ℕ) → Fin d → OE E),
  FiniteDimensional ℚ_[l] E → Unif ϖ →
  (∀ i n n', (∀ j, j ≤ i → n j = n' j) → sq n i = sq n' i) → (∀ n i, sq n i ≠ 0) →
  (∀ i n, Tendsto (fun k' => ((sq (Function.update n i k') i : OE E) : Ql l)) atTop (nhds 0)) →
  ∀ f : PolarisedDeformation.PS E d, f ≠ 0 → ∃ (n : Fin d → ℕ) (y : PolarisedDeformation.PS E d →ₐ[OE E] OE E),
    (∀ j, sq n j = ϖ ^ M * y (MvPowerSeries.X j)) ∧ y f ≠ 0
end T
end ChangeOfWeight
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation FramedDeformation.GlobalPatchedRing

noncomputable section
namespace ChangeOfWeight
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ}
def FactorsThroughFiniteGaloisLevels {D : GlobalLiftingData l E m} (Z : PatchedRingCoordinates D q k) : Prop :=
  ∃ F : ℕ → Fld, (∀ n, FiniteDimensional ℚ (F n) ∧ IsGalois ℚ (F n)) ∧
    ∀ γ γ', IsSequenceInSubgroup (Gal D.F) γ → IsSequenceInSubgroup (Gal D.F) γ' → (∀ n, (γ n)⁻¹ * γ' n ∈ Gal (F n)) → Z.r γ = Z.r γ'
namespace T
def PatchedRingFactorsThroughLevels : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (m q k : ℕ) (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ)
  (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (W : Raw D U ex Q), D.Ok → (U : Filter ℕ) ≤ atTop → FactorsThroughFiniteGaloisLevels W.pat
end T
end ChangeOfWeight
end
end
