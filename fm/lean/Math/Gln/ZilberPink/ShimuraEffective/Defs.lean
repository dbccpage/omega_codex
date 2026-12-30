import Gln.ZilberPink.ShimuraEffective.SizeBounds.Defs
import Gln.ZilberPink.ShimuraEffective.Statement
import Gln.ZilberPink.Shimura.Assembly.Descent
import Gln.ZilberPink.Shimura.CanonicalModels.Statements
import Gln.ZilberPink.Shimura.GaloisOrbits.Statements
import Gln.ZilberPink.UniversalFamilyEffective.ComponentsDegreeBounds

set_option autoImplicit false
noncomputable section
namespace ShimuraEffective
open ShimuraZilberPink ShimuraZilberPink.LieLatticeDatum Matrix MvPolynomial
open SiegelEffective (IsCutOutByForms Form)
open UniversalFamilyEffective (DegF)

def IsSmallDatum (D : LieLatticeDatum) (R : ℕ) : Prop := Big R ∧ Small D.L R ∧ Als ℝ R D.y₀
def RatMatrixSizeBound {σ τ : Type} (R : ℕ) (α : Matrix σ τ ℚ) : Prop := ∀ i j, IsSmallAlgebraicNumber R (α i j)
def IntegralGroupElementSizeBound {n : ℕ} (R : ℕ) (γ : IntegralGL₃ n) : Prop := ∀ i j, |γ.1 i j| ≤ R ∧ |γ⁻¹.1 i j| ≤ R
def LevelSizeBound (M R : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ M ≤ R
structure IsSpecialLeafMap (D D' : LieLatticeDatum) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : CoordVector D'.n ℝ) : Prop where
  lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
  cen : ad D'.L ℝ z * qr α = 0 ∧ D'.der (D'.mt z) = ⊥
  mem : ∀ y ∈ D.X, qr α *ᵥ y + z ∈ D'.X
def Gph {A κ κ' : Type} (X : Set A) (θ : A → κ → ℂ) (θ' : A → κ' → ℂ) (p : (κ → ℂ) × (κ' → ℂ)) : Prop :=
  ∃ y ∈ X, ∃ s s' : ℂ, s ≠ 0 ∧ s' ≠ 0 ∧ p = (s • θ y, s' • θ' y)
section
variable {D : LieLatticeDatum} (C : D.Canon)
structure NormalisedModelBounds (M b : ℕ) : Prop where
  r : C.r M ≤ b
  bs : ∃ k ≤ b, CanonicalModels.IsEmbeddingFormBasis M k (C.θ M)
  one : ∀ T ∈ C.𝒯 M, T.card = 1
  ζ : IsSmallAlgebraicNumber b (C.ζ M)
  sc : ‖C.θ M D.y₀‖ = 1
def TateComplexityEstimateAt (c : ℕ) : Prop := ∀ y k η, C.IsPointDefinedOver k y → C.House k y η → ∃ N, D.HasPointComplexity y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def HeightBoundAt₂ (c : ℕ) : Prop := ∀ y k N, C.IsPointDefinedOver k y → D.HasPointComplexity y N →
  C.House k y ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (U : RationalSubspace₃ D.n) (X : ℕ), U ≠ ⊥ ∧
    D.Tight U y ∧ U ≤ D.mt y ∧ D.Den U X ∧ (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def AuxiliaryArithmeticBoundAt (c : ℕ) : Prop := ∀ y k U X, C.IsPointDefinedOver k y → D.Tight U y → U ≤ D.mt y → U ≠ ⊥ →
  D.Den U X → ∃ y₁ k₁, C.IsPointDefinedOver k₁ y₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (D.mt y₁) < Module.finrank ℚ (D.mt y) ∧ ∀ N₁, D.HasPointComplexity y₁ N₁ → ∃ N, D.HasPointComplexity y N ∧ N ≤ (X + N₁ + 2) ^ c
def ComplexityBoundAt (b : ℕ) : Prop := ∀ d : ℕ, ∀ p ∈ D.X, SiegelZilberPink.F.DegLe ⊥ d (C.θ 3 p) → ∃ N ≤ b * d ^ b, D.SpecialComplexityLe (D.spA p) N
variable (D)
def IsReducedWithSmallData (b : ℕ) (y : CoordVector D.n ℝ) : Prop := ∃ P, IntegralGroupElementSizeBound b P ∧ D.Red P (1 / b) y
def ReductionAtLevel (b : ℕ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.lev 3, IsReducedWithSmallData D b (act γ y)
def GENat (M b : ℕ) : Prop := D.lev M ≤ Subgroup.closure {γ ∈ D.lev M | IntegralGroupElementSizeBound b γ} ∧
  ∀ γ ∈ D.lev 1, ∃ t, IntegralGroupElementSizeBound b t ∧ t ∈ D.lev 1 ∧ t⁻¹ * γ ∈ D.lev M
def LemSat (a b : ℕ) : Prop := ∀ U y N v, IsReducedWithSmallData D a y → D.Nor U y → D.IsProj U N v → ∀ i j, |v i j| ≤ b * N ^ 2
def CountBoundOn {κ : Type} (θ : CoordVector D.n ℝ → κ → ℂ) (𝔉 : CoordVector D.n ℝ → Prop) (c : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) V, 0 < e →
  IsCutOutByForms D.X θ Set.univ δ V → ∀ (T : ℝ) (S : Finset (CoordVector D.n ℝ)) (v : CoordVector D.n ℝ → SquareMatrix₁₁ D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ D.Keeps ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    c δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → CoordVector D.n ℝ) (w : ℂ → SquareMatrix₁₁ D.n ℂ),
      D.Arc y ∧ SiegelZilberPink.Hol (SiegelZilberPink.ent w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ SiegelZilberPink.RkLe 1 (SiegelZilberPink.ent w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.Keeps (w t) (y t)
def Cnt {κ : Type} (θ : CoordVector D.n ℝ → κ → ℂ) (b : ℕ) (c : ℕ → ℕ → ℕ) : Prop := ∃ 𝔉, (∀ y ∈ D.X, ∃ γ ∈ D.lev 3, 𝔉 (act γ y)) ∧
  (∀ U y N v, 𝔉 y → D.Nor U y → D.IsProj U N v → ∀ i j, |v i j| ≤ b * N ^ b) ∧ CountBoundOn D θ 𝔉 c
end

variable (F : ℕ → ℕ) (S : Sys)
structure ExplicitSizeModels : Prop where
  nm : ∀ D M R, IsSmallDatum D R → LevelSizeBound M R → NormalisedModelBounds (S.C D) M (F R)
  gr : ∀ D D' α z M M' R, IsSmallDatum D R → IsSmallDatum D' R → LevelSizeBound M R → LevelSizeBound M' R → RatMatrixSizeBound R α → Als ℝ R z → IsSpecialLeafMap D D' α z →
    DefinableComplex (F R) (Gph D.X ((S.C D).θ M) fun y => (S.C D').θ M' (qr α *ᵥ y + z))
def EffectiveModelBound : Prop := ∃ S, ExplicitSizeModels F S
def Y0 : Prop := ∀ n (L : LieLat n) R, Big R → Small L R → ∀ J ∈ pts L, ∃ J' ∈ dom L J, Als ℝ (F R) J'
def EffectiveReduction : Prop := ∀ D R, IsSmallDatum D R → ReductionAtLevel D (F R) ∧ LemSat D R (F R) ∧ ∀ M, 0 < M → M ≤ R → GENat D M (F R)
def EST : Prop := ∀ D R, IsSmallDatum D R → TateComplexityEstimateAt (S.C D) (F R)
def EffectiveHeightStatement₂ : Prop := ∀ D R, IsSmallDatum D R → HeightBoundAt₂ (S.C D) (F R)
def LemT : Prop := ∀ D R, IsSmallDatum D R → AuxiliaryArithmeticBoundAt (S.C D) (F R)
def EffectiveComplexityStatement : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) b, Big b → D.n ≤ b → IsSmallAlgebraicNumber b (C.ζ 3) → TateComplexityEstimateAt C b → HeightBoundAt₂ C b → AuxiliaryArithmeticBoundAt C b → ComplexityBoundAt C (A 1 b)
def wr (n b δ e : ℕ) : ℕ := exponentialTowerBaseTwo (n ^ 2 + 60) (δ + e + b)
def EffectiveCountBound : Prop := ∀ D R, IsSmallDatum D R → Cnt D ((S.C D).θ 3) (F R) (wr D.n (F R))
def EffectiveCountVariant : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon), ∃ b, Cnt D (C.θ 3) b (wr D.n b)
def UniformCountBound : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon), ∃ b c, (∀ e, Monotone (c · e)) ∧ Cnt D (C.θ 3) b c

def HasFewPoints (D : LieLatticeDatum) {κ : Type} (θ : CoordVector D.n ℝ → κ → ℂ) (K : Set ℂ) (ω : ℝ) (V : Set (CoordVector D.n ℝ)) : Prop :=
  {W | SiegelZilberPink.F.Optimal D.X (SiegelZilberPink.F.fm θ) D.Spc V W}.Finite ∧ ({W | SiegelZilberPink.F.Optimal D.X (SiegelZilberPink.F.fm θ) D.Spc V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, SiegelZilberPink.F.Optimal D.X (SiegelZilberPink.F.fm θ) D.Spc V W → ∀ c : Fin (SiegelZilberPink.F.dim D.X (SiegelZilberPink.F.fm θ) W + 2) → κ, ∃ (e : ℕ) (P : MvPolynomial _ ℂ),
      (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ Form K e P ∧ ∀ y ∈ W, eval (θ y ∘ c) P = 0
def FrameAtLevelThree : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) b c, Big b → D.n ≤ b → C.r 3 ≤ b → IsSmallAlgebraicNumber b (C.ζ 3) → ComplexityBoundAt C b → Cnt D (C.θ 3) b c →
  ∀ δ d e K V, 0 < e → HasDegreeLeOverPurelyTranscendental d K → IsCutOutByForms D.X (C.θ 3) K δ V →
    HasFewPoints D (C.θ 3) K ((exponentialTowerBaseTwo 3 b * (c (δ + 1) (exponentialTowerBaseTwo 2 b * e) + 1)) ^ 8 * (d : ℝ) ^ (1 / (e : ℝ))) V ∧
    ∀ W, SiegelZilberPink.F.Optimal D.X (SiegelZilberPink.F.fm (C.θ 3)) D.Spc V W → ∃ U y, D.Adm U y ∧ IsLeast {S | D.Spc S ∧ W ⊆ S} (orb (D.lev 3) (D.ws U y)) ∧
      GaloisOrbits.Spn U ((exponentialTowerBaseTwo 3 b * (c (δ + 1) (exponentialTowerBaseTwo 2 b) + 1) * d) ^ exponentialTowerBaseTwo 2 b)
structure EffectiveInputData {D : LieLatticeDatum} (C : D.Canon) (M b : ℕ) : Prop where
  big : Big b ∧ D.n ≤ b ∧ LevelSizeBound M b
  nm : NormalisedModelBounds C 3 b ∧ NormalisedModelBounds C M b
  gr : ∀ γ ∈ D.lev 1, DefinableComplex b (Gph D.X (C.θ M) fun y => C.θ M (act γ y)) ∧ DefinableComplex b (Gph D.X (C.θ M) (C.θ 3))
  gen : GENat D M b
  cx : ComplexityBoundAt C b
def PASS : Prop := ∀ (D : LieLatticeDatum) (C : D.Canon) M b c, EffectiveInputData C M b → (∀ e, Monotone (c · e)) → Cnt D (C.θ 3) b c → ∀ J ∈ pts D.L, D.y₀ ∈ dom D.L J →
  ∃ (r : ℕ) (θ : Fin r → Fr D.L J → ℂ), ∃ ζ, Model D.L J θ M (A 30 b) ζ ∧
    Bound D.L J θ M ζ (fun δ e => exponentialTowerBaseTwo 9 (c (exponentialTowerBaseTwo 3 (δ + A 30 b)) (A 30 b * e) + δ + e + A 30 b)) (A 30 b)
def EffectiveInputDataExists : Prop := ∀ (D : LieLatticeDatum) M, 0 < M → 3 ∣ M → ∃ (C : D.Canon) (b : ℕ), EffectiveInputData C M b
def EffectiveMainImplication : Prop := EffectiveInputDataExists → PASS → (UniformCountBound → Uniform) ∧ (EffectiveCountVariant → Written)
structure Ok : Prop where
  gr : IsGrowthScale F ∧ ∀ R, Big R → F R ≤ ack 10 R
  nm : ExplicitSizeModels F S
  y0 : Y0 F
  red : EffectiveReduction F
  ar : EST F S ∧ EffectiveHeightStatement₂ F S ∧ LemT F S
  cnt : EffectiveCountBound F S
def EffectiveMainStatement : Prop := EffectiveComplexityStatement → PASS → ∀ F S, Ok F S → Effective

end ShimuraEffective
