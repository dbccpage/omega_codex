import Gln.ZilberPink.SiegelEffective.Statement
import Gln.ZilberPink.SiegelEffective.RegularZeroStatements
import Gln.ZilberPink.Siegel.ThetaHeightExplicit.Defs
import Gln.ZilberPink.MumfordTateComplexity.DescentStatements

set_option autoImplicit false
noncomputable section
namespace SiegelEffective
open SiegelZilberPink Matrix Complex MvPolynomial
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace UpperTriangleIndex sym upperTriangleCoords thetaFirstMoment)
open SiegelZilberPink.N (IsJacobiReduced red)
open SiegelZilberPink.MumfordTateComplexityBound (Fld ThetaPointInField House st)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def Big (R : ℕ) : Prop := 65536 ≤ R
def E : ℕ → ℕ → ℕ
  | 0, R => R
  | k + 1, R => powerTower (E k R) (E k R)

def gd (M : ℕ) (c : Fin g → LevelCharacteristic g M) (τ : Pt g) : ℂ :=
  (of fun j a => thetaFirstMoment τ (fun i => ((c a i : ℕ) : ℂ) / M) j).det
structure Good (g M b : ℕ) : Prop where
  low : powerTower 3 (g + 8) ≤ M
  le : M ≤ b ∧ M ^ (2 * g) ≤ b
  dvd : 64 ∣ M
  lvl : Lvl g M (QuarterTransversals g M)
  gal : GaloisMarkingExistsAtLevel g M
  as : ASat g M
  red : (∀ τ ∈ siegel g, ∃ γ : Sp g, IsJacobiReduced (act γ.1 τ)) ∧ (∀ τ : Pt g, IsJacobiReduced τ → Reduced (1 / red g) τ) ∧ red g ≤ b
  base : Base g M (1 / N.red g) (QuarterTransversals g M)
  decay : ∀ τ : Pt g, Reduced (1 / N.red g) τ → (∃ i, 1 / (b : ℝ) ≤ ‖thetaNull₂ M τ i‖) ∧ (∀ i, ‖thetaNull₂ M τ i‖ ≤ b) ∧
    ∀ T ∈ QuarterTransversals g M, ‖∏ i ∈ T, thetaNull₂ M τ i‖ ≤ b * Real.exp (-(1 / (b : ℝ) * ∑ i, (τ i i).im))
  sz : ∀ (τ : Pt g) (k : Fld) [NumberField k] (c₀ : LevelCharacteristic g M) (y : LevelCharacteristic g M → k), ThetaPointInField M k τ → thetaNull₂ M τ c₀ ≠ 0 →
    (∀ c, (y c : ℂ) = ratio M c₀ τ c) →
    Height.logHeight y ≤ b * (Module.finrank ℚ k : ℝ) ^ b * (1 + Real.log |(NumberField.discr k : ℝ)|)
  rel0 : ∀ c : Option (Option (UpperTriangleIndex g)) → LevelCharacteristic g M, ∃ P : MvPolynomial (Option (Option (UpperTriangleIndex g))) ℤ, P ≠ 0 ∧ ScaleAuxiliaryFunction.PS P b (2 ^ b) ∧
    ∀ τ ∈ siegel g, ∀ s : ℂ, aeval (fun i => s * thetaNull₂ M τ (c i)) P = 0
  rel1 : ∀ (e : Fin g → LevelCharacteristic g M) (c : Option (UpperTriangleIndex g) → LevelCharacteristic g M), ∃ P : MvPolynomial (Option (Option (UpperTriangleIndex g))) ℂ,
    P ≠ 0 ∧ P.totalDegree ≤ b ∧ ∀ τ ∈ siegel g, ∀ s : ℂ,
      eval (fun o => o.elim (s ^ (g + 2) * gd M e τ) fun i => s * thetaNull₂ M τ (c i)) P = 0
def EffectiveGoodLevel : Prop := ∀ g M, 0 < M → lev g ∣ M → Good g M (E 20 M)

def LemSat (g : ℕ) (c C : ℝ) : Prop := ∀ (𝔩 : Lie g) τ N, Reduced c τ → Nor 𝔩 τ →
  Den (𝔩 : Set (Mat g ℚ)) N → ∃ v : MatrixTensorSquare₂ g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
    ∀ A : Mat g ℤ, toQ (app v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • toQ A - toQ (app v A)) * Y).trace = 0
def PointComplexityBoundAt (g M b : ℕ) : Prop := ∀ d : ℕ, ∀ τ ∈ siegel g, DegLe ⊥ M d τ →
  ∃ (𝔥 : Lie g) (N : ℕ), Adm 𝔥 τ ∧ md 𝔥 τ = sd τ ∧ Den (𝔥 : Set (Mat g ℚ)) N ∧ N ≤ b * d ^ b
def CountBoundOn (g M : ℕ) (𝔉 : Pt g → Prop) (C : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) (V : Set (Pt g)), 0 < e →
  CutBy Set.univ M δ V → ∀ (T : ℝ) (S : Finset (Pt g)) (v : Pt g → MatrixTensorSquare₂ g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ Keeps ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → Pt g) (w : ℂ → MatrixTensorSquare₂ g ℂ),
      Arc τ ∧ Hol (ent w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ RkLe 1 (ent w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ Keeps (w t) (τ t)
def EffectiveFrameStatement : Prop := ∀ g M 𝒯 (𝔉 : Pt g → Prop) (c : ℝ) (b : ℕ) (C : ℕ → ℕ → ℕ), Lvl g M 𝒯 → GaloisMarkingExistsAtLevel g M → ASat g M →
  16 ≤ b → M ≤ b → M ^ (2 * g) ≤ b → 0 < c → (∀ τ ∈ siegel g, ∃ γ : Sp g, 𝔉 (act γ.1 τ)) → (∀ τ, 𝔉 τ → Reduced c τ) →
  LemSat g c b → PointComplexityBoundAt g M b → CountBoundOn g M 𝔉 C →
    Bound g M (fun δ e => (powerTower 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def EffectiveProjectorSizeBound : Prop := ∀ g (c : ℝ) R, Big R → g ≤ R → 0 < c → c⁻¹ ≤ R → LemSat g c (E 12 R)

def nn (g : ℕ) : ℕ := 2 ^ (g + 4) ^ 2
def yy (v : SymmetricCoordinateSpace g) (i j : Fin g) : ℝ := (sym v i j).im
def SiegelReducedSet (g : ℕ) : Set (SymmetricCoordinateSpace g) := {v | (∀ i, 1 < nn g * yy v i i) ∧ (∀ i j, |yy v i j| < nn g * yy v i i) ∧
  (∀ m : Fin g → ℝ, m ≠ 0 → ∑ i, yy v i i * m i ^ 2 < nn g * (m ⬝ᵥ (sym v).map im *ᵥ m)) ∧ ∀ p, |(v p).re| < 2}
def nw (v Δ : SymmetricCoordinateSpace g) : ℝ := ∑ p : UpperTriangleIndex g, ‖Δ p‖ / min (yy v p.1.1 p.1.1) (yy v p.1.2 p.1.2) ^ 2
def Tm (w : SymmetricCoordinateSpace g → ℝ) (f : SymmetricCoordinateSpace g → ℂ) : Prop :=
  ∀ v ∈ SiegelReducedSet g, AnalyticAt ℂ f v ∧ ‖f v‖ ≤ w v ∧ ∀ Δ, ‖fderiv ℂ f v Δ‖ ≤ w v * nw v Δ
def IsPolynomialOnReducedSet {ν : Type} (φ : ν → SymmetricCoordinateSpace g → ℂ) (b : ℕ) (f : SymmetricCoordinateSpace g → ℂ) : Prop :=
  ∃ P : MvPolynomial ν ℂ, P.totalDegree ≤ b ∧ ∀ v ∈ SiegelReducedSet g, f v = eval (fun a => φ a v) P
structure Pkg (M b : ℕ) {ν : Type} [Fintype ν] (φ : ν → SymmetricCoordinateSpace g → ℂ) (ψ : SymmetricCoordinateSpace g → SymmetricCoordinateSpace g) (δ : UpperTriangleIndex g → SymmetricCoordinateSpace g → SymmetricCoordinateSpace g)
    (G : SymmetricCoordinateSpace g → Mat g ℂ) (s : SymmetricCoordinateSpace g → ℂ) : Prop where
  card : Fintype.card ν ≤ b
  an : ∀ a, AnalyticOnNhd ℂ (φ a) (SiegelReducedSet g)
  small : ∀ p, Tm (fun _ => 1 / (nn g : ℝ) ^ 4) fun v => ψ v p
  dual : ∀ k, ∀ v ∈ SiegelReducedSet g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1
  clo : ∀ a k, IsPolynomialOnReducedSet φ b fun v => fderiv ℂ (φ a) v (δ k v)
  lin : ∀ k, ∃ Ω : SymmetricCoordinateSpace g → Mat g ℂ, (∀ i j, IsPolynomialOnReducedSet φ b fun v => Ω v i j) ∧
    ∀ v ∈ SiegelReducedSet g, ∀ i j, fderiv ℂ (fun u => G u i j) v (δ k v) = (G v * Ω v) i j
  sp : ∀ v ∈ SiegelReducedSet g, (G v)ᵀ * J (Fin g) ℂ * G v = J (Fin g) ℂ ∧
    (G v).toBlocks₁₂ = sym v * (G v).toBlocks₂₂ ∧ (G v).toBlocks₂₂.det ≠ 0
  bd : ∀ i j, Tm (fun _ => b) fun v => (G v * (fromBlocks 1 (-sym (v + ψ v)) 0 1 : Mat g ℂ)) i j
  alg : ∀ a, ∃ P : MvPolynomial (Option (UpperTriangleIndex g)) ℂ, P ≠ 0 ∧ P.totalDegree ≤ b ∧
    ∀ v ∈ SiegelReducedSet g, eval (fun o => o.elim (φ a v) fun p => ex (v p + ψ v p)) P = 0
  eqMulThetaNull : ∀ c, ∃ a, ∀ v ∈ SiegelReducedSet g, s v ≠ 0 ∧ φ a v = s v * thetaNull₂ M (sym v) c
def ThetaPackageAt (g M b : ℕ) : Prop := ∃ (ν : Type) (_ : Fintype ν) (φ : ν → SymmetricCoordinateSpace g → ℂ), ∃ ψ δ G s, Pkg M b φ ψ δ G s
def ThetaPackage : Prop := ∀ g M b, Good g M b → ThetaPackageAt g M (E 2 b)
def ThetaConstantsInClassAt (g M b : ℕ) : Prop := ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (KhovanskiiBound.Fn I)) (K : KhovanskiiBound.Cls 14)
  (τ : (I → ℝ) → Pt g) (s : RealDomainComplexFunction I), Fintype.card I ≤ b ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (KhovanskiiBound.pull e))) ∧ Continuous τ ∧ Function.Injective τ ∧ (∀ t, τ t ∈ siegel g ∧ s t ≠ 0) ∧
  (∀ p, IsJacobiReduced p → p ∈ Set.range τ) ∧ (∀ i j, HasComplexDegreeLe L b fun t => τ t i j) ∧ ∀ c, HasComplexDegreeLe L b fun t => s t * thetaNull₂ M (τ t) c
def ThetaConstantsInClass : Prop := ∀ g M b, powerTower 3 (g + 8) ≤ b → ThetaPackageAt g M b → ThetaConstantsInClassAt g M (E 1 b)
def AnalyticCurveSelection₂ : Prop := ∀ (κ ι : Type) [Fintype κ] (f : ι → (κ → ℂ) → ℂ) (h : (κ → ℂ) → ℂ), (∀ i, AnalyticAt ℂ (f i) 0) →
  AnalyticAt ℂ h 0 → (∃ᶠ x in nhds 0, h x ≠ 0 ∧ ∀ i, f i x = 0) → ∃ γ : ℂ → κ → ℂ, AnalyticAt ℂ γ 0 ∧ γ 0 = 0 ∧
    (∀ i, ∀ᶠ s in nhds 0, f i (γ s) = 0) ∧ ¬ ∀ᶠ s in nhds 0, h (γ s) = 0
def PointCountBound : Prop := ∀ g M b, 0 < M → powerTower 3 (g + 8) ≤ b → ThetaConstantsInClassAt g M b →
  CountBoundOn g M IsJacobiReduced fun δ e => powerTower (16 * g ^ 4 + 27) (δ + e + b)

def LemNn : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : ℕ), Big R → Fintype.card ι ≤ R → ∃ c ≤ E 2 R,
  ∀ (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q δ : ℕ) (𝒰 : Set (Matrix ι ι ℤ)), MumfordTateComplexity.Perfect (𝔫 : Set (Matrix ι ι ℚ)) →
  0 < q → 0 < δ → (∀ u ∈ 𝒰, IsCoprime u.det q ∧ MumfordTateComplexity.NormMod (𝔫 : Set (Matrix ι ι ℚ)) q u) →
  (∀ q' : ℕ, q' ∣ q → ∀ x, MumfordTateComplexity.zq x ∈ 𝔫 → (∀ u ∈ 𝒰, (q' : ℤ) ∣ (u * x).trace) → ∀ i j, (q' : ℤ) ∣ δ * x i j) →
  ∀ x, MumfordTateComplexity.zq x ∈ 𝔫 → (∀ y, MumfordTateComplexity.zq y ∈ 𝔫 → (q : ℤ) ∣ (x * y).trace) →
    ∀ i j, (q : ℤ) ∣ ((c.factorial * δ) ^ c : ℕ) * x i j
def ThetaEquationsAt (g M b : ℕ) : Prop := ∀ c₀ : LevelCharacteristic g M, ∃ 𝓔 : Finset (MvPolynomial (Option (LevelCharacteristic g M)) ℤ),
  (∀ f ∈ 𝓔, ScaleAuxiliaryFunction.PS f b (2 ^ b)) ∧ (∀ τ ∈ siegel g, thetaNull₂ M τ c₀ ≠ 0 → ∀ f ∈ 𝓔,
    aeval (fun o : Option (LevelCharacteristic g M) => o.elim (ex (1 / (8 * M ^ 2))) (ratio M c₀ τ)) f = 0) ∧
  ∀ x : LevelCharacteristic g M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (LevelCharacteristic g M) => o.elim (ex (1 / (8 * M ^ 2))) x) f = 0) →
    (∃ T, SiegelHeightBound.Qtr T ∧ ∀ c ∈ T, x c ≠ 0) → ∃ τ ∈ siegel g, thetaNull₂ M τ c₀ ≠ 0 ∧ ratio M c₀ τ = x
def TateComplexityEstimateAt (g M c : ℕ) : Prop := ∀ (τ : Pt g) k η, ThetaPointInField M k τ → House M k τ η →
  ∃ N, MumfordTateComplexityBound.HasDerivedComplexity τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def TightIdealReductionAt (g M c : ℕ) : Prop := ∀ (τ : Pt g) k 𝔫 X, ThetaPointInField M k τ → Tight 𝔫 τ → 𝔫 ≤ mt τ → 𝔫 ≠ ⊥ →
  Den (st 𝔫) X → ∃ (τ₁ : Pt g) (k₁ : Fld), ThetaPointInField M k₁ τ₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (mt τ₁) < Module.finrank ℚ (mt τ) ∧ ∀ N₁, MumfordTateComplexityBound.HasDerivedComplexity τ₁ N₁ → ∃ N, MumfordTateComplexityBound.HasDerivedComplexity τ N ∧ N ≤ (X + N₁ + 2) ^ c
def HeightBoundAt (g M c : ℕ) : Prop := ∀ (τ : Pt g) k N, ThetaPointInField M k τ → MumfordTateComplexityBound.HasDerivedComplexity τ N →
  House M k τ ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (𝔫 : Lie g) (X : ℕ), 𝔫 ≠ ⊥ ∧
    MumfordTateComplexity.Perfect (st 𝔫) ∧ 𝔫 ≤ mt τ ∧ Nor 𝔫 τ ∧ Den (st 𝔫) X ∧
      (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def EffectiveEstimate : Prop := ∀ g M b, Good g M b → TateComplexityEstimateAt g M (E 30 b) ∧ TightIdealReductionAt g M (E 30 b)
def EffectiveThetaEquations : Prop := ∀ g M b, Good g M b → SiegelHeightBound.IsGoodLevelWithMarking g M → ThetaEquationsAt g M (E 8 b)
def LevelHypotheses (g M b : ℕ) : Prop := Good g M b ∧ TateComplexityEstimateAt g M b ∧ ThetaEquationsAt g M b
def HTn : Prop := ∀ g M b, SiegelHeightBound.IsGoodLevelWithMarking g M → LevelHypotheses g M b → HeightBoundAt g M (E 40 b)
def G5n : Prop := ∀ g M b, Good g M b → ∀ (τ : Pt g) k η, Reduced (1 / red g) τ → ThetaPointInField M k τ → House M k τ η →
  ∀ i j, |cx τ i j| ≤ E 4 b * ((Module.finrank ℚ k + 1) * η + 1)
def CXn : Prop := ∀ g M b, Big b → g ≤ b → 0 < M → M ≤ b → TateComplexityEstimateAt g M b → TightIdealReductionAt g M b → HeightBoundAt g M b → PointComplexityBoundAt g M (E 3 b)
def EffectiveTheoremFromIntermediates : Prop := EffectiveGoodLevel → EffectiveFrameStatement → EffectiveProjectorSizeBound → ThetaPackage → ThetaConstantsInClass → PointCountBound → EffectiveEstimate → EffectiveThetaEquations → HTn → CXn → Effective

end SiegelEffective
