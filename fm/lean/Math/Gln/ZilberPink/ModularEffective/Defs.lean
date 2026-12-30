import Mathlib
import Gln.ZilberPink.ModularEffective.Statement
import Gln.ZilberPink.ModularCurvesEffective.CountingOrbitStatements
import Gln.ZilberPink.Modular.Reduction.Statement
import Gln.ZilberPink.Tori.Defs
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.ModularChains

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective

open ZilberPinkModularCurves ZilberPinkModular ModularCurvesEffective MvPolynomial Filter Topology
open ZilberPinkModular.Z (PointSpecialDimLe Shape mapPolysToComplex)
open ZilberPinkTori (td)

noncomputable section

section
variable (K : Type) {F F' ι I : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
def HasRelationOfDegreeLe₂ (δ : ℕ) (y : ι → F) (S : Finset ι) : Prop :=
  ∃ G : MvPolynomial ι K, G ≠ 0 ∧ G.totalDegree ≤ δ ∧ (∀ i ∈ G.vars, i ∈ S) ∧ aeval y G = 0
def AuxVectorCondition (δ z : ℕ) (y : ι → F) : Prop := ∀ S : Finset ι, S.card = z + 1 → HasRelationOfDegreeLe₂ K δ y S
def IsBoundedDeformation (δ e : ℕ) (η : ι → F) (y : ι → F') : Prop :=
  (∀ G : MvPolynomial ι K, aeval η G = 0 → aeval y G = 0) ∧
  (∀ G : MvPolynomial ι K, G.totalDegree ≤ e → aeval y G = 0 → aeval η G = 0) ∧
  ∀ S : Finset ι, AlgebraicIndependent K (fun i : S => η i) ∨ HasRelationOfDegreeLe₂ K δ η S
variable {K}
def evK (t : I → F) (u : F) (m : Polynomial (MvPolynomial I K)) : F :=
  Polynomial.eval₂ (aeval t : MvPolynomial I K →ₐ[K] F).toRingHom u m
end

def RelationStatement₂ : Prop :=
  ∀ (K F I ι : Type) [Field K] [Field F] [Algebra K F] [Fintype I] [Fintype ι] (M δ : ℕ) (t : I → F) (η : ι → F)
    (m : ι → Polynomial (MvPolynomial I K)) (G : MvPolynomial ι K), Fintype.card I ≤ M → Fintype.card ι ≤ M → M ≤ δ →
    2 ≤ δ → (∀ j, (m j).natDegree ≤ δ ∧ (∀ k, ((m j).coeff k).totalDegree ≤ δ) ∧ aeval t (m j).leadingCoeff ≠ 0 ∧
      evK t (η j) (m j) = 0) → G.totalDegree ≤ δ → aeval η G ≠ 0 → ∃ R : Polynomial (MvPolynomial I K),
        R.coeff 0 ≠ 0 ∧ (R.coeff 0).totalDegree ≤ δ ^ (2 * M + 4) ∧ evK t (aeval η G) R = 0

def LiftingStatement₂ : Prop :=
  ∀ (K Ω F I ι : Type) [Field K] [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra K Ω] [Algebra K F] [Fintype ι]
    (t : I → Ω) (z : I → F) (y : ι → F) (m : ι → Polynomial (MvPolynomial I K)), AlgebraicIndependent K t →
    (∀ j, aeval z (m j).leadingCoeff ≠ 0 ∧ evK z (y j) (m j) = 0) → ∃ η : ι → Ω, (∀ j, evK t (η j) (m j) = 0) ∧
      ∀ G : MvPolynomial (I ⊕ ι) K, aeval (Sum.elim t η) G = 0 → aeval (Sum.elim z y) G = 0

def DeformationProperty : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (ι : Type) [Fintype ι] (M δ : ℕ) (y : ι → ℂ), Countable K → Fintype.card ι ≤ M → M ≤ δ →
    2 ≤ δ → ∃ (δ1 : ℕ) (η : ι → ℂ), δ ≤ δ1 ∧ δ1 ≤ δ ^ (4 * M + 8) ^ 2 ^ M ∧ IsBoundedDeformation K δ1 (δ1 ^ 2) η y

def TangentVectorIsDerivationValue : Prop :=
  ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [Algebra K F] [Fintype ι] (δ : ℕ) (η l : ι → F),
    (∀ S : Finset ι, AlgebraicIndependent K (fun i : S => η i) ∨ HasRelationOfDegreeLe₂ K δ η S) → (∀ G : MvPolynomial ι K, G.totalDegree ≤ δ →
      aeval η G = 0 → ∑ j, aeval η (pderiv j G) * l j = 0) → ∃ D : Derivation K F F, ∀ j, D (η j) = l j

def TangentPointEmbedsInComplex : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (F ι κ : Type) [Field F] [Algebra K F] [Fintype ι] [Fintype κ] (y l : ι → F) (w : κ → F),
    Countable K → (∀ G : MvPolynomial ι K, aeval y G = 0 → ∑ j, aeval y (pderiv j G) * l j = 0) →
    ∃ (E : IntermediateField K F) (φ : E →ₐ[K] ℂ) (D : Derivation K ℂ ℂ) (y' l' : ι → E) (w' : κ → E),
      (∀ j, y' j = y j ∧ l' j = l j ∧ D (φ (y' j)) = φ (l' j)) ∧ ∀ k, w' k = w k

def DifferentialDeformationProperty : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (ι : Type) [Fintype ι] (M δ : ℕ) (y : ι → ℂ) (D : Derivation K ℂ ℂ), Countable K →
    2 * Fintype.card ι ≤ M → M ≤ δ → 2 ≤ δ → ∃ (δ1 : ℕ) (η : ι → ℂ) (D' : Derivation K ℂ ℂ), δ ≤ δ1 ∧
      δ1 ≤ δ ^ (4 * M + 8) ^ 2 ^ M ∧ IsBoundedDeformation K δ1 δ1 (Sum.elim η fun i => D' (η i)) (Sum.elim y fun i => D (y i))

def Ram (D : ℂ → ℂ) (t P Q R : ℂ) : Prop :=
  Q ^ 3 ≠ R ^ 2 ∧ D P = D t * (P ^ 2 - Q) ∧ D Q = D t * (4 * (P * Q - R)) ∧ D R = D t * (6 * (P * R - Q ^ 2))

def TaylorExpansionProperty : Prop :=
  ∀ (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (ι : Type) (f : ι → ℂ → ℂ) (A B : ι → MvPolynomial ι C),
    (∀ i, AnalyticAt ℂ (f i) 0 ∧ aeval (fun k => f k 0) (B i) ≠ 0 ∧ D (f i 0) = deriv (f i) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), deriv (f i) s * aeval (fun k => f k s) (B i) = aeval (fun k => f k s) (A i)) →
    ∀ H : MvPolynomial ι C, aeval (fun k => f k 0) H = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (fun k => f k s) H = 0

def RationalStatement : Prop :=
  ∀ (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin 2 → ℂ) (H G : MvPolynomial (Fin 2) C),
    (∀ i, D (t i) ≠ 0 ∧ Ram D (t i) (P i) (Q i) (R i)) → H ≠ 0 → G ≠ 0 → aeval t H = 0 → aeval (jInvariantOfEisenstein Q R) G = 0 →
      ∃ N ≤ G.totalDegree, ModRel N (jInvariantOfEisenstein Q R 0) (jInvariantOfEisenstein Q R 1)

structure Pos {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)) : Prop where
  cnt : Countable k
  qb : algebraicClosure ℚ ℂ ≤ k
  mem : ∀ i, i ∈ J ↔ IsAlgebraic k (x i)
  sub : I ⊆ T1
  ne : I.Nonempty
  ind : AlgebraicIndependent k fun i : I => x i
  alg : ∀ i, IsAlgebraic (IntermediateField.adjoin k (x '' (I : Set (Fin n)))) (x i)
  existsModularRelation : ∀ i, i ∉ J → ∃ a ∈ T1, ∃ N, ModRel N (x i) (x a)

def ModularLogarithms : Prop :=
  ∀ (n : ℕ) (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), Pos k x J T1 I →
    ∃ (D : Derivation k ℂ ℂ) (t P Q R : Fin n → ℂ) (w : Option (Fin n) → ℂ) (a : Fin n → Option (Fin n))
      (g : Fin n → Fin 4 → ℂ), (∀ G : MvPolynomial (Fin n) k, aeval (jInvariantOfEisenstein Q R) G = 0 ↔ aeval x G = 0) ∧
      ∀ i, Ram D (t i) (P i) (Q i) (R i) ∧ (D (t i) = 0 ↔ i ∈ J) ∧ (∀ e, D (g i e) = 0) ∧ (i ∉ J →
        (∀ b, a i = some b → b ∈ T1 \ I) ∧ g i 2 * w (a i) + g i 3 ≠ 0 ∧
          t i * (g i 2 * w (a i) + g i 3) = g i 0 * w (a i) + g i 1)

def EffectiveModularPolynomials : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ Φ : MvPolynomial (Fin 2) ℚ, Φ.totalDegree ≤ 2 * N ^ 4 ∧
    ∀ x y : ℂ, aeval ![x, y] Φ = 0 ↔ ModRel N x y

def ZilberPinkAuxStatement : Prop :=
  ∀ (n δ : ℕ) (K k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), K ≤ k → Pos k x J T1 I → 2 ≤ δ →
    ∃ ξ : Fin n → ℂ, IsBoundedDeformation K (δ ^ ex n) δ ξ x ∧ (∀ i a N, i ∉ J → ModRel N (ξ i) (ξ a) → N ≤ δ ^ ex n) ∧
      ∀ S : Finset (Fin n), Disjoint S J → (∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ ModRel N (ξ i) (ξ a)) →
        S.card + td K (fun i : J => ξ i) + I.card ≤ T1.card + td K ξ

def IsFiniteOverRationalFunctions (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (ZilberPinkModularCurves.C.RationalAdjoinTuple t) ℂ), AlgebraicIndependent ℚ t ∧
    FiniteDimensional (ZilberPinkModularCurves.C.RationalAdjoinTuple t) K₀ ∧ Module.finrank (ZilberPinkModularCurves.C.RationalAdjoinTuple t) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def Acc {n : ℕ} (Gs : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (Cm : Finset (Fin n)) (p : Fin n → ℂ) : Prop :=
  ∃ H : Fin n → Fin 2 → Fin 2 → Polynomial (Polynomial ℂ), ∃ᶠ z in 𝓝[≠] p, ZilberPinkModular.modularJTuple z ∈ ZilberPinkModular.ZeroSet Gs ∧
    ∃ (g : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ), ∀ i, (g i).det ≠ 0 ∧
      g i 0 0 * z (a i) + g i 0 1 = z i * (g i 1 0 * z (a i) + g i 1 1) ∧ (i ∈ Cm → g i 1 0 ≠ 0) ∧
      ∀ r s, (H i r s).map (Polynomial.evalRingHom t) ≠ 0 ∧ (H i r s).evalEval t (g i r s) = 0

def PWn (ν : ℕ → ℕ) (h n₀ : ℕ) : Prop :=
  ∀ n ≤ n₀, ∀ (δ : ℕ) (Gs : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (Cm : Finset (Fin n)) (T : ℝ)
    (Sg : Finset (Fin n → ℂ)), (∀ G ∈ Gs, G.totalDegree ≤ δ) → 1 ≤ T →
    (∀ z ∈ Sg, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧ MemModularRelationSet Gs a Cm g z) →
    (ν δ : ℝ) * T ^ ((1 : ℝ) / h) < (Sg.card : ℝ) → ∃ p ∈ Sg, Acc Gs a Cm p

def yv (z : ℂ) : Fin 4 → ℂ := ![2 * Real.pi * Complex.I * z / 12, EisensteinSeries.E2 (UpperHalfPlane.ofComplex z),
  ModularForm.E₄ (UpperHalfPlane.ofComplex z), ModularForm.E₆ (UpperHalfPlane.ofComplex z)]
def rv {F : Type} [CommRing F] (y : Fin 4 → F) : Fin 4 → F :=
  ![1, y 1 ^ 2 - y 2, 4 * (y 1 * y 2 - y 3), 6 * (y 1 * y 3 - y 2 ^ 2)]

def EffectiveFiniteness : Prop :=
  ∀ (n : ℕ) (F : Fin n → MvPolynomial (Fin n × Fin 4) ℂ) (p : Fin n → ℂ), (∀ i, 0 < (p i).im) → ∀ᶠ z in 𝓝[≠] p,
    (∀ j, eval (fun k => yv (z k.1) k.2) (F j) = 0) → (Matrix.of fun j i => ∑ e,
      eval (fun k => yv (z k.1) k.2) (pderiv (i, e) (F j)) * rv (yv (z i)) e).det = 0

def IsConstantOverAlgebraicCurves {ι : Type} [Fintype ι] (g : KhovanskiiBound.Fn ι) (Λ : Finset ι) (p : ι → ℝ) : Prop :=
  ∀ H : ι → Polynomial (Polynomial ℝ), ∀ᶠ x in 𝓝 p, g x = 0 → (∃ t, ∀ l ∈ Λ,
    (H l).map (Polynomial.evalRingHom t) ≠ 0 ∧ (H l).evalEval t (x l) = 0) → ∀ i, i ∉ Λ → x i = p i

def Dat {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ} (K : KhovanskiiBound.Cls c) (S : ℕ) (L : List (KhovanskiiBound.Fn ι)) (g : KhovanskiiBound.Fn ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)) : Prop :=
  K.ok S L ∧ g ∈ KhovanskiiBound.W L ^ S ∧ 1 ≤ T ∧
    (∀ p, ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ S ∧ ∀ x, eval x F = g (Λ.piecewise x p)) ∧
    ∀ p ∈ P, g p = 0 ∧ (∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) ∧ ∀ p' ∈ P,
      (g (Λ.piecewise p' p) = 0 → IsConstantOverAlgebraicCurves g Λ (Λ.piecewise p' p)) ∧ ((∀ i, i ∉ Λ → p i = p' i) → p = p')

def UniformDatum : Prop :=
  ∀ (c : ℕ) (K : KhovanskiiBound.Cls c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (KhovanskiiBound.Fn ι)) (g : KhovanskiiBound.Fn ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), Dat K S L g Λ T P → ∀ p' ∈ P, (∀ p ∈ P, g (Λ.piecewise p' p) = 0) →
      P.card ≤ KhovanskiiBound.tw (c + 1) S

def RelationLowering : Prop :=
  ∀ (c : ℕ) (K : KhovanskiiBound.Cls c) (ι : Type) [Fintype ι] [DecidableEq ι] (S e : ℕ) (L : List (KhovanskiiBound.Fn ι)) (g : KhovanskiiBound.Fn ι)
    (Λ J : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), Dat K S L g Λ T P → S ≤ e → e ≤ 2 ^ (2 * S) → J ⊆ Λ →
    (∀ j ∈ Λ, j ∉ J → KhovanskiiBound.RelOn ((2 * e) ^ S) (insert j J) P) → P.Nonempty →
      ∃ P', KhovanskiiBound.Part (KhovanskiiBound.tw (Λ.card + c + 8) S * T ^ (8 * (S : ℝ) ^ 2 / e)) P P' ∧
        (KhovanskiiBound.RelOn ((2 * e) ^ S) J P' ∨ ∃ p' ∈ P', ∀ p ∈ P', g (Λ.piecewise p' p) = 0)

def EffectivePointCount : Prop :=
  ∀ (c : ℕ) (K : KhovanskiiBound.Cls c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (KhovanskiiBound.Fn ι)) (g : KhovanskiiBound.Fn ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), Dat K S L g Λ T P →
      (P.card : ℝ) ≤ KhovanskiiBound.tw (Λ.card + c + 11) S * T ^ (1 / (S : ℝ))

def nu (n h δ : ℕ) : ℕ := exponentialTower (4 * n + 19) (8 * δ + h + 6 * n + 16)
def PW : Prop := ∀ n h : ℕ, 1 ≤ h → PWn (nu n h) h n

def AccumulationSpecialization : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ ℂ) (Gs : Finset (MvPolynomial (Fin n) K)) (T Cm : Finset (Fin n)) (a : Fin n → Fin n)
    (p : Fin n → ℂ), Countable K → (∀ i, 0 < (p i).im) → (∀ i ∈ Cm, a i = i) → (∀ i, i ∉ Cm → a i ∈ T) →
    Acc (mapPolysToComplex Gs) a Cm p → ∃ (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), K ≤ k ∧
      Pos k x J T1 I ∧ T1.card + ((J \ Cm).image a).card ≤ I.card + T.card ∧ (∀ G ∈ Gs, aeval x G = 0) ∧
      ∀ G : MvPolynomial (Fin n) K, aeval x G = 0 → aeval (ZilberPinkModular.modularJTuple p) G = 0

structure Hyp (A B : ℕ) (ν : ℕ → ℕ) (n : ℕ) : Prop where
  one : 1 ≤ A
  abc : IsogenyEstimate.AbcPoly A B
  mono : Monotone ν
  le : ∀ x, x ≤ ν x
  pw : PWn ν (4 * kap B) n

def EffectiveThreshold (ν : ℕ → ℕ) (A B D n δ : ℕ) : ℕ := (4 * A * D * ν (δ ^ ex n ^ (n + 1))) ^ (2 * kap B)
def ModularRelationCondition {n : ℕ} (X : ℕ) (x : Fin n → ℂ) : Prop := ∃ i k, ∃ N ≤ X, ZilberPinkModularCurves.Rel N x i k

def K2 : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D r : ℕ) (K : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (Gs : Finset (MvPolynomial (Fin n) K)),
    Hyp A B ν n → IsFiniteOverRationalFunctions D K → 2 ≤ δ → (∀ i, IsAlgebraic K (x i)) → PointSpecialDimLe x r → r < n →
    (∀ G ∈ Gs, G.totalDegree ≤ δ ∧ aeval x G = 0) → ModularRelationCondition ((4 * A * D * ν δ) ^ (2 * kap B)) x ∨
      ∃ (σ : ℂ →ₐ[K] ℂ) (T Cm : Finset (Fin n)) (a : Fin n → Fin n) (p : Fin n → ℂ), T.card ≤ r ∧ Shape T Cm a x ∧
        (∀ i, 0 < (p i).im) ∧ Acc (mapPolysToComplex Gs) a Cm p ∧ ZilberPinkModular.modularJTuple p = fun i => σ (x i)

def Core (al : Prop) : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D r v : ℕ) (K : IntermediateField ℚ ℂ) (x : Fin n → ℂ), Hyp A B ν n → IsFiniteOverRationalFunctions D K → 2 ≤ δ →
    (al → ∀ i, IsAlgebraic K (x i)) → AuxVectorCondition K δ v x → PointSpecialDimLe x r → r + v < n + td K x → ModularRelationCondition (EffectiveThreshold ν A B D n δ) x

def O1 : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D : ℕ) (K : IntermediateField ℚ ℂ) (p q : Ideal (MvPolynomial (Fin n) ℂ)), Hyp A B ν n →
    IsFiniteOverRationalFunctions D K → 2 ≤ δ → p.IsPrime → q.IsPrime → p ≤ q → DegSt K δ p → defect q < defect p →
      ∃ i k, ∃ N ≤ EffectiveThreshold ν A B D n δ, (∀ y ∈ ComplexZeroSet q, ModRel N (y i) (y k)) ∧ ¬ ∀ y ∈ ComplexZeroSet p, ModRel N (y i) (y k)

def IsNonzeroPolynomialOn {k ι : Type} [Field k] (K : Set k) (δ : ℕ) (S : Finset ι) (G : MvPolynomial ι k) : Prop :=
  G ≠ 0 ∧ G.totalDegree ≤ δ ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ K

def LeadingCoeffNode : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] [DecidableEq ι] (n δ : ℕ) (K : Subfield k) (I : Finset ι) (G : ι → MvPolynomial ι k),
    Fintype.card ι ≤ n → n ≤ δ → 2 ≤ δ → (∀ j, j ∉ I → IsNonzeroPolynomialOn K δ (insert j I) (G j)) →
    ∃ (R : ι → MvPolynomial ι k) (Qs : Finset (Ideal (MvPolynomial ι k))), Qs.card ≤ δ ^ n ∧
      (∀ j, IsNonzeroPolynomialOn K δ I (R j) ∧ (j ∉ I → ∀ x, eval x (R j) ≠ 0 → {u | eval (Function.update x j u) (G j) = 0}.Finite)) ∧
      (∀ q' ∈ Qs, q'.IsPrime ∧ (∀ j, j ∉ I → G j ∈ q') ∧ (∀ F ∈ q', F.vars ⊆ I → F = 0) ∧ ∀ e F, δ ≤ e →
        IsNonzeroPolynomialOn K e Finset.univ F → F ∉ q' → ∃ R' ∈ q' ⊔ Ideal.span {F}, IsNonzeroPolynomialOn K (e ^ (2 * n + 4)) I R') ∧
      ∀ q : Ideal (MvPolynomial ι k), q.IsPrime → (∀ j, j ∉ I → G j ∈ q) → (∃ j, R j ∈ q) ∨ ∃ q' ∈ Qs, q' ≤ q

def EffectiveTreeProperty : Prop :=
  ∀ (n δ : ℕ) (K : IntermediateField ℚ ℂ) (f : ℕ → ℕ) (𝒬 : Set (Ideal (MvPolynomial (Fin n) ℂ))), n ≤ δ → 2 ≤ δ →
    Monotone f → (∀ x, x ≤ f x) → (∀ q ∈ 𝒬, q.IsPrime) →
    (∀ e q', δ ≤ e → q'.IsPrime → DegSt K e q' → ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f e ∧
      (∀ F ∈ Fs, IsNonzeroPolynomialOn (K : Set ℂ) (f e) Finset.univ F ∧ F ∉ q') ∧ ∀ q ∈ 𝒬, q' < q → ∃ F ∈ Fs, F ∈ q) →
    𝒬.Finite ∧ 𝒬.ncard ≤ ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] δ) ^ (n + 1) ^ 2 ∧
      ∀ q ∈ 𝒬, DegSt K ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] δ) q

def PrimeComplexityBound : Prop :=
  ∀ (A B n e D : ℕ) (K : IntermediateField ℚ ℂ) (q : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ A → IsogenyEstimate.AbcPoly A B → IsFiniteOverRationalFunctions D K →
    1 ≤ e → q.IsPrime → DegSt K e q → (∀ i c, IsCMValue c → (∀ x ∈ ComplexZeroSet q, x i = c) → IsCMValueDiscriminantLe ((2 * A * D * e) ^ kap B : ℕ) c) ∧
      ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ ComplexZeroSet q, ¬ IsCMValue (x i)) → (∀ x ∈ ComplexZeroSet q, ModRel N (x i) (x k)) →
        N ≤ (2 * A * D * e) ^ kap B

def nxt (ν : ℕ → ℕ) (A B D n δ : ℕ) : ℕ := (4 * A * D * ν (δ ^ ex n ^ (n + 1))) ^ (kap B * 2 ^ (n + 10))

def EffectiveOptimalityProperty : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D : ℕ) (K : IntermediateField ℚ ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)), Hyp A B ν n →
    IsFiniteOverRationalFunctions D K → n ≤ δ → 2 ≤ δ → CutBy K δ p → OptimalModularSubvarietiesBounded K ((nxt ν A B D n)^[n + 2] δ) p

structure Leaves : Prop where
  rel : RelationStatement₂
  lift : LiftingStatement₂
  deformationProperty₂ : RelationStatement₂ → LiftingStatement₂ → DeformationProperty
  jet : TangentVectorIsDerivationValue
  emb : TangentVectorIsDerivationValue → TangentPointEmbedsInComplex
  dfd : TangentVectorIsDerivationValue → DeformationProperty → DifferentialDeformationProperty
  tay : TaylorExpansionProperty
  rat : TaylorExpansionProperty → RationalStatement
  log : TangentPointEmbedsInComplex → EffectiveModularPolynomials → ModularLogarithms
  phi : EffectiveModularPolynomials
  wz : DifferentialDeformationProperty → RationalStatement → ModularLogarithms → EffectiveModularPolynomials → ZilberPinkAuxStatement
  geo : ZilberPinkAuxStatement → EffectiveModularPolynomials → WeaklyOptimalDegreeBound
  fork : RelationStatement₂ → LiftingStatement₂ → LeadingCoeffNode
  cst : KhovanskiiBound.PfaffianCalculusFacts → KhovanskiiBound.RegularCriticalPointLimit → UniformDatum
  low : KhovanskiiBound.PfaffianCalculusFacts → KhovanskiiBound.BombieriPilaHypersurface → LeadingCoeffNode → RelationLowering
  cnt : KhovanskiiBound.PfaffianCalculusFacts → UniformDatum → RelationLowering → EffectivePointCount
  pw : KhovanskiiBound.PfaffianCalculusFacts → ModularCurvesEffective.K.J5 → EffectivePointCount → PW
  fin : EffectiveFiniteness
  acc : TangentPointEmbedsInComplex → RationalStatement → EffectiveModularPolynomials → EffectiveFiniteness → AccumulationSpecialization
  k2 : MatrixEntryBound → LargeGaloisOrbitBound → K2
  k4 : K2 → AccumulationSpecialization → ZilberPinkAuxStatement → EffectiveModularPolynomials → Core True
  k1 : Core True → Core False
  o1 : Core False → O1
  tree : LeadingCoeffNode → EffectiveTreeProperty
  primeComplexityBound₂ : LargeGaloisOrbitBound → PrimeComplexityBound
  top : EffectiveTreeProperty → O1 → EffectiveModularPolynomials → PrimeComplexityBound → EffectiveOptimalityProperty
  num : PW → EffectiveOptimalityProperty → OptimalSubvarietyBoundOfAbc

theorem pilaWilkie_and_optimalSubvarietyBound_of (l : Leaves) : WeaklyOptimalDegreeBound ∧ (KhovanskiiBound.PfaffianCalculusFacts → KhovanskiiBound.RegularCriticalPointLimit → KhovanskiiBound.BombieriPilaHypersurface → ModularCurvesEffective.K.J5 → MatrixEntryBound → LargeGaloisOrbitBound → PW ∧ OptimalSubvarietyBoundOfAbc) :=
  have e := l.emb l.jet
  have r := l.rat l.tay
  have w := l.wz (l.dfd l.jet (l.deformationProperty₂ l.rel l.lift)) r (l.log e l.phi) l.phi
  have f := l.fork l.rel l.lift
  ⟨l.geo w l.phi, fun al rg hy jc h7 lo =>
    have p := l.pw al jc (l.cnt al (l.cst al rg) (l.low al hy f))
    ⟨p, l.num p (l.top (l.tree f) (l.o1 (l.k1 (l.k4 (l.k2 h7 lo) (l.acc e r l.phi l.fin) w l.phi))) l.phi (l.primeComplexityBound₂ lo))⟩⟩

end

end ModularEffective
