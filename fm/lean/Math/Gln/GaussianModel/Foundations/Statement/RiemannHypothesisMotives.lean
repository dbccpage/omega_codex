import Gln.GaussianModel.Foundations.Statement.Representations
import Gln.GaussianModel.Foundations.Zeros.Statement

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open NumberField IsDedekindDomain Filter Matrix ComplexConjugate Asymptotics
open Motives (IsFrobenius InInertia)
open Statement (factorAt factorAtInfinity)
open scoped ContDiff

def angles {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : Multiset ℂ := A.charpoly.roots.map fun z => z / ‖z‖

def zerosAt (F : ℂ → ℂ) (γ : ℝ) : ℕ := analyticOrderNatAt F (1 / 2 + γ * .I)

def ZeroCountNearHeightLE (F : ℂ → ℂ) (t B : ℝ) : Prop := ∀ s : Finset ℝ, (∀ γ ∈ s, |γ - t| ≤ 1) → ∑ γ ∈ s, (zerosAt F γ : ℝ) ≤ B

section
variable {k : Type*} [Field k] [NumberField k] (good : Set (HeightOneSpectrum (𝓞 k))) (α : HeightOneSpectrum (𝓞 k) → Multiset ℂ)

def eulerFactor (𝔭 : HeightOneSpectrum (𝓞 k)) (s : ℂ) : ℂ := ((α 𝔭).map fun z => 1 - z * (normOf 𝔭 : ℂ) ^ (-s)).prod⁻¹

def factorsOver (p : ℕ) (s : ℂ) : ℂ := ∏ᶠ 𝔭 ∈ {𝔭 ∈ good | (p : 𝓞 k) ∈ 𝔭.asIdeal}, eulerFactor α 𝔭 s

structure IsLFunction (d r : ℕ) (F : ℂ → ℂ) : Prop where
  hasProd (s : ℂ) : 1 < s.re → HasProd (fun 𝔭 : good => eulerFactor α 𝔭 s) (F s / (s - 1) ^ r)
  holomorphic : DifferentiableOn ℂ F {s | 0 < s.re}
  riemann (s : ℂ) : 0 < s.re → F s = 0 → s.re = 1 / 2
  count : ∃ C, ∀ t, ZeroCountNearHeightLE F t (C * Real.log (2 + |t|))
  completed : ∃ (a : ℝ → ℂ) (N : ℕ) (Q : ℝ) (ε : ℂ) (Λ : ℂ → ℂ), Measurable a ∧ (∀ ξ, ‖a ξ‖ ≤ Module.finrank ℚ k * d) ∧ 0 < Q ∧ ‖ε‖ = 1 ∧
    (∀ s : ℂ, 0 < s.re → (∀ p ≥ N, p.Prime → factorAt a p s = factorsOver good α p s) ∧
      Λ s = s ^ r * Q ^ s * factorAtInfinity a s * (∏ p ∈ N.primesBelow, factorAt a p s / factorsOver good α p s) * F s) ∧
    Differentiable ℂ Λ ∧ (∀ δ > (0 : ℝ), ∃ C : ℝ, ∀ s, ‖Λ s‖ ≤ C * Real.exp (‖s‖ ^ (1 + δ))) ∧ ∀ s, Λ s = ε * conj (Λ (1 - conj s))

end

section
variable {G : Type} [Group G]

def Splits (f : G → ℂ) (s : Multiset (G → ℂ)) : Prop :=
  s.sum = f ∧ ∀ ψ ∈ s, ∃ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ), IsIrreducible ρ ∧ ψ = fun g => (ρ g).trace

open Classical in
def occurrences (f : G → ℂ) (X : Set (G → ℂ)) : ℕ := (epsilon (Splits f)).countP (· ∈ X)

end

variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime]

def frobAt (𝔭 : HeightOneSpectrum (𝓞 k)) : k.fixingSubgroup := Classical.epsilon (IsFrobAt 𝔭)

structure Choices : Prop where
  splits (G : Type) [Group G] (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ) : ∃! s, Splits (fun g => (ρ g).trace) s
  frobenius (k : IntermediateField ℚ Qbar) [NumberField k] (𝔭 : HeightOneSpectrum (𝓞 k)) : IsFrobAt 𝔭 (frobAt 𝔭)
  good (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : System k ℓ) : (∀ᶠ 𝔭 in cofinite, S.GoodAt 𝔭) ∧
    ∀ 𝔭 σ, S.GoodAt 𝔭 → IsFrobAt 𝔭 σ → IsConj (S.ρ σ) (S.ρ (frobAt 𝔭)) ∧ ∀ ι (U : Motive S ι), IsConj (U.ρ σ) (U.ρ (frobAt 𝔭))

open Classical in
def RiemannForMotives : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : System k ℓ) (ι) (U : Motive S ι),
  ∃ F, IsLFunction {𝔭 | S.GoodAt 𝔭} (fun 𝔭 => angles (U.ρ (frobAt 𝔭))) U.d (if U.IsPower then 1 else 0) F

def poles (S : System k ℓ) (ι : ℚ_[ℓ] →+* ℂ) : ℕ :=
  occurrences (fun σ => ι (S.ρ σ).trace) (Set.range fun (j : ℤ) (σ : k.fixingSubgroup) => cyclo ι σ ^ j)

def RiemannForSystems : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (S : System k ℓ) (ι : ℚ_[ℓ] →+* ℂ),
  ∃ F, IsLFunction {𝔭 | S.GoodAt 𝔭} (fun 𝔭 => angles ((S.ρ (frobAt 𝔭)).map ι)) S.r (poles S ι) F

section
variable {r : ℕ} (ρ : GalQ →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ])

structure HasExponent (θ : ℝ) : Prop where
  nonneg : 0 ≤ θ
  unramified : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, InInertia p σ → ρ σ = 1
  small : ∃ C : ℝ, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsFrobenius p σ → ∃ a : ℤ, (ρ σ).trace = a ∧ |(a : ℝ)| ≤ C * (p : ℝ) ^ θ

def IsGoodPrime (p : ℕ) : Prop := p.Prime ∧ p ≠ ℓ ∧ ∀ σ, InInertia p σ → ρ σ = 1

end

open Classical in
def SquareRootCancellation : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : GalQ →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]) (θ : ℝ) (ι : ℚ_[ℓ] →+* ℂ),
  HasExponent ρ θ → ∃ a : ℕ → ℤ, (∀ p σ, IsGoodPrime ρ p → IsFrobenius p σ → (ρ σ).trace = a p) ∧
    let m := occurrences (fun σ => ι (ρ σ).trace) {cyclo ι ^ ⌊θ⌋₊}
    (fun x : ℝ => (∑ p ∈ .Iic ⌊x⌋₊ with IsGoodPrime ρ p, a p * Real.log p) - m * x ^ (⌊θ⌋₊ + 1) / (⌊θ⌋₊ + 1))
      =O[atTop] fun x => x ^ (θ + 1 / 2) * Real.log x ^ 2

def tensorTrace {r : ℕ} (P : MvPolynomial ℤ ℚ) (ρ : GalQ → Matrix (Fin r) (Fin r) ℚ_[ℓ]) (σ : GalQ) : ℚ_[ℓ] :=
  P.aeval fun j : ℤ => (ρ (σ ^ j)).trace

structure SameTensors {ℓ' r r' : ℕ} [Fact ℓ'.Prime] (ρ : GalQ → Matrix (Fin r) (Fin r) ℚ_[ℓ]) (ρ' : GalQ → Matrix (Fin r') (Fin r') ℚ_[ℓ'])
    (ι : ℚ_[ℓ] →+* ℂ) (ι' : ℚ_[ℓ'] →+* ℂ) : Prop where
  powers (a b : ℕ) (j : ℤ) : occurrences (fun σ => ι ((ρ σ).trace ^ a * (ρ σ⁻¹).trace ^ b)) {cyclo ι ^ j} =
    occurrences (fun σ => ι' ((ρ' σ).trace ^ a * (ρ' σ⁻¹).trace ^ b)) {cyclo ι' ^ j}
  tensors {n n' : ℕ} (W : GalQ →* Matrix (Fin n) (Fin n) ℚ_[ℓ]) (W' : GalQ →* Matrix (Fin n') (Fin n') ℚ_[ℓ']) (P) (j : ℤ) :
    (∀ σ, (W σ).trace = tensorTrace P ρ σ) → (∀ σ, (W' σ).trace = tensorTrace P ρ' σ) →
      occurrences (fun σ => ι (W σ).trace) {cyclo ι ^ j} = occurrences (fun σ => ι' (W' σ).trace) {cyclo ι' ^ j}
  irreducible : (IsIrreducible fun σ => (ρ σ).map ι) → IsIrreducible fun σ => (ρ' σ).map ι'

def IndependenceOfEll : Prop := ∀ (ℓ ℓ' r r' : ℕ) [Fact ℓ.Prime] [Fact ℓ'.Prime] (ρ : GalQ →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ])
    (ρ' : GalQ →ₜ* Matrix (Fin r') (Fin r') ℚ_[ℓ']) (θ θ' : ℝ), HasExponent ρ θ → HasExponent ρ' θ' →
  (∀ᶠ p : ℕ in atTop, p.Prime → ∀ σ, IsFrobenius p σ → ∃ a : ℤ, (ρ σ).trace = a ∧ (ρ' σ).trace = a) → ∀ ι ι', SameTensors ρ ρ' ι ι'

def cosine (η : ℝ → ℝ) (γ : ℝ) : ℝ := ∫ ξ, η ξ * Real.cos (γ * ξ)

structure IsWindow (η : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  compact : HasCompactSupport η
  even (ξ) : η (-ξ) = η ξ
  nonneg (ξ) : 0 ≤ η ξ
  cosine_nonneg (γ) : 0 ≤ cosine η γ
  one_le {γ} : |γ| ≤ 1 → 1 ≤ cosine η γ

def lowZeros (η : ℝ → ℝ) (n : ℕ) (F : ℂ → ℂ) (t : ℝ) : ℝ := (∑' γ, zerosAt F γ * cosine η (γ - t)) / n

def ConductorOfProduct : Prop := ∀ η, IsWindow η → ∃ C : ℝ, ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ ℓ' : ℕ) [Fact ℓ.Prime] [Fact ℓ'.Prime]
    (S : System k ℓ) (S' : System k ℓ') (ι ι') (U : Motive S ι) (U' : Motive S' ι') (r r' F F'),
  IsLFunction {𝔭 | S.GoodAt 𝔭} (fun 𝔭 => angles (U.ρ (frobAt 𝔭))) U.d r F →
  IsLFunction {𝔭 | S'.GoodAt 𝔭} (fun 𝔭 => angles (U'.ρ (frobAt 𝔭))) U'.d r' F' → ∃ r'' F'',
    IsLFunction {𝔭 | S.GoodAt 𝔭 ∧ S'.GoodAt 𝔭} (fun 𝔭 => angles (kronecker (U.ρ (frobAt 𝔭)) (U'.ρ (frobAt 𝔭)))) (U.d * U'.d) r'' F'' ∧
    (∀ f ∈ [F, F', F''], ∀ t, Summable fun γ => zerosAt f γ * cosine η (γ - t)) ∧
    let n := Module.finrank ℚ k
    (∀ t t', lowZeros η (n * (U.d * U'.d)) F'' (t + t') ≤ 2 * lowZeros η (n * U.d) F t + 2 * lowZeros η (n * U'.d) F' t' + C) ∧
    ∀ t, ZeroCountNearHeightLE F'' t (n * (U.d * U'.d) * (4 * lowZeros η (n * U.d) F 0 + 4 * lowZeros η (n * U'.d) F' 0 + C * Real.log (2 + |t|)))

variable {G : Type} [Group G] [TopologicalSpace G]

variable (G) in
structure Lift where
  galois : G →ₜ* GalQ
  surjective : Function.Surjective galois
  frob : ℕ → G
  isFrobenius {p : ℕ} : p.Prime → ∃ σ, IsFrobenius p σ ∧ σ⁻¹ * galois (frob p) ∈ Motives.inertia p

namespace Lift
variable (𝒢 : Lift G)

variable (k) in
abbrev above : Subgroup G := k.fixingSubgroup.comap 𝒢.galois.toMonoidHom

def Matches {d n : ℕ} (ρ : k.fixingSubgroup → Matrix (Fin d) (Fin d) ℂ) (π : 𝒢.above k →ₜ* unitaryGroup (Fin n) ℂ) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ (j : ℕ) (g : 𝒢.above k), IsConj (𝒢.frob p ^ j) g.1 → (π g).1.charpoly.roots = angles (ρ ⟨𝒢.galois g, g.2⟩)

variable (k) in
structure Describes (ι : ℚ_[ℓ] →+* ℂ) (π : ∀ {S : System k ℓ} (U : Motive S ι), 𝒢.above k →ₜ* unitaryGroup (Fin U.d) ℂ) : Prop where
  frobenius {S : System k ℓ} (U : Motive S ι) : 𝒢.Matches U.ρ (π U)
  irreducible {S : System k ℓ} (U : Motive S ι) : IsIrreducible fun g => (π U g).1
  injective {S S' : System k ℓ} (U : Motive S ι) (U' : Motive S' ι) : (∀ g, (π U g).1.trace = (π U' g).1.trace) ↔ U.IsTwist U'
  surjective {n : ℕ} (ρ : 𝒢.above k →ₜ* Matrix (Fin n) (Fin n) ℂ) : IsIrreducible ρ →
    ∃ (S : System k ℓ) (U : Motive S ι), ∀ g, (ρ g).trace = (π U g).1.trace
  product {S S' : System k ℓ} (U : Motive S ι) (U' : Motive S' ι) : ∃ (S'' : System k ℓ) (n : ℕ) (V : Fin n → Motive S'' ι),
    (∀ σ, (U.ρ σ).trace * (U'.ρ σ).trace = ∑ i, ((V i).ρ σ).trace) ∧ ∀ g, (π U g).1.trace * (π U' g).1.trace = ∑ i, (π (V i) g).1.trace
  dual {S : System k ℓ} (U : Motive S ι) : ∃ (S' : System k ℓ) (V : Motive S' ι) (j : ℤ),
    (∀ σ, (V.ρ σ).trace = cyclo ι σ ^ j * (U.ρ σ⁻¹).trace) ∧ ∀ g, (π V g).1.trace = (π U g⁻¹).1.trace

structure IsOneGroup (ι : ℚ_[ℓ] →+* ℂ) : Prop where
  dense (N : ℕ) : Dense {g | ∃ p ≥ N, p.Prime ∧ IsConj (𝒢.frob p) g}
  components : {g | 𝒢.galois g = 1} = connectedComponent 1
  describes (k : IntermediateField ℚ Qbar) [NumberField k] : ∃ π, 𝒢.Describes k ι @π

end Lift

def OneGroup : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ),
  ∃ (G : Type) (_ : Group G) (_ : MetricSpace G) (𝒢 : Lift G), IsTopologicalGroup G ∧ CompactSpace G ∧ 𝒢.IsOneGroup ι

structure Theorems : Prop where
  choices : Choices
  motives : RiemannForMotives
  systems : RiemannForSystems
  cancellation : SquareRootCancellation
  independence : IndependenceOfEll
  conductor : ConductorOfProduct
  oneGroup : OneGroup

end GaussianFoundations.SlidingFunctions.Consequences
