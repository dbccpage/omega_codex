import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open NumberField IsDedekindDomain Polynomial Filter Topology Matrix Asymptotics
open scoped ComplexConjugate Classical

section
variable (K : Type) [Field K] [NumberField K]

abbrev Gal := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K

abbrev Place := HeightOneSpectrum (𝓞 K)

variable {K}

def norm (v : Place K) : ℕ := v.asIdeal.absNorm

def IsPrimeOver (𝔓 : Ideal (𝓞 (AlgebraicClosure K))) (v : Place K) : Prop := 𝔓.IsPrime ∧ 𝔓.LiesOver v.asIdeal

def InInertiaOf (𝔓 : Ideal (𝓞 (AlgebraicClosure K))) (σ : Gal K) : Prop := ∀ x, σ • x - x ∈ 𝔓

def IsFrobeniusOf (𝔓 : Ideal (𝓞 (AlgebraicClosure K))) (v : Place K) (σ : Gal K) : Prop := ∀ x, σ • x - x ^ norm v ∈ 𝔓

def IsFrobenius (v : Place K) (σ : Gal K) : Prop := ∃ 𝔓, IsPrimeOver 𝔓 v ∧ IsFrobeniusOf 𝔓 v σ

def DensityOne (s : Set (Place K)) : Prop :=
  Tendsto (fun x : ℕ => ({v ∈ s | norm v ≤ x}.ncard / {v : Place K | norm v ≤ x}.ncard : ℝ)) atTop (𝓝 1)

def LiesOver (v : Place K) (p : ℕ) : Prop := (p : 𝓞 K) ∈ v.asIdeal

end

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]

def IsUnramifiedAt {n : ℕ} (r : Gal K → GL (Fin n) (PadicAlgCl ℓ)) (v : Place K) : Prop :=
  ∀ 𝔓, IsPrimeOver 𝔓 v → ∀ σ, InInertiaOf 𝔓 σ → r σ = 1

variable (K ℓ) in
structure Rep (n : ℕ) where
  toHom : Gal K →ₜ* GL (Fin n) (PadicAlgCl ℓ)
  unramified : ∀ᶠ v in cofinite, IsUnramifiedAt toHom v

namespace Rep
variable {n d : ℕ}

def mat (ρ : Rep K ℓ n) (σ : Gal K) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ) := (ρ.toHom σ).1

def IsStable (ρ : Rep K ℓ n) (V : Submodule (PadicAlgCl ℓ) (Fin n → PadicAlgCl ℓ)) : Prop := ∀ σ, ∀ x ∈ V, ρ.mat σ *ᵥ x ∈ V

def IsIrreducible (ρ : Rep K ℓ n) : Prop := 0 < n ∧ ∀ V, ρ.IsStable V → V = ⊥ ∨ V = ⊤

structure IsQuotientMap (ρ : Rep K ℓ n) (V : Submodule (PadicAlgCl ℓ) (Fin n → PadicAlgCl ℓ)) (U : Rep K ℓ d)
    (π : (Fin n → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] (Fin d → PadicAlgCl ℓ)) : Prop where
  stable : ρ.IsStable V
  onto : V.map π = ⊤
  comm : ∀ σ, ∀ x ∈ V, π (ρ.mat σ *ᵥ x) = U.mat σ *ᵥ π x

def IsConstituent (U : Rep K ℓ d) (ρ : Rep K ℓ n) : Prop := U.IsIrreducible ∧ ∃ V π, ρ.IsQuotientMap V U π

structure Series (ρ : Rep K ℓ n) where
  r : ℕ
  V : Fin (r + 1) → Submodule (PadicAlgCl ℓ) (Fin n → PadicAlgCl ℓ)
  first : V 0 = ⊥
  last : V (Fin.last r) = ⊤
  dim : Fin r → ℕ
  factor : ∀ i, Rep K ℓ (dim i)
  irreducible : ∀ i, (factor i).IsIrreducible
  quotient : ∀ i, ∃ π, ρ.IsQuotientMap (V i.succ) (factor i) π ∧ V i.succ ⊓ LinearMap.ker π = V i.castSucc

def IsIso {d' : ℕ} (U : Rep K ℓ d) (U' : Rep K ℓ d') : Prop :=
  ∃ e : (Fin d → PadicAlgCl ℓ) ≃ₗ[PadicAlgCl ℓ] (Fin d' → PadicAlgCl ℓ), ∀ σ x, e (U.mat σ *ᵥ x) = U'.mat σ *ᵥ e x

def IsDirectSum (ρ : Rep K ℓ n) {I : Type} {m : I → ℕ} (U : ∀ i, Rep K ℓ (m i)) : Prop :=
  ∃ e : (Σ i, Fin (m i)) ≃ Fin n, ∀ σ, ρ.mat σ = reindex e e (blockDiagonal' fun i => (U i).mat σ)

end Rep

def cyclotomic (ℓ : ℕ) [Fact ℓ.Prime] (σ : Gal K) : PadicAlgCl ℓ :=
  algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter (AlgebraicClosure K) ℓ σ.toRingEquiv).1

namespace Rep
variable {n d : ℕ}

def Series.count {ρ : Rep K ℓ n} (c : ρ.Series) (k : ℕ) : ℕ := Nat.card {i // ∀ σ, (c.factor i).mat σ = cyclotomic ℓ σ ^ k • 1}

def HasExponent (ρ : Rep K ℓ n) (θ : ℝ) : Prop :=
  ∃ C : ℝ, DensityOne {v | ∀ σ, IsFrobenius v σ → ∃ a : ℤ, (ρ.mat σ).trace = a ∧ |(a : ℝ)| ≤ C * (norm v : ℝ) ^ θ}

def IsIntegral (ρ : Rep K ℓ n) : Prop := ∃ θ, ρ.HasExponent θ

def IsGood (ρ : Rep K ℓ n) (v : Place K) : Prop :=
  ∃ p : ℕ, p.Prime ∧ LiesOver v p ∧ p ≠ ℓ ∧ ¬ (p : ℤ) ∣ discr K ∧ ∀ v', LiesOver v' p → IsUnramifiedAt ρ.toHom v'

end Rep

def IsWeilInteger (q w : ℕ) (z : PadicAlgCl ℓ) : Prop :=
  _root_.IsIntegral ℤ z ∧ ∀ z' ∈ (minpoly ℚ z).aroots ℂ, ‖z'‖ = (q : ℝ) ^ ((w : ℝ) / 2)

namespace Rep
variable {n d : ℕ}

def HasWeight (ρ : Rep K ℓ n) (U : Rep K ℓ d) (w : ℕ) : Prop :=
  ∀ v σ, ρ.IsGood v → IsFrobenius v σ → ∀ z ∈ (U.mat σ).charpoly.roots, IsWeilInteger (norm v) w z

def IsPiece (U : Rep K ℓ d) (ρ : Rep K ℓ n) (w : ℕ) : Prop :=
  ∀ (e : ℕ) (T : Rep K ℓ e), T.IsConstituent U → T.IsConstituent ρ ∧ ρ.HasWeight T w

def augmentation (ρ : Rep K ℓ n) (𝔓 : Ideal (𝓞 (AlgebraicClosure K))) : Submodule (PadicAlgCl ℓ) (Fin n → PadicAlgCl ℓ) :=
  .span _ {y | ∃ τ x, InInertiaOf 𝔓 τ ∧ y = ρ.mat τ *ᵥ x - x}

def IsLocalPolynomial (ρ : Rep K ℓ n) (v : Place K) (P : (PadicAlgCl ℓ)[X]) : Prop :=
  ∀ 𝔓 σ, IsPrimeOver 𝔓 v → IsFrobeniusOf 𝔓 v σ → ∃ f : Module.End (PadicAlgCl ℓ) ((Fin n → PadicAlgCl ℓ) ⧸ ρ.augmentation 𝔓),
    (∀ x, f ((ρ.augmentation 𝔓).mkQ x) = (ρ.augmentation 𝔓).mkQ (ρ.mat σ *ᵥ x)) ∧ f.charpoly = P

def localPolynomial (ρ : Rep K ℓ n) (v : Place K) : (PadicAlgCl ℓ)[X] := Classical.epsilon (ρ.IsLocalPolynomial v)

def eulerFactor (ρ : Rep K ℓ n) (ι : PadicAlgCl ℓ →+* ℂ) (v : Place K) (s : ℂ) : ℂ :=
  (((ρ.localPolynomial v).map ι).roots.map fun z => 1 - z * (norm v : ℂ) ^ (-s)).prod⁻¹

def HasEulerProduct (ρ : Rep K ℓ n) (ι : PadicAlgCl ℓ →+* ℂ) (S : Set (Place K)) (s L : ℂ) : Prop :=
  HasProd (fun v : (Sᶜ : Set (Place K)) => ρ.eulerFactor ι v s) L

structure IsOmitted (ρ : Rep K ℓ n) (U : Rep K ℓ d) (S : Set (Place K)) : Prop where
  finite : S.Finite
  good : ∀ v ∉ S, ρ.IsGood v
  unramified : ∀ v ∉ S, IsUnramifiedAt U.toHom v

end Rep

structure Basics (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  embedding : Nonempty (PadicAlgCl ℓ →+* ℂ)
  frobenius (v : Place K) : ∃ σ, IsFrobenius v σ
  good {n} (ρ : Rep K ℓ n) : {v | ¬ ρ.IsGood v}.Finite
  series {n} (ρ : Rep K ℓ n) : Nonempty ρ.Series
  constituent {n d} (ρ : Rep K ℓ n) (c : ρ.Series) (U : Rep K ℓ d) : U.IsConstituent ρ ↔ ∃ i, U.IsIso (c.factor i)
  count {n} (ρ : Rep K ℓ n) (c c' : ρ.Series) (k) : c.count k = c'.count k
  directSum {I : Type} [Finite I] {m : I → ℕ} (U : ∀ i, Rep K ℓ (m i)) : ∃ (n : ℕ) (ρ : Rep K ℓ n), ρ.IsDirectSum U
  localPolynomial {n} (ρ : Rep K ℓ n) (v) : ∃! P, ρ.IsLocalPolynomial v P
  unramified {n} (ρ : Rep K ℓ n) (v σ) : IsUnramifiedAt ρ.toHom v → IsFrobenius v σ → ρ.localPolynomial v = (ρ.mat σ).charpoly
  cyclotomic (k : ℕ) : ∃ ρ : Rep K ℓ 1, (∀ σ, ρ.mat σ = cyclotomic ℓ σ ^ k • 1) ∧ ρ.HasExponent k

structure IsPure {n : ℕ} {ρ : Rep K ℓ n} (c : ρ.Series) (w : Fin c.r → ℕ) : Prop where
  integral (v) : ρ.IsGood v → ∃ P : ℤ[X], ∀ σ, IsFrobenius v σ → (ρ.mat σ).charpoly = P.map (Int.castRingHom _)
  weight (i) : ρ.HasWeight (c.factor i) (w i)
  part (j : ℕ) {d} (U : Rep K ℓ d) : U.IsDirectSum (fun i : {i // w i = j} => c.factor i) → U.IsPiece ρ j ∧ ∀ v, ρ.IsGood v →
    IsUnramifiedAt U.toHom v ∧ ∃ P : ℤ[X], ∀ σ, IsFrobenius v σ → (U.mat σ).charpoly = P.map (Int.castRingHom _)
  exponent : 0 < n → IsLeast {θ : ℝ | ρ.HasExponent θ} (((Finset.univ.sup w : ℕ) : ℝ) / 2)
  field : ∃ (E : Subfield (PadicAlgCl ℓ)) (_ : NumberField E) (P : Fin c.r → Place K → (𝓞 E)[X]), ∀ i,
    (∀ v σ, ρ.IsGood v → IsFrobenius v σ → ((c.factor i).mat σ).charpoly = (P i v).map (E.subtype.comp (algebraMap (𝓞 E) E))) ∧
    ∀ μ : E →+* PadicAlgCl ℓ, ∃ j, ∀ v σ, ρ.IsGood v → IsFrobenius v σ →
      ((c.factor j).mat σ).charpoly = (P i v).map (μ.comp (algebraMap (𝓞 E) E))

def Purity (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (n : ℕ) (ρ : Rep K ℓ n), ρ.IsIntegral → ∀ c : ρ.Series, ∃ w, IsPure c w

structure IsPartialLFunctionPoleCleared {d : ℕ} (U : Rep K ℓ d) (ι : PadicAlgCl ℓ →+* ℂ) (S : Set (Place K)) (W m : ℕ) (F : ℂ → ℂ) : Prop where
  hasProd (s : ℂ) : (W : ℝ) / 2 + 1 < s.re → U.HasEulerProduct ι S s (F s / (s - (W / 2 : ℕ) - 1) ^ m)
  holomorphic : DifferentiableOn ℂ F {s | (W : ℝ) / 2 < s.re}
  riemann (s : ℂ) : (W : ℝ) / 2 < s.re → F s = 0 → s.re = ((W : ℝ) + 1) / 2
  count : ∃ C : ℝ, ∀ (t : ℝ) (T : Finset ℝ), (∀ γ ∈ T, |γ - t| ≤ 1) →
    ∑ γ ∈ T, (analyticOrderNatAt F (((W : ℂ) + 1) / 2 + γ * .I) : ℝ) ≤ C * Real.log (2 + |t|)
  pole : Even W → F ((W / 2 : ℕ) + 1) ≠ 0

def HasMeromorphicLFunction {d : ℕ} (U : Rep K ℓ d) (ι : PadicAlgCl ℓ →+* ℂ) (S : Set (Place K)) (W : ℕ) : Prop :=
  ∃ L : ℂ → ℂ, MeromorphicOn L {s | (W : ℝ) / 2 < s.re} ∧ (∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → U.HasEulerProduct ι S s (L s)) ∧
    ∀ s : ℂ, (W : ℝ) / 2 < s.re → 0 < meromorphicOrderAt L s → s.re = ((W : ℝ) + 1) / 2

structure ObeysRiemann {n : ℕ} (ρ : Rep K ℓ n) (W m : ℕ) : Prop where
  partialL (S) : ρ.IsOmitted ρ S → ∃ F, ∀ ι, IsPartialLFunctionPoleCleared ρ ι S W m F
  primeSum : ∃ a : Place K → ℤ, (∀ v σ, ρ.IsGood v → IsFrobenius v σ → (ρ.mat σ).trace = a v) ∧
    (fun x : ℝ => (∑ᶠ v ∈ {v | ρ.IsGood v ∧ (norm v : ℝ) ≤ x}, a v * Real.log (norm v)) - m * x ^ (W / 2 + 1 : ℕ) / ((W / 2 : ℕ) + 1))
      =O[atTop] fun x => x ^ (((W : ℝ) + 1) / 2) * Real.log x ^ 2
  anySet (S : Set (Place K)) : S.Finite → (∀ v, LiesOver v ℓ → v ∈ S) → ∀ ι, HasMeromorphicLFunction ρ ι S W

def Riemann (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (n : ℕ) (ρ : Rep K ℓ n) (W : ℕ), IsLeast {θ : ℝ | ρ.HasExponent θ} ((W : ℝ) / 2) → ∀ c : ρ.Series, ObeysRiemann ρ W (c.count (W / 2))

def RiemannForPieces (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (n d : ℕ) (ρ : Rep K ℓ n) (U : Rep K ℓ d) (w : ℕ), ρ.IsIntegral → U.IsPiece ρ w → ∀ (c : U.Series) (ι),
    (Odd w → c.count (w / 2) = 0) ∧ (∀ S, ρ.IsOmitted U S → ∃ F, IsPartialLFunctionPoleCleared U ι S w (c.count (w / 2)) F) ∧
      ∀ S : Set (Place K), S.Finite → (∀ v, LiesOver v ℓ → v ∈ S) → HasMeromorphicLFunction U ι S w

structure FiniteProduct where
  num : Multiset (Nat.Primes × ℂ)
  den : Multiset (Nat.Primes × ℂ)

def FiniteProduct.eval (R : FiniteProduct) (s : ℂ) : ℂ :=
  (R.num.map fun e => 1 - e.2 * (e.1 : ℂ) ^ (-s)).prod / (R.den.map fun e => 1 - e.2 * (e.1 : ℂ) ^ (-s)).prod

structure CompletionData where
  a : ℕ
  b : ℕ
  H : Multiset ℕ
  Q : ℝ
  η : ℂ
  R : FiniteProduct

def CompletionData.gamma (D : CompletionData) (w : ℕ) (s : ℂ) : ℂ :=
  Complex.Gammaℝ (s - w / 2) ^ D.a * Complex.Gammaℝ (s - w / 2 + 1) ^ D.b * (D.H.map fun h : ℕ => Complex.Gammaℂ (s - h)).prod

def CompletionData.shifts (D : CompletionData) (w : ℕ) : Multiset ℂ :=
  Multiset.replicate D.a 0 + Multiset.replicate D.b 1 + D.H.bind fun h : ℕ => {(w : ℂ) / 2 - h, (w : ℂ) / 2 - h + 1}

structure IsCompletion {d : ℕ} (U : Rep K ℓ d) (ι : PadicAlgCl ℓ →+* ℂ) (S : Set (Place K)) (w m : ℕ) (D : CompletionData) (ξ : ℂ → ℂ) :
    Prop where
  odd : Odd w → D.a = 0 ∧ D.b = 0
  lt : ∀ h ∈ D.H, 2 * h < w
  degree : D.a + D.b + 2 * D.H.card = d * Module.finrank ℚ K
  Q_pos : 0 < D.Q
  norm_η : ‖D.η‖ = 1
  norm_R : ∀ e ∈ D.R.num + D.R.den, ‖e.2‖ ≤ (e.1 : ℝ) ^ ((w : ℝ) / 2)
  product (s : ℂ) : (w : ℝ) / 2 + 1 < s.re → ∃ L, U.HasEulerProduct ι S s L ∧
    ξ s = ((s - w / 2) * (s - w / 2 - 1)) ^ m * ((D.Q : ℂ) ^ s * D.gamma w s * D.R.eval s * L)
  entire : Differentiable ℂ ξ
  order : ∀ δ > (0 : ℝ), ∃ C : ℝ, ∀ s, ‖ξ s‖ ≤ C * Real.exp (‖s‖ ^ (1 + δ))
  equation (s : ℂ) : ξ s = D.η * conj (ξ (w + 1 - conj s))
  riemann (s : ℂ) : ξ s = 0 → s.re = ((w : ℝ) + 1) / 2

structure IsWeakCompletion {d : ℕ} (U : Rep K ℓ d) (ι : PadicAlgCl ℓ →+* ℂ) (S : Set (Place K)) (w : ℕ)
    (Q : ℝ) (μ : Multiset ℂ) (η : ℂ) (R : FiniteProduct) : Prop where
  Q_pos : 0 < Q
  re_shift : ∀ m ∈ μ, -1 / 2 < m.re
  norm_R : ∀ e ∈ R.num + R.den, ‖e.2‖ < (e.1 : ℝ) ^ (((w : ℝ) + 1) / 2)
  out : ∃ Λ : ℂ → ℂ, MeromorphicOn Λ Set.univ ∧
    (∀ s : ℂ, (w : ℝ) / 2 + 1 < s.re → ∃ L, U.HasEulerProduct ι S s L ∧
      Λ s = (Q : ℂ) ^ s * (μ.map fun m => Complex.Gammaℝ (s - w / 2 + m)).prod * R.eval s * L) ∧
    ∀ᶠ s in codiscrete ℂ, Λ s = η * conj (Λ (w + 1 - conj s))

structure IsUniqueCompletion {d : ℕ} (U : Rep K ℓ d) (ι : PadicAlgCl ℓ →+* ℂ) (S : Set (Place K)) (w m : ℕ) (D : CompletionData)
    (ξ : ℂ → ℂ) : Prop where
  completion : IsCompletion U ι S w m D ξ
  unique (D' ξ') : IsCompletion U ι S w m D' ξ' → D'.a = D.a ∧ D'.b = D.b ∧ D'.H = D.H ∧ D'.Q = D.Q ∧ D'.η = D.η ∧
    (∀ s : ℂ, (w : ℝ) / 2 < s.re → D'.R.eval s = D.R.eval s) ∧ ξ' = ξ
  unique_weak (Q μ η R) : IsWeakCompletion U ι S w Q μ η R → Q = D.Q ∧ μ = D.shifts w ∧ η = D.η ∧
    ∀ s : ℂ, ((w : ℝ) + 1) / 2 ≤ s.re → R.eval s = D.R.eval s
  sign : (∀ v ∉ S, ∃ P : ℤ[X], U.localPolynomial v = P.map (Int.castRingHom _)) →
    (D.η = 1 ∨ D.η = -1) ∧ ∀ s, ξ s = D.η * ξ (w + 1 - s)

def FunctionalEquation (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (n d : ℕ) (ρ : Rep K ℓ n) (U : Rep K ℓ d) (w : ℕ), ρ.IsIntegral → U.IsPiece ρ w → ∀ (c : U.Series) (ι S), ρ.IsOmitted U S →
    ∃ D ξ, IsUniqueCompletion U ι S w (c.count (w / 2)) D ξ

def MeromorphicContinuation (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (n : ℕ) (ρ : Rep K ℓ n) (θ : ℝ), ρ.HasExponent θ → ∀ (ι S), ρ.IsOmitted ρ S →
    ∃ L : ℂ → ℂ, MeromorphicOn L Set.univ ∧ ∀ s : ℂ, θ + 1 < s.re → ρ.HasEulerProduct ι S s (L s)

def Coefficients (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (m : (E →+* PadicAlgCl ℓ) → ℕ) (r : ∀ μ, Rep K ℓ (m μ)) (a : Place K → 𝓞 E) (θ C : ℝ),
    DensityOne {v | (∀ μ σ, IsFrobenius v σ → ((r μ).mat σ).trace = μ (a v)) ∧ ∀ τ : E →+* ℂ, ‖τ (a v)‖ ≤ C * (norm v : ℝ) ^ θ} →
    ∀ (n : ℕ) (ρ : Rep K ℓ n), ρ.IsDirectSum r → ρ.HasExponent θ ∧
      ∀ μ (d : ℕ) (U : Rep K ℓ d), U.IsConstituent (r μ) → U.IsConstituent ρ ∧ ∃ w, ρ.HasWeight U w ∧ U.IsPiece ρ w

structure Theorems (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  basics : Basics K ℓ
  purity : Purity K ℓ
  riemann : Riemann K ℓ
  riemannForPieces : RiemannForPieces K ℓ
  functionalEquation : FunctionalEquation K ℓ
  meromorphicContinuation : MeromorphicContinuation K ℓ
  coefficients : Coefficients K ℓ

def Main : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime], Theorems K ℓ

end MainClauses.IntegralRep
