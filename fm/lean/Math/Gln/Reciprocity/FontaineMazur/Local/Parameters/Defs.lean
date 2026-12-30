import Mathlib

noncomputable section

open NumberField Filter Topology
open scoped Pointwise Kronecker ComplexConjugate

namespace FontaineMazurTheory.Local.Parameters

variable {Ω : Type} [Field Ω] [CharZero Ω] {p : Nat.Primes}

variable (Ω p) in
structure PrimeAbove where
  ideal : Ideal (𝓞 Ω)
  isMaximal : ideal.IsMaximal
  mem : ((p : ℕ) : 𝓞 Ω) ∈ ideal

def PrimeAbove.group (𝔓 : PrimeAbove Ω p) : Subgroup Gal(Ω/ℚ) := MulAction.stabilizer Gal(Ω/ℚ) 𝔓.ideal

variable {𝔓 : PrimeAbove Ω p}

def HasDegree (j : ℕ) (φ : 𝔓.group) : Prop := ∀ x : 𝓞 Ω, φ.val⁻¹ • x - x ^ (p : ℕ) ^ j ∈ 𝔓.ideal

variable (𝔓) in
structure Block where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  [nonempty : Nonempty ι]
  rep : 𝔓.group →* Matrix ι ι ℂ
  smooth : ∀ᶠ φ in 𝓝 1, rep φ = 1
  shift : ℂ
  power : ℕ

namespace Block

attribute [instance] fintype decEq nonempty

variable (a b : Block 𝔓)

def rank : ℕ := Fintype.card a.ι * (a.power + 1)

def scale (m : ℕ) : ℂ := ((p : ℕ) : ℂ) ^ (m - a.power / 2 - a.shift)

def traceOn (k j : ℕ) (φ : 𝔓.group) : ℂ := (a.rep φ).trace * ∑ m ∈ .range (min k (a.power + 1)), a.scale m ^ j

def frobenius : Matrix a.ι a.ι ℂ :=
  ((a.rep '' {φ | HasDegree 1 φ}).ncard : ℂ)⁻¹ • ∑ᶠ A ∈ a.rep '' {φ | HasDegree 1 φ}, A

def roots : Multiset ℂ := a.frobenius.charpoly.roots.map (a.scale 0 * ·)

def term (k : ℕ) : Block 𝔓 where
  ι := a.ι × b.ι
  rep := ⟨⟨fun φ => a.rep φ ⊗ₖ b.rep φ, by simp⟩, fun _ _ => by simp [Matrix.mul_kronecker_mul]⟩
  smooth := by filter_upwards [a.smooth, b.smooth] with φ h k; simp [h, k]
  shift := a.shift + b.shift
  power := a.power + b.power - 2 * k

def tensor : Multiset (Block 𝔓) := (Multiset.range (min a.power b.power + 1)).map (a.term b)

def mirror : Block 𝔓 := { a with shift := -conj a.shift }

end Block

inductive RealType
  | character (odd : Bool)
  | induced (k : ℕ)
  deriving DecidableEq

namespace RealType

def angles : RealType → Multiset ℤ
  | character _ => {0}
  | induced k => {(k : ℤ), -(k : ℤ)}

def sign : RealType → ℂ
  | character odd => if odd then -1 else 1
  | induced _ => 0

def gamma : RealType → Multiset ℂ
  | character odd => {if odd then 1 else 0}
  | induced k => {(k : ℂ) / 2, (k : ℂ) / 2 + 1}

def tensor : RealType → RealType → Multiset RealType
  | character a, character b => {character (xor a b)}
  | character _, induced k | induced k, character _ => {induced k}
  | induced k, induced l => {induced (k + l), induced (k.dist l)}

end RealType

@[ext] structure Parameter (𝔔 : ∀ p, PrimeAbove Ω p) where
  finite : ∀ p, Multiset (Block (𝔔 p))
  real : Multiset (RealType × ℂ)

namespace Parameter

variable {𝔔 : ∀ p, PrimeAbove Ω p} (P Q : Parameter 𝔔) (p)

def angles : Multiset ℤ := P.real.bind (·.1.angles)

def rank : ℕ := P.angles.card

def traceOn (k j : ℕ) (φ : (𝔔 p).group) : ℂ := ((P.finite p).map (·.traceOn k j φ)).sum

def trace (j : ℕ) (φ : (𝔔 p).group) : ℂ := ((P.finite p).map fun a => a.traceOn (a.power + 1) j φ).sum

def roots : Multiset ℂ := (P.finite p).bind (·.roots)

def gamma : Multiset ℂ := P.real.bind fun a => a.1.gamma.map (· + a.2)

def tensor : Parameter 𝔔 where
  finite p := (P.finite p).bind fun a => (Q.finite p).bind a.tensor
  real := P.real.bind fun a => Q.real.bind fun b => (a.1.tensor b.1).map (·, a.2 + b.2)

def IsUnramified : Prop := ∀ a ∈ P.finite p, a.power = 0 ∧ ∀ φ, HasDegree 0 φ → a.rep φ = 1

def completed (s : ℂ) : ℂ :=
  (P.gamma.map fun μ => Complex.Gammaℝ (s + μ)).prod *
    ∏' p, ((P.roots p).map fun α => (1 - α * ((p : ℕ) : ℂ) ^ (-s))⁻¹).prod

def HasEquation (N : ℕ) : Prop :=
  0 < N ∧ ∃ (Λ : ℂ → ℂ) (ε : ℂ), Meromorphic Λ ∧ (∃ c, ∀ s, c < s.re → Λ s = P.completed s) ∧
    ∀ᶠ s in codiscrete ℂ, Λ s = ε * (N : ℂ) ^ (1 / 2 - s) * conj (Λ (1 - conj s))

structure IsBounded (θ : ℝ) : Prop where
  rank_eq : ∀ p, ((P.finite p).map (·.rank)).sum = P.rank
  unramified : ∀ᶠ p in cofinite, P.IsUnramified p
  mirror : ∀ p, (P.finite p).map (·.mirror) = P.finite p
  mirror_real : P.real.map (fun a => (a.1, -conj a.2)) = P.real
  shift : ∀ p, ∀ a ∈ P.finite p, |a.shift.re| < θ
  shift_real : ∀ a ∈ P.real, |a.2.re| < θ

def HasTraces (w : ℕ) (t : Gal(Ω/ℚ) → ℂ) : Prop :=
  ∀ j φ, HasDegree j φ → P.trace p j φ = t φ / (√(p : ℕ) : ℝ) ^ (j * w)

end Parameter

structure IsSystem {𝔔 : ∀ p, PrimeAbove Ω p} (𝒮 : Set (Parameter 𝔔)) : Prop where
  bounded : ∀ P ∈ 𝒮, P.IsBounded (1 / 2)
  pairs : ∀ P ∈ 𝒮, ∀ Q ∈ 𝒮, ∃ N, (P.tensor Q).HasEquation N
  standard : ∀ S : Finset Nat.Primes, ∀ U ∈ 𝓝 (1 : Gal(Ω/ℚ)), ∃ C : ℕ, ∀ P ∈ 𝒮, (∀ p ∉ S, P.IsUnramified p) →
    (∀ p ∈ S, ∀ a ∈ P.finite p, ∀ φ, HasDegree 0 φ → φ.val ∈ U → a.rep φ = 1) → ∃ N ≤ C ^ P.rank, P.HasEquation N
  artin : ∀ P ∈ 𝒮, ∀ (n : ℕ) (A : Gal(Ω/ℚ) →* Matrix (Fin n) (Fin n) ℂ), (∀ᶠ g in 𝓝 1, A g = 1) →
    (∀ᶠ p in cofinite, P.HasTraces p 0 fun g => (A g).trace) → ∀ p, P.HasTraces p 0 fun g => (A g).trace
  curves : ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → ∃ P ∈ 𝒮, P.real = {(.induced 1, 0)} ∧
    (∀ᶠ p : Nat.Primes in cofinite, ∃ α β : ℂ, α * β = (p : ℕ) ∧
      α + β = (p : ℕ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point ∧
      ∀ j φ, HasDegree j φ → P.trace p j φ = (α ^ j + β ^ j) / (√(p : ℕ) : ℝ) ^ j) ∧
    ∀ q : Nat.Primes, W = ⟨1, 0, 0, 0, (q : ℕ)⟩ →
      ∀ j φ, HasDegree j φ → P.trace q j φ = (1 + ((q : ℕ) : ℂ) ^ j) / (√(q : ℕ) : ℝ) ^ j

end FontaineMazurTheory.Local.Parameters
