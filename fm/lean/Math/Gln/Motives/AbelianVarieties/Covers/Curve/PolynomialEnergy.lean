import Gln.Motives.AbelianVarieties.Covers.Curve.Basic

noncomputable section
namespace AbelianMotives.Cloth
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Crossings GaussianFoundations.Graphs GaussianFoundations.Places MeasureTheory Set Filter
open GaussianFoundations.Motives (Onto constIndicatorProfile GalQ Qbar)
open GaussianFoundations.Flag (extendedHeight)
open ShtukaTheory.Positive.Cover (CompositumGroupData URep Embeds HasCoords)
variable {L : Lin} [World L] [Sheaves L] [Places L] {𝒵 𝒵' : Flow} {c : Curve L 𝒵} [MovingDivisors c] [Graphs c] [GraphBoxes c]
  {G₀ : QGroup} {Γ : Type} [Group Γ]

variable (c)

structure Bd (π : Onto 𝒵 𝒵') (P : 𝒵' → ℝ) (a : ℝ) : Prop where
  isOpen : IsOpenProfile P
  fin : c.square.Fin (P ∘ π)
  le : c.square.E (P ∘ π) ≤ a

structure Bump (π₀ : Onto 𝒵 (Z.flow G₀)) (r A : ℝ) where
  ι : Type
  [fintype : Fintype ι]
  cell : G₀ → ι
  card : Fintype.card ι ≤ A
  P : Z G₀ → ℝ
  bd : Bd c π₀ P A
  le (z) : P z ≤ 1
  mem {z} : 0 < P z → z.t ∈ Ioo 0 1
  near {z} : 0 < P z → dist z.g 1 < r
  one {t a a' b b'} : t ∈ Ioo 0 1 → cell a = cell a' → cell b = cell b' → P ⟨t, a⁻¹ * a' * (b⁻¹ * b')⟩ = 1

attribute [instance] Bump.fintype

variable (Λ : CompositumGroupData G₀ Γ) (π : Onto 𝒵 (Z.flow Λ.G))

structure Seed (r A : ℝ) where
  pos : 0 < r
  ι : Type
  [fintype : Fintype ι]
  cell : G₀ → ι
  card : Fintype.card ι ≤ A
  P : Z Λ.G → ℝ
  bd : Bd c π P (Λ.unit * A)
  le (z) : P z ≤ 1
  near {z y} : 0 < P (y⁻¹ * z) → Λ.Near r z y
  one {z y : Z Λ.G} : |z.t - y.t| < r / 4 → cell (Λ.φ y.g) = cell (Λ.φ z.g) → Λ.κ y.g = Λ.κ z.g → P (y⁻¹ * z) = 1

attribute [instance] Seed.fintype

structure Between (r : ℝ) (U : Set (Z Λ.G)) (P : Z Λ.G → ℝ) (e : ℝ) : Prop where
  nonneg : 0 ≤ e
  bd : Bd c π P (e + mass (P ∘ π) * comass (P ∘ π))
  one {z} : z ∈ U → P z = 1
  le (z) : P z ≤ 1
  near {z} : 0 < P z → z ∈ Λ.thick r U

structure Poly (p : Nat.Primes) (m : ℕ) : Prop where
  large : 23 ≤ Λ.E
  prime : logPrime p ≤ Λ.E
  seed : ∀ r ∈ Ioc (0 : ℝ) 1, Nonempty (Seed c Λ π r ((Λ.E / r) ^ m))
  strip : c.square.E (intervalSlab 𝒵 1 0 (Real.log p)) ≤ Λ.E

end AbelianMotives.Cloth
