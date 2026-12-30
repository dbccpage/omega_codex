import Gln.GaussianModel.Foundations.Motives.Crossings.Main
import Gln.GaussianModel.Foundations.Motives.Conductors.Main
import Gln.GaussianModel.Foundations.Motives.Reductions.Reductions
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Defs
import Gln.GaussianModel.Foundations.Statement.Representations
import Gln.GaussianModel.FiniteCovers.Algebraicity.Flags.LatticeValuations
import Gln.Motives.AbelianVarieties.Covers.Group
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace AbelianMotives.Cloth
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Crossings GaussianFoundations.Graphs GaussianFoundations.Places MeasureTheory Set Filter
open GaussianFoundations.Motives (Onto constIndicatorProfile GalQ Qbar)
open GaussianFoundations.Flag (extendedHeight)
open ShtukaTheory.Positive.Cover (CompositumGroupData URep Embeds HasCoords)
variable {L : Lin} [World L] [Sheaves L] [Places L] {𝒵 𝒵' : Flow} {c : Curve L 𝒵} [MovingDivisors c] [Graphs c] [GraphBoxes c]
  {G₀ : QGroup} {Γ : Type} [Group Γ]

section
variable (c)

def above (p : Nat.Primes) : Measure L.Place := volume.withDensity fun v => .ofReal (c.ord p v)

def Drawn (p : Nat.Primes) : Prop := ∃ V : L.Div, 0 ≤ V ∧ order V =ᵐ[volume] c.ord p

def fil (p : Nat.Primes) (w : ℝ) : L.Sub Unit :=
  (c.factor 1).van (⟨max (1 - w) 0 • c.ord p, Crossings.regular_ord c p (le_max_right ..)⟩ : c.regulars)

def kf (p : Nat.Primes) (B : 𝒵 → ℝ) (w : ℝ) : L.Sub Unit := c.kernel 1 B ⊓ fil c p w

def Almost (P : Nat.Primes → 𝒵 → Prop) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∀ᵐ v ∂above c p, ∀ u ∈ c.stab v, 𝒵.pos u = Real.log p → P p u

def Realised (γ : 𝒵 →ₜ* GalQ) : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (S : SlidingFunctions.System k 2) (ι : ℚ_[2] →+* ℂ)
  (U : SlidingFunctions.Motive S ι), ∃ (w : ℤ) (π : (𝒵.ker ⊓ k.fixingSubgroup.comap γ.toMonoidHom : Subgroup 𝒵) →ₜ* Matrix.unitaryGroup (Fin U.d) ℂ),
    U.HasWeight w ∧ Almost c fun p u => ∀ (n : ℕ) g (σ : k.fixingSubgroup), g.1 = 𝒵.phase (u ^ n) → σ = γ (u ^ n) →
      (π g).1.charpoly.roots = (U.ρ σ).charpoly.roots.map (· / ((((p : ℝ) ^ n) ^ ((w : ℝ) / 2) : ℝ) : ℂ))

end

structure InPeriod (p : Nat.Primes) (ξ h : ℝ) (B : 𝒵 → ℝ) : Prop where
  profile : IsProfile B
  le (z) : B z ≤ h
  mem {z} : B z ≠ 0 → 𝒵.pos z ∈ Icc ξ (ξ + Real.log p)

def lift (π : Onto 𝒵 𝒵') (h : ℝ) (U : Set 𝒵') : 𝒵 → ℝ := constIndicatorProfile h (π ⁻¹' U)

structure IsRed (v : L.Place) (a : ℝ) {R : Type} [CompleteLattice R] [GaussianFoundations.RankLattice R] [CompleteSpace R] (s : GaussianFoundations.Flag.Map (L.Sub Unit) R) : Prop where
  grade : GaussianFoundations.Flag.Map.IsSpec s
  gap (X Y) : a * GaussianFoundations.exc (s X) (s Y) = excessUpToDepth X Y v a

structure Flat (B : L.Sub Unit) (σ : ℝ) (K : L.Sub Unit) : Prop where
  isBundleFlat : Bdl K
  le : K ≤ B
  slope (Y) : Bdl Y → K ≤ Y → Y ≤ B → ht K - ht Y ≤ σ * (rk Y - rk K)

structure IsLevel (γ : 𝒵 →ₜ* GalQ) (π₀ : Onto 𝒵 (Z.flow G₀)) (E : IntermediateField ℚ Qbar) (Λ : CompositumGroupData G₀ Γ)
    (π : Onto 𝒵 (Z.flow Λ.G)) : Prop where
  real (z) : Λ.φ (π z).g = (π₀ z).g
  galois (z) : Λ.κ (π z).g = 1 ↔ γ z ∈ E.fixingSubgroup

variable (c) (Λ : CompositumGroupData G₀ Γ) (π : Onto 𝒵 (Z.flow Λ.G)) (p : Nat.Primes)

def Meets (v : L.Place) (a : Z Λ.G) (r h Δ : ℝ) : Prop :=
  ∀ z : Z Λ.G, 0 ≤ z.t → ∀ w ∈ Icc (h * logPrime p) 1, ∀ h' ∈ Ioc 0 Δ,
    excessUpToDepth (kf c p (lift π h (Λ.thick r {z * a})) w) (kf c p (lift π h' (Λ.thick (r / 1000) {z})) w) v (Δ * c.ord p v) = 0

structure CurveSquareRulesPrice (k : ℕ) : Prop where
  slope {ξ U r η h w} : Λ.Over (ξ - 1) ξ U → Λ.Plain U → r ∈ Ioc 0 1 → η ∈ Ioc 0 1 → h ∈ Ioc 0 ((η * r / Λ.E) ^ k) → w ∈ Icc r 1 →
    ∃ K, Flat (fil c p w) (Real.exp ξ * (w + 100 * r)) K ∧ kf c p (lift π h (Λ.thick r U)) w ≤ K ∧
      exc K (kf c p (lift π h U) w) ≤ η * Λ.unit * h
  existsAntitoneFamily {ξ U r} : Λ.Over (ξ - 1) ξ U → Λ.Plain U → r ∈ Ioc 0 1 → ∃ K : ℝ → L.Sub Unit, Antitone K ∧
    (∀ u ≥ 0, 1 - (kappa Λ.G).real (Λ.thick r U) * u ≤ rk (K u)) ∧ (∀ u, extendedHeight (K u) ≤ .ofReal (Real.exp ξ * Λ.unit * (Λ.E / r) ^ k)) ∧
    ∀ u ∈ Icc 0 1, K u ≤ c.kernel 1 (lift π u U)
  height {ξ h w} : h ∈ Ioc 0 1 → w ∈ Icc (h * logPrime p) 1 →
    extendedHeight (kf c p (lift π h (Λ.period p ξ)) w) ≤ .ofReal (Real.exp ξ * h * (p * Λ.E) ^ k)
  poles {ι : Type} {s : Finset ι} {U : ι → Set (Z Λ.G)} {ξ r h w} : (∀ i ∈ s, Λ.Over ξ (ξ + logPrime p) (U i)) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Λ.thick r (U i)) (Λ.thick r (U j))) →
    r ∈ Ioc 0 1 → h ∈ Ioc 0 1 → w ∈ Icc (h * (logPrime p + 2)) 1 →
    ∃ e : L.Place → ℝ, Measurable e ∧ ∫⁻ v, .ofReal (e v) ∂above c p ≤ .ofReal (Real.exp ξ * h ^ 2 * (p * Λ.E / r) ^ k) ∧
      ∀ᵐ v ∂above c p, ∀ Δ > 0, ∀ (R : Type) [CompleteLattice R] [GaussianFoundations.RankLattice R] [CompleteSpace R] (f : GaussianFoundations.Flag.Map (L.Sub Unit) R), IsRed v (Δ * c.ord p v) f →
        Δ * GaussianFoundations.exc (f (fil c p w) ⊓ s.inf fun i => f (kf c p (lift π h (U i)) w)) (f (kf c p (lift π h (⋃ i ∈ s, U i)) w)) ≤ e v

end AbelianMotives.Cloth
