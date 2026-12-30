import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Cell
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Sections

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
open Rules (IsOpenProfile mass comass)
open scoped Pointwise
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} {C : Motives.Curve D Z} {w : ℕ}

def Translates (C : Motives.Curve D Z) : Prop := ∀ u : Z, ∃ (P : Class L) (φ : PartialRankEmbedding P L), (∀ X : L.Sub Unit, Neutral X → P X ∧ φ X = X) ∧
  ∀ (w : ℕ) ψ, IsOpenProfile ψ → mass ψ < w → P (C.K w ψ) ∧ φ (C.K w ψ) = C.K w (Z.shift u ψ)

abbrev moved (B : Background C w) (u : Z) : Background C w :=
  { B with
    ψ i := Z.shift u (B.ψ i)
    profiles := ⟨fun i => (B.profiles.1 i).shift u, fun i => C.energy_shift (B.profiles.1 i) u ▸ ENNReal.mul_ne_top (by simp) (B.profiles.2 i), B.profiles.3⟩
    wide := by simpa using B.wide }

structure Counts (B : Background C w) (κ : ℝ → ℝ) : Prop where
  low {τ} : τ ≤ -B.top → κ τ = -τ
  high {τ} : B.top ≤ τ → κ τ = 0
  eq {τ φ} : τ ∈ Ioo (-B.top) B.top → IsOpenProfile φ → B.Free φ → mass φ = w - B.top + τ → w * rk (B.sections ⊓ C.K w φ) = κ τ

def Stage.Apart (A : Stage D Z) (s : Finset Z) : Prop := ∀ z ∈ s, ∀ z' ∈ s, ∀ x, 0 < A.outer (x * z⁻¹) → 0 < A.outer (x * z'⁻¹) → z = z'

structure Probed (A : Stage D Z) (κ : ℝ → ℝ) where
  B : Background A.C.toCurve A.w
  (δ M : ℝ)
  δ_pos : 0 < δ
  δ_le : δ ≤ (A.ε / A.w) ^ 20
  inv_le : δ⁻¹ ≤ M
  le_R : M ^ 10 ≤ A.R
  counts : Counts B κ
  top_le : B.top ≤ A.b
  cost_le : B.cost ≤ M * exp (-A.t)
  on (i) : (B.mark i).In (On A.S ·)
  free {i x ξ} : 0 < B.ψ i x → ξ ∈ A.free → Z.pos x + A.t ∉ Ioo ξ (ξ + A.ι)
  bddBelow : BddBelow A.free
  doubling : volume ({z | 0 < A.outer z}⁻¹ * {z | 0 < A.outer z}) ≤ .ofReal (M * mass A.inner)
  Good : Z → Prop
  nearly {ξ} : A.R ≤ exp ξ → Nearly (onBand Z ξ) δ Good
  sees {ξ u} {s : Finset Z} : A.R ≤ exp ξ → u ∈ Ioc 0 A.R⁻¹ → s.Nonempty → A.Apart s → (∀ z ∈ s, Good z ∧ Z.pos z ∈ Icc ξ (ξ + M⁻¹)) →
    ∃ l m, B.Sees (ξ - A.t) δ (fun g : s => Z.shift g.1 (u • A.inner)) l m ∧ (∀ p ∈ l.support, |log p - ξ| ≤ M) ∧
      ∀ g, dist (average D l (exp (ξ - A.t)) (m g)) (A.Y g.1) ≤ δ

variable (T : Tower D Z)

structure Probes (m : Z → L.SubspaceFlag) (t η : ℝ) (S : Set Site) (κ : ℝ → ℝ) (q : Onto Z Z') (A : Stage D Z') : Prop where
  probed : Nonempty (Probed A κ)
  frob (ω) : A.C.frob ω = q (T.θ ω)
  t_eq : A.t = t
  subset : S ⊆ A.S
  near (ξ) : ∫ z in unitBand Z ξ, d2 (A.Y (q z)) (T.avg m t z) ≤ η

class HasPreliminaryModels : Prop where
  fine (a : ℕ) : ∃ k : ℕ, ∀ c > k, ∀ e > (0 : ℕ), ∃ K : ℕ, ∀ᶠ j : ℕ in atTop, ∀ H m, T.Fine j H m → ∀ S : Set Site, S.Countable → ∃ κ, ∀ t,
    ∃ (Z' : Flow) (q : Onto Z Z') (A : Stage D Z'), Probes T m t ((j : ℝ) ^ a)⁻¹ S κ q A ∧ A.b = j ^ k ∧ A.w = j ^ c ∧ A.ε = ((j : ℝ) ^ e)⁻¹ ∧
      A.R = j ^ K ∧ A.Tiles ∧ ∀ p : Nat.Primes, inertia p ≤ H → p ∈ A.C.good
  steady (B : ℝ) : ∀ η > 0, ∃ b : ℕ, ∃ δ > 0, ∀ w ≥ 4 * b, ∀ ε ∈ Ioc (0 : ℝ) (1 / 10000), ∀ U ∈ 𝓝 (1 : Z), ∃ K > (0 : ℕ), ∀ᶠ j : ℕ in atTop,
    ∀ H m, Tame j H → IsMarking B (1 / 2) m → T.Steady U H δ m → ∀ (t) (S : Set Site) (p : Nat.Primes), S.Countable →
    ∃ (κ : ℝ → ℝ) (Z' : Flow) (q : Onto Z Z') (A : Stage D Z'), Probes T m t η S κ q A ∧ A.b = b ∧ A.w = w ∧ A.ε = ε ∧ A.R = j ^ K ∧
      Icc (-2) (-1) ⊆ A.free ∧ (inertia p ≤ H → (∀ u ∈ T.inertia p, ∀ ζ, m (ζ * u) = m ζ) → p ∈ A.C.good)
  fixed {B ξ m} {x y : ℝ} : IsMarking B ξ m → (∀ ζ, -Z.pos ζ ∈ Icc x y → m ζ = 0) → ∀ η > 0, ∃ b, ∀ ε ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ S : Set Site, S.Countable → ∃ κ R, ∀ t, ∃ (Z' : Flow) (q : Onto Z Z') (A : Stage D Z'), Probes T m t η S κ q A ∧ A.R = R ∧ A.b = b ∧ A.ε = ε ∧
      Icc x y ⊆ A.free

end GaussianFoundations.SlidingFunctions.Cells
