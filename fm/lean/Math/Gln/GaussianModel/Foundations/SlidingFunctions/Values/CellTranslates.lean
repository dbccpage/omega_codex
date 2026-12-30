import Gln.GaussianModel.Foundations.SlidingFunctions.Values.NearlyAllPoints
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Basic
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L]

def share {L : Lin} [Ranked L] (N X : L.Sub Unit) : ℝ := exc X N / (1 - rk N)

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow}

variable (D Z) in
structure Stage where
  C : FullCurve D Z
  [sharp : C.Sharp]
  w : ℕ
  (t ε R b ι : ℝ)
  whole : ∃ n : ℕ, R = n
  big : 10000 ≤ R
  small : ε ≤ 1 / 10000
  inv_le : R⁻¹ ≤ ε
  one_le_b : 1 ≤ b
  wide : 4 * b ≤ w
  w_le : w ≤ R
  ι_le : ι ≤ (R ^ 3)⁻¹
  good (p : Nat.Primes) : R ≤ p → p ∈ C.good
  weight {P} : R ≤ exp P → |(window D 1 P).real univ - 1| ≤ ε
  (outer inner : Z → ℝ)
  open_outer : IsOpenProfile outer
  open_inner : IsOpenProfile inner
  outer_le (z) : outer z ≤ 1
  inner_le (z) : inner z ≤ outer z
  outer_eq {z} : 0 < inner z → outer z = 1
  pos_mem {z} : 0 < outer z → Z.pos z + t ∈ Ioo 0 ι
  mass_pos : 0 < mass inner
  mass_le : mass outer ≤ (1 + ε) * mass inner
  energy_outer : C.energy outer ≤ .ofReal (R * mass outer * exp (-t))
  energy_inner : C.energy inner ≤ .ofReal (R * mass inner * exp (-t))
  S : Set Site
  countable : S.Countable
  disjoint : Disjoint S C.sites
  Y : Z → L.SubspaceFlag
  measurable_Y : SqMeasurable Y
  cellLawSupportedInIcc (z) : (Y z).LawSupportedIn (Icc (-b) b)
  mean_Y (z) : (Y z).mean = 0
  on_Y (z τ) : On S (Y z τ)
  cellSubbundle (z τ) : Bdl (Y z τ)
  ht_Y (z τ) : ht (Y z τ) ≤ R * exp (Z.pos z - t)
  free : Set ℝ
  mem_free {ξ} : R ≤ exp ξ → ξ ∈ free

attribute [instance] Stage.sharp

namespace Stage
variable (A : Stage D Z)

def K (h : ℝ) (z : Z) : L.Sub Unit := A.C.K A.w (Z.shift z (h • A.outer))

def K' (h : ℝ) (z : Z) : L.Sub Unit := A.C.K A.w (Z.shift z (h • A.inner))

def Under (u : ℝ) (z : Z) (X y : L.Sub Unit) : Prop := exc X (A.K' u z ⊔ y) ≤ A.ε * (1 - rk (A.K' u z))

structure Low (F τ : ℝ) (X : L.Sub Unit) : Prop where
  trimmed : Trimmed (A.R ^ 4 * exp (-A.t)) X
  on : On (A.C.sites ∪ A.S) X
  under {u ξ} : u ≤ A.R⁻¹ → A.R ^ 6 ≤ u * exp ξ → F ≤ ξ → Nearly (onBand Z ξ) (A.ε ^ 2) fun z => A.Under u z X (A.Y z τ)

def IsMultiples (p : Nat.Primes) (T : ℝ → L.Sub Unit) : Prop := Antitone T ∧ (∀ a, Neutral (T a) ∧ On A.C.sites (T a)) ∧
  (∀ a ∈ Icc (0 : ℝ) A.w, rk (T a) = 1 - a / A.w) ∧ ∀ᵐ v ∂placesOver D p, ∀ (a h ξ : ℝ) (α : Z → ℝ), IsOpenProfile α → mass α < A.w →
    0 < h → α ≤ constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + 1 / 2)) → a ∈ Ioc (h * log p) A.w → ReductionLE v ((a - h * log p) * exp ξ * D.ord p v) (T a) (A.C.K A.w α)

structure Level (τ r : ℝ) (X : L.Sub Unit) : Prop extends A.Low 0 τ X where
  mem : r ∈ Icc 0 1
  rk_eq {ξ} : A.R ^ 7 ≤ exp ξ → Nearly (onBand Z ξ) (A.ε ^ 2) fun z => |rk (A.Y z τ) - r| ≤ A.ε
  le_share {h} (ξ) : h ∈ Icc A.R⁻¹ A.R → Nearly (onBand Z ξ) A.ε fun z => Z.pos z ∈ A.free → r - A.ε ≤ share (A.K h z) X
  le_rk : r * (A.w - 4 * A.b) - A.ε ≤ A.w * rk X
  chain {p : Nat.Primes} {T c} : log p ≤ A.ε⁻¹ → A.IsMultiples p T → c ∈ Icc 0 (A.w - 4 * A.b) →
    ∃ F Ξ, A.Low F τ Ξ ∧ r * c - A.ε ≤ A.w * exc Ξ (T c)

def HasLevels : Prop := ∀ c, ∃ τ ∈ Icc c (c + A.ε), ∃ r X, A.Level τ r X

structure Tiles : Prop where
  finite : Finite Z.ker
  eq_real {z} : 0 < A.outer z → z = Z.real (Z.pos z)
  le_mass : (1 - A.ε) * A.ι ≤ Nat.card Z.ker * mass A.outer

end Stage

variable (T : Tower D Z)

structure Models (m : Z → L.SubspaceFlag) (t η : ℝ) (S : Set Site) (q : Onto Z Z') (A : Stage D Z') : Prop where
  levels : A.HasLevels
  frob (ω) : A.C.frob ω = q (T.θ ω)
  t_eq : A.t = t
  subset : S ⊆ A.S
  near (ξ) : ∫ z in unitBand Z ξ, d2 (A.Y (q z)) (T.avg m t z) ≤ η

class HasModels : Prop where
  fine (a : ℕ) : ∃ k : ℕ, ∀ c > k, ∀ e > (0 : ℕ), ∃ K : ℕ, ∀ᶠ j : ℕ in atTop, ∀ H m, T.Fine j H m → ∀ (t) (S : Set Site), S.Countable →
    ∃ (Z' : Flow) (q : Onto Z Z') (A : Stage D Z'), Models T m t ((j : ℝ) ^ a)⁻¹ S q A ∧ A.b = j ^ k ∧ A.w = j ^ c ∧ A.ε = ((j : ℝ) ^ e)⁻¹ ∧
      A.R = j ^ K ∧ A.Tiles ∧ ∀ p : Nat.Primes, inertia p ≤ H → p ∈ A.C.good
  steady (B : ℝ) : ∀ η > 0, ∃ b : ℕ, ∃ δ > 0, ∀ w ≥ 4 * b, ∀ ε ∈ Ioc (0 : ℝ) (1 / 10000), ∀ U ∈ 𝓝 (1 : Z), ∃ K > (0 : ℕ), ∀ᶠ j : ℕ in atTop,
    ∀ H m, Tame j H → IsMarking B (1 / 2) m → T.Steady U H δ m → ∀ (t) (S : Set Site) (p : Nat.Primes), S.Countable →
    ∃ (Z' : Flow) (q : Onto Z Z') (A : Stage D Z'), Models T m t η S q A ∧ A.b = b ∧ A.w = w ∧ A.ε = ε ∧ A.R = j ^ K ∧ Icc (-2) (-1) ⊆ A.free ∧
      (inertia p ≤ H → (∀ u ∈ T.inertia p, ∀ ζ, m (ζ * u) = m ζ) → p ∈ A.C.good)
  fixed {B ξ m} {x y : ℝ} : IsMarking B ξ m → (∀ ζ, -Z.pos ζ ∈ Icc x y → m ζ = 0) → ∀ η > 0, ∃ b, ∀ ε ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ (t) (S : Set Site), S.Countable → ∃ (Z' : Flow) (q : Onto Z Z') (A : Stage D Z'), Models T m t η S q A ∧ A.b = b ∧ A.ε = ε ∧ Icc x y ⊆ A.free

end GaussianFoundations.SlidingFunctions.Cells
