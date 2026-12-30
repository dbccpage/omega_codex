import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.PointWeightCost.Defs
import Gln.GaussianModel.MaassForms.Variety.SlowSequences

noncomputable section

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω]

structure Family (V : Variety Ω) (𝓢 : Filter ℝ := atTop) where
  𝒰 : Ultrafilter ℕ
  unit : ℕ → ℝ
  unit_pos (n) : 0 < unit n
  large : Tendsto unit 𝒰 𝓢
  le_atTop : (𝒰 : Filter ℕ) ≤ atTop
  one_le : ∀ᶠ n in 𝒰, 1 ≤ unit n
  scales : V.Scales 𝓢

namespace Family
variable {V : Variety Ω} {𝓢} (𝓕 : Family V 𝓢) (X Y K : ℕ → Sys Ω) (p : ℕ → Sys Ω × ℝ)

instance : Unbounded (𝓕.𝒰 : Filter ℕ) := ⟨⟨id, tendsto_id.mono_left 𝓕.le_atTop⟩⟩

abbrev slow : Filter (ℕ → ℕ) := Maass.slow (𝓕.𝒰 : Filter ℕ)

@[simps] def scale (k : ℕ → ℕ) : Family V 𝓢 where
  𝒰 := 𝓕.𝒰
  unit n := 𝓕.unit n * max (k n : ℝ) 1
  unit_pos n := mul_pos (𝓕.unit_pos n) (by positivity)
  large s h := have := 𝓕.scales
    (𝓕.large.eventually (V.scale_ge (P := (· ∈ s)) h)).mono fun n h => h _ (le_mul_of_one_le_right (𝓕.unit_pos n).le (le_max_right ..))
  le_atTop := 𝓕.le_atTop
  one_le := 𝓕.one_le.mono fun _ h => one_le_mul_of_one_le_of_one_le h (le_max_right ..)
  scales := 𝓕.scales

def lim (f : ℕ → ℝ) : ℝ := limUnder (𝓕.𝒰 : Filter ℕ) f

def Over : Prop := ∀ᶠ n in 𝓕.𝒰, (X n).Over V.const V.field

structure Rational : Prop where
  «over» : 𝓕.Over X
  narrow : ∀ ε > 0, ∃ C : ℝ, ∀ᶠ j : ℕ in atTop, ∀ᶠ n in 𝓕.𝒰, V.Narrow (X n ^ j) (C * j * 𝓕.unit n) ε

def Null : Prop := ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, V.Narrow (X n) (ε * 𝓕.unit n) ε

def Covers : Prop := ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Sys.Covers V.const ε (X n) (Y n)

def Incl : Prop := ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, Sys.Incl V.const ε (X n) (Y n)

def PositivePartCovers {α : Type} (s : Finset α) (c : α → ℝ) (X : α → ℕ → Sys Ω) : Prop := ∑ a ∈ s, c a = 0 ∧
  ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∀ M : Sys Ω, M.Over V.const ⊤ → ∀ Λ, 0 ≤ Λ → -(ε * Λ) ≤ ∑ a ∈ s, c a * (X a n * M).hull V.const Λ

structure HasShare (K X : ℕ → Sys Ω) (σ : ℝ) : Prop where
  sub : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub V.const (X n)
  share : Tendsto (fun n => (K n).rank / (X n).rank) 𝓕.𝒰 (𝓝 σ)

def hullIn (κ : ℕ → ℝ) (Λ : ℝ) : ℝ := 𝓕.lim fun n => (X n).hull V.const (κ n * 𝓕.unit n ^ 2 * Λ) / (κ n * 𝓕.unit n ^ 2)

def hullAt (η Λ : ℝ) : ℝ := 𝓕.lim fun n =>
  limsup (fun p : Sys Ω × ℝ => (p.1 * X n).hull V.const (p.2 * 𝓕.unit n ^ 2 * Λ) / (p.2 * 𝓕.unit n ^ 2)) (V.pads (η * 𝓕.unit n))

def hull (Λ : ℝ) : ℝ := ⨅ η : Set.Ioi (0 : ℝ), 𝓕.hullAt X η Λ

def dim : ℝ := ⨆ Λ : ℕ, 𝓕.hull X Λ

def BoundedBy (B : ℝ) : Prop := ∀ Λ, 0 ≤ Λ → 𝓕.hull X Λ ≤ 𝓕.hull X B

def vol : ℝ := ⨆ Λ : ℕ, ⨅ η : Set.Ioi (0 : ℝ), limsup (fun j : ℕ => 𝓕.hullAt (X ^ j) (η * j) (Λ * j ^ 2) / j ^ 2) atTop

structure Pure : Prop where
  rational : 𝓕.Rational X
  hull_eq {Λ} : 0 ≤ Λ → 𝓕.hull X Λ = min (𝓕.vol X) Λ

def Stabilises (p : ℕ → Sys Ω × ℝ) (X : ℕ → Sys Ω) : Prop := ∀ ⦃K : ℕ → Sys Ω⦄ ⦃σ c Λ : ℝ⦄, 0 ≤ Λ → 𝓕.HasShare K (fun n => (p n).1 * X n) σ →
  (∀ᶠ n in 𝓕.𝒰, ((p n).1 * X n).size - (K n).size ≤ c * ((p n).2 * 𝓕.unit n ^ 2) * ((p n).1 * X n).rank) → 𝓕.hull X Λ ≤ σ * 𝓕.hull K Λ + c

structure IsPad : Prop where
  rational : 𝓕.Rational fun n => (p n).1
  pos : ∀ᶠ n in 𝓕.𝒰, 0 < (p n).2
  hull_le_sub {X : ℕ → Sys Ω} : 𝓕.Over X → 𝓕.Stabilises p X

structure IsBase : Prop where
  pos : ∀ᶠ n in 𝓕.𝒰, 0 < (p n).2
  null : 𝓕.Null fun n => (p n).1

structure Late (p : ℕ → Sys Ω × ℝ) (X : ℕ → Sys Ω) : Prop where
  hull_eq {Λ} : 0 ≤ Λ → 𝓕.hullIn (fun n => (p n).1 * X n) (fun n => (p n).2) Λ = 𝓕.hull X Λ
  hull_le_sub : 𝓕.Stabilises p X
  of_covers {Y : ℕ → Sys Ω} : 𝓕.Over Y → 𝓕.Covers Y X → (∀ Λ ≥ 0, 𝓕.hull Y Λ ≤ 𝓕.hull X Λ) → 𝓕.Stabilises p Y

def inter : ℝ := ⨅ j : ℕ, (𝓕.vol (X ^ (j + 1) * Y) - 𝓕.vol (X ^ (j + 1))) / (2 * (j + 1))

end Family
end SteinbergRankThree.Hodge
