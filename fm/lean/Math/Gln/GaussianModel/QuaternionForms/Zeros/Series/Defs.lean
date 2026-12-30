import Gln.GaussianModel.QuaternionForms.Zeros.Defs

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal Polynomial

structure SeriesFamily (B ι κ : Type) [NRing B] where
  toFun : κ → MvPowerSeries ι B
  comm (k l) : Commute (toFun k) (toFun l)

namespace SeriesFamily

variable {E B ι κ : Type} [VField E] [NRing B] [Fintype ι]

instance : CoeFun (SeriesFamily B ι κ) fun _ => κ → MvPowerSeries ι B := ⟨toFun⟩

variable (B) in
structure IsMonomial (n : ℕ) (p : ℤ[X]) : Prop where
  pos : 0 < n
  low : ∀ j < n, (p.coeff j : B) = 0
  lead : (p.coeff n : B) ≠ 0
  len (E : Type) [VField E] (t : 𝒪 E) : (∀ g : 𝔖, g • t = t) → len (p.aeval t : 𝒪 E).val = n * len t.val

structure Model (F : SeriesFamily B ι κ) where
  Alg : Type
  [ring : NRing Alg]
  variety : Variety B Alg ι
  var : ι → Alg
  fn : κ → Alg
  smul_var (g : 𝔖) (i) : g • var i = var i
  smul_fn (g : 𝔖) (k) : g • fn k = fn k
  act_var (i) : variety.act (var i) = .X i
  act_fn (k) : variety.act (fn k) = F k
  injective : Injective variety.act
  generate (Q : Subring Alg) : (∀ c, variety.alg c ∈ Q) → (∀ i, var i ∈ Q) → (∀ k, fn k ∈ Q) → ∀ a, a ∈ Q
  param {i n ξ} : variety.Param i n ξ ↔ ∃ (m : ℕ) (p : ℤ[X]), n = m ∧ IsMonomial B m p ∧ p.aeval (var i) = ξ

def IsEval (z : ι → Scalar E) (φ : MvPowerSeries ι (𝒪 E) →ᵣ 𝒪 E) : Prop :=
  ∀ f (s : ℝ), ∀ᶠ S : Finset (ι →₀ ℕ) in atTop, s ≤ v ((φ f : E) - ∑ d ∈ S, algebraMap _ E (∏ i, z i ^ d i) * (f.coeff d : 𝒪 E).val)

open Classical in
def evalAt (z : ι → Scalar E) : MvPowerSeries ι (𝒪 E) →ᵣ 𝒪 E := if h : ∃ φ, IsEval z φ then h.choose else Series.constantCoeffHom ι (𝒪 E)

structure IsCircle (s : ℝ) (Λ : Set (Scalar E)) : Prop where
  uncountable : ¬Λ.Countable
  v_eq : ∀ z ∈ Λ, v (algebraMap _ E z) = s
  v_sub : Λ.Pairwise fun z w => v (algebraMap _ E (z - w)) = s

def Grows (s : ℝ) (e a : E) : Prop := ∃ C : ℝ, ∀ n : ℕ, (n * s - C : ℝ) ≤ v (e * a ^ n)

structure NearOn (c ε : ℝ) (e a : E) : Prop where
  commute : Commute e a
  unit : IsUnit a
  low : Grows (c - ε) e a
  high : Grows (-c - ε) e (Ring.inverse a)

def EigenLaw {Y : Type*} [MeasurableSpace Y] (a : κ → E) (ν : Measure Y) (ψ : κ → Y → ℝ) : Prop :=
  ∀ S : Finset κ, ∀ ε > 0, ∃ (J : Type) (_ : Fintype J) (V : J → Set Y) (e : J → E), (∀ j, MeasurableSet (V j)) ∧ Pairwise (Disjoint on V) ∧
    CompleteOrthogonalIdempotents e ∧ ∀ j, ν.real (V j) = ‖e j‖ ∧ ∀ k ∈ S, ∃ c, NearOn c ε (e j) (a k) ∧ ∀ᵐ y ∂ν, y ∈ V j → |ψ k y - c| ≤ ε

end SeriesFamily
end QuaternionForms
