import Gln.Reciprocity.FontaineMazur.Gaussian.DigitLimitCone
import Gln.Reciprocity.FontaineMazur.WeilPairing.Defs
import Gln.ForMathlib.Probability.SmallCarry

noncomputable section

open Filter Topology NumberField Discrete ModP HeightUpperBound FontaineMazurTheory.Weil

namespace FontaineMazurTheory.Gaussian

def count (D : ℝ → ℝ) (j u : ℝ) : ℝ := if j ≤ D u then 1 else 0

def stairs (n a b : ℝ) (j u : ℝ) : ℝ := max (n - j) 0 * block a b u

def mass (a : ℝ → ℝ → ℝ) : ℝ := ∫ j in Set.Ioi 0, ∫ u, a j u

structure Under (D : ℝ → ℝ) (a : ℝ → ℝ → ℝ) : Prop where
  isStep : IsStep D
  nonneg : ∀ j u, 0 ≤ a j u
  antitone : ∀ u, Antitone (a · u)
  measurable : ∀ j, Measurable (a j)
  le : ∃ C ≥ 0, ∀ j > 0, ∀ u, a j u ≤ C * count D j u

structure Fits (z : ℝ) (D : ℝ → ℝ) : Prop where
  isStep : IsStep D
  nonneg : 0 ≤ D
  fold_le : ∃ p, p.Prime ∧ ∀ u, fold p D u ≤ z / Real.log p

def atDigits (N : ℕ) (a : ℝ → ℝ → ℝ) : DigitProfile := Classical.epsilon fun α : DigitProfile =>
  ∀ j μ, (α j μ : ℝ) = if 0 < μ then a ((j + 1) / N) (Real.log μ) else 0

def digits (N : ℕ) (D : ℝ → ℝ) (μ : ℝ) : ℕ := if 0 < μ then ⌊D (Real.log μ) * N⌋₊ else 0

abbrev Vec := ∀ i : Index, SampleSpace → Fin i.m → ℤ

structure Near (V V' : Vec) : Prop where
  left : ∀ᶠ i in stages, IsLocal (V i)
  right : ∀ᶠ i in stages, IsLocal (V' i)
  small : Tendsto (fun i => entropy (V i - V' i) / (i.m * i.N)) stages (𝓝 0)

structure IsSide (z : ℝ) (A : Index → ℕ) : Prop where
  pos : ∀ i, 0 < A i
  tendsto : Tendsto (fun i => Real.log (A i) / i.N) stages (𝓝 z)

def box {A : Index → ℕ} (E : ∀ i : Index, SampleSpace → Fin i.m → ZMod (A i)) : Vec :=
  fun i => leastResidue ∘ E i

def HasSize (z : ℝ) (V : Vec) : Prop := ∃ A, IsSide z A ∧
  ∃ E : ∀ i : Index, SampleSpace → Fin i.m → ZMod (A i), (∀ i, Uniform (E i)) ∧ Near V (box E)

variable {F : Type} [Field F] [NumberField F] (X : FiltrationCone F) {κ : Type} [Fintype κ]

abbrev digit (α : DigitProfile) (V : SampleSpace → κ → ℤ) : X :=
  X.digitPoint (fun _ => α) fun o k => (V o k : 𝓞 F)

abbrev Full (α : DigitProfile) (V : SampleSpace → κ → ℤ) : Prop :=
  X.HasFullNorm (fun _ => α) fun o k => (V o k : 𝓞 F)

def IsFull (D : ℝ → ℝ) (V : Vec) : Prop := ∀ᶠ i in stages, Full X (atDigits i.N (count D)) (V i)

def zeta (V : Vec) (a : ℝ → ℝ → ℝ) : Cone X := limit fun i => digit X (atDigits i.N a) (V i)

def information (V : Vec) : Cone X := limit fun i => info X (V i)

def SharpHeights : Prop := ∀ D, IsStep D → 0 ≤ D → ∃ᶠ z : ℝ in atTop, ∀ V, HasSize z V →
  HeightAtMost (zeta X V (count D)) ((z - deg D) * wt D + Q D)

end FontaineMazurTheory.Gaussian
