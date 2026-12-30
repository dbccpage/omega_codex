import Gln.Reciprocity.FontaineMazur.Local.Infinity.Poles.Ideals
import Gln.Reciprocity.FontaineMazur.Windows.Points
import Gln.Reciprocity.FontaineMazur.Boxes.Local.Degeneration

open Filter Topology CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Window FontaineMazurTheory.Registers
open Real (exp log)
open FontaineMazurTheory.Local.Infinity.Poles (Ball)
open FontaineMazurTheory.Local.Lattice (levels)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Local.Infinity.Legs

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P ℚ} {X : FiltrationCone ℚ}
  (W : ReceivesPaths X G V) {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

def interval (a l : ℝ) : ModP.DigitProfile := .window 1 (exp a) (exp (a + l))

variable (X) in
structure Wide (l : ℝ) (f : Ω → ℤ) : Prop where
  nonneg : 0 ≤ l
  full : AlwaysFull X (fun _ : Unit => interval 0 l) fun o _ => f ((Placement.std Ω 0).get o)

def legs (a l : ℝ) (f : Ω → ℤ) : G.points.Point Ω := W.windowPoint (fun _ : Unit => interval a l) fun o _ => f o

def ideal (a l : ℝ) (f : Ω → ℤ) : G.points.Point Ω := legs W a l f ∔ G.points.neg Ω

def Carries {A : Type} [Add A] (c : ℕ) (f : A → ℤ) : Prop := ∃ s : Finset ℤ, s.card ≤ c ∧ ∀ x y, f (x + y) - (f x + f y) ∈ s

def value (n : ℕ) (x : Ball n) : ℤ := x.val

def spaced (n N R : ℕ) (x : Ball n × Ball N) : ℤ := value n x.1 + R * value N x.2

variable (G Ω Ω') in
def negFirstVariableNoise : G.points.Point (Ω × Ω') := G.points.sum (G.points.neg Ω) 0

structure IsLong (n N : ℕ → ℕ) : Prop where
  low : levels.Bounded fun k => n k
  high : levels.Bounded fun k => log (N k)
  le : ∀ᶠ k in atTop, 16 * n k ≤ N k ∧ k ≤ N k

def HasWindowTests (δ : Λ) : Prop := ∀ ⦃n N⦄, IsLong n N → ∀ᶠ b : ℕ → ℝ in atTop, ∃ u : ∀ k, G.points.Point (Ball (n k) × Ball (N k)),
  (levels.Bounded fun k => ‖u k‖ ^ 2) ∧ (levels.Short fun k => (G.pairingAt (exp (b k) • δ)).gap (u k) (negFirstVariableNoise G _ _)) ∧
  ∀ a l : ℕ → ℝ, levels.Bounded l → (∀ᶠ k in atTop, 0 ≤ l k ∧ b k ≤ a k ∧ a k + l k ≤ b k + N k / 4) →
    levels.Small fun k => -⟪u k, legs W (a k) (l k) (spaced (n k) (N k) (2 ^ n k))⟫

def IsBlindLowDigitIndependent (δ : Λ) : Prop := ∀ ⦃n N⦄ ⦃l : ℕ → ℝ⦄, IsLong n N → levels.Bounded l → (∀ᶠ k in atTop, 0 ≤ l k ∧ 16 * l k ≤ N k) →
  ∀ᶠ a : ℕ → ℝ in atTop, ∀ d : ℕ → ℝ, (levels.Small fun k => d k - (a k + log (N k))) →
    levels.Small fun k => -(G.pairingAt (exp (d k) • δ)).pair (negFirstVariableNoise G _ _) (legs W (a k) (l k) (spaced (n k) (N k) (2 ^ n k)))

end FontaineMazurTheory.Local.Infinity.Legs
