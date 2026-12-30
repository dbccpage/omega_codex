import Gln.GaussianModel.Foundations.Flag.Finite
import Gln.GaussianModel.Foundations.Flag.TriangleInequality
import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.Mixture

noncomputable section
namespace GaussianFoundations.Points.Construction.SlopeInstability
open MeasureTheory Set GaussianFoundations.Flag
open scoped NNReal ENNReal
variable {α D E : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [AddCommGroup E] [Module ℝ E]

section
variable (C : α → Prop) (d : α → ℝ)

structure IsDegree : Prop where
  isLat : IsLat C
  bot : d ⊥ = 0
  super {a b} : C a → C b → d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)
  bdd : ∃ K, ∀ a, C a → d a ≤ K

structure IsClosedDegree : Prop extends IsDegree C d where
  closed (c : ℝ) : IsClosed {a | C a ∧ c ≤ d a}

def Bounded (a : α) : Prop := ∃ K, ∀ x, C x → d x ≤ d a + K * dist x a

def maximisers : Set α := {a | C a ∧ ∀ x, C x → d x ≤ d a}

def above (a b : α) (u : ℝ) : ℝ≥0∞ := ⨆ (x) (_ : C x ∧ a ≤ x ∧ x ≤ b), .ofReal (d x - d a - u * (rk x - rk a))

def below (a b : α) (u : ℝ) : ℝ≥0∞ := ⨆ (x) (_ : C x ∧ a ≤ x ∧ x ≤ b), .ofReal (d x - d b + u * (rk b - rk x))

def pieceMeanSquareSlope (a b : α) : ℝ≥0∞ := 2 * ((∫⁻ u in Ioi 0, above C d a b u) + ∫⁻ u in Iic 0, below C d a b u)

def flagDeg (F : Flag α) : ℝ := ∫ u, (d (F u) - if u ≤ 0 then d ⊤ else 0)

def weighted (F : Flag α) (a : α) : ℝ := d a + F.meanOn a

def IsMaximisingFlag (F G : Flag α) : Prop := ∀ u, IsGreatest (maximisers C fun a => weighted d F a - u * rk a) (G u)

open Classical in
def maximiserFlag (F : Flag α) : Flag α := if h : ∃ G, IsMaximisingFlag C d F G then h.choose else 0

structure Chain where
  n : ℕ
  step : ℕ → α
  isChain : Flag.Chain C step n

instance : CoeFun (Chain C) fun _ => ℕ → α := ⟨Chain.step⟩

instance : Preorder (Chain C) := .lift fun c => range c.step

variable {C}

def Chain.rank (c : Chain C) (j : ℕ) : ℝ := rk (c (j + 1)) - rk (c j)

def Chain.heat (c : Chain C) (d : α → ℝ) : ℝ≥0∞ := ∑ j ∈ .range c.n, pieceMeanSquareSlope C d (c j) (c (j + 1))

end

variable (D E) in
structure Directions where
  ev : D → Module.Dual ℝ E
  ext {g} : (∀ x, ev x g = 0) → g = 0
  mixed : D → D → LinearMap.BilinForm ℝ E
  mixed_nonneg (x v g) : 0 ≤ mixed x v g g

namespace Directions
variable (X : Directions D E)

def forms : Submodule ℝ (D → ℝ) := LinearMap.range (.pi X.ev)

def mix (P : Mixture D) : Module.Dual ℝ E := P.eval ∘ₗ .pi X.ev

def ch (x v : D) (g : E) : ℝ := X.ev x g * X.ev v g - X.mixed x v g g

end Directions

variable (α) in
structure DegreeData (X : Directions D E) where
  Fin : α → Prop
  deg : α → E
  isDegree (x) : IsDegree Fin fun a => X.ev x (deg a)
  closed (c : D → ℝ) : IsClosed {a | Fin a ∧ ∀ x, c x ≤ X.ev x (deg a)}

namespace DegreeData
variable {X : Directions D E} (V : DegreeData α X) (c : Chain V.Fin) (p : Module.Dual ℝ E)

def along (a : α) : ℝ := p (V.deg a)

def chern (j : ℕ) : E := (c.rank j)⁻¹ • (V.deg (c (j + 1)) - V.deg (c j))

def mean (f : E → ℝ) : ℝ := ∑ j ∈ .range c.n, c.rank j * f (V.chern c j)

def FiniteMeanSquareSlope : Prop := ∀ x, c.heat (V.along (X.ev x)) ≠ ∞

def heat : ℝ := (c.heat (V.along p)).toReal

def instability : ℝ := V.heat c p - V.mean c fun g => p g ^ 2

def disc (χ : D → D → ℝ) (x v : D) : ℝ := V.mean c (X.ch x v) - χ x v

def BoundedSlopes : Prop := ∀ x, Bounded V.Fin (V.along (X.ev x)) ⊥ ∧ Bounded V.Fin (V.along (X.ev x)) ⊤

structure Cools (χ : D → D → ℝ) : Prop where
  bounded : V.BoundedSlopes
  le {P : Mixture D} (positive : P.Positive X.forms) (x : D) {F G : Flag α} (finite : F.IsFinite) (mem : F.In V.Fin)
    (cooling : IsMaximisingFlag V.Fin (V.along (X.mix P)) F G) (c : Chain V.Fin) (steps : range c ⊆ range G) :
    P.eval (fun v => χ x v + V.mean c fun g => X.mixed x v g g) + flagDeg (V.along (X.ev x)) F ≤ flagDeg (V.along (X.ev x)) G

end DegreeData
end GaussianFoundations.Points.Construction.SlopeInstability
