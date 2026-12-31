import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frame.SumIntersectionWords
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Defs
import Gln.Reciprocity.FontaineMazur.Extension.Metric.Defs

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} (P : PrimeDepths Λ) (𝓠 : Filter ℕ) (A F : ℝ → G.Sub) (S : ℕ → ℝ → ℝ → G.Sub)

variable (G) in
def place (s e : ℕ) : Embedding G.toBundle G.toBundle := G.copy₂ (Sum.inl_ne_inr : (.inl s : ℕ ⊕ ℕ) ≠ .inr e)

variable (G) in
def onSamples {s s' : ℕ} (h : s ≠ s') : Embedding G.toBundle G.toBundle :=
  G.copy₂ (Sum.inl_injective.ne h : (.inl s : ℕ ⊕ ℕ) ≠ .inl s')

def branchLetter {κ : Type*} (V : ℕ → ℝ → G.Sub) (c : κ → ℝ) (a : ℕ × ℕ × κ) : G.Sub :=
  (place G a.1 a.2.1).sub (V a.1 (c a.2.2))

def IsFrameOrHighLevelSample (m₀ : ℕ) (V : ℝ → G.Sub) : Prop := V = F ∨ ∃ m ≥ m₀, ∃ u, V = S m u

structure Exchangeable : Prop where
  given : Algebraic P ⊤ 𝓠 A
  frame : Algebraic P ⊤ 𝓠 F
  rational : ∀ m c, Rational P ⊤ fun u => S m u (u + c)
  exchange : ∀ {κ : Type} (Φ : Word (ℕ × ℕ × κ)), ∀ ε > (0 : ℝ), ∃ m₀, ∀ (c : κ → ℝ) (V : ℕ → ℝ → G.Sub) (o : ℕ),
    (∀ s, IsFrameOrHighLevelSample F S 0 (V s)) → IsFrameOrHighLevelSample F S m₀ (V o) →
    |val (Φ.eval (branchLetter V c)) -
      val (Φ.eval (branchLetter (Function.update V o fun v => G.tensor.right (A v)) c))| ≤ ε

structure IsFrame {μ : Measure ℝ} (D : Grading G.Sub μ) : Prop extends Exchangeable P 𝓠 A F S where
  distance : G.IsDistance D
  splits : ∀ {s s'} (h : s ≠ s') (r e u) {Ω}, MeasurableSet Ω → (place G r e).sub (F u) ≤
    (place G r e).sub (F u) ⊓ (onSamples G h).sub (D Ω) ⊔ (place G r e).sub (F u) ⊓ (onSamples G h).sub (D Ωᶜ)
  mean_inf : ∃ z : RealFiltration G.Sub, (∀ t, z.step t = D (Iic (2 * (val (F 0) - t)))) ∧ ∀ {s s'} (h : s ≠ s') (u), ∀ n > 0,
    dist (runningMean (fun e => .indicator ((place G s e).sub (F u) ⊓ (place G s' e).sub (F u))) n)
      ((onSamples G h).filt z) ^ 2 ≤ 1 / (n : ℕ)
  mean_sup : ∃ z : RealFiltration G.Sub, (∀ t, z.step t = D (Ici (2 * (t - val (F 0))))) ∧ ∀ {s s'} (h : s ≠ s') (u), ∀ n > 0,
    dist (runningMean (fun e => .indicator ((place G s e).sub (F u) ⊔ (place G s' e).sub (F u))) n)
      ((onSamples G h).filt z) ^ 2 ≤ 1 / (n : ℕ)

end FontaineMazurTheory.Monodromy
