import Gln.Reciprocity.FontaineMazur.Ground.Limit.Defs
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.Basic

noncomputable section

open Filter Topology Real MetricLattice FontaineMazurTheory.Weil

namespace FontaineMazurTheory.FirstCurve

variable {Λ : DepthSpace}

structure IsLowStep (D : ℝ → ℝ) : Prop where
  isStep : IsStep D
  nonneg : 0 ≤ D
  le : ∀ u, D u ≤ 1 / 2

def cell (p : ℕ) (a b : ℝ) (i : ℤ) : ℝ → ℝ := block (a + i * log p) (b + i * log p)

structure RoughJets (E : Bundle Λ) (P : PrimeDepths Λ) (c : Scales ℕ) where
  one_le_factor : ∀ n, 1 ≤ c.factor n
  span : ℕ → E.Sub
  val_span_pos : ∀ n, 0 < val (span n)
  finDeg_span : ∀ n, (span n).FinDeg
  tendsto_deg_span : Tendsto (fun n => (span n).deg / (c.factor n * val (span n))) c.filter (𝓝 0)
  J : (ℝ → ℝ) → ℕ → E.Sub
  le_span : ∀ D n, J D n ≤ span n
  tendsto_val : ∀ {D}, IsLowStep D →
    Tendsto (fun n => val (J D n) / val (span n)) c.filter (𝓝 (min 1 (deg D)))
  tendsto_sup : ∀ {D D'}, IsLowStep D → IsLowStep D' →
    Tendsto (fun n => dist (J (D ⊔ D') n) (J D n ⊔ J D' n) / val (span n)) c.filter (𝓝 0)
  tendsto_cell : ∀ {p : ℕ} {a b s s' δ : ℝ} {I : Finset ℤ} {d : ℤ → ℝ} {i i' : ℤ}, p.Prime → a < b →
    b ≤ a + 1 / 2 → (∀ j ∈ I, 0 ≤ d j) → 0 ≤ s' → 0 < δ →
    δ ≤ (s - s') * exp (a + i * log p) → δ ≤ (s - s') * exp (a + i' * log p) →
    ∑ j ∈ I, d j + s ≤ 1 / (3 * log p) →
    Tendsto (fun n => lengthMod (c.factor n • δ • P p)
      (J (∑ j ∈ I, d j • cell p a b j + s' • cell p a b i') n)
      (J (∑ j ∈ I, d j • cell p a b j + s • cell p a b i) n) / (c.factor n * val (span n)))
      c.filter (𝓝 0)
  tendsto_contact : ∀ {p : ℕ} {a b s δ : ℝ}, p.Prime → a < b → b < a + log p → 0 < s →
    s ≤ 1 / (3 * log p) → 0 < δ →
    Tendsto (fun n => contact (c.factor n • δ • P p) (J (s • block a b) n)
      (J (s • block b (a + log p)) n) / (c.factor n * val (span n))) c.filter (𝓝 0)
  exists_balanced : ∀ {ν : ℝ → ℝ} {ε : ℝ}, IsBalancedDivisor ν → 0 < deg ν → deg ν < 1 → 0 < ε →
    ∃ X : ℕ → E.Sub, (∀ n, X n ≤ span n) ∧
      (∀ D, IsLowStep D → D ≤ ν →
        Tendsto (fun n => relVal (J D n) (X n) / val (span n)) c.filter (𝓝 0)) ∧
      ∀ᶠ n in c.filter, val (X n) ≤ (deg ν + ε) * val (span n) ∧
        (X n).DegGE (-(((1 - deg ν) * wt ν + ε) * (c.factor n * val (span n))))

end FontaineMazurTheory.FirstCurve
