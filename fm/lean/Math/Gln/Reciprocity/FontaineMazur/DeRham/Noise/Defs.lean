import Gln.Reciprocity.FontaineMazur.DeRham.TatePeriod.Defs
import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.MovingFamily

noncomputable section

open Real Set Discrete CatZeroCone FontaineMazurTheory.Registers FontaineMazurTheory.Registers.Point FontaineMazurTheory.DeRham.Tate
open scoped NNReal

namespace FontaineMazurTheory.DeRham.TruncatedTateFiltrationsNoise

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {K Ω V ι : Type} [Finite Ω] [Nonempty Ω]
  [AddCommGroup V] [Finite V] [Fintype ι]

def OnVar (y : Point G Ω) : Prop := ModP.DependsOnVar y.filt (Placement.std Ω 0).get

def sheetMarks (σ : K → Equiv.Perm Ω) (x : Point G Ω) (κ : K) : RealFiltration G.Sub := (relabel (σ κ)⁻¹ x).filt

structure HasSublevelCostSetClosureRules (S : Set (K → RealFiltration G.Sub)) : Prop where
  isClosed : IsClosed S
  convex : ∀ y ∈ S, ∀ y' ∈ S, ∀ s t : ℝ≥0, s + t = 1 → (fun κ => s • y κ ∔ t • y' κ) ∈ S
  perm : ∀ y ∈ S, ∀ g : LocalPerm, (fun κ => g • y κ) ∈ S
  coneAdd : ∀ y ∈ S, ∀ u, HtLE u 0 → (fun κ => y κ ∔ u) ∈ S

structure Compares (cost : ℝ → ℝ → Set (K → RealFiltration G.Sub)) (σ : K → Equiv.Perm V)
    (loss : ∀ k : ℕ, ((ZMod k)ˣ → RealFiltration G.Sub) → ℝ) (w N k : ℕ) [NeZero N] (C : ℝ) : Prop where
  isSublevelCostSetOfMarks : ∀ μ > 0, ∀ c, HasSublevelCostSetClosureRules (cost μ c)
  mem : ∀ {ι : Type} [Fintype ι] {M : ℕ} [NeZero M] (ξ : ι → V) {y : Point G (ι → ZMod M)} {μ h c : ℝ},
    N.Coprime M → OnVar y → HtLE y.filt h → 0 < μ →
    loss (N * M) ((k * μ).toNNReal • cyclotomicMarks w N y) ≤ (k * μ) ^ 2 →
    k * h + C * μ * (1 + ‖y‖ ^ 2 + log (Nat.card (ι → ZMod M))) ≤ c →
    sheetMarks (fun κ => (σ κ).prodCongr (.refl _)) (lift (seed ξ) ((k : ℝ≥0) • y)) ∈ cost μ c

structure IsTruncatedTateFamilyNoise (P : PrimeDepths Λ) (ξ : ι → V) (w : ℕ) (C n D : ℝ) (I : Set ℝ) (x : ℝ → Point G V) :
    Prop where
  contains : ∀ μ ∈ I, Integral.Contains G.points (x μ) (Integral.seeds ξ (exp D)) (C * √n)
  norm_le : ∀ μ ∈ I, ‖x μ‖ ≤ C * √D
  tails : ∀ μ ∈ I, ∀ R : ℝ≥0, 0 < R → dist (x μ).filt ((x μ).filt.truncate R) ≤ C * D / R
  htLE : ∀ μ ∈ I, HtLE (x μ).filt (C * D * μ)
  shear : ∀ μ ∈ I, G.points.move (Traces.shear id) (sum (x μ) (x μ)) ≤ C
  natural : ∀ μ (R R' : V ≃+ V), (∀ i, R (ξ i) = R' (ξ i)) → relabel R.toEquiv (x μ) = relabel R'.toEquiv (x μ)
  congruent : ∀ X ∈ I, ∀ θ > 0, ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ 3 < q ∧ q.Coprime (Nat.card V) ∧ X / q ∈ I) →
    ∑ q ∈ s, defect ((θ * X / q) • P q) (x X).filt (times (q ^ w) (x (X / q))).filt ≤
      C * X * ((θ * D + √D) * θ * Traces.weight s + D * (1 + ∑ q ∈ s, (q : ℝ)⁻¹))

end FontaineMazurTheory.DeRham.TruncatedTateFiltrationsNoise
