import Gln.Motives.AbelianVarieties.Shtukas.Theta.Germs
import Gln.Motives.AbelianVarieties.Shtukas.PrimesAndReadings.Defs
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Theta
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Finset

structure Grid where
  κ : ℝ
  η : ℝ
  m : ℕ

def Grid.HasPositiveParameters (g : Grid) : Prop := 0 < g.κ ∧ 0 < g.η

variable (W : HeightedPlaceSystem) {A Ω : Type}

def share (ω : W.Place) (Δ : ℝ) (p : Formula (W.L Ω)) : ℝ := GaussianFoundations.rk (p.eval (W.red ω Δ).sub)

structure Splits (n : ℕ) (E : ℕ → W.L Ω) : Prop where
  neutral : ∀ k < n, W.ht (E k) = 0
  sup : (range n).sup E = ⊤
  sum : ∑ k ∈ range n, GaussianFoundations.rk (E k) = 1

def graded (E : ℕ → W.L Ω) (p : Formula (W.L Ω)) : ℕ → Formula (W.L Ω)
  | 0 => .var ⊥
  | n + 1 => (graded E p n).sup (((p.inf (.var ((range (n + 1)).sup E))).sup (.var ((range n).sup E))).inf (.var (E n)))

def IsSectionHeightBound [Fintype A] (G : Germs A) (g : Grid) (P : A → ℕ → W.L Ω) (H : ℝ) : Prop :=
  ∃ h ≥ 0, (∀ a, ∀ j < g.m, W.ht (P a j) ≤ .ofReal h) ∧ g.m * g.η * (G.D * g.κ * (∫ v, G.b v) + Fintype.card A * h) ≤ H

variable (A Ω) in
structure Counts [Fintype A] where
  gen : Germs A → Grid → (A → ℕ → W.L Ω) → ℝ
  loc : W.Place → ℝ → Germs A → Grid → (A → ℕ → Formula (W.L Ω)) → ℝ
  gen_le {G g} (P Q) : g.HasPositiveParameters → gen G g P ≤ gen G g Q + g.η * ∑ a, ∑ j ∈ range g.m, GaussianFoundations.exc (P a j) (Q a j)
  loc_le {ω Δ G g} (P Q) : 0 < Δ → g.HasPositiveParameters → loc ω Δ G g P ≤
    loc ω Δ G g Q + g.η * ∑ a, ∑ j ∈ range g.m, (share W ω Δ (P a j) - share W ω Δ ((P a j).inf (Q a j)))
  loc_add_le {ω Δ G g} (P Q) : 0 < Δ → g.HasPositiveParameters → loc ω Δ G g P + loc ω Δ G g Q ≤
    loc ω Δ G g (fun a j => (P a j).inf (Q a j)) + loc ω Δ G g fun a j => (P a j).sup (Q a j)
  gen_map {G g} (e : Ω ≃ Ω) (P : A → ℕ → W.L Ω) : g.HasPositiveParameters → gen G g P ≤ gen G g fun a j => W.map e (P a j)
  gen_le_loc {ω Δ G g} (P) : 0 < Δ → g.HasPositiveParameters → gen G g P ≤ loc ω Δ G g fun a j => .var (P a j)
  liouville {G g P} {H s δ : ℝ} (w : Weight) : g.HasPositiveParameters → IsSectionHeightBound W G g P H → 0 < s → 0 < δ →
    W.weighted w {ω | gen G g P + δ < loc ω (s * w.d (W.pri ω)) G g fun a j => .var (P a j)} ≤ .ofReal (H / (s * δ))
  loc_graded {ω Δ G g n E} (P) : 0 < Δ → g.HasPositiveParameters → Splits W n E →
    loc ω Δ G g P ≤ loc ω Δ G g fun a j => graded W E (P a j) n
  loc_split {ω Δ g n E} {G : Germs A} (o : A → ℕ → ℕ) : 0 < Δ → g.HasPositiveParameters → Splits W n E → G.Regular (W.pri ω) →
    (∀ a k, o a k ≤ g.m) → loc ω Δ G g (fun a j => .var ({k ∈ range n | o a k ≤ j}.sup E)) ≤
      ∑ k ∈ range n, GaussianFoundations.rk (E k) * max (G.D * g.κ - g.η * ∑ a, (o a k : ℝ)) 0
  transport {ω Δ g C δ} {G' G : Germs A} (π : A ≃ A) (P : A → ℕ → W.L Ω) : 0 < Δ → g.HasPositiveParameters → 0 < C → 0 < δ →
    G'.Regular (W.pri ω) → G.Regular (W.pri ω) → G'.Transport G (W.pri ω) π C δ → (∀ a, Monotone (P a)) →
    loc ω Δ G' g (fun a j => .var (P (π a) j)) ≤ loc ω Δ G g (fun a j => .var (P a j)) + 2 * (G.D + G'.D) * C * Δ / δ
  peaks {ω Δ g d} {C c ε r q : ℝ} {G : Germs A} (P : A → ℕ → W.L Ω) (Q : A → W.L Ω) : 0 < Δ → g.HasPositiveParameters → 1 ≤ C → 1 ≤ c →
    W.char ω = 0 → G.Peaks (W.pri ω) d C c → 0 < ε → 2 * C * ε ≤ g.κ → Δ + c * (g.m * g.η) < ε * r / c →
    (∀ a, q ≤ GaussianFoundations.rk (Q a)) → q ≤ 1 → (∀ a a' j, d a a' ≤ r → Q a' ≤ P a j) →
    G.D * (g.κ * (q - 100 * √(c * g.κ / Δ)) - 2 * C * ε) ≤ loc ω Δ G g fun a j => .var (P a j)
  average {G g} {H s δ ε q t : ℝ} (w : Weight) (P : W.L Ω → A → ℕ → W.L Ω) (X : AlgebraicPrime → W.L Ω) : g.HasPositiveParameters →
    (∀ a j, (∀ Y, P Y a j = P ⊤ a j) ∨ ∃ e : Ω ≃ Ω, ∀ Y, P Y a j = W.map e Y) → IsSectionHeightBound W G g (P ⊤) H →
    0 < s → 0 ≤ δ → 0 ≤ ε → 0 < t → t < 1 → AlgebraicPrime.LocConst X → (∀ v, w.d v ≠ 0 → GaussianFoundations.rk (X v) ≤ q ∧ W.ht (X v) ≠ ⊤) →
    W.weighted w {ω | loc ω (s * w.d (W.pri ω)) G g (fun a j => .var (P (X (W.pri ω)) a j)) + δ <
      loc ω (s * w.d (W.pri ω)) G g fun a j => .var (P ⊤ a j)} ≤ .ofReal ε →
    ∃ Q : W.L Ω, GaussianFoundations.rk Q ≤ q / t ∧ W.ht Q ≤ .ofReal (4 * s) ∧
      gen G g (P ⊤) ≤ gen G g (P Q) + 4 * (δ + ε * (G.D * g.κ) + H / s) / (1 - t)

class HasCounts : Prop where
  out (A Ω : Type) [Fintype A] [Nonempty A] [Finite Ω] [Nonempty Ω] : Nonempty (Counts W A Ω)

end ShtukaTheory.Theta
