import Gln.Motives.AbelianVarieties.Shtukas.PrimesAndReadings.Defs
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Scaling
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Real

structure Level where
  H : OpenNormalSubgroup GalQ
  S : Finset ℕ
  unram (v : AlgebraicPrime) (σ : GalQ) : v.p ∉ S → v.IsInertia σ → σ ∈ H

namespace Level
variable (K : Level)

def cost : ℝ := log K.H.toSubgroup.index + ∑ q ∈ K.S, log q

def Good (p : ℕ) : Prop := p.Prime ∧ 5 ≤ p ∧ p ∉ K.S

def Sees {X α : Type*} [SMul GalQ X] (f : X → α) : Prop := ∀ g ∈ K.H, ∀ x, f (g • x) = f x

open Classical in
def window (x : ℝ) : Finset ℕ := {q ∈ Finset.Icc ⌈x⌉₊ ⌊exp (1 / 2) * x⌋₊ | K.Good q}

def density (x : ℝ) (v : AlgebraicPrime) : ℝ :=
  if v.p ∈ K.window x then log v.p / v.p / ∑ q ∈ K.window x, log q / q else 0

end Level

variable (W : HeightedPlaceSystem) {Ω : Type}

def mean (d : AlgebraicPrime → ℝ) (s : ℝ) (C : AlgebraicPrime → W.Flag Ω) : W.Flag Ω := ((s⁻¹ : ℝ) • (W.hn fun v => ((s * d v : ℝ) • C v)))

def horizontal (w : Weight) (C : AlgebraicPrime → W.Flag Ω) (s : ℝ) (σ : GalQ) : W.Flag Ω :=
  mean W (fun v => w.d (σ⁻¹ • v)) s fun v => C (σ⁻¹ • v)

def graph (K : Level) (C : GalQ → W.Flag Ω) (x s : ℝ) (σ : GalQ) : W.Flag Ω :=
  mean W (K.density x) s fun v => C (v.frob * σ)

def distOneAt (ω : W.Place) (Δ : ℝ) (y z : W.Flag Ω) : ℝ := dist₁ ((W.red ω Δ).flag y) ((W.red ω Δ).flag z)

def Mostly (p : ℕ) (M H : ℝ) (P : W.Place → Prop) : Prop :=
  ∃ E, MeasurableSet E ∧ W.above p E ≤ .ofReal M⁻¹ ∧ (H = 0 → E = ∅) ∧ ∀ ω ∉ E, W.char ω = p → P ω

structure Marks (K : Level) (p : ℕ) (M H : ℝ) (w : Weight) (C : AlgebraicPrime → W.Flag Ω) : Prop where
  two : 2 ≤ M
  cost : K.cost ≤ M
  good : K.Good p
  log_le : log p ≤ M
  sees_d : K.Sees w.d
  sees : K.Sees C
  supp : ∃ A : Finset ℕ, (∀ v, v.p ∉ A → w.d v = 0) ∧ (∀ q ∈ A, K.Good q) ∧ p ∉ A ∧ ∑ q ∈ A, log q ≤ M
  cap (v) : C v ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)
  height (v) : W.height (C v) ≤ .ofReal H

def orbitPair (Z Z' : ℝ → GalQ → W.Flag Ω) (f : ℕ) (ω : W.Place) (Δ s : ℝ) : ℝ :=
  (∑ j ∈ .range f, GaussianFoundations.Flag.pair ((W.red ω Δ).flag (Z s (W.frob ω ^ j * W.anchor ω)))
    ((W.red ω Δ).flag (Z' s (W.frob ω ^ j * W.anchor ω)))) / f

def TheoremC : Prop := ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (K : Level) (w : Weight) (C : AlgebraicPrime → W.Flag Ω) (p : ℕ),
  K.Sees w.d → K.Sees C → (∀ v, W.height (C v) = 0) → K.Good p → (∀ v, w.d v ≠ 0 → K.Good v.p ∧ v.p ≠ p) →
  ∀ ω, W.char ω = p → ∀ s > 0, ∀ σ,
    (W.red ω 0).flag (horizontal W w C (p * s) ((W.frob ω)⁻¹ * σ)) = (W.red ω 0).flag (horizontal W w C s σ)

structure Laws (κ : ℕ) : Prop where
  pos : 0 < κ
  hor {Ω : Type} [Finite Ω] [Nonempty Ω] {K p M H w} {C : AlgebraicPrime → W.Flag Ω} {s : ℝ} :
    Marks W K p M H w C → 0 < s → H ≤ s / M ^ κ → Mostly W p M H fun ω => ∀ (j : ℕ), ∀ Δ ≤ s / M ^ κ,
      ∫ σ, distOneAt W ω Δ (horizontal W w C s σ) (horizontal W w C (p ^ j * s) ((W.frob ω ^ j)⁻¹ * σ)) ∂haar ≤ M⁻¹
  gra {Ω : Type} [Finite Ω] [Nonempty Ω] {K : Level} {p j : ℕ} {M x s : ℝ} {C : GalQ → W.Flag Ω} :
    2 ≤ M → K.cost ≤ M → K.Good p → log p ≤ M → M ^ κ ≤ x → log (p ^ j * x) ≤ M → 0 < s → K.Sees C →
    (∀ σ, (C σ ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0))) → (∀ σ, W.height (C σ) ≤ .ofReal (s / M ^ κ)) → Mostly W p M 1 fun ω => ∀ Δ ≤ s / M ^ κ,
      ∫ σ, distOneAt W ω Δ (graph W K C x s σ) (graph W K C (p ^ j * x) (p ^ j * s) ((W.frob ω ^ j)⁻¹ * σ)) ∂haar ≤ M⁻¹
  locality {Ω : Type} [Finite Ω] [Nonempty Ω] {K p M H w} {C : AlgebraicPrime → W.Flag Ω} {s Δ δ : ℝ} :
    Marks W K p M H w C → 0 < Δ → H ≤ Δ / M ^ κ → Δ ≤ s / M ^ κ → M⁻¹ ≤ δ → Mostly W p M H fun ω => ∀ γ : Ω ≃ Ω,
      ∫ t in log s..log s + log p,
          ∫ σ, distOneAt W ω Δ (horizontal W w C (exp t) σ) (W.move γ (horizontal W w C (exp t) σ)) ∂haar ≤
        log p * κ * (δ + (∫ v, w.d v * distOneAt W ω Δ (C v) (W.move γ (C v))) / δ ^ 2)
  period {Ω : Type} [Finite Ω] [Nonempty Ω] {K p M w w'} {C C' : AlgebraicPrime → W.Flag Ω} {f : ℕ} {ω ω' : W.Place} (t t' : ℝ) :
    Marks W K p M 0 w C → Marks W K p M 0 w' C' → 0 < f → (AlgebraicPrime.base p).frob ^ f ∈ K.H → W.char ω = p → W.char ω' = p →
      ∫ u in t..t + log p, orbitPair W (horizontal W w C) (horizontal W w' C') f ω 0 (exp u) =
        ∫ u in t'..t' + log p, orbitPair W (horizontal W w C) (horizontal W w' C') f ω' 0 (exp u)
  depth {Ω : Type} [Finite Ω] [Nonempty Ω] {K p M w w'} {C C' : AlgebraicPrime → W.Flag Ω} {f : ℕ} {ω : W.Place} {s Δ : ℝ} :
    Marks W K p M 0 w C → Marks W K p M 0 w' C' → 0 < f → (AlgebraicPrime.base p).frob ^ f ∈ K.H → W.char ω = p → 0 < s →
    Δ ≤ s / M ^ κ → orbitPair W (horizontal W w C) (horizontal W w' C') f ω 0 s ≤
      orbitPair W (horizontal W w C) (horizontal W w' C') f ω Δ s + M⁻¹

end Scaling

class HeightedPlaceSystem.HasScaling (W : HeightedPlaceSystem) : Prop where
  laws : ∃ κ, Scaling.Laws W κ

end ShtukaTheory
