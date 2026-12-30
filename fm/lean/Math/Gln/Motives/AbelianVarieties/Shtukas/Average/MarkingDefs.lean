import Gln.Motives.AbelianVarieties.Shtukas.Fibre.Defs
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology

def Weight.Marks (w : Weight) {α : Sort*} (C : AlgebraicPrime → α) : Prop :=
  ∃ H : OpenSubgroup GalQ, ∀ g ∈ H, ∀ v, w.d v ≠ 0 → C (g • v) = C v

section
variable {w : Weight} {α β γ : Sort*} {C : AlgebraicPrime → α} {C' : AlgebraicPrime → β}

theorem AlgebraicPrime.LocConst.marks (h : AlgebraicPrime.LocConst C) : w.Marks C := h.imp fun _ k g hg v _ => k g hg v

theorem Weight.Marks.const (a : α) : w.Marks fun _ => a := ⟨⊤, fun _ _ _ _ => rfl⟩

theorem Weight.Marks.comp (h : w.Marks C) (f : α → β) : w.Marks fun v => f (C v) :=
  h.imp fun _ k g hg v hv => congrArg f (k g hg v hv)

theorem Weight.Marks.comp₂ (h : w.Marks C) (h' : w.Marks C') (f : α → β → γ) : w.Marks fun v => f (C v) (C' v) :=
  let ⟨H, k⟩ := h; let ⟨H', k'⟩ := h'
  ⟨H ⊓ H', fun g hg v hv => by simp only [k g hg.1 v hv, k' g hg.2 v hv]⟩

end

def Fibre.Finer {I : Index} {S : I → System} (φ ψ : Fibre I S) : Prop :=
  ∀ c > 0, ∀ᶠ c' in 𝓝[>] 0, ∀ᶠ i in I.𝒰, ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (X Y : (S i).L Ω),
    GaussianFoundations.rk ((φ.red c i).sub X ⊓ (φ.red c i).sub Y) ≤ GaussianFoundations.rk ((ψ.red c' i).sub X ⊓ (ψ.red c' i).sub Y)

namespace HeightedPlaceSystem
variable (W : HeightedPlaceSystem) {I : Index} {Ω : I → Type}

theorem avg_congr {Ω : Type} {w : Weight} {s : ℝ} {C C' : AlgebraicPrime → W.Flag Ω} (h : ∀ v, w.d v ≠ 0 → C v = C' v) :
    W.avg w s C = W.avg w s C' := by
  refine congrArg (fun f => ((s⁻¹ : ℝ) • W.hn f)) (funext fun v => ?_)
  by_cases hv : w.d v = 0
  · rw [hv, mul_zero, dil_nonpos le_rfl, dil_nonpos le_rfl]
  · rw [h v hv]

def atZero (ω : I → W.Place) : ShtukaTheory.Fibre I fun i => W.R (ω i) 0 := .self I _ fun i => W.exact_zero (ω i) le_rfl

def SameAt (ω : I → W.Place) (Δ : I → ℝ) (y z : ∀ i, W.Flag (Ω i)) : Prop :=
  ∀ ε > 0, ∀ᶠ i in I.𝒰, dist ((W.red (ω i) (Δ i)).flag (y i)) ((W.red (ω i) (Δ i)).flag (z i)) ≤ ε * √(I.U i)

def Light (y : ∀ i, W.Flag (Ω i)) (H : I → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in I.𝒰, ∃ z, dist (y i) z ≤ ε * √(I.U i) ∧ W.height z ≤ .ofReal (ε * H i * √(I.U i))

def Load (μ : I → Measure W.Place) (Δ H : I → ℝ) : Prop :=
  ∀ᶠ i in I.𝒰, 0 < H i ∧ ENNReal.ofReal (H i) • μ i ≤ ENNReal.ofReal (Δ i) • volume

structure Marking (w : I → Weight) (C : ∀ i, AlgebraicPrime → W.Flag (Ω i)) : Prop where
  marks : ∀ᶠ i in I.𝒰, (w i).Marks (C i)
  tame (v : I → AlgebraicPrime) : (∀ i, (w i).d (v i) ≠ 0) → I.Tame fun i => C i (v i)

end HeightedPlaceSystem
end ShtukaTheory
