import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.PointWeightCost.Scales

noncomputable section

namespace SteinbergRankThree.Hodge
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω}

theorem Polarised.polarised_const_rich (V : Polarised Ω) : V.const.Rich := ⟨V.packings, fun g R c h _ _ _ x => V.swaps g R c h (V.le x)⟩

namespace Points
variable (P : Points k F)

def VanishingCodimGe (X : Sys Ω) (s l Λ c : ℝ) : Prop := ∀ Q N A A' Y, k Q → Q ≠ ⊥ → sys N A = X * sys Q ⊥ → F A' → IsNew k Y →
  ∀ᶠ y in P.generic, c * exc N A ≤ exc N (Y y) + l * exc A' A + Λ * P.defect s A' Y

def Saves (X : Sys Ω) (s : ℝ) (r : ℕ) (t ε : ℝ) : Prop := ∀ (Y : Sys Ω) (l Λ c : ℝ), Y.Over k F → 0 ≤ c → 0 ≤ l → 0 ≤ Λ →
  P.VanishingCodimGe Y s l Λ c → Y.rank * (t * c - Λ * ε) ≤ (X * Y).raw k (r * l)

structure IsWeight (b : Sys Ω → ℝ) (s₀ M κ Λ : ℝ) : Prop where
  nonneg (Y) : 0 ≤ b Y
  const {Y : Sys Ω} {Q} : Y.Over k F → k Q → Q ≠ ⊥ → b (Y * sys Q ⊥) = b Y
  chain {N A C} : k N → F A → k C → C ≤ N → exc C A * b (sys C A) + exc N (A ⊔ C) * b (sys N (A ⊔ C)) ≤ exc N A * b (sys N A)
  cheap {Y : Sys Ω} {s} : Y.Over k F → s ∈ Set.Icc (s₀ / M) (s₀ * M) → ¬P.VanishingCodimGe Y s (M * κ * s ^ 2) (Λ * κ * s ^ 2) (b Y * s ^ 2)

end Points

def Polarised.Narrow (V : Polarised Ω) (X : Sys Ω) (w δ : ℝ) : Prop :=
  X.Over V.const V.field ∧ ∃ G, V.Width G w ∧ Sys.Covers V.const δ G X

structure Variety.HasCostPointCodim (V : Variety Ω) (β : ℝ) (f : Filter ℝ := atTop) : Prop where
  pos : 0 < β
  cheap {ε : ℝ} : 0 < ε → ∃ δ > 0, ∀ᶠ ρ : ℝ in atTop, ∀ R : ℝ, ∀ᶠ s in f, ∀ X, V.Narrow X (R * s) δ → ∀ ε' > 0, ∀ᶠ p in V.pads (ρ * s),
    ∀ N A C, sys N A = p.1 * X → V.const C → C ≤ N → ∃ Q A' Y, V.const Q ∧ Q ≠ ⊥ ∧ Indep N Q ∧ Indep A Q ∧ Indep C Q ∧
      V.field A' ∧ A ≤ A' ∧ IsNew V.const Y ∧ (∀ y, Y y ≤ C ⊓ Q) ∧ exc A' A ≤ ε * (exc N A * rk Q) ∧
        V.points.defect s A' Y ≤ ε' * (exc N A * rk Q) ∧
          ∀ᶠ y in V.points.generic, exc (C ⊓ Q) (Y y) ≤ β * p.2 * s ^ 2 * ((exc C A + ε * exc N A) * rk Q)
  dear {ε : ℝ} : 0 < ε → ∀ᶠ ρ : ℝ in atTop, ∀ᶠ s in f, ∃ Λ ≥ 0, ∀ᶠ p in V.pads (ρ * s),
    V.points.VanishingCodimGe p.1 s (β * p.2 * s ^ 2) (Λ * p.2) ((1 - ε) * (β * p.2 * s ^ 2))

end SteinbergRankThree.Hodge
