import Gln.Reciprocity.FontaineMazur.Boxes.FrobeniusModel

noncomputable section

open Real FontaineMazurTheory.Traces CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Boxes

variable {Γ : Type} [Group Γ] {W : FrobeniusSetting Γ}

structure IsLadder (S : W.Stage) (coarse : Subgroup Γ) {Ω : Type} [Finite Ω] [Nonempty Ω]
    (x : Γ → S.Point Ω) (error : ℕ → ℝ) (top : S.Point Ω) (𝒞 : Set (S.Point Ω)) : Prop where
  height : ∀ c ∈ 𝒞, S.HeightLE c 0
  norm_sq_le : ∀ c ∈ 𝒞, ‖c‖ ^ 2 ≤ log (Nat.card Ω)
  step : ∀ c ∈ 𝒞, c ≠ top → ∃ c' ∈ 𝒞, ‖c‖ ^ 2 + 1 / 2 ≤ ‖c'‖ ^ 2 ∧ ∃ g : Γ, ∀ h ∈ coarse,
    ∃ u, S.HeightLE u 0 ∧ c ∔ u = c' ∧ ∀ {p φ}, W.IsFrob p φ → -error p ≤ ⟪u, x (h * g * φ)⟫

structure IsTower (S : W.Stage) (coarse : Subgroup Γ) (C t N : ℕ) {Ω : ℕ → Type} [∀ n, Finite (Ω n)]
    [∀ n, Nonempty (Ω n)] (x : ∀ n, Γ → S.Point (Ω n)) (m : ℕ → ∀ n, S.Point (Ω n)) : Prop where
  pos : 0 < C
  level_le : S.level ≤ coarse
  log_card : ∃ κ ≤ (C : ℝ), ∀ n, log (Nat.card (Ω n)) = κ * n
  top : (∀ n, m n n = S.whole _) ∨ ∀ n, m n n = S.neg _
  invariant : ∀ n, t ≤ n → n ≤ N → ∃ H : Subgroup Γ, H.Normal ∧ S.level ≤ H ∧
    log H.index ≤ C * (n + 1) ∧ ∀ h ∈ H, ∀ g, x n (h * g) = x n g
  symmetric : ∀ n, t ≤ n → ∀ h ∈ coarse, ∃ σ : Equiv.Perm (Ω n),
    (∀ k ≤ n, S.relabel σ (m k n) = m k n) ∧ ∀ g, x n (h * g) = S.relabel σ (x n g)
  tame : ∀ n, t ≤ n → ∀ g, S.IsTame (((n : ℝ) + 2) ^ C) (x n g)
  height : ∀ n, t ≤ n → ∀ g, S.HeightLE (x n g) 0
  norm_sq_le : ∀ n, t ≤ n → ∀ g, ‖x n g‖ ^ 2 ≤ C * (t + 1)
  inner_le : ∀ k n, t ≤ k → k ≤ n → ∀ g, ⟪m n n, x n g⟫ ≤ ⟪m k n, x n g⟫
  ladder : ∀ k n, t ≤ k → k ≤ n → ∃ 𝒞, m k n ∈ 𝒞 ∧
    IsLadder S coarse (x n) (fun p => (p * ((n : ℝ) + 2)) ^ C * exp (((t : ℝ) - k) / C)) (m n n) 𝒞
  split : ∀ n, t ≤ n → n ≤ N → ∃ (D : Type) (_ : Finite D) (_ : Nonempty D) (e : Ω N ≃ Ω n × D),
    (∀ k ≤ n, S.relabel e (m k N) = S.sum (m k n) 0) ∧ ∀ g,
    dist (S.relabel e (x N g ∔ (C : ℝ≥0) • m n N)) (S.sum (x n g ∔ (C : ℝ≥0) • m n n) 0) ≤
      C * exp (((t : ℝ) - n) / C)

end FontaineMazurTheory.Boxes
