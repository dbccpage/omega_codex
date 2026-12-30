import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Modules
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.PresentedSheaves

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent Filter Grand Grand.Variety FormsAsCovers.Blur.True Diagonal
open QuaternionForms hiding red ulim
open scoped ENNReal NNReal
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} (Q : HodgeSquare M)

variable (M) in
abbrev Layer.shift (g : 𝔾) : M.X.Lim →ₒ M.X.Lim := UltraPower.map late (M.acts.hom g)

variable [NeZero (2 * frank n - 2)] {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n) {𝔎 ℒ Λ : Type} [Group 𝔎] [Preorder ℒ] [OrderBot ℒ] [Ring Λ]
  (𝓒 : Cells n 𝔎 ℒ) (β : Set (GL (Fin n) 𝔸))

open Layer (shift) in
structure IsBelow (r c ε : ℝ≥0∞) (b : ℚ) (𝓓 : Finset ℚ) (𝓢 : Graded (ℚ × ℚ) (Q.square mem).R) (Φ : ℚ × ℚ → ℚ × ℚ → (Q.square mem).R → M.X.Lim) (G : Gauge Λ)
    (𝓡 : Graded ℚ M.X.Lim) (N : SubquotientModule₂ ℚ M.X.Lim Λ) : Prop where
  rank {𝓡₀ : Graded ℚ M.X.Lim} {ρ : SubquotientModule₂ ℚ M.X.Lim Λ → ℝ≥0∞} {K : ℝ≥0} {μ : ℝ≥0∞} : 𝓡₀.all.Countable → (∀ g a, ∀ s ∈ 𝓡₀.sec a, shift M g s ∈ 𝓡₀.sec a) →
    𝓡₀ ≤ 𝓡 → onto Q mem true 𝓡₀.all ⊆ 𝓢.all → IsRank 𝓡₀ ρ →
    (∀ (N : SubquotientModule₂ ℚ M.X.Lim Λ) 𝒢 m, (∀ g ∈ 𝒢, g ∈ Set.Icc 0 (4 * b)) → N.Thick 𝓡₀ G M.X.geometry.toSpace 𝒢 m → ρ N ≤ K * N.mass G 𝓓) →
    (∀ g : 𝔾, g.1 ∈ β → ρ (N.along (· - 2 * b) (shift M g)) ≤ μ) → ∀ᶠ l in atTop,
      ∑ i, ρ (N.blur Φ (fun s => (Q.square mem).fst s) ((Q.square mem).eqs 𝓢 (𝓒.coset l i)) (5 * b)) ≤ r * (1 + c) * μ + K * 𝓓.card * (r * c * N.len G b + ε)
  mixed {k t : ℚ} {μ : ℝ≥0∞} : k ∈ Set.Icc 0 b → t ∈ 𝓓 → (Q.square mem).theta (k, k) ∈ 𝓢.sec (k, k) → (∀ g, shift M g (HodgeSquare.theta M γ k) ∈ 𝓡.sec k) →
    (∀ g : 𝔾, g.1 ∈ β → (N.cut {(k + k, shift M g (HodgeSquare.theta M γ k) * HodgeSquare.theta M γ k)}).len G (t - 2 * b) ≤ μ) → ∀ᶠ l in atTop,
      ∑ i, ((N.box Φ).cut (insert ((k, k), (Q.square mem).theta (k, k)) ((Q.square mem).eqs 𝓢 (𝓒.coset l i)))).len G (t, 5 * b) ≤
        r * (1 + c) * μ + (r * c * N.len G b + ε)

def Grades (𝔞 : Set ((ℚ × ℚ) × (Q.square mem).R)) (ρ : ℝ) (c ε : ℝ≥0∞) (b : ℚ) (𝓓 : Finset ℚ) (ν : ℝ) (m : ℝ≥0) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ ⦃τ 𝓢 Φ⦄, IsDirect Q mem true ν τ 𝓢 Φ → 𝔞 ⊆ 𝓢.all → (∀ t ∈ 𝓓, t ≤ τ) → ∀ ⦃ν' τ' 𝓡' π⦄, IsModel M.X ν' τ' 𝓡' π → τ ≤ τ' →
    ∀ ⦃Λ : Type⦄ [Ring Λ] (G : Gauge Λ) (P : Presentation M.X.Lim Λ k) ⦃𝓡⦄, 𝓢.Maps 𝓡 Prod.snd Φ → P.needs 𝓡 ⊆ 𝓡'.all →
      .ofReal ν' * G (⊤ : Submodule Λ P.W) ⊥ ≤ m → (∀ r, P.deg r ∈ Set.Icc 0 b) →
      (∃ g, P.IsFixed (.range Q.pair.fam) (Layer.shift M g <| HodgeSquare.theta M γ ·) δ) →
        IsBelow Q mem 𝓒 β (.ofReal (ρ * ν / (Q.square mem).vol)) c ε b 𝓓 𝓢 Φ G 𝓡 (P.sheaf π)

end FormsAsCovers.Blur.ModuleRanks
