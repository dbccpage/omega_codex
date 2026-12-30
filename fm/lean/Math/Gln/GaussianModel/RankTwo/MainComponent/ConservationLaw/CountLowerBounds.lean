import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.RankAsLengthLimit

noncomputable section
namespace RankTwoForms.Component.JetRanks
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Polynomial Points.Grid
open Integers.Orbits (Ordinary)
open GaussianFoundations.Motives (Qbar)
open Module (End)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {B : Primes τ} {𝒜 : Ordinary Q R K} {M n : ℕ}
  {E : Plane B 𝒜 M} {ι κ μ ρ γ : Type} [Finite ι] [Finite κ] [Finite μ] {ε : ℝ} {i w σ : ℝ} [Fintype γ] [PolyClosed R] [Q.Linear]

theorem Disc.le_count' (G : Disc E γ ε) [g : G.Good] (h : ∀ c, rk (G.A c) ≤ 1 - σ) {k} (le : k ≤ Fintype.card γ) (lt : k * ε < i) (fit : k * ε ≤ Nat.card κ) :
    σ * (k * ε) ≤ G.count κ (ball 0) i := by
  obtain ⟨C, -, rfl⟩ := exists_subset_card_eq le
  have p := mul_pos (sub_pos.2 lt) E.unit_pos; have := g.pos
  have a := G.le_len_level' (ball 0) h p.le le_rfl fit
  have b := len_sup_twist_mono (inf_le_left (a := (ball 0).pow κ) (b := G.level κ (ball 0) univ (#C * ε * E.unit)))
    (sup_le (G.tail_le_level (s := C) (ball 0) (le_trans (by positivity) lt.le)) (Disc.rel_le_level ..)) p.le within_of_full
  rw [sup_of_le_left (by rw [Hom.map_inf, Disc.twist_level]; exact inf_le_of_right_le (Disc.level_mono _ _ (subset_univ _) (by linarith)))] at b
  rw [← add_mul, sub_add_cancel] at a
  exact le_of_mul_le_mul_left (le_trans (by linarith) (b.trans (len_sup_twist_le _ _ p.le))) p

theorem Disc.le_count (G : Disc E γ ε) [g : G.Good] (h : ∀ c, rk (G.A c) = 1 - σ) {k} (le : k ≤ Fintype.card γ) (lt : k * ε < i) (fit : k * ε ≤ Nat.card κ) :
    σ * (k * ε) ≤ G.count κ (ball 0) i := G.le_count' (h · |>.le) le lt fit

theorem Mesh.sum_count_le (G : Mesh E ρ γ n ε) [G.Good] {s : Finset ρ} (fit : Fintype.card γ * ε < Nat.card κ) (z : 0 ≤ i) (mass : #s * (n : ℝ)⁻¹ ≤ w) (one : w ≤ 1)
    {J : ℕ} (l : i + J * Nat.card μ ≤ Nat.card κ) :
    (n : ℝ)⁻¹ * ∑ r ∈ s, ((G.disc r).count κ (ball 0) (i + J * Nat.card μ) - (G.disc r).count κ (ball 0) i) ≤ J * G.rank μ (G.window κ μ i) w s := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Nat.cast_succ, add_one_mul, ← add_assoc] at l ⊢
    have a := ih (le_trans (by simp) l); have le : i ≤ i + J * Nat.card μ := le_add_of_nonneg_right (by positivity)
    generalize i + J * Nat.card μ = j at l a le ⊢
    have t (j r) := tendsto_gens ((ball 0).pow κ) (tail 𝒜 κ j (ball 0) ⊔ sub ((G.disc r).rel κ))
    have := le_of_tendsto_of_tendsto ((tendsto_finsetSum s fun r _ => (t (j + Nat.card μ) r).sub (t j r)).const_mul (n : ℝ)⁻¹) (G.tendsto_rank (w := w) s fit (z.trans le) l) <|
      eventually_mem_nhdsWithin.mono fun θ (p : 0 < θ) => by
        simp only [← sub_div, ← sum_div, ← mul_div_assoc]; gcongr ?_ / _
        refine le_trans (le_of_eq (congrArg _ (sum_congr rfl fun r _ => ?_))) (G.sum_le_len _ _ mass one)
        have : tail 𝒜 κ (j + Nat.card μ) (ball 0) ≤ tail 𝒜 κ j (ball 0) := by unfold tail; gcongr; simp
        rw [len_eq_of_le_left (Y := tail 𝒜 κ j (ball 0)) inf_le_left _ within_of_full]
        simp only [twist_ball, ball_pow, add_zero, sup_comm (ball θ), ← sup_assoc, sup_of_le_left this, add_sub_cancel_left]
    simp only [Disc.count, sum_sub_distrib] at a this ⊢; linarith [G.rank_anti (μ := μ) (w := w) s fit z le]

end RankTwoForms.Component.JetRanks
