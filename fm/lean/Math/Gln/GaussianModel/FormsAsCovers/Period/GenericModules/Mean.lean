import Gln.GaussianModel.FormsAsCovers.Period.GenericModules.Length
import Gln.GaussianModel.FormsAsCovers.Period.GenericModules.Filtrations

noncomputable section
namespace FormsAsCovers.Period.Pieces
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub MeasureTheory Filter Topology
open GaussianFoundations.Rules (Thin mass)
open Finset
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {Z : Flow} {A : Type} {B : Box Ω Z A} {P'' P' P N' N W : Ω.Sub Unit}
  {φ χ f : Z → ℝ} {E E' : Set Z} {s : Finset A} {σ : Z} {δ ε : ℝ}

theorem abs_sum_sub_le {t : Finset ℕ} {x y b : ℕ → ℝ} (h : ∀ i, |x i - y i| ≤ b i) : |∑ i ∈ t, x i - ∑ i ∈ t, y i| ≤ ∑ i ∈ t, b i := by
  rw [← sum_sub_distrib]; exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => h i)

theorem coupling (t : Finset ℕ) {g μ ν : ℕ → ℝ} {ρ d : ℕ → ℕ → ℝ} {M : ℝ} (pos : ∀ i j, 0 ≤ ρ i j) (u : ∀ i, ∑ j ∈ t, ρ i j ≤ μ i)
    (v : ∀ j, ∑ i ∈ t, ρ i j ≤ ν j) (b : ∀ i, |g i| ≤ M) (l : ∀ i j, |g i - g j| ≤ d i j) : |∑ i ∈ t, g i * μ i - ∑ j ∈ t, g j * ν j| ≤
    M * (∑ i ∈ t, μ i + ∑ j ∈ t, ν j - 2 * ∑ i ∈ t, ∑ j ∈ t, ρ i j) + ∑ i ∈ t, ∑ j ∈ t, d i j * ρ i j := by
  have k {x y : ℕ → ℝ} (h : ∀ i, y i ≤ x i) : |∑ i ∈ t, g i * x i - ∑ i ∈ t, g i * y i| ≤ M * (∑ i ∈ t, x i - ∑ i ∈ t, y i) := by
    rw [← sum_sub_distrib x, mul_sum]
    exact abs_sum_sub_le fun i => by have := sub_nonneg.2 (h i); grw [← mul_sub, abs_mul, abs_of_nonneg this, b]
  have w : |∑ i ∈ t, ∑ j ∈ t, g i * ρ i j - ∑ i ∈ t, ∑ j ∈ t, g j * ρ i j| ≤ ∑ i ∈ t, ∑ j ∈ t, d i j * ρ i j :=
    abs_sum_sub_le fun i => abs_sum_sub_le fun j => by have := pos i j; grw [← sub_mul, abs_mul, abs_of_nonneg this, l]
  have u := k u; have v := k v
  rw [sum_comm (f := fun j i => ρ i j)] at v; rw [sum_comm (f := fun i j => g j * ρ i j)] at w
  simp only [← mul_sum, abs_le] at u v w ⊢; constructor <;> linarith

namespace Box
variable (B) in
theorem exists_lipschitz (c : Continuous f) (pos : 0 < ε) : ∃ s, ∃ C > 0, (∀ σ ∈ tsupport B.ψ, |f σ| ≤ C) ∧
    ∀ σ ∈ tsupport B.ψ, ∀ z ∈ tsupport B.ψ, |f σ - f z| ≤ ε + C * B.gap s σ z := by
  have k := B.profile.3.isCompact
  obtain ⟨M, p, b⟩ := (k.image c).isBounded.exists_pos_norm_le
  simp only [Set.forall_mem_image, Real.norm_eq_abs] at b
  obtain ⟨s, r, q, h⟩ := B.exists_gap ((k.prod k).inter_right (isClosed_le (continuous_const (y := ε)) (c.fst'.sub c.snd').abs))
    fun p m e => pos.not_ge (by simpa [e] using m.2)
  refine ⟨s, max M (2 * M / r), by positivity, fun σ m => le_max_of_le_left (b m), fun σ m z n => ?_⟩
  have : 0 ≤ B.gap s σ z := sum_nonneg fun _ _ => norm_nonneg _
  obtain l | l := le_total |f σ - f z| ε
  · exact le_add_of_le_of_nonneg l (by positivity)
  · have h : r ≤ B.gap s σ z := h (σ, z) ⟨⟨m, n⟩, l⟩
    grw [← le_max_right, ← h, abs_sub, b m, b n]; rw [div_mul_cancel₀ _ q.ne']; linarith

def Graded.sample (G : B.Graded) (S : B.Slices δ) (f : Z → ℝ) : ℝ :=
  ∑ j ∈ range S.n, f (S.σ j) * (rk (G.sub (B.K (S.φ j))) - rk (G.sub (B.K (S.φ (j + 1)))))

theorem Graded.mean_near (G : B.Graded) (S : B.Slices δ) (c : Continuous f) (h : ∀ z ∈ tsupport B.ψ, ∀ σ, dist z σ ≤ δ → |f z - f σ| ≤ ε) :
    |G.value (B.mean f) / mass B.ψ - G.sample S f| ≤ ε * ‖G.total‖ := by
  have a := B.isAdditive_mean c
  simp only [sample, G.rk_sub_sub, mul_sum, value, sum_div, norm_total]
  rw [sum_comm]; refine abs_sum_sub_le fun i => ?_
  have m := G.isMod i
  have r := sum_cell (P' := G.bot i) (P := G.top i) (fun j => B.K (S.φ j)) S.n
  conv_rhs at r => simp only [cell, S.zero, S.last, K_zero, K_whole, inf_top_eq, inf_bot_eq, sub_self, sub_zero]
  rw [(G.splits i).norm_eq, ← r, a.eq_sub m, ← S.value_graded a m.1, ← S.value_graded a m.2]
  simp only [value, of_n, of_top, of_bot]
  rw [← sum_sub_distrib, sum_div, mul_sum]
  refine abs_sum_sub_le fun j => ?_
  have l := S.layer j; have u := S.isMod m.1 j
  have k : B.IsMod (S.piece (G.bot i) j) (S.piece (G.top i) j) := ⟨u.2, (S.isMod m.2 j).2, sup_le_sup_right (inf_le_inf_right _ m.le) _⟩
  have e : cell (G.bot i) (G.top i) (B.K (S.φ (j + 1))) (B.K (S.φ j)) = B.len (S.piece (G.bot i) j) (S.piece (G.top i) j) / mass B.ψ := by
    rw [len, mul_div_cancel_left₀ _ B.pos.ne', cell, Slices.piece, Slices.piece]; linarith [isAdditive_rk.step m.1 l, isAdditive_rk.step m.2 l]
  rw [a.add u k, add_sub_cancel_left, e, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos B.pos, div_le_div_iff_of_pos_right B.pos]
  refine k.integral_near l.left l.right l.le' l.le u.le (S.piece_le ..) c fun z n =>
    h z (subset_tsupport _ fun e => n ?_) _ (l.thin.near (sub_ne_zero.2 n.symm))
  linarith [l.left.1 z, l.left_le z, l.le z, show B.ψ z = 0 from e]

theorem Graded.Alike.sample_near {G H : B.Graded} {η C : ℝ} (h : G.Alike s η H) (S : B.Slices δ) (pos : 0 < ε) (q : 0 < C)
    (b : ∀ i, |f (S.σ i)| ≤ C) (lip : ∀ i j, |f (S.σ i) - f (S.σ j)| ≤ ε + C * B.gap s (S.σ i) (S.σ j)) : |G.sample S f - H.sample S f| ≤
    ε + C * ((S.n * S.n + 1) * η) + 2 * C * ∑ i ∈ range S.n, B.stray s (S.σ i) (B.K (S.φ (i + 1))) (B.K (S.φ i)) := by
  obtain ⟨θ, o, t, l⟩ := h
  have le i := (S.isMod_K i).le
  have total (G : B.Graded) : ∑ i ∈ range S.n, (rk (G.sub (B.K (S.φ i))) - rk (G.sub (B.K (S.φ (i + 1))))) = ‖G.total‖ :=
    (sum_range_sub' (fun i => rk (G.sub (B.K (S.φ i)))) _).trans (by simp [S.zero, S.last, G.sub_top])
  have k := coupling (range S.n) (ρ := G.moved H S θ) (fun i j => cell_nonneg (G.sub_mono (le i)) (H.back_mono (le j)))
    (fun i => (sum_cell (fun j => H.back θ (B.K (S.φ j))) _).trans_le (cell_le (G.sub_mono (le i))))
    (fun j => (sum_cell' (fun j => G.sub (B.K (S.φ j))) _).trans_le ((cell_le (H.back_mono (le j))).trans (H.rk_back_le (le j)))) b lip
  refine k.trans ?_
  simp only [total, add_mul ε, sum_add_distrib, mul_assoc C, ← mul_sum, G.sum_moved H S t]
  have u := rank_mul_le_right (H.total * θ) G.total; have v := rank_mul_le_left H.total (θ * G.total)
  rw [← mul_assoc] at v; rw [t] at u v
  have d : 0 ≤ ‖G.total‖ + ‖H.total‖ - 2 * ‖θ‖ := by linarith only [u, v]
  have x : 0 ≤ C * (S.n * S.n * (‖G.total‖ + ‖H.total‖ - 2 * ‖θ‖) + ∑ a ∈ s, ‖θ * G.act a - H.act a * θ‖) :=
    mul_nonneg q.le (add_nonneg (mul_nonneg (mul_self_nonneg _) d) (sum_nonneg fun _ _ => norm_nonneg _))
  linear_combination x + C * G.sum_gap_moved H S o s + C * (S.n * S.n + 1) * l + ε * Laurent.rank_le_one θ

theorem isContinuous_mean (c : Continuous f) : B.IsContinuous (B.mean f) := fun ε _ => by
  have := B.pos
  obtain ⟨ε, pos, rfl⟩ : ∃ x > 0, ε = 6 * x * mass B.ψ := ⟨ε / 6 / mass B.ψ, by positivity, by field_simp⟩
  obtain ⟨s, C, q, b, lip⟩ := B.exists_lipschitz c pos
  obtain ⟨δ, p, h⟩ := Metric.uniformity_basis_dist_le.mem_iff.1
    (B.profile.3.isCompact.uniformContinuousAt_of_continuousAt f (fun _ _ => c.continuousAt) (Metric.dist_mem_uniformity pos))
  obtain ⟨S, small⟩ := B.exists_slices s p (div_pos pos q)
  have near (G : B.Graded) := abs_le.1 <| (G.mean_near S c fun z m σ d => le_of_lt (@h (z, σ) d m)).trans (mul_le_of_le_one_right pos.le (rank_le_one _))
  refine ⟨s, ε / C / (S.n * S.n + 1), by positivity, fun G H l => ?_⟩
  have m i := subset_tsupport B.ψ (S.pos i).ne'
  have k := l.sample_near S pos q (fun i => b _ (m i)) fun i j => lip _ (m i) _ (m j)
  rw [mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ q.ne', abs_le] at k; rw [le_div_iff₀ q] at small
  rw [← div_le_iff₀ this, ← abs_of_pos this, ← abs_div, sub_div, abs_le]
  constructor <;> linarith only [k, near G, near H, small]

end Box
end FormsAsCovers.Period.Pieces
