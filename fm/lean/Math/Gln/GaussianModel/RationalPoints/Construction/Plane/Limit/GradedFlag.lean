import Gln.GaussianModel.RationalPoints.Construction.Instability.CoolingProperties
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane.Limit
open MeasureTheory Set Filter Topology SlopeInstability
open GaussianFoundations.Flag hiding Chain
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {C : α → Prop} (c : SlopeInstability.Chain C) {d : α → ℝ} (F G : Flag α) (g h : ℕ → ℝ) {j : ℕ}

abbrev gr (j : ℕ) := F.map (induce (c j) (c (j + 1)))

def level (j : ℕ) : ℝ := ⨍ x, x ∂(gr c F j).law

def spread : ℝ := ∑ j ∈ .range c.n, ‖(gr c F j).shift (-g j)‖ ^ 2

def grPair : ℝ := ∑ j ∈ .range c.n, pair (gr c F j) (gr c G j)

theorem rk_top_piece (j) : rk (⊤ : Between (c j) (c (j + 1))) = c.rank j := by simp [Between.rk_def, SlopeInstability.Chain.rank, c.le_succ j]

theorem sum_norm_gr : ∑ j ∈ .range c.n, ‖gr c F j‖ ^ 2 = ‖F‖ ^ 2 := by simpa using c.isChain.grades.norm_sq F
theorem pair_le_grPair : pair F G ≤ grPair c F G := by simpa [grPair] using c.isChain.grades.pair_le F G

theorem d2_gr_le (m : j ∈ Finset.range c.n) : d2 (gr c F j) (gr c G j) ≤ d2 F G := by
  grw [← sq_le_sq₀ (by simp) (by simp), ← c.isChain.grades.d2_sq_le F G]
  simpa using Finset.single_le_sum (f := fun j => d2 (gr c F j) (gr c G j) ^ 2) (fun _ _ => sq_nonneg _) m

theorem abs_grPair_sub_le (F' G' : Flag α) : |grPair c F G - grPair c F' G'| ≤ c.n * (d2 F F' * ‖G‖ + d2 G G' * ‖F'‖) := by
  rw [grPair, grPair, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (d2 F F' * ‖G‖ + d2 G G' * ‖F'‖) fun j m => ?_).trans (by simp [mul_add]))
  have H F F' G : |pair (gr c F j) (gr c G j) - pair (gr c F' j) (gr c G j)| ≤ d2 F F' * ‖G‖ :=
    (abs_pair_sub_le ..).trans (mul_le_mul (d2_gr_le c F F' m) (by simpa [gr] using d2_gr_le c G 0 m) (by simp) (by simp))
  grw [← H, ← H, (gr c G j).pair_comm, (gr c G' j).pair_comm]; exact abs_sub_le ..

theorem grPair_mono {c c' : SlopeInstability.Chain C} (l : c ≤ c') : grPair c F G ≤ grPair c' F G := by
  refine SlopeInstability.Chain.sum_le_sum l (fun a b => pair (F.map (induce a b)) (G.map (induce a b))) (fun a => ?_) fun a b e _ p q => ?_
  · have H (X : Between a a) : X.1 = a := X.le.antisymm (by simpa using X.ge)
    rw [show F.map (induce a a) = 0 by ext; rw [H, H], pair_zero_left]
  have := RankLattice.isModular (α := α)
  have A Y Z : rk (induce a e Y ⊓ induce a e Z) ≤ rk (induce a b Y ⊓ induce a b Z) + rk (induce b e Y ⊓ induce b e Z) := by
    simp only [Between.rk_def, Between.val_inf, val_induce, inf_eq_left.2 p, inf_eq_left.2 q, inf_eq_left.2 (p.trans q)]
    have m Y : (Y ⊓ e ⊔ a) ⊓ b = Y ⊓ b ⊔ a := by rw [sup_comm, sup_inf_assoc_of_le _ p, inf_assoc, inf_eq_right.2 q, sup_comm]
    have := rk_sup_add_inf ((Y ⊓ e ⊔ a) ⊓ (Z ⊓ e ⊔ a)) b
    rw [inf_inf_distrib_right, m, m] at this
    linarith [rk_mono (sup_le (by gcongr) (by simp) : (Y ⊓ e ⊔ a) ⊓ (Z ⊓ e ⊔ a) ⊔ b ≤ (Y ⊓ e ⊔ b) ⊓ (Z ⊓ e ⊔ b))]
  have B Z : (F.map (induce a e)).meanOn (induce a e Z) ≤ (F.map (induce a b)).meanOn (induce a b Z) + (F.map (induce b e)).meanOn (induce b e Z) :=
    (integrates_meanOn ..).le ((integrates_meanOn ..).add (integrates_meanOn ..)) fun t => by
      simp only [map_apply, rk_induce p, rk_induce q, rk_induce (p.trans q)]; split_ifs <;> linarith [A (F t) Z]
  exact (integrates_pair ..).le ((integrates_pair ..).add (integrates_pair ..)) fun t => by
    simp only [map_apply, mean_induce p, mean_induce q, mean_induce (p.trans q)]; split_ifs <;> linarith [B (G t)]

theorem spread_eq : spread c F g = ‖F‖ ^ 2 - 2 * ∑ j ∈ .range c.n, g j * (gr c F j).mean + ∑ j ∈ .range c.n, c.rank j * g j ^ 2 := by
  simp only [spread, ← sum_norm_gr c F, norm_shift_sq, rk_top_piece, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr! 1; ring

theorem grPair_le {t : ℝ} (pos : 0 < t) :
    grPair c F G ≤ ∑ j ∈ .range c.n, c.rank j * (g j * h j) + (t⁻¹ + 1) * (spread c F g + spread c G h) + t * (‖F‖ ^ 2 + ‖G‖ ^ 2) := by
  simp only [spread, ← sum_norm_gr c F, ← sum_norm_gr c G, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have H (y z : Flag (Between (c j) (c (j + 1)))) : pair y z ≤ t⁻¹ * ‖y‖ ^ 2 + t * ‖z‖ ^ 2 := (pair_le y z).trans <| by
    field_simp; nlinarith [sq_nonneg (‖y‖ - t * ‖z‖), sq_nonneg ‖y‖, sq_nonneg (t * ‖z‖)]
  have A := H ((gr c F j).shift (-g j)) (gr c G j)
  have B := H ((gr c G j).shift (-h j)) (gr c F j)
  have E := (abs_le.1 (abs_pair_le ((gr c F j).shift (-g j)) ((gr c G j).shift (-h j)))).1
  simp only [pair_shift_left, pair_shift_right, mean_shift, rk_top_piece, (gr c G j).pair_comm (gr c F j)] at A B E
  linarith [sq_nonneg (‖(gr c F j).shift (-g j)‖ - ‖(gr c G j).shift (-h j)‖), sq_nonneg ‖(gr c F j).shift (-g j)‖, sq_nonneg ‖(gr c G j).shift (-h j)‖]

theorem rank_mul_level (j) : c.rank j * level c F j = (gr c F j).mean := by
  rw [← rk_top_piece, ← (gr c F j).law_univ]; exact measure_smul_average ..

theorem level_sub_le : ∑ j ∈ .range c.n, c.rank j * (g j - level c F j) ^ 2 ≤ spread c F g := Finset.sum_le_sum fun j _ => by
  have := sq_nonneg ‖(gr c F j).shift (-level c F j)‖
  simp only [norm_shift_sq, rk_top_piece, ← rank_mul_level] at this ⊢; linarith

theorem level_pow_le {k : ℕ} (i : Integrable (· ^ (2 * k)) F.law) : ∑ j ∈ .range c.n, c.rank j * level c F j ^ (2 * k) ≤ ∫ x, x ^ (2 * k) ∂F.law := by
  rw [← c.isChain.grades.integral F i]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [one_mul, ← measure_smul_average, ← rk_top_piece, ← (gr c F j).law_univ, smul_eq_mul]
  obtain e | n := eq_zero_or_neZero (gr c F j).law
  · simp only [e, measureReal_zero_apply, zero_mul, le_rfl]
  exact mul_le_mul_of_nonneg_left ((Even.convexOn_pow (𝕜 := ℝ) (even_two_mul k)).map_average_le (by fun_prop) isClosed_univ (by simp) (gr c F j).integrable
    (integrable_map _ i)) measureReal_nonneg

theorem flagDeg_le_centred (deg : IsDegree C d) (m : F.In C) (i : HasDeg d F) :
    .ofReal (2 * (flagDeg d F - ∑ j ∈ .range c.n, g j * (gr c F j).mean) - ‖F‖ ^ 2) ≤ ∑ j ∈ .range c.n, pieceMeanSquareSlope C (tilt d (g j)) (c j) (c (j + 1)) := by
  have I := (i.integrates.sub (Integrates.sum (.range c.n) fun j => (gr c F j).integrates_mean.mul (g j))).sub (integrates_norm_sq F)
  have := I.ofReal_le.trans <| lintegral_mono (g := fun u => ∑ j ∈ .range c.n, tail C (tilt d (g j)) (c j) (c (j + 1)) u) fun u => by
    let φ j := tilt d u (F u ⊓ c j) - if u ≤ 0 then tilt d u (c j) else 0
    have e : (d (F u) - if u ≤ 0 then d ⊤ else 0) - u * (rk (F u) - if u ≤ 0 then rk (⊤ : α) else 0) = φ c.n - φ 0 := by
      by_cases p : u ≤ 0 <;> simp [φ, p, tilt, deg.bot, rk_bot]; ring
    rw [sub_right_comm, e, ← Finset.sum_range_sub, ← Finset.sum_sub_distrib]
    refine (Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le (fun _ _ => ENNReal.ofReal_add_le) _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have n := deg.isLat.inf (m u) (c.mem (j + 1))
    have := ((deg.tilt (g j)).tilt u).super n (c.mem j)
    rw [inf_assoc, inf_eq_right.2 (c.le_succ j)] at this
    refine le_gain (deg.isLat.sup n (c.mem j)) le_sup_right (sup_le inf_le_right (c.le_succ j)) ?_
    simp only [φ, tilt, map_apply, rk_induce (c.le_succ j), rk_top_piece, SlopeInstability.Chain.rank] at this ⊢
    split_ifs <;> linarith
  rw [lintegral_finsetSum _ fun _ _ => by fun_prop] at this
  simp only [pieceMeanSquareSlope_eq, two_mul (∫⁻ _, _), Finset.sum_add_distrib]
  exact ofReal_le_add this this (by linarith)

end GaussianFoundations.Points.Construction.Plane.Limit
