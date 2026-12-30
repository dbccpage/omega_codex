import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.BlockMatching
import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.FiniteStackApproximation
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Blocks.Bubbles.Main

noncomputable section
namespace Maass.Legs.Box
open GaussianFoundations Filter Topology Finset
open GaussianFoundations.Ideles (Place pnorm IsRadius)
open scoped Classical BigOperators

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {κ ε : ℝ}

structure Reads (u : Dial L) (X : Marked F L) (A R : Finset F) (κ : ℝ) : Prop where
  off (b) : On u.sitesᶜ (X b)
  support_subset : X.support ⊆ A
  subset : R ⊆ A
  nonempty : R.Nonempty
  eq_top : ∀ a ∈ R, X a = ⊤
  le_support : κ * #A ≤ #X.support
  le_card : κ * #A ≤ #R

theorem abs_profile_sub {𝓜 : Matrices τ F Adic.Admissible L} (H : ExactLine 𝓜) {X} {n θ θ' : ℝ} (p : 0 ≤ n) :
    |profile 𝓜 X n θ' - profile 𝓜 X n θ| ≤ |θ' - θ| := by
  rw [profile, profile, ← sub_div, abs_div, abs_of_nonneg p]
  exact div_le_of_le_mul₀ p (abs_nonneg _) ((abs_count_sub H one_pos).trans (by rw [← sub_mul, abs_mul, abs_of_nonneg p]))

theorem posDiv (𝓦 : Wide τ F L) (p : Place F) {r : ℝ} (h : 0 < r) : PosDiv ((r * Real.log (pnorm p)) • 𝓦.div (some p)) :=
  .smul ⟨𝓦.div_nonneg _, 𝓦.unit_pos.trans_eq (𝓦.divisorDegree_div _).symm⟩ (mul_pos h (GaussianFoundations.Theta.log_pnorm_pos p))

theorem abs_mass_sub {s n N m k δ : ℝ} (p : 0 < s) (q : 0 < N) (r : 0 < m) (h : |n / N * m - k| ≤ δ * k) :
    |s * n - k * (N * (s / m))| ≤ δ * (k * (N * (s / m))) := by
  rw [show s * n - k * (N * (s / m)) = (n / N * m - k) * (N * (s / m)) by field, abs_mul]
  grw [h, abs_of_pos (by positivity), mul_assoc]

theorem mean_range_le {f : ℕ → ℝ} {k m : ℕ} {c : ℝ} (p : ∀ i, 0 ≤ f i) (q : 0 < κ * m) (a : κ * m ≤ k) (b : k ≤ m) (h : ∑ i ∈ range m, f i ≤ c) :
    (∑ i ∈ range k, f i) / k ≤ c / (κ * m) :=
  div_le_div₀ ((sum_nonneg fun i _ => p i).trans h) ((sum_le_sum_of_subset_of_nonneg (range_mono b) fun i _ _ => p i).trans h) q a

namespace Reads
variable {u : Dial L} {X : Marked F L} {A R : Finset F}

theorem exists_le {𝓑 : Blocks F L} {Y : 𝓑.Line} (h : Reads u X Y.pts R κ) (e : Y.mark = X) (k : 0 < κ) {f : F → ℝ} {c : ℝ} (p : ∀ a, 0 ≤ f a) (q : 0 ≤ c)
    (l : ∑ a ∈ Y.unmarkedPoints₂, f a ≤ c * #Y.pts) : ∃ a ∈ R, a ∈ Y.unmarkedPoints₂ ∧ f a ≤ c / κ := by
  have i : R ⊆ Y.unmarkedPoints₂ := fun a m => Y.mem_unmarkedPoints₂.2 ⟨h.subset m, e ▸ h.eq_top a m⟩
  refine (exists_le_of_sum_le (g := fun _ => c / κ) h.nonempty ((sum_le_sum_of_subset_of_nonneg i fun a _ _ => p a).trans (l.trans ?_))).imp
    fun a h => ⟨h.1, i h.1, h.2⟩
  grw [sum_const, nsmul_eq_mul, ← h.le_card]; exact le_of_eq (by field)

theorem exists_cells (h : Reads u X A R κ) (m : ℕ) : ∃ k ≤ m, κ * m ≤ k ∧ |(#X.support / #A * m - k : ℝ)| ≤ 1 := by
  have n : (0 : ℝ) < #A := mod_cast (h.nonempty.mono h.subset).card_pos
  exact ⟨_, Nat.ceil_le.2 (mul_le_of_le_one_left m.cast_nonneg ((div_le_one n).2 (Nat.cast_le.2 (card_le_card h.support_subset)))),
    by grw [← Nat.le_ceil, (le_div_iff₀ n).2 h.le_support], Nat.abs_sub_ceil_le (by positivity)⟩

end Reads

variable [ExactLines] [HasBlocks] (𝓦 : Wide τ F L) (u : Dial L)

omit [HasBlocks] in
theorem count_sub_le [Scales] (two : Module.finrank ℚ F = 2) {𝓑 : Blocks F L} {Y Y' : 𝓑.Line} {X X' s m} {h : ℝ} (M : Match 𝓦 X s m Y) (M' : Match 𝓦 X' s m Y')
    (n : Y.pts.Nonempty) (n' : Y'.pts.Nonempty) (a : |Y'.share - Y.share| ≤ h)
    (b : ∀ t ∈ Set.Icc 0 1, profile 𝓦.toMatrices X' #Y'.pts t ≤ profile 𝓦.toMatrices X #Y.pts t + h) : Y'.count m 1 - Y.count m 1 ≤ 2 * h := by
  simp only [M.count_eq n fun D => Scales.out 𝓦 X D two M.s_pos, M'.count_eq n' fun D => Scales.out 𝓦 X' D two M.s_pos, ← expect_sub_distrib]
  refine expect_le (nonempty_range_iff.2 M.m_pos.ne') fun α i => expect_le nonempty_range_add_one fun l j => ?_
  have le {a : ℕ} (h : a ≤ m) : (a / m : ℝ) ≤ 1 := div_le_one_of_le₀ (mod_cast h) m.cast_nonneg
  have c : |max (α / m - l / m * Y'.share) 0 - max (α / m - l / m * Y.share) 0| ≤ h := by
    grw [abs_max_sub_max_le_abs, sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_nonneg (by positivity), le (mem_range_succ_iff.1 j), one_mul, abs_sub_comm, a]
  have := b (max (α / m - l / m * Y.share) 0) ⟨le_max_right .., max_le
    ((sub_le_self _ (by unfold Blocks.Line.share; positivity)).trans (le (mem_range.1 i).le)) zero_le_one⟩
  linarith [abs_le.1 ((abs_profile_sub (ExactLines.out 𝓦) (X := X') (#Y'.pts).cast_nonneg).trans c)]

theorem exists_profile_le (e : 0 < ε) : ∃ h > 0, ∀ {X : Marked F L} {A ρ r p θ n}, X.support ⊆ A → A.Nonempty → IsRadius A ρ r → Bubbling A ρ p θ n h →
    ∀ t ∈ Set.Icc 0 1, ∃ a ∈ A, profile 𝓦.toMatrices X #A t ≤ profile 𝓦.toMatrices (keep X (Close p θ a)) #(A.filter (Close p θ a)) t + ε := by
  obtain ⟨C, c, B⟩ : ∃ C > 0, ∀ 𝓑 : Blocks F L, 𝓑.Bubbles C := ⟨_, by positivity, fun 𝓑 => 𝓑.bubbles⟩
  obtain ⟨m, m0, small⟩ := Real.exists_nat_pos_inv_lt (by positivity : 0 < ε / 3)
  refine ⟨ε / 3 / C, by positivity, @fun X A ρ r p θ n i ne R b t ht => ?_⟩
  obtain ⟨𝓑, Y, rfl, M⟩ := exists_match 𝓦 i one_pos m0
  have near : |⌊t * m⌋₊ / (m : ℝ) - t| ≤ ε / 3 := by
    grw [div_sub' (by positivity), abs_div, mul_comm _ t, Nat.abs_floor_sub_le (mul_nonneg ht.1 m.cast_nonneg), Nat.abs_cast, one_div, small]
  have k {X} {Y : 𝓑.Line} (M : Match 𝓦 X 1 m Y) (n : Y.pts.Nonempty) :
      |rk (Y.sections m (⌊t * m⌋₊ * #Y.pts)) / #Y.pts / m - profile 𝓦.toMatrices X #Y.pts t| ≤ ε / 3 := by
    have := n.card_pos
    rw [M.rk_sections n (by simp), Nat.cast_mul, mul_div_mul_right _ _ (by positivity), div_right_comm, div_div, mul_div_cancel_left₀ _ (by positivity)]
    exact (abs_profile_sub (ExactLines.out 𝓦) (Nat.cast_nonneg _)).trans near
  obtain ⟨a, i, l⟩ := exists_le_of_sum_le (f := fun _ => rk (Y.sections m (⌊t * m⌋₊ * #Y.pts)) / #Y.pts) ne <| le_trans
    (by rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (mod_cast ne.card_ne_zero)])
    ((B 𝓑).rk_le Y R (b.line m0) (Nat.floor_le_of_le (mul_le_of_le_one_left m.cast_nonneg ht.2)))
  replace l := div_le_div_of_nonneg_right l m.cast_nonneg
  rw [add_div, mul_div_cancel_right₀ _ (by positivity), mul_div_cancel₀ _ c.ne'] at l
  exact ⟨a, i, by rw [← pts_bubble]; linarith [abs_le.1 (k M ne), abs_le.1 (k (M.bubble p θ a) (b.nonempty i))]⟩

theorem exists_bdl_near_value_ht_le_mul (k : 0 < κ) (e : 0 < ε) : ∃ C, ∀ {X : Marked F L} {A R ρ r s}, Reads u X A R κ → IsRadius A ρ r → 0 ≤ r → 0 < s →
    ∃ a ∈ R, ∃ B, Bdl B ∧ dist B (value 𝓦.toMatrices u X s a) ≤ ε ∧ ht B ≤ C * (s * r) := by
  obtain ⟨C, c, H⟩ : ∃ C > 0, ∀ 𝓑 : Blocks F L, 𝓑.Bubbles C := ⟨_, by positivity, fun 𝓑 => 𝓑.bubbles⟩
  obtain ⟨m, m0, small⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat ((C + 9) / κ)).eventually_le_const e)).exists
  refine ⟨𝓦.unit * C / κ ^ 2, @fun X A R ρ r s reads radius r0 s0 => ?_⟩
  obtain ⟨𝓑, Y, rfl, M⟩ := exists_match 𝓦 reads.support_subset s0 m0
  have ne := reads.nonempty.mono reads.subset
  have := ne.card_pos; have := 𝓦.unit_pos
  have p : 0 < κ * m := by positivity
  obtain ⟨B, b, near, low⟩ := (H 𝓑).exists_low Y m radius r0
  rw [M.size.scale_eq] at low
  obtain ⟨a, i, j, low⟩ := reads.exists_le M.mark k (fun _ => sum_nonneg fun _ _ => Degrees.ht_nonneg (b ..)) (by positivity) low
  obtain ⟨n, hi, lo, l⟩ := reads.exists_cells m
  have : NeZero n := .of_pos (Nat.cast_pos.1 (p.trans_le lo))
  have big := (one_le_inv_mul₀ p).2 lo
  obtain ⟨Z, z, h, d⟩ := exists_low_value u (ExactLines.out 𝓦) s0 big (reads.eq_top a i) reads.off (by positivity)
    (abs_mass_sub s0 (by positivity) (by positivity) (l.trans big)) (b a)
  refine ⟨a, i, Z, z, le_trans ?_ small, h.trans ((mean_range_le (fun _ => Degrees.ht_nonneg (b ..)) p lo hi low).trans_eq (by field))⟩
  grw [d, mean_range_le (fun _ => dist_nonneg) p lo hi <| (sum_le_sum fun _ _ => dist_triangle ..).trans <|
    sum_add_distrib.trans_le (add_le_add (near a j) (M.sum_dist ne (reads.eq_top a i)))]
  exact le_of_eq (by field)

theorem exists_congruent [Scales] (two : Module.finrank ℚ F = 2) (k : 0 < κ) (e : 0 < ε) : ∃ h > 0, ∀ {X : Marked F L} {A R ρ r p θ n s},
    Reads u X A R κ → IsRadius A ρ r → Bubbling A ρ p θ n h → 0 < s →
    (∀ a ∈ A, |(#(keep X (Close p θ a)).support / #(A.filter (Close p θ a)) - #X.support / #A : ℝ)| ≤ h ∧
      ∀ t ∈ Set.Icc 0 1, profile 𝓦.toMatrices (keep X (Close p θ a)) #(A.filter (Close p θ a)) t ≤ profile 𝓦.toMatrices X #A t + h) →
    ∃ a ∈ R, distAt ((h * s * n * Real.log (pnorm p)) • 𝓦.div (some p))
      (value 𝓦.toMatrices u X s a) (value 𝓦.toMatrices u (keep X (Close p θ a)) s a) ≤ ε := by
  obtain ⟨C, c, H⟩ : ∃ C > 0, ∀ 𝓑 : Blocks F L, 𝓑.Bubbles C := ⟨_, by positivity, fun 𝓑 => 𝓑.bubbles⟩
  obtain ⟨m, m0, small⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat ((C * (C + 4) / κ + 26) / κ)).eventually_le_const e)).exists
  obtain ⟨h, h0, hm⟩ : ∃ h > 0, m * h = (m : ℝ)⁻¹ := ⟨(m : ℝ)⁻¹ / m, by positivity, by field⟩
  have h1 : h ≤ (m : ℝ)⁻¹ := hm ▸ le_mul_of_one_le_left h0.le (mod_cast m0)
  refine ⟨h, h0, @fun X A R ρ r p θ n s reads radius b s0 same => ?_⟩
  obtain ⟨𝓑, Y, rfl, M⟩ := exists_match 𝓦 reads.support_subset s0 m0
  simp only [← pts_bubble] at same
  have ne := reads.nonempty.mono reads.subset
  have pos : 0 < κ * m := by positivity
  have share (a) (i : a ∈ Y.pts) : |(Y.bubble p θ a).share - Y.share| ≤ h := by
    rw [M.share_eq ne, (M.bubble p θ a).share_eq (b.nonempty i), sub_sub_sub_cancel_left, abs_sub_comm]; exact (same a i).1
  have drop : Y.drop m 1 p θ ≤ 2 * h := sub_le_iff_le_add.2 <| expect_le ne fun a i => sub_le_iff_le_add.1 <|
    count_sub_le 𝓦 two M (M.bubble p θ a) ne (b.nonempty i) (share a i) (same a i).2
  have v := posDiv 𝓦 p (mul_pos (mul_pos h0 s0) b.n_pos)
  have sum := (H 𝓑).congruent Y (g := m) (k := 1) radius (b.line (by omega)) le_rfl fun a i => (share a i).trans h1
  rw [M.size.div_eq, smul_smul, mul_one, show h * (m * (1 : ℕ)) * n * Real.log (pnorm p) * (s / m) = h * s * n * Real.log (pnorm p) by simp [field]] at sum
  generalize (h * s * n * Real.log (pnorm p)) • 𝓦.div (some p) = V at *
  obtain ⟨a, i, -, mean⟩ := reads.exists_le M.mark k (c := C * (C + 4) / m) (fun _ => expect_nonneg fun _ _ => distAt_nonneg v ..) (by positivity)
    (sum.trans (by linear_combination C * #Y.pts * (h1 + (m : ℝ) * drop + (C + 2) * hm)))
  have j := reads.subset i
  have t := reads.eq_top a i
  have := ne.card_pos; have := (b.nonempty j).card_pos
  obtain ⟨n, hi, lo, l⟩ := reads.exists_cells m
  have : NeZero n := .of_pos (Nat.cast_pos.1 (pos.trans_le lo))
  have big : 2 ≤ 2 / (κ * m) * n := by grw [← lo, div_mul_cancel₀ _ pos.ne']
  have l' : |(#(keep X (Close p θ a)).support / #(Y.bubble p θ a).pts * m - n : ℝ)| ≤ 2 := by
    grw [abs_sub_le _ _ _, l, ← sub_mul, abs_mul, (same a j).1, Nat.abs_cast, mul_comm, hm, m.cast_inv_le_one, one_add_one_eq_two]
  refine ⟨a, i, le_trans ?_ small⟩
  grw [distAt_value_le u (ExactLines.out 𝓦) s0 (one_le_two.trans big) t reads.off (by positivity)
    (abs_mass_sub s0 (by positivity) (by positivity) (l.trans (one_le_two.trans big))) (keep_eq_top t) (class_keep reads.off) (by positivity)
    (abs_mass_sub s0 (by positivity) (by positivity) (l'.trans big)) v, mean_range_le (c := C * (C + 4) / κ + 10) (fun _ => distAt_nonneg v ..) pos lo hi]
  · exact le_of_eq (by field)
  rw [expect_eq_sum_div_card, card_range, div_right_comm, div_le_div_iff_of_pos_right (by positivity)] at mean
  have := (sum_le_sum fun _ _ => (abs_sub_le_iff.1 (abs_distAt_sub_le v ..)).2).trans <|
    sum_add_distrib.trans_le (add_le_add (M.sum_dist ne t) ((M.bubble p θ a).sum_dist (b.nonempty j) (keep_eq_top t)))
  rw [sum_sub_distrib] at this; linarith

end Maass.Legs.Box
