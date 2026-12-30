import Gln.GaussianModel.SteinbergRankThree.Automorphic.PrimeMeans

noncomputable section
namespace SteinbergRankThree.Analysis.Image
open Filter Topology Finset Real
open Automorphic (mem_primes pnorm_pos two_le_pnorm tendsto_pnorm)
variable {F : Type} [Field F] [NumberField F]

variable (F) in
def most : Filter (Place F) := .comk (fun s => HasMean (s.indicator 1) (0 : ℝ)) (hasMean_indicator_zero (by simp))
  (fun _ h _ l => h.of_norm_le (.of_forall fun v => by unfold Set.indicator; split_ifs <;> simp; tauto))
  fun _ a _ b => (add_zero (0 : ℝ) ▸ a.add b).of_norm_le (.of_forall fun v => by unfold Set.indicator; split_ifs <;> simp_all)

theorem eventually_most {p : Place F → Prop} : (∀ᶠ v in most F, p v) ↔ HasMean ({v | ¬p v}.indicator 1) (0 : ℝ) := .rfl

theorem most_le : most F ≤ cofinite := fun _ m => hasMean_indicator_zero (Eventually.mono m fun _ m _ => not_not.2 m)

theorem hasMean_of_most {g : Place F → ℝ} {C} (b : ∀ v, ‖g v‖ ≤ C) (t : Tendsto g (most F) (𝓝 0)) : HasMean g 0 :=
  hasMean_zero_of_le fun ε p => ⟨_, _, ((eventually_most.1 (NormedAddGroup.tendsto_nhds_zero.1 t ε p)).const_mul C).add (hasMean_const ε), by simp,
    .of_forall fun v => by have := b v; unfold Set.indicator; split_ifs with h <;> simp at h this ⊢ <;> linarith⟩

def dampedWeight (g : Place F → ℝ) (v : Place F) : ℝ := g v / (1 + g v / pnorm v)

theorem hasMean_damp_of_bounded {g : Place F → ℝ} {C m} (p : ∀ v, 0 ≤ g v) (b : ∀ v, g v ≤ C) (h : HasMean g m) : HasMean (dampedWeight g) m := by
  refine hasMean_of_approx fun ε q => ⟨_, _, _, _, h, hasMean_const ε, by simp [q.le], le_rfl, ?_⟩
  filter_upwards [(tendsto_pnorm.const_div_atTop (C ^ 2)).eventually_le_const q] with v l
  have := p v; have := pnorm_pos v
  rw [norm_sub_rev, show g v - dampedWeight g v = g v ^ 2 / (pnorm v + g v) by unfold dampedWeight; field_simp; ring, norm_of_nonneg (by positivity)]
  exact le_trans (by gcongr; exacts [b v, by linarith]) l

theorem hasMean_zero_of_damp {g : Place F → ℝ} (p : ∀ v, 0 ≤ g v) (h : HasMean (dampedWeight g) 0) : HasMean g 0 := by
  refine (mul_zero (2 : ℝ) ▸ h.const_mul 2).of_norm_le ((tendsto_pnorm.eventually (Tendsto.eventually_le_const one_half_pos h)).mono fun v l => ?_)
  have := p v; have := pnorm_pos v; have := log_pos (one_lt_two.trans_le (two_le_pnorm v))
  grw [smul_eq_mul, ← single_le_sum (fun v _ => by have := p v; unfold dampedWeight; positivity) (mem_primes.2 le_rfl), smul_eq_mul] at l
  rw [norm_of_nonneg (p v)]; unfold dampedWeight at l ⊢; field_simp at l ⊢; nlinarith

theorem mean_rest {c e : Place F → ℝ} {m} (p : ∀ v, 0 ≤ c v) (q : ∀ v, 0 ≤ e v) (h : HasMean c m) (one : 1 ≤ m)
    (le : ∀ δ > (0 : ℝ), ∀ᶠ Q in atTop, ∀ P, (log Q)⁻¹ * ∑ v ∈ P, log (pnorm v) / pnorm v * (c v + e v) * exp (-(log (pnorm v) / log Q)) ≤ 1 + δ) :
    m = 1 ∧ HasMean e 0 := by
  have key δ (pos : (0 : ℝ) < δ) : ∀ᶠ Q in atTop, 0 ≤ (log Q)⁻¹ * mertensSum e Q ∧ (log Q)⁻¹ * mertensSum e Q * exp (-1) + m < 1 + δ := by
    obtain ⟨B, big, small⟩ := ((eventually_ge_atTop 1).and ((tendsto_exp_neg_atTop_nhds_zero.const_mul m).eventually_lt_const (u := δ / 2) (by simpa))).exists
    filter_upwards [le _ (half_pos pos), eventually_gt_atTop 1, (h.tendsto_integral₀ p (φ := fun x => exp (-x)) (b := B) (by positivity)
      (by fun_prop)).eventually_const_lt (u := m - δ / 2) (by simp; linarith)] with Q a o b
    have L := log_pos o
    refine ⟨mul_nonneg (by positivity) (sum_nonneg fun v _ => by have := q v; positivity), ?_⟩
    have a := a (primes F (Q ^ B))
    simp only [mul_add, add_mul, sum_add_distrib, smul_eq_mul] at a b
    suffices (log Q)⁻¹ * mertensSum e Q * exp (-1) ≤ (log Q)⁻¹ * ∑ v ∈ primes F (Q ^ B), log (pnorm v) / pnorm v * e v * exp (-(log (pnorm v) / log Q)) by
      linarith
    grw [← sum_le_sum_of_subset_of_nonneg (s := primes F Q) (fun v m => mem_primes.2 ((mem_primes.1 m).trans (self_le_rpow_of_one_le o.le big)))
      fun v _ _ => by have := q v; positivity, mul_assoc, mertensSum, sum_mul]
    simp only [smul_eq_mul]
    gcongr with v m
    · have := q v; positivity
    exact (div_le_one L).2 (log_le_log (pnorm_pos v) (mem_primes.1 m))
  refine ⟨one.antisymm' (le_of_forall_pos_lt_add fun δ p => (key δ p).exists.elim fun Q h => by nlinarith [exp_pos (-1), h.1, h.2]),
    NormedAddGroup.tendsto_nhds_zero.2 fun δ p => (key (δ * exp (-1)) (by positivity)).mono fun Q h => ?_⟩
  exact (norm_of_nonneg h.1).trans_lt (lt_of_mul_lt_mul_right (by linarith) (exp_nonneg (-1)))

theorem tight [HasRankin F] {S : Finset (Place F)} (A : Series S) {f : Place F → ℂ} {m} (b : ∀ v, ‖f v‖ ≤ 3) (h : HasMean (‖f ·‖ ^ 2) m) (one : 1 ≤ m)
    (t : Tendsto (fun v => ‖A.trace v - f v‖) (most F) (𝓝 0)) : HasMean (‖f ·‖ ^ 2) 1 ∧ HasMean (fun v => ‖A.trace v - f v‖ ^ 2) 0 := by
  have rankin := HasRankin.primes_le A
  generalize A.trace = a at t rankin
  let c v := if ‖a v‖ ≤ 4 then a v else 0
  have four v : ‖c v‖ ≤ 4 := by unfold c; split_ifs <;> simp [*]
  have seven v : ‖c v - f v‖ ≤ 4 + 3 := norm_sub_le_of_le (four v) (b v)
  have near := (hasMean_of_most (g := fun v => ‖c v - f v‖) (by simpa using seven) (t.congr' ((t.eventually_le_const one_pos).mono fun v l => by
    simp [c, show ‖a v‖ ≤ 4 by linarith [norm_le_norm_add_norm_sub' (a v) (f v), b v]]))).const_mul (4 + 3)
  rw [mul_zero] at near
  have mean : HasMean (‖c ·‖ ^ 2) m := hasMean_of_approx fun ε p => ⟨_, _, _, _, h, near, by simp [p.le], p.le, .of_forall fun v => by
    grw [sq_sub_sq, norm_mul, norm_of_nonneg (by positivity), norm_eq_abs, abs_norm_sub_norm_le, four, b]⟩
  obtain ⟨rfl, rest⟩ := mean_rest (e := dampedWeight fun v => ‖a v - c v‖ ^ 2) (fun _ => by unfold dampedWeight; positivity) (fun _ => by unfold dampedWeight; positivity)
    (c := dampedWeight (‖c ·‖ ^ 2)) (hasMean_damp_of_bounded (C := 4 ^ 2) (fun _ => by positivity) (fun v => by grw [four]) mean) one fun δ p => by
      filter_upwards [(tendsto_inv_atTop_nhdsGT_zero.comp tendsto_log_atTop).eventually (rankin δ p), eventually_gt_atTop 1] with Q k o P
      have L := log_pos o
      refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => ?_) (by positivity)) (k P)
      have N := pnorm_pos v
      have := one_le_exp (x := log (pnorm v) / log Q) (by positivity)
      rw [show dampedWeight _ v + dampedWeight _ v = dampedWeight (‖a ·‖ ^ 2) v by simp only [dampedWeight, c]; split_ifs <;> simp, rpow_add N, rpow_one, rpow_def_of_pos N, exp_neg]
      calc _ = log (pnorm v) * ‖a v‖ ^ 2 / (pnorm v * exp (log (pnorm v) / log Q) + ‖a v‖ ^ 2 * exp (log (pnorm v) / log Q)) := by unfold dampedWeight; field_simp
        _ ≤ log (pnorm v) * ‖a v‖ ^ 2 / (pnorm v * exp (log (pnorm v) / log Q) + ‖a v‖ ^ 2 * 1) := by gcongr
        _ = _ := by rw [mul_one]; rfl
  refine ⟨h, (((near.add (hasMean_zero_of_damp (fun _ => by positivity) rest)).const_mul 2).of_eq (fun _ => rfl) (by simp)).of_norm_le (.of_forall fun v => ?_)⟩
  grw [norm_pow, norm_norm, norm_sub_le_norm_sub_add_norm_sub (a v) (c v) (f v), add_sq_le, ← seven v]; linarith

end SteinbergRankThree.Analysis.Image
