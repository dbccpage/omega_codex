import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Moments

noncomputable section
namespace Automorphic.Fourth.Euler
open NumberField Finset Filter Real
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {a : Ideal (𝓞 F) → ℂ} {c : Place F → ℕ → ℂ} {g h : Place F → ℝ} {σ : ℝ}

def Slow (a : Ideal (𝓞 F) → ℂ) : Prop := ∃ C ≥ (0 : ℝ), ∃ B : ℕ, ∀ x ≥ 1, ∑ 𝔫 ∈ ideals F (exp x), ‖a 𝔫‖ ^ 2 ≤ C * x ^ B * exp x

theorem Slow.sum_le : Slow a → ∃ C > (0 : ℝ), ∃ B : ℕ, ∀ s > (1 : ℝ), ∀ T, ∑ 𝔫 ∈ T, ‖a 𝔫‖ ^ 2 / (𝔫.absNorm : ℝ) ^ s ≤ C * (s / (s - 1)) ^ B := by
  rintro ⟨C, p, B, le⟩
  refine ⟨(C + 1) * exp 1 * B.factorial, by positivity, B + 1, fun s l T => ?_⟩
  have z : 0 < s := by positivity
  have sum := (hasSum_choose_mul_geometric_of_norm_lt_one B (r := s⁻¹) (by rw [norm_inv, norm_of_nonneg z.le]; exact inv_lt_one_of_one_lt₀ l)).mul_left
    ((C + 1) * exp 1 * B.factorial)
  rw [← one_div_pow, show 1 / (1 - s⁻¹) = s / (s - 1) by field_simp] at sum
  rw [← sum_fiberwise_of_maps_to fun _ => mem_image_of_mem fun 𝔫 : Ideal (𝓞 F) => ⌊log 𝔫.absNorm⌋₊]
  refine (sum_le_sum fun n _ => ?_).trans (sum_le_hasSum _ (fun _ _ => by positivity) sum)
  have b : (n + 1 : ℝ) ^ B ≤ B.factorial * (n + B).choose B := mod_cast n.ascFactorial_eq_factorial_mul_choose B ▸ Nat.pow_succ_le_ascFactorial _ B
  rw [← sum_erase (a := ⊥) _ (by simp [z.ne'])]
  calc _ ≤ ∑ 𝔫 ∈ ideals F (exp (n + 1)), ‖a 𝔫‖ ^ 2 / (exp n * s ^ n) := ?_
    _ ≤ _ := by grw [← sum_div, le _ (by simp), b, exp_add, inv_pow]; field_simp; linarith [((n + B).choose B).cast_nonneg (α := ℝ)]
  refine (sum_le_sum fun 𝔫 m => ?_).trans (sum_le_sum_of_subset_of_nonneg (fun 𝔫 m => ?_) fun _ _ _ => by positivity)
  all_goals obtain ⟨o, -, rfl⟩ := (mem_erase.1 m).imp_right mem_filter.1
  · gcongr _ / ?_
    grw [rpow_def_of_pos (absNorm_pos o), pow_le_pow_left₀ z.le (by linarith [add_one_le_exp (s - 1)] : s ≤ exp (s - 1)), ← exp_nat_mul, ← exp_add, exp_le_exp]
    nlinarith [Nat.floor_le (log_natCast_nonneg 𝔫.absNorm)]
  · exact mem_ideals.2 ⟨o, le_exp_of_log_le (Nat.lt_floor_add_one _).le⟩

theorem Slow.summable (s : Slow a) (l : 1 < σ) : Summable fun 𝔫 => ‖a 𝔫‖ ^ 2 / (𝔫.absNorm : ℝ) ^ σ :=
  have ⟨_, _, _, le⟩ := s.sum_le
  summable_of_sum_le (fun _ => by positivity) (le σ l)

theorem square_mul (one : ∀ v, c v 0 = 1) (σ : ℝ) (v : Place F) (k : ℕ) (𝔫) (n : ¬v.asIdeal ∣ 𝔫) :
    ‖euler c (v.asIdeal ^ k * 𝔫)‖ ^ 2 / ((v.asIdeal ^ k * 𝔫).absNorm : ℝ) ^ σ =
      ‖c v k‖ ^ 2 / ((pnorm v : ℝ) ^ σ) ^ k * (‖euler c 𝔫‖ ^ 2 / (𝔫.absNorm : ℝ) ^ σ) := by
  rw [euler_pow_mul one n, norm_mul, map_mul, map_pow, Nat.cast_mul, mul_rpow, Nat.cast_pow, ← rpow_pow_comm] <;> first | positivity | ring

theorem Slow.summable_at (s : Slow (euler c)) (one : ∀ v, c v 0 = 1) (l : 1 < σ) (v : Place F) : Summable fun k => ‖c v k‖ ^ 2 / ((pnorm v : ℝ) ^ σ) ^ k :=
  ((s.summable l).comp_injective (Function.LeftInverse.injective (mult_pow v))).congr fun k => by
    simpa [euler_top one] using square_mul one σ v k 1 v.prime.not_dvd_one

def Sparse (g : Place F → ℝ) : Prop := ∃ C, ∀ s ∈ Set.Ioc (1 : ℝ) 2, ∀ P, ∑ v ∈ P, g v / (pnorm v : ℝ) ^ s ≤ C * (1 - log (s - 1))

theorem Sparse.add : Sparse g → Sparse h → Sparse fun v => g v + h v
  | ⟨C, a⟩, ⟨D, b⟩ => ⟨C + D, fun s m P => by simpa only [add_div, sum_add_distrib, add_mul] using add_le_add (a s m P) (b s m P)⟩

theorem Sparse.mono (sp : Sparse g) (p : ∀ v, 0 ≤ g v) {D : ℝ} (z : 0 ≤ D) (S : Finset (Place F)) (le : ∀ v ∉ S, h v ≤ D * g v) : Sparse h := by
  obtain ⟨C, b⟩ := sp
  refine ⟨D * C + ∑ v ∈ S, |h v|, fun s m P => ?_⟩
  have l : log (s - 1) ≤ 0 := log_nonpos (by linarith [m.1]) (by linarith [m.2])
  calc _ ≤ ∑ v ∈ P ∩ S, |h v| + ∑ v ∈ P \ S, D * (g v / (pnorm v : ℝ) ^ s) := ?_
    _ ≤ _ := by
      grw [← mul_sum, b s m, sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => abs_nonneg _]
      nlinarith [show 0 ≤ ∑ v ∈ S, |h v| by positivity]
  rw [← sum_inter_add_sum_sdiff P S]
  refine add_le_add (sum_le_sum fun v _ => ?_) (sum_le_sum fun v o => by grw [le v (mem_sdiff.1 o).2, mul_div_assoc])
  exact le_trans (by gcongr; exact le_abs_self _) (div_le_self (abs_nonneg _) (one_le_rpow (one_le_absNorm v.ne_bot) (zero_le_one.trans m.1.le)))

theorem Sparse.summable (sp : Sparse g) (p : ∀ v, 0 ≤ g v) (l : 1 < σ) : Summable fun v => g v / (pnorm v : ℝ) ^ σ :=
  have ⟨_, le⟩ := sp
  summable_of_sum_le (fun v => div_nonneg (p v) (by positivity)) fun P => le_trans (sum_le_sum fun v _ => div_le_div_of_nonneg_left (p v)
    (rpow_pos_of_pos (pnorm_pos v) _) (rpow_le_rpow_of_exponent_le (one_le_absNorm v.ne_bot) (min_le_left σ 2))) (le _ (by simpa) P)

theorem Slow.sparse (sl : Slow (euler c)) (one : ∀ v, c v 0 = 1) {D : ℝ} (p : 0 ≤ D) (small : ∀ v, ‖c v 1‖ ^ 2 ≤ D * pnorm v) : Sparse (‖c · 1‖ ^ 2) := by
  obtain ⟨C, z, B, le⟩ := sl.sum_le
  refine ⟨(1 + D) * (C + B), fun s ⟨l, two⟩ P => ?_⟩
  have sum := hasSum_smooth (g := fun 𝔫 => ‖euler c 𝔫‖ ^ 2 / (𝔫.absNorm : ℝ) ^ s) (by simp [euler_top one]) (square_mul one s) (sl.summable_at one l) P
  have prod := hasSum_le_of_sum_le sum fun T => (sum_map T (.subtype _) _).ge.trans (le s l _)
  have : exp ((∑ v ∈ P, ‖c v 1‖ ^ 2 / (pnorm v : ℝ) ^ s) / (1 + D)) ≤ C * (s / (s - 1)) ^ B := by
    grw [← prod, sum_div, exp_sum]
    gcongr with v
    grw [← (sl.summable_at one l v).sum_le_tsum (range 2) fun _ _ => by positivity]
    suffices ∀ x ≥ 0, x ≤ D → exp (x / (1 + D)) ≤ 1 + x by
      simpa [sum_range_succ, one] using this (‖c v 1‖ ^ 2 / (pnorm v : ℝ) ^ s) (by positivity)
        (div_le_of_le_mul₀ (by positivity) p (by grw [small, ← self_le_rpow_of_one_le (one_le_absNorm v.ne_bot) l.le]))
    intro x q b
    grw [← le_log_iff_exp_le (by positivity), ← one_sub_inv_le_log_of_pos (by positivity), ← b]
    field_simp; simp
  have q : 0 < s - 1 := by linarith
  rw [← le_log_iff_exp_le (by positivity), log_mul z.ne' (by positivity), log_pow, log_div (by positivity) q.ne', div_le_iff₀' (by positivity)] at this
  grw [this, mul_assoc, log_le_self z.le, (log_le_sub_one_of_pos (x := s) (by positivity)).trans (by linarith : _ ≤ (1 : ℝ))]
  gcongr; nlinarith [log_nonpos q.le (by linarith)]

theorem sparse_one : Sparse fun _ : Place F => 1 := by
  obtain ⟨C, p, le⟩ := card_ideals_le F
  simpa using Slow.sparse (F := F) (c := fun _ _ => 1) ⟨C, p.le, 0, fun x _ => by simpa [euler] using le _ (exp_nonneg x)⟩ (fun _ => rfl) zero_le_one
    fun v => by simpa using one_le_absNorm v.ne_bot

end Automorphic.Fourth.Euler
