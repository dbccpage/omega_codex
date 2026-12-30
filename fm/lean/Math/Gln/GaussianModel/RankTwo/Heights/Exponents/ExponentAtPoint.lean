import Gln.GaussianModel.RankTwo.Heights.Exponents.LawOfLargeNumbers
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.LawOfLargeNumbers
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.PointExponent

noncomputable section
namespace RankTwoForms.Heights.Exponents
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField MeasureTheory Set

variable {K : Lin} [Tensor K] [ValuedField K] {N Γ B N' Γ' B' g : K.Sub Unit} {T : Set Site} {c d s t : ℝ}

def law (N Γ B : K.Sub Unit) : Measure ℝ := expLaw (lat N ⊔ sub B) (lat Γ)

def cdf (N Γ B : K.Sub Unit) : ℝ → ℝ := expProb (lat N ⊔ sub B) (lat Γ)

theorem cdf_mem : cdf N Γ B t ∈ Icc 0 1 := ⟨expProb_nonneg .., expProb_le_one ..⟩

theorem integrable_cdf : IntervalIntegrable (cdf N Γ B) volume s t := (monotone_expProb ..).intervalIntegrable

@[simp] theorem law_perm (p) : law (perm p N) (perm p Γ) (perm p B) = law N Γ B := by
  rw [law, law, ← expLaw_move p (_ ⊔ sub B)]; simp [move_sub]

theorem law_Iic (l : Γ ≤ N) : (law N Γ B).real (Iic t) = cdf N Γ B t := expLaw_Iic _ _ _ (by within [lat_mono l])

theorem isLaw (l : Γ ≤ N) (B) : IsLaw (law N Γ B) := by
  have f : IsFiniteMeasure (law N Γ B) := by unfold law; infer_instance
  refine ⟨le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Iic_atTop _)) fun t => ?_, ae_le_exponent ?_⟩
  · exact (law_Iic l).trans_le cdf_mem.2
  · rw [twist_zero]; exact le_sup_of_le_left (lat_mono l)

theorem len_eq_gap (l : Γ ≤ N) : len (lat Γ) (twist t (lat N) ⊔ sub B) = exc N B * gap (law N Γ B) t := by
  simpa [gap, law] using len_twist_eq_mean (lat N ⊔ sub B) (lat Γ) t (by within [lat_mono l])

theorem excMod_eq_gap (l : Γ ≤ N) (p : 0 < t) : excMod t Γ (N ⊓ B) = exc N B * gap (law N Γ B) t / t := by
  rw [← len_eq_gap l, excMod, ← len_inf_of_le (W := sub N) (by simpa), ← len_inf_of_le (W := sub N) (Z := twist t _ ⊔ _) (by simpa), twist_lat,
    Hom.map_inf, sup_inf_assoc_of_le _ inf_le_left, sup_inf_assoc_of_le _ inf_le_left, sup_comm, inf_comm, inf_comm (sub B)]

theorem gap_eq_integral (l : Γ ≤ N) (p : 0 < exc N B) (h : 0 ≤ t) : gap (law N Γ B) t = ∫ s in 0..t, cdf N Γ B s := by
  have := len_twist_eq_intervalIntegral (M := lat N ⊔ sub B) (Y := lat Γ) (by rw [twist_zero]; exact le_sup_of_le_left (lat_mono l)) h
  simpa [len_eq_gap l, p.ne', cdf] using this

theorem gens_eq_cdf : gens (twist t (lat N)) (lat Γ ⊔ sub B) = exc N B * (1 - cdf N Γ B t) := by
  simpa [gens_sup_sub, cdf] using gens_twist_eq (lat N ⊔ sub B) (lat Γ) t

theorem abs_gap_sub_le (l : Γ ≤ N) (l' : Γ' ≤ N') (p : 0 < exc N B) (p' : 0 < exc N' B') (h : ∀ t, |cdf N Γ B t - cdf N' Γ' B' t| ≤ d) (b : max s 0 ≤ c) :
    |gap (law N Γ B) s - gap (law N' Γ' B') s| ≤ c * d := by
  have := isLaw l B; have := isLaw l' B'; have := (abs_nonneg _).trans (h 0)
  obtain z | z := le_total s 0
  · have := gap_le (law N Γ B) s; have := gap_le (law N' Γ' B') s; have : 0 ≤ c * d := mul_nonneg (by grind) ‹_›
    have := @gap_nonneg (law N Γ B) s; have := @gap_nonneg (law N' Γ' B') s; grind
  rw [gap_eq_integral l p z, gap_eq_integral l' p' z, ← intervalIntegral.integral_sub integrable_cdf integrable_cdf, mul_comm]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (E := ℝ) fun t _ => h t).trans (by gcongr; grind)

theorem gens_le_add_rankModulo (M Y : K.Mod Unit) (B B') (m : M ≲ ball 0 := by within) (y : Y ≲ ball 0 := by within) : gens M (Y ⊔ sub B') ≤ gens M (Y ⊔ sub B) + exc B B' := by
  refine (gens_triangle M (Y ⊔ sub B ⊓ (M ⊔ Y)) _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [← gens_inf, ← sup_inf_assoc_of_le _ le_sup_right, inf_comm (Y ⊔ _), ← inf_assoc, inf_sup_self, gens_inf]
  · grw [sup_comm Y, gens_sup_le, gens_of_le (le_sup_left (a := Y)), add_zero, gens_anti _ (show ⊥ ⊔ sub B' ≤ Y ⊔ (Y ⊔ sub B') by simp),
      ← gens_sup_sub, gens_bot_eq_fibreRank, fibreRank_sup_sub _ _]
    gcongr; simp [span_le_iff]

theorem abs_cdf_sub_le (p : 0 < exc N B) (B' t) : |cdf N Γ B t - cdf N Γ B' t| ≤ 2 * dist B B' / exc N B := by
  have a := gens_le_add_rankModulo (twist t (lat N)) (lat Γ) B B'; have b := gens_le_add_rankModulo (twist t (lat N)) (lat Γ) B' B
  rw [gens_eq_cdf, gens_eq_cdf] at a b
  have := excess_triangle₄ N B B'; have := excess_triangle₄ N B' B; have := excess_le_dist₂ B B'; have := (excess_le_dist₂ B' B).trans_eq (dist_comm ..)
  have ⟨_, _⟩ : cdf N Γ B' t ∈ _ := cdf_mem
  have := exc_nonneg B B'
  rw [le_div_iff₀ p, ← abs_of_pos p, ← abs_mul, abs_le]; constructor <;> nlinarith

theorem abs_cdf_sub_le_red (p : 0 < exc N B) (l : g ≤ Γ) (t) : |cdf N g B t - cdf N Γ B t| ≤ exc (red Γ) (red g ⊔ red (Γ ⊓ B)) / exc N B := by
  have m := lat_mono l
  have a : gens (lat Γ) (lat g ⊔ sub B) ≤ exc (red Γ) (red g ⊔ red (Γ ⊓ B)) := by
    have : red g ⊔ red (Γ ⊓ B) ≤ fib ((lat g ⊔ sub B) ⊓ sub Γ) := sup_le (red_le_fib (by simpa)) (red_le_fib (le_inf (le_sup_of_le_right (by simp)) (by simp)))
    rw [gens_lat]; linarith [rk_mono this, rk_le_rk_add_excess (red Γ) (red g ⊔ red (Γ ⊓ B)), red.rk_eq Γ]
  have b := gens_triangle (twist t (lat N)) (lat Γ ⊔ sub B) (lat g ⊔ sub B)
  rw [gens_eq_cdf, gens_eq_cdf, gens_sup_sub, sup_right_idem] at b
  rw [abs_of_nonpos (sub_nonpos.2 (by exact expProb_mono m le_rfl)), le_div_iff₀ p]; linarith

section
variable (n : On T N) (o : On T Γ) (b : On T B) (n' : On Tᶜ N') (o' : On Tᶜ Γ') (b' : On Tᶜ B') (l : Γ ≤ N) (l' : Γ' ≤ N')
include n o b n' o' b' l l'

theorem law_mul : law (N ⊓ N') (Γ ⊓ Γ') (B ⊔ B') = law N Γ B ∗ law N' Γ' B' := by
  have := lat_mono l; have := lat_mono l'
  rw [law, ← lat_mul_lat, ← lat_mul_lat]; exact expLaw_mul_target

theorem cdf_min (e : red (Γ ⊓ N' ⊔ N ⊓ Γ') = red (Γ ⊓ N') ⊔ red (N ⊓ Γ')) (p : 0 < exc N B) (p' : 0 < exc N' B') (t) :
    cdf (N ⊓ N') (Γ ⊓ N' ⊔ N ⊓ Γ') (B ⊔ B') t = 1 - (1 - cdf N Γ B t) * (1 - cdf N' Γ' B' t) := by
  have := lat_mono l; have := lat_mono l'
  refine .trans ?_ (expProb_min (by simpa using p.ne') (by simpa using p'.ne') t)
  simp only [← mul_eq_smul]
  rw [sup_sub_mul_sup_sub, mul_sup_eq, sup_mul_eq, lat_mul_lat, lat_mul_lat, lat_mul_lat, expProb_inf_target, cdf, lat_sup e,
    ← expProb_sup_sub, ← expProb_sup_sub _ (_ ⊔ _ ⊔ (_ ⊔ _))]
  · congr 1; simp only [mul_sub_eq, sub_mul_eq, Hom.map_sup, Hom.map_inf]; order
  all_goals simp only [mul_sub_eq, sub_mul_eq, sup_le_iff, lat_le_sub_iff, sub_le_sub_iff_le, span_lat]; and_intros <;> order

end

theorem le_len_double (Γ Z : K.Sub Unit) (p : 0 ≤ c) : (1 - rk Z) * c + len (lat Γ) (sub Z ⊔ ball c) ≤
    len (lat Γ) (sub Z ⊔ ball (c + c)) + len (ball c) (lat Γ ⊔ sub Z ⊔ ball (c + c)) := by
  have t := len_target (ball c) Z p
  have a := len_sup_eq (ball c) (lat Γ) (sub Z ⊔ ball (c + c))
  rw [sup_comm (ball c), len_sup_eq _ _ _, sup_left_comm, ball_sup_ball, min_eq_left (by linarith), ← sup_assoc] at a
  rw [sup_comm] at t; simp [exc] at t; linarith

theorem tight_min {M Y C : K.Sub Unit} (l : Γ ≤ N) (l' : Γ' ≤ N') (le : Y ≤ M) (p : 0 < exc N B) (p' : 0 < exc N' B') (q : 0 < exc M C)
    (f : ∀ t, cdf M Y C t = 1 - (1 - cdf N Γ B t) * (1 - cdf N' Γ' B' t)) (z : 0 < c) (h : c ≤ d) :
    Tight (law M Y C) (c - gap (law N Γ B) c) d ((c / d) ^ 2 + 2 / c * (c + 2 * gap (law N' Γ' B') c - gap (law N' Γ' B') (2 * c))) := by
  have := isLaw le C; have := isLaw l B
  refine (tight_of_gap z h ⟨by grind [gap_le (law N Γ B) c], by simp [gap_nonneg]⟩).mono ?_
  gcongr _ + _ * ?_
  simp (disch := positivity) only [gap_eq_integral le q, gap_eq_integral l p, gap_eq_integral l' p']
  have m (t) : cdf N Γ B t ≤ cdf M Y C t ∧ cdf N' Γ' B' t ≤ cdf M Y C t ∧ cdf M Y C t ≤ cdf N Γ B t + cdf N' Γ' B' t := by
    have ⟨_, _⟩ : cdf N Γ B t ∈ _ := cdf_mem; have ⟨_, _⟩ : cdf N' Γ' B' t ∈ _ := cdf_mem
    rw [f]; and_intros <;> nlinarith
  have u := intervalIntegral.integral_mono z.le integrable_cdf integrable_cdf fun t => (m t).1
  have v := intervalIntegral.integral_mono (show c ≤ 2 * c by linarith) integrable_cdf integrable_cdf fun t => (m t).2.1
  have w := intervalIntegral.integral_mono z.le integrable_cdf (integrable_cdf.add integrable_cdf) fun t => (m t).2.2
  rw [intervalIntegral.integral_add integrable_cdf integrable_cdf] at w
  simp only [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := c) (c := 2 * c) integrable_cdf integrable_cdf]
  rw [abs_of_nonpos (by linarith)]; linarith

end RankTwoForms.Heights.Exponents
