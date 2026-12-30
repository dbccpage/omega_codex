import Gln.GaussianModel.RankTwo.Automorphic.CharacterFamilies.OffDiagonalTerms
import Gln.GaussianModel.RankTwo.Automorphic.CharacterFamilies.Kernel

noncomputable section
namespace Automorphic.Family
open NumberField Finset Filter ComplexConjugate
open Real (exp log)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {b : Ideal (𝓞 F) → ℂ} {𝔫 : Ideal (𝓞 F)} {φ : (InfinitePlace F → ℂ) → ℂ} {B T x : ℝ}

theorem norm_term_le : ‖term b B T x 𝔫‖ ≤ ‖b 𝔫‖ / √(𝔫.absNorm : ℝ) := by
  have (s : ℝ) : ‖(bump s : ℂ)‖ ≤ 1 := by
    rw [bump, Complex.norm_of_nonneg (expNegInvGlue.nonneg _), expNegInvGlue]
    split_ifs with h
    exacts [zero_le_one, by simpa using le_of_not_ge h]
  grw [term, norm_mul, norm_mul, this, Complex.norm_exp_ofReal_mul_I, norm_div, Complex.norm_of_nonneg (by positivity), mul_one, mul_one]

theorem IsKernel.diagonal (h : IsKernel φ) (wil : WiltonBound b) (mom : Moment b 1) : Diagonal b := by
  obtain ⟨N, est⟩ := h.all_classes wil
  obtain ⟨C, mom⟩ := mom 1 one_pos
  filter_upwards [eventually_ge_atTop (2 * N + 5)] with k big
  filter_upwards [eventually_ne_atTop 0] with l z R
  filter_upwards [h.family (5 * l + 3) z, (ideals F R).eventually_all.2 fun 𝔯 m => est 𝔯 (mem_ideals.1 m).1, eventually_ge_atTop 2,
    eventually_ge_atTop C, eventually_ge_atTop (exp 1)] with B fam est two large e
  choose X ker using fam
  refine ⟨X, fun T height x pos 𝔯 m c => ?_⟩
  have one : 1 ≤ B := by linarith
  have r := (mem_ideals.1 m).1
  have lg := (Real.le_log_iff_exp_le (by positivity)).2 e
  have pow (n : ℕ) : B ^ n = exp (n * log B) := by rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  have short : exp x ≤ (B ^ l) ^ 2 := by grw [← pow_mul', pow, pos.2]; gcongr; simp
  have S : Setting φ b T x (B ^ l) X := by
    refine ⟨one, (le_self_pow₀ one (by omega)).trans height.1, by grw [pow, pos.1], short, _, ?_, ker⟩
    have : ∑ 𝔪 ∈ ideals F (exp (x + 1)), ‖term b B T x 𝔪‖ ≤ (∑ 𝔪 ∈ ideals F (exp (x + 1)), ‖b 𝔪‖ ^ 1 / 𝔪.absNorm) * exp (x + 1) := by
      rw [sum_mul]
      refine sum_le_sum fun 𝔪 m => ?_
      have := one_le_absNorm (mem_ideals.1 m).1
      grw [norm_term_le, ← (mem_ideals.1 m).2, div_mul_cancel₀ _ (by positivity), ← Real.one_le_sqrt.2 this]; simp
    grw [this, mom _ (Real.one_le_exp (by grw [← pos.1]; positivity)), large, Real.rpow_one, show exp (x + 1) ≤ (B ^ l) ^ 2 * B by grw [Real.exp_add, short, e], Real.exp_add, short, e]
    exact le_of_eq (by field_simp; ring)
  set L := ⨆ 𝔫 : ideals F (𝔯.absNorm * exp (x + 1)), ‖c 𝔫‖
  have p : 0 ≤ L := Real.iSup_nonneg fun _ => norm_nonneg _
  refine .trans (sum_le_sum fun 𝔮 _ => (congrArg norm ?_).le) ((est 𝔯 m S (le_self_pow₀ one z) (ideals F (𝔯.absNorm * exp (x + 1)))
    (term c B T (x + log 𝔯.absNorm)) (L / exp ((x - 1) / 2)) (by positivity) (fun 𝔫 m => ?_) fun _ => of_term_ne_zero one).trans ?_)
  · simp only [excess, mul_sub, sum_sub_distrib]
    congr 1
    · simp only [mean, twistedIdealSum, map_mul, map_sum, mul_sum, sum_mul, sum_comm (s := (univ : Finset (X 𝔮).ι))]
      rw [sum_comm]; congr! 3; ring
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun 𝔪 m => ?_
    have : 𝔯 * 𝔪 ∈ ideals F (𝔯.absNorm * exp (x + 1)) :=
      mem_ideals.2 ⟨mul_ne_zero r (mem_ideals.1 m).1, by grw [map_mul, Nat.cast_mul, (mem_ideals.1 m).2]⟩
    simp [this]
  · by_cases o : term c B T (x + log 𝔯.absNorm) 𝔫 = 0
    · rw [o, norm_zero]; positivity
    obtain ⟨n, le⟩ := of_term_ne_zero one o
    refine norm_term_le.trans (div_le_div₀ p (Finite.le_ciSup (fun 𝔫 : ideals F _ => ‖c 𝔫‖) ⟨𝔫, m⟩) (Real.exp_pos _) ?_)
    rw [← Real.exp_log (absNorm_pos n), ← Real.exp_half]
    gcongr; linarith [le_of_abs_le le, Real.log_natCast_nonneg 𝔯.absNorm]
  have := one.trans S.height
  grw [show T ≤ B ^ (k + 1) by grw [height.2, pow_succ', two], ← mul_assoc B, ← pow_mul, ← pow_succ', mul_comm _ L, div_mul_eq_mul_div, mul_div_assoc]
  simp only [pow, ← Real.exp_add, ← Real.exp_sub]
  have : (2 * (k + 1) * N + 19 : ℝ) ≤ k ^ 2 := by norm_cast; nlinarith only [big]
  gcongr L * exp ?_
  push_cast; nlinarith only [this, lg, pos.2]

instance hasFamilies : HasFamilies := ⟨fun wil mom => (exists_isKernel _).choose_spec.diagonal wil (mom.of_le one_le_two)⟩

end Automorphic.Family
