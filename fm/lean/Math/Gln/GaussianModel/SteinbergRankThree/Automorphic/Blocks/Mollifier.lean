import Gln.GaussianModel.SteinbergRankThree.Automorphic.Blocks.BlockIntegrals
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Moments

noncomputable section

namespace SteinbergRankThree.Analysis.Blocks

open NumberField Finset MeasureTheory Filter Topology Automorphic Real

variable {F : Type} [Field F] [NumberField F] {w x K C Q Z : ℝ} {f : ℝ → ℝ} {q : Place F → ℕ → ℂ} {𝔫 : Ideal (𝓞 F)}

variable (F) in
theorem mass_coeffs : ∃ C, ∀ Z (q : Place F → ℕ → ℂ), (∀ v k, ‖q v k‖ ≤ 6) → mass Z (coeffs q) ≤ exp (∑ v ∈ primes F Z, ‖q v 1‖ ^ 2 / pnorm v + C) := by
  obtain ⟨a, s⟩ := (summable_nat_add_iff 3).2 (summable_pow_mul_geometric_of_norm_lt_one 12 (r := (1 / 2 : ℝ)) (by norm_num))
  have p := s.nonneg fun _ => by positivity
  obtain ⟨C, t⟩ := (summable_pnorm F one_lt_two).mul_right (8 * a)
  simp only [rpow_two] at t
  refine ⟨C, fun Z q h => ?_⟩
  let d (v k) := ‖expo (q v) k‖ ^ 2 / pnorm v ^ k
  have le (v) (k : ℕ) : d v (k + 2) ≤ ((pnorm v : ℝ) ^ 2)⁻¹ * (8 * ((k + 3 : ℕ) ^ 12 * (1 / 2) ^ (k + 3))) := calc
    _ ≤ (((k + 2 : ℕ) + 1 : ℝ) ^ 6) ^ 2 / (2 ^ k * pnorm v ^ 2) := by
      have := pnorm_pos v
      simp only [d]; rw [pow_add _ k]; gcongr; exacts [norm_expCoeff_le (fun _ => h ..) _, two_le_pnorm v]
    _ = _ := by rw [div_pow, one_pow]; push_cast; field_simp; ring
  have u (v) : Summable fun k => d v (k + 2) := .of_nonneg_of_le (fun _ => by positivity) (le v) ((s.summable.mul_left _).mul_left _)
  have u' (v) := (summable_nat_add_iff 2).1 (u v)
  have k := hasSum_subtype_iff_indicator.1 <| hasSum_smooth (g := fun 𝔫 => ‖coeffs q 𝔫‖ ^ 2 / 𝔫.absNorm) (by simp)
    (fun v k 𝔫 n => by simp only [coeffs_pow_mul n, d, map_mul, map_pow, norm_mul, pnorm]; push_cast; ring) u' (primes F Z)
  calc _ = _ := sum_congr rfl fun 𝔫 m => by
        rw [mem_ideals] at m
        exact (Set.indicator_of_mem (s := smoothIdeals (primes F Z)) ⟨m.1, fun v d => mem_primes.2 ((absNorm_le_of_dvd m.1 d).trans m.2)⟩
          fun 𝔫 => ‖coeffs q 𝔫‖ ^ 2 / 𝔫.absNorm).symm
    _ ≤ _ := sum_le_hasSum (ideals F Z) (fun _ _ => Set.indicator_nonneg (fun _ _ => by positivity) _) k
    _ ≤ ∏ v ∈ primes F Z, exp (‖q v 1‖ ^ 2 / pnorm v + ((pnorm v : ℝ) ^ 2)⁻¹ * (8 * a)) := by
      gcongr with v
      grw [← (u' v).sum_add_tsum_nat_add 2, hasSum_le (le v) (u v).hasSum ((s.mul_left _).mul_left _), ← add_one_le_exp]
      simp [sum_range_succ, d]; linarith
    _ ≤ _ := by grw [← exp_sum, sum_add_distrib, sum_le_hasSum _ (fun _ _ => by positivity) t]

theorem Window.mass_le (W : Window w f) (x) (a : Ideal (𝓞 F) × Ideal (𝓞 F) → ℂ) (y : Ideal (𝓞 F) × Ideal (𝓞 F) → ℝ)
    (h : ∀ ξ, √(mass Z fun 𝔫 => ∑ p ∈ pairs 𝔫, a p * expMulI₂ (ξ * -y p)) ≤ C * exp (K * growth ξ)) :
    √(mass Z fun 𝔫 => ∑ p ∈ pairs 𝔫, a p * hat f (x - y p)) ≤ C * bound f K := by
  let _ : Fintype (ideals F Z) := inferInstance
  let V (c : Ideal (𝓞 F) → ℂ) : EuclideanSpace ℂ (ideals F Z) := .toLp 2 fun 𝔫 => c 𝔫 / √𝔫.1.absNorm
  have n (c : Ideal (𝓞 F) → ℂ) : √(mass Z c) = ‖V c‖ := by rw [EuclideanSpace.norm_eq, mass, ← sum_coe_sort]; simp [V, div_pow]
  have i (p) := (integrable_mul_additiveCharacter (f := (f ·)) W.integrable.ofReal (x - y p)).const_mul (a p)
  have e (ξ 𝔫) : ((f ξ : ℂ) • expMulI₂ (ξ * x) • V fun 𝔫 => ∑ p ∈ pairs 𝔫, a p * expMulI₂ (ξ * -y p)) 𝔫 =
      (∑ p ∈ pairs 𝔫.1, a p * (f ξ * expMulI₂ (ξ * (x - y p)))) / √𝔫.1.absNorm := by
    simp only [V, PiLp.smul_apply, smul_eq_mul, sum_div, mul_sum, sub_eq_add_neg, mul_add, expMulI_add₂]
    exact sum_congr rfl fun _ _ => by ring
  refine le_of_eq_of_le ?_ (W.norm_le (E := EuclideanSpace ℂ (ideals F Z)) (g := fun ξ => expMulI₂ (ξ * x) • V fun 𝔫 => ∑ p ∈ pairs 𝔫, a p * expMulI₂ (ξ * -y p))
    fun ξ => by simpa only [norm_smul, norm_expMulI₂, one_mul, n] using h ξ)
  rw [n]; congr 1; ext 𝔫
  rw [eval_integral_piLp fun 𝔫 => by simp only [e]; exact (integrable_finsetSum _ fun p _ => i p).div_const _]
  simp only [e, integral_div, integral_finsetSum _ fun p _ => i p, integral_const_mul]; rfl

def shift (Q ξ : ℝ) (q : Place F → ℕ → ℂ) (v : Place F) (k : ℕ) : ℂ := q v k * expMulI₂ (ξ * -(log (pnorm v) / log Q)) ^ k

theorem coeffs_shift (ξ) (h : 𝔫 ≠ ⊥) : coeffs (shift Q ξ q) 𝔫 = coeffs q 𝔫 * expMulI₂ (ξ * -(log 𝔫.absNorm / log Q)) := by
  refine ideal_induction h (by simp) fun v k 𝔫 n e => ?_
  rw [coeffs_pow_mul n, coeffs_pow_mul n, e, show expo (shift Q ξ q v) = _ from expCoeff_mul_pow .., mul_mul_mul_comm, additiveCharacter_pow₂, ← expMulI_add₂, map_mul, map_pow,
    Nat.cast_mul, Nat.cast_pow, log_mul (pow_pos (absNorm_pos v.ne_bot) _).ne' (absNorm_pos (ne_bot_of_not_dvd n)).ne', log_pow, pnorm]
  congr 2; ring

def mollifiedBlock (f : ℝ → ℝ) (x Q : ℝ) (q : Place F → ℕ → ℂ) (𝔫 : Ideal (𝓞 F)) : ℂ := ∑ p ∈ pairs 𝔫, cutoff f x Q q p.1 * cutoff f 0 Q (-q) p.2

theorem quarter_le_growth (ξ ζ : ℝ) : |ξ - ζ| ^ (1 / 4 : ℝ) ≤ growth ξ + growth ζ := by
  have (ξ : ℝ) : |ξ| ^ (1 / 4 : ℝ) ≤ growth ξ := le_trans (by gcongr; simp) (rpow_le_rpow_of_exponent_le (y := 1 / 4) (by simp) (by norm_num))
  grw [abs_sub, rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) (by simp) (by norm_num), this, this]

namespace Window

variable (W : Window w f)
include W

theorem mass_mollifiedBlock (h : ∀ v k, ‖q v k‖ ≤ 3) (E) : ∃ M, ∀ Q > 1, energy Q q ≤ E → ∀ Z ≤ Q ^ 2, mass Z (mollifiedBlock f x Q q) ≤ M := by
  obtain ⟨C, c⟩ := mass_coeffs F
  refine ⟨(exp (C / 2) * bound f (2 * E) * bound f (2 * E)) ^ 2, fun Q o e Z z => (sqrt_le_iff.1 ?_).2⟩
  have L := log_pos o
  let y (𝔫 : Ideal (𝓞 F)) := log 𝔫.absNorm / log Q
  refine le_of_eq_of_le (by unfold mollifiedBlock cutoff; simp only [y, mul_assoc]) <|
    W.mass_le (Z := Z) 0 (fun p => cutoff f x Q q p.1 * coeffs (-q) p.2) (y ·.2) fun ζ => ?_
  rw [mul_right_comm]
  refine le_of_eq_of_le (by congr! 4; simp only [cutoff, y]; ring) <|
    W.mass_le (Z := Z) x (fun p => coeffs q p.1 * (coeffs (-q) p.2 * expMulI₂ (ζ * -y p.2))) (y ·.1) fun ξ => ?_
  have s : ∑ v ∈ primes F Z, ‖(shift Q ξ q + shift Q ζ (-q)) v 1‖ ^ 2 / pnorm v ≤ 4 * (growth ξ + growth ζ) * E := by
    have := growth_pos ξ; have := growth_pos ζ
    grw [← e, energy, mul_sum, ← sum_le_sum_of_subset_of_nonneg (s := primes F Z ×ˢ {1})
      (fun x m => by rw [mem_product, mem_primes, mem_singleton] at m; simpa [mem_powers, m.2] using m.1.trans z)
      fun x _ _ => by have := primePower_freq_nonneg x; have := weight_nonneg q x; positivity]
    rw [sum_product]; refine sum_le_sum fun v _ => ?_
    simp only [sum_singleton, weight, primePowerLog, shift, Pi.add_apply, Pi.neg_apply, pow_one, Nat.cast_one, one_mul, div_one, neg_mul, ← sub_eq_add_neg, ← mul_sub]
    grw [norm_mul, mul_pow, norm_wave_sub_sq_le_rpow _ _ (by positivity), quarter_le_growth]; exact le_of_eq (by ring)
  calc _ = √(mass Z (coeffs (shift Q ξ q + shift Q ζ (-q)))) := congrArg _ <| sum_congr rfl fun 𝔫 m => by
        have n := (mem_ideals.1 m).1
        rw [coeffs_add _ _ n]; congr 3; refine sum_congr rfl fun p m => ?_
        rw [← (mem_pairs n).1 m] at n
        rw [coeffs_shift _ (left_ne_zero_of_mul n), coeffs_shift _ (right_ne_zero_of_mul n), mul_right_comm]
    _ ≤ _ := by
      grw [c Z (shift Q ξ q + shift Q ζ (-q)) fun v k => (norm_add_le ..).trans (by simp [shift]; linarith [h v k]), s, ← exp_half, ← exp_add, ← exp_add]
      gcongr exp ?_; linarith

theorem poly_mollifiedBlock (o : 1 < Q) (l : x + 4 * w ≤ 33 / 20) (s : 4 * w ≤ 1 / 10) (ψ : Hecke F) (t) :
    poly (Q ^ (7 / 4 : ℝ)) (mollifiedBlock f x Q q) ψ t = poly (Q ^ 2) (cutoff f x Q q) ψ t * poly (Q ^ 2) (cutoff f 0 Q (-q)) ψ t := by
  let g (p : Ideal (𝓞 F) × Ideal (𝓞 F)) := cutoff f x Q q p.1 * term ψ t p.1 * (cutoff f 0 Q (-q) p.2 * term ψ t p.2)
  have z {x y q 𝔫} (l : x + 4 * w ≤ y) (n : cutoff f x Q q 𝔫 * term ψ t 𝔫 ≠ 0) : 𝔫 ∈ ideals F (Q ^ y) := mem_ideals.2
    ⟨by rintro rfl; exact n (mul_eq_zero_of_right _ (term ψ t).map_zero), le_of_not_ge fun k => n (by simp [cutoff, W.hat_zero o l k])⟩
  have m {p} (n : g p ≠ 0) := And.intro (z l (left_ne_zero_of_mul n)) (z ((zero_add _).trans_le s) (right_ne_zero_of_mul n))
  have two {y : ℝ} (l : y ≤ 2) : ideals F (Q ^ y) ⊆ ideals F (Q ^ 2) := ideals_mono (by simpa using rpow_le_rpow_of_exponent_le o.le l)
  have e {a : Σ _, _} (h : a ∈ (ideals F (Q ^ (7 / 4 : ℝ))).sigma pairs) := (mem_pairs (mem_ideals.1 (mem_sigma.1 h).1).1).1 (mem_sigma.1 h).2
  rw [poly_eq, poly_eq, poly_eq, sum_mul_sum, ← sum_product']; simp only [mollifiedBlock, sum_mul]
  rw [sum_sigma', sum_congr rfl (g := (g ·.2)) fun a h => by simp only [g]; rw [← e h, map_mul]; ring]
  refine sum_bij_ne_zero (g := g) (fun a _ _ => a.2) (fun a _ n => mem_product.2 ⟨two (by norm_num) (m n).1, two (by norm_num) (m n).2⟩)
    (fun a h _ b k _ c => Sigma.ext (by rw [← e h, ← e k, c]) (heq_of_eq c)) (fun p _ n => ⟨⟨p.1 * p.2, p⟩, ?_, n, rfl⟩) fun _ _ _ => rfl
  obtain ⟨a, b⟩ := m n; rw [mem_ideals] at a b
  have n := mul_ne_zero a.1 b.1
  refine mem_sigma.2 ⟨mem_ideals.2 ⟨n, ?_⟩, (mem_pairs n).2 rfl⟩
  grw [map_mul, Nat.cast_mul, a.2, b.2, ← rpow_add (by positivity)]; norm_num

theorem mollifiedBlock_prime {v : Place F} (l : 4 * w ≤ x) (h : |x - log (pnorm v) / log Q| ≤ w) : mollifiedBlock f x Q q v.asIdeal = q v 1 := by
  rw [mollifiedBlock, sum_eq_single_of_mem (v.asIdeal, ⊤) ((mem_pairs v.ne_bot).2 (by simp))]
  · simp [cutoff, W.one 0 (by grind), show hat f (x - log v.asIdeal.absNorm / log Q) = 1 from W.one _ h]
  rintro ⟨a, b⟩ m n; rw [mem_pairs v.ne_bot] at m
  rcases v.irreducible.isUnit_or_isUnit m.symm with u | u <;> obtain rfl := Ideal.isUnit_iff.1 u
  · simp [cutoff, W.zero x (by grind)]
  · simp_all

end SteinbergRankThree.Analysis.Blocks.Window
