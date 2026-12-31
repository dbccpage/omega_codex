import Gln.GaussianModel.SteinbergRankThree.Automorphic.RankinBound.Mass
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.EulerFactors

noncomputable section

namespace SteinbergRankThree.Analysis.Rankin

open NumberField Filter Finset Real Automorphic.Fourth.Euler
open Automorphic hiding coeff
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)} (A : Series S) (α : Fin 3 → ℂ) {r s : ℝ} {𝔡 𝔨 𝔫 : Ideal (𝓞 F)}

def padded : ℕ → ℂ
  | n + 2 => sym₃ α n
  | _ => 0

def middle : ℂ := α 0 * α 1 + α 0 * α 2 + α 1 * α 2

@[simp] theorem sym₃_zero : sym₃ α 0 = 1 := by simp [sym₃]

theorem sym₃_succ (k) : sym₃ α (k + 1) = sym₃ α k * α 2 + sym (α 0) (α 1) (k + 1) := by
  rw [sym₃, sum_range_succ, sym₃, sum_mul, Nat.sub_self, pow_zero, mul_one]
  exact congrArg (· + _) (sum_congr rfl fun j m => by rw [Nat.succ_sub (mem_range_succ_iff.1 m), pow_succ, mul_assoc])

theorem sym₃_one : sym₃ α 1 = ∑ i, α i := by simp [sym₃_succ, Fin.sum_univ_three, add_comm]

theorem padded_step (n) : padded α (n + 3) = (∑ i, α i) * padded α (n + 2) - middle α * padded α (n + 1) + (∏ i, α i) * padded α n := by
  obtain _ | _ | n := n <;> simp [padded, sym₃_succ, sym_succ, middle, Fin.sum_univ_three, Fin.prod_univ_three] <;> ring

theorem cubic (i) : α i ^ 3 = (∑ i, α i) * α i ^ 2 - middle α * α i + ∏ i, α i := by
  fin_cases i <;> simp [middle, Fin.sum_univ_three, Fin.prod_univ_three] <;> ring

theorem padded_add (k m) : padded α (m + k + 3) = padded α (k + 3) * padded α (m + 2) +
    ((∏ i, α i) * padded α (k + 1) - middle α * padded α (k + 2)) * padded α (m + 1) + (∏ i, α i) * padded α (k + 2) * padded α m := by
  induction k generalizing m with
  | zero => rw [padded_step]; simp [padded, sym₃_one, sub_eq_add_neg]
  | succ k ih => rw [show m + (k + 1) = m + 1 + k by ring, ih, padded_step α m, padded_step α (k + 1)]; ring

theorem geometric_le (i) : ∃ C, ∀ z ∈ Set.Icc (0 : ℝ) 1, ∀ D, HasSum (fun k => ‖sym₃ α k‖ ^ 2 * z ^ k) D →
    ‖α i‖ ^ 2 * z < 1 ∧ (1 - ‖α i‖ ^ 2 * z)⁻¹ ≤ C * D := by
  obtain ⟨b, c, e⟩ : ∃ b c, ∀ k, α i ^ k = padded α (k + 2) + b * padded α (k + 1) + c * padded α k := by
    refine ⟨α i - ∑ i, α i, middle α + α i * (α i - ∑ i, α i), fun k => ?_⟩
    induction k with
    | zero => simp [padded]
    | succ k ih => linear_combination α i * ih - padded_step α k + padded α k * cubic α i
  refine ⟨3 * (1 + ‖b‖ ^ 2 + ‖c‖ ^ 2), fun z ⟨p, l⟩ D h => ?_⟩
  have shift {f : ℕ → ℂ} {D} (o : f 0 = 0) (h : HasSum (fun k => ‖f (k + 1)‖ ^ 2 * z ^ k) D) : HasSum (fun k => ‖f k‖ ^ 2 * z ^ k) (D * z) :=
    (hasSum_nat_add_iff' 1).1 (by simpa [o, pow_succ z, mul_assoc] using h.mul_right z)
  have one := shift (f := fun k => padded α (k + 1)) rfl h
  have sum := ((h.add (one.mul_left (‖b‖ ^ 2))).add ((shift (f := padded α) rfl one).mul_left (‖c‖ ^ 2))).mul_left 3
  have le (k) : (‖α i‖ ^ 2 * z) ^ k ≤ 3 * (‖padded α (k + 2)‖ ^ 2 * z ^ k + ‖b‖ ^ 2 * (‖padded α (k + 1)‖ ^ 2 * z ^ k) + ‖c‖ ^ 2 * (‖padded α k‖ ^ 2 * z ^ k)) := by
    have (x y w : ℝ) : (x + y + w) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + w ^ 2) := by linarith [sq_nonneg (x - y), sq_nonneg (x - w), sq_nonneg (y - w)]
    grw [mul_pow, pow_right_comm, ← norm_pow, e, norm_add₃_le, this, norm_mul, norm_mul]; exact le_of_eq (by ring)
  have g := sum.summable.of_nonneg_of_le (fun _ => by positivity) le
  have lt := (le_abs_self _).trans_lt (summable_geometric_iff_norm_lt_one.1 g)
  have := h.nonneg fun _ => by positivity
  exact ⟨lt, (hasSum_le le (hasSum_geometric_of_lt_one (by positivity) lt) sum).trans (by grw [l, l]; linarith)⟩

variable {α}

theorem norm_sym₃_le (h : ∀ i, ‖α i‖ ≤ r) (k : ℕ) : ‖sym₃ α k‖ ≤ (k + 1) ^ 2 * r ^ k := by
  have := (norm_nonneg _).trans (h 0)
  induction k with
  | zero => simp
  | succ k ih =>
    grw [sym₃_succ, norm_add_le, norm_mul, ih, h, norm_sym_le (h 0) (h 1), mul_assoc, ← pow_succ, ← add_mul]
    gcongr; push_cast; nlinarith

theorem norm_padded_le (h : ∀ i, ‖α i‖ ≤ r) (one : 1 ≤ r) (n k : ℕ) (l : n ≤ k + 2 := by omega) : ‖padded α n‖ ≤ (k + 1) ^ 2 * r ^ k := by
  unfold padded; split
  · grw [norm_sym₃_le h]; gcongr <;> omega
  · rw [norm_zero]; positivity

section

variable (v : Place F) (h : ∀ i, ‖α i‖ ≤ r) (one : 1 ≤ r) (mid : ‖middle α‖ ≤ ‖∑ i, α i‖) (det : ‖∏ i, α i‖ ≤ 1)
include h

theorem norm_trace_le : ‖∑ i, α i‖ ≤ 3 * r := by simpa using norm_sum_le_of_le univ fun i _ => h i

include one mid det

theorem local_shift (k : ℕ) : Local v (sym₃ α) (fun m => sym₃ α (m + k)) ((k + 1) ^ 5 * r ^ k) := by
  obtain _ | k := k
  · simpa using .refl
  have l : Local v (sym₃ α) (fun m => padded α (m + 1)) 1 := Local.refl.shift rfl fun _ => rfl
  refine (((Local.refl.mul _).add (l.mul _)).add ((l.shift (r := padded α) rfl fun _ => rfl).mul _)).mono ?_ (padded_add α k)
  simp only [mul_one]
  grw [norm_sub_le, norm_mul, norm_mul, norm_mul, det, mid, norm_trace_le h, norm_padded_le h one (k + 3) (k + 1), norm_padded_le h one (k + 1) k,
    norm_padded_le h one (k + 2) k]
  obtain ⟨d, z, rfl⟩ := exists_nonneg_add_of_le one
  rw [← sub_nonneg, pow_succ (1 + d)]; push_cast; ring_nf; positivity

theorem local_remove : Local v (sym₃ α) (sym 0 0) (8 * r) := by
  have l : Local v (sym₃ α) (fun m => padded α (m + 1)) 1 := Local.refl.shift rfl fun _ => rfl
  have m := l.shift (r := padded α) rfl fun _ => rfl
  refine (((Local.refl.add (l.mul (-∑ i, α i))).add (m.mul (middle α))).add ((m.shift (r := fun m => padded α (m - 1)) rfl fun _ => rfl).mul (-∏ i, α i))).mono
    (by simp only [norm_neg]; linarith [norm_trace_le h]) fun k => ?_
  obtain _ | k := k
  · simp [padded]
  rw [show sym₃ α (k + 1) = _ from padded_step α k]; simp; ring

end

theorem det_le (v) : ‖∏ i, A.α v i‖ ≤ 1 := by
  by_cases h : v ∈ S
  exacts [by simp [A.zero v h], (A.unitary v h).1.le]

theorem middle_le (v) : ‖middle (A.α v)‖ ≤ ‖∑ i, A.α v i‖ := by
  by_cases h : v ∈ S
  · simp [A.zero v h, middle]
  obtain ⟨d, e⟩ := A.unitary v h
  have n (i) : A.α v i ≠ 0 := prod_ne_zero_iff.1 (norm_ne_zero_iff.1 (d.trans_ne one_ne_zero)) i (mem_univ _)
  rw [← Complex.norm_conj (∑ i, _), e, ← mul_one ‖∑ i, _‖, ← d, ← norm_mul, Fin.sum_univ_three, Fin.prod_univ_three, middle]
  exact le_of_eq (by congr 1; field_simp [n]; ring)

def radius (v : Place F) : ℝ := max 1 ‖A.α v‖

theorem one_le_radius (v) : 1 ≤ radius A v := le_max_left ..

theorem le_radius (v i) : ‖A.α v i‖ ≤ radius A v := le_max_of_le_right (norm_le_pi_norm ..)

theorem radius_eq (v) : radius A v = 1 ∨ ∃ i, radius A v = ‖A.α v i‖ := (max_choice ..).imp_right fun e =>
  (Finite.exists_max (‖A.α v ·‖)).imp fun _ h => le_antisymm (e.trans_le ((pi_norm_le_iff_of_nonempty _).2 h)) (le_radius ..)

theorem radius_le (v) : radius A v ≤ 2 * ‖A.trace v‖ + 1 := by
  obtain e | ⟨i, e⟩ := radius_eq A v
  · simp [e]
  have one := one_le_radius A v
  have : radius A v ^ 3 ≤ ‖A.trace v‖ * radius A v ^ 2 + ‖A.trace v‖ * radius A v + 1 := by
    grw [e, ← norm_pow, cubic, norm_add_le, norm_sub_le, norm_mul, norm_mul, det_le, middle_le, norm_pow]; rfl
  have sq : radius A v ≤ radius A v ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right (a := radius A v ^ 2) (by nlinarith [norm_nonneg (A.trace v)]) (by positivity)

def cost (𝔫 : Ideal (𝓞 F)) : ℝ := (∏ v ∈ Automorphic.primeFactors 𝔫, (multiplicity v.asIdeal 𝔫 + 1 : ℝ)) ^ 5 * power (radius A) 𝔫

theorem cost_auxWeight_nonneg (𝔫) : 0 ≤ cost A 𝔫 := by unfold cost power; positivity

theorem cost_eulerFactorBound_eq_prod (n : 𝔫 ≠ ⊥) {T} (s : Automorphic.primeFactors 𝔫 ⊆ T) :
    cost A 𝔫 = ∏ v ∈ T, (multiplicity v.asIdeal 𝔫 + 1) ^ 5 * radius A v ^ multiplicity v.asIdeal 𝔫 := by
  rw [cost, power_eq (one_le_radius A) n s, prod_mul_distrib, prod_pow, prod_subset s (by simp +contextual [mem_primeFactors n, mult_eq_zero])]

theorem cost_norm_sym3_le_radius_pow (v) (k : ℕ) : ‖sym₃ (A.α v) k‖ ≤ (k + 1) ^ 5 * radius A v ^ k := by
  have := one_le_radius A v
  grw [norm_sym₃_le (le_radius A v)]; gcongr <;> simp

theorem cost_bounded_coprime_shifted_coeff (n : 𝔡 ≠ ⊥) (m : 𝔨 ≠ ⊥) : HeckeSumDominatedCost A.coeff (fun 𝔫 => if IsCoprime 𝔫 𝔨 then A.coeff (𝔡 * 𝔫) else 0) (cost A 𝔡 * cost A 𝔨) := by
  let d (v : Place F) (k) := if v.asIdeal ∣ 𝔨 ∧ k ≠ 0 then 0 else sym₃ (A.α v) (k + multiplicity v.asIdeal 𝔡)
  rw [cost_eulerFactorBound_eq_prod A n subset_union_left, cost_eulerFactorBound_eq_prod A m (subset_union_right (s₁ := Automorphic.primeFactors 𝔡)), ← prod_mul_distrib]
  refine (cost_eulerFactorBound_euler_modify_finset (d := d) (by simp) (fun v => ?_) _).mono le_rfl fun 𝔫 z => ?_
  · have one := one_le_radius A v
    by_cases k : v.asIdeal ∣ 𝔨
    · refine ((local_remove v (le_radius A v) one (middle_le A v) (det_le A v)).mul (sym₃ (A.α v) (multiplicity v.asIdeal 𝔡))).mono ?_
        fun j => by cases j <;> simp [d, k]
      have : 1 ≤ multiplicity v.asIdeal 𝔨 := (finite_mult v m).le_multiplicity_of_pow_dvd (by rwa [pow_one])
      gcongr ?_ * (?_ * ?_)
      exacts [cost_norm_sym3_le_radius_pow .., by grw [← this]; norm_num, le_self_pow₀ one (by omega)]
    · exact (local_shift v (le_radius A v) one (middle_le A v) (det_le A v) (multiplicity v.asIdeal 𝔡)).mono (by simp [mult_eq_zero k]) (by simp [d, k])
  split_ifs with k
  · refine finprod_congr fun v => ?_
    have : ¬(v.asIdeal ∣ 𝔨 ∧ multiplicity v.asIdeal 𝔫 ≠ 0) := fun ⟨a, b⟩ => b (mult_eq_zero (isCoprime_place.1 (k.symm.of_isCoprime_of_dvd_left a)))
    dsimp only; rw [mult_mul v n z, add_comm]
    split_ifs with t
    · simp only [d, this, ite_false]
    · rw [mult_eq_zero (𝔫 := 𝔡) fun e => t (mem_union_left _ ((mem_primeFactors n).2 e)), add_zero]
  obtain ⟨v, a, b⟩ : ∃ v ∈ Automorphic.primeFactors 𝔨, multiplicity v.asIdeal 𝔫 ≠ 0 := by
    contrapose! k
    rw [← prod_primeFactors m]
    exact .prod_right fun v e => (isCoprime_place.2 (by simpa using (finite_mult v z).not_pow_dvd_of_multiplicity_lt ((k v e).trans_lt one_pos))).symm.pow_right
  refine (finprod_eq_zero _ v (by simp [a, b, d, (mem_primeFactors m).1 a]) ?_).symm
  exact (Automorphic.primeFactors 𝔡 ∪ Automorphic.primeFactors 𝔨 ∪ Automorphic.primeFactors 𝔫).finite_toSet.subset fun w => not_imp_comm.1 <| by
    simp +contextual [mem_primeFactors z, mult_eq_zero]

theorem cost_eulerFactorBound_le_norm_rpow_mul {ε : ℝ} (p : 0 < ε) : ∃ C > 0, ∀ 𝔫 ≠ ⊥, cost A 𝔫 ≤ C * (𝔫.absNorm : ℝ) ^ ε * power (radius A) 𝔫 := by
  obtain ⟨C, z, le⟩ := prod_mult_le F (ε := ε / 5) (by positivity)
  refine ⟨C ^ 5, by positivity, fun 𝔫 n => ?_⟩
  grw [cost, power, le 𝔫 n, mul_pow, ← rpow_mul_natCast (by simp)]; simp

theorem exists_growth : ∃ θ ≥ 0, Growth A.coeff θ := by
  obtain ⟨N, le⟩ := A.le
  obtain ⟨C, z, b⟩ := cost_eulerFactorBound_le_norm_rpow_mul A one_pos
  obtain ⟨D, p, card⟩ := card_ideals_le F
  have pow {𝔫} (n : 𝔫 ≠ ⊥) : power (radius A) 𝔫 ≤ 𝔫.absNorm ^ N := by
    conv_rhs => rw [← prod_primeFactors n, map_prod, Nat.cast_prod, ← prod_pow]
    rw [power_eq (one_le_radius A) n subset_rfl]
    unfold radius
    gcongr ∏ _ ∈ _, ?_ with v
    rw [map_pow, Nat.cast_pow, pow_right_comm]
    gcongr
    exact max_le (one_le_pow₀ (one_le_absNorm v.ne_bot)) ((pi_norm_le_iff_of_nonempty _).2 (le v))
  refine ⟨(2 * N + 3 : ℕ), by positivity, D * C ^ 2, by positivity, fun x => (sum_le_card_nsmul _ _ ((C * exp x * exp x ^ N) ^ 2) fun 𝔫 m => ?_).trans ?_⟩
  · obtain ⟨n, l⟩ := mem_ideals.1 m
    have : ‖A.coeff 𝔫‖ ≤ cost A 𝔫 := by
      rw [cost_eulerFactorBound_eq_prod A n subset_rfl, Series.coeff, euler_eq (by simp) n, norm_prod]
      gcongr; apply cost_norm_sym3_le_radius_pow
    grw [b 𝔫 n, pow n, rpow_one, l, l] at this
    grw [div_le_self (by positivity) (one_le_absNorm n), this]
  · grw [nsmul_eq_mul, card _ (exp_nonneg _), exp_nat_mul]; exact le_of_eq (by ring)

theorem term_pow (s) (v : Place F) (k : ℕ) : term A.coeff s (v.asIdeal ^ k) = ‖sym₃ (A.α v) k‖ ^ 2 * ((pnorm v : ℝ) ^ (1 + s))⁻¹ ^ k := by
  rw [term, Series.coeff, euler_pow (by simp), map_pow, Nat.cast_pow, ← rpow_pow_comm (by simp), inv_pow]; rfl

theorem summable_at (h : Summable (term A.coeff s)) (v : Place F) : Summable fun k => ‖sym₃ (A.α v) k‖ ^ 2 * ((pnorm v : ℝ) ^ (1 + s))⁻¹ ^ k :=
  (h.comp_injective (Function.LeftInverse.injective (mult_pow v))).congr (term_pow A s v)

theorem cost_summable_auxWeight_sq_div_absNorm_rpow {θ} (h : Growth A.coeff θ) (z : 0 ≤ θ) (l : θ < s) : Summable fun 𝔫 => cost A 𝔫 ^ 2 / (𝔫.absNorm : ℝ) ^ (1 + s) := by
  obtain ⟨σ, a, b⟩ := exists_between l
  have sum := h.summable (by linarith) a
  have one (v : Place F) : 1 < (pnorm v : ℝ) ^ (1 + σ) := one_lt_rpow (by linarith [two_le_pnorm v]) (by linarith)
  obtain ⟨C, p, le⟩ := cost_eulerFactorBound_le_norm_rpow_mul A (half_pos (sub_pos.2 b))
  refine ((summable_power (j := 2) (σ := 1 + σ) (one_le_radius A) (fun v => ?_) ?_).mul_left (C ^ 2)).of_nonneg_of_le (fun _ => by positivity) fun 𝔫 => ?_
  · obtain e | ⟨i, e⟩ := radius_eq A v <;> rw [e]
    · simpa using one v
    obtain ⟨_, g⟩ := geometric_le (A.α v) i
    exact (div_lt_one (one_pos.trans (one v))).1 (g _ ⟨by positivity, inv_le_one_of_one_le₀ (one v).le⟩ _ (summable_at A sum v).hasSum).1
  · refine (((sum.comp_injective IsDedekindDomain.HeightOneSpectrum.asIdeal_injective).mul_left 8).add
      ((summable_pnorm F (σ := 1 + σ) (by linarith)).mul_left 2)).of_nonneg_of_le (fun _ => by positivity) fun v => ?_
    have : radius A v ^ 2 ≤ 8 * ‖A.trace v‖ ^ 2 + 2 := by nlinarith [radius_le A v, one_le_radius A v, sq_nonneg (2 * ‖A.trace v‖ - 1)]
    have e := term_pow A σ v 1
    rw [pow_one] at e
    grw [this, Function.comp_apply, e, sym₃_one, Series.trace]; exact le_of_eq (by ring)
  · by_cases n : 𝔫 = ⊥
    · simp [n, show 1 + s ≠ 0 by linarith, show 1 + σ ≠ 0 by linarith]
    have := cost_auxWeight_nonneg A 𝔫
    have q := absNorm_pos n
    grw [le 𝔫 n, show 1 + s = 1 + σ + (s - σ) / 2 + (s - σ) / 2 by ring, rpow_add q _ (_ / 2), rpow_add q _ (_ / 2)]
    exact le_of_eq (by field_simp)

end SteinbergRankThree.Analysis.Rankin
