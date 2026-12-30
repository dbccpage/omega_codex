import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Basic
import Gln.GaussianModel.Foundations.Hecke.LFunctions.EulerProduct

noncomputable section
namespace Automorphic
open NumberField Finset Filter
export GaussianFoundations.Statement.Hecke (ofNorm mem_ofNorm summable_ideals)
variable {F : Type} [Field F] [NumberField F] {𝔪 𝔫 : Ideal (𝓞 F)} {a b : Ideal (𝓞 F) → ℂ} {c : Place F → ℕ → ℂ} {ε σ X Y : ℝ} {i j : ℕ}

theorem ideals_mono (h : X ≤ Y) : ideals F X ⊆ ideals F Y := fun _ m => mem_ideals.2 ((mem_ideals.1 m).imp_right h.trans')

theorem ideals_eq_empty (h : X < 1) : ideals F X = ∅ :=
  eq_empty_of_forall_notMem fun _ m => h.not_ge ((one_le_absNorm (mem_ideals.1 m).1).trans (mem_ideals.1 m).2)

open Classical in
def divisors (𝔫 : Ideal (𝓞 F)) : Finset (Ideal (𝓞 F)) := {𝔪 ∈ ideals F 𝔫.absNorm | 𝔪 ∣ 𝔫}

theorem mem_divisors (h : 𝔫 ≠ ⊥) : 𝔪 ∈ divisors 𝔫 ↔ 𝔪 ∣ 𝔫 := by
  simpa only [divisors, mem_filter, mem_ideals, and_iff_right_iff_imp] using fun d => ⟨ne_zero_of_dvd_ne_zero h d, absNorm_le_of_dvd h d⟩

variable (F)

theorem card_ideals_le : ∃ C > (0 : ℝ), ∀ X ≥ 0, #(ideals F X) ≤ C * X := by
  obtain ⟨C, b⟩ := ((NumberField.Ideal.tendsto_norm_le_div_atTop F).comp tendsto_natCast_atTop_atTop).bddAbove_range
  refine ⟨max C 1, by positivity, fun X p => ?_⟩
  obtain l | l := lt_or_ge X 1
  · simp only [ideals_eq_empty l, card_empty, Nat.cast_zero]; positivity
  have := (div_le_iff₀ (mod_cast Nat.floor_pos.2 l)).1 (b ⟨⌊X⌋₊, rfl⟩)
  grw [le_max_left C 1] at this
  refine le_trans ?_ (this.trans (by grw [Nat.floor_le p]))
  simp only [Nat.cast_le]
  exact (card_filter_le ..).trans (Nat.card_eq_card_finite_toFinset _).ge

theorem card_moduli_le : ∃ C > (0 : ℝ), ∀ Q ≥ 0, #(moduli F Q) ≤ C * Q := by
  obtain ⟨C, p, b⟩ := card_ideals_le F
  refine ⟨C * 2, by positivity, fun Q l => le_trans ?_ ((b (2 * Q) (by positivity)).trans_eq (mul_assoc ..).symm)⟩
  exact Nat.cast_le.2 (card_le_card_of_injOn _ (fun v m => mem_ideals.2 ⟨v.ne_bot, (mem_moduli.1 m).2.2⟩)
    IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn)

theorem prod_mult_le (h : 0 < ε) : ∃ C > 0, ∀ 𝔫 : Ideal (𝓞 F), 𝔫 ≠ ⊥ →
    ∏ v ∈ primeFactors 𝔫, (multiplicity v.asIdeal 𝔫 + 1 : ℝ) ≤ C * (𝔫.absNorm : ℝ) ^ ε := by
  classical
  obtain ⟨A, o, a⟩ := ((eventually_ge_atTop 1).and ((tendsto_id.atTop_mul_const (by positivity : 0 < Real.log 2 * ε)).eventually_ge_atTop 1)).exists
  let T := primes F (Real.exp (1 / ε))
  have b (v : Place F) (k : ℕ) : k + 1 ≤ (if v ∈ T then A else 1) * ((pnorm v : ℝ) ^ k) ^ ε := by
    have z := k.cast_nonneg (α := ℝ)
    have p : 0 ≤ if v ∈ T then A else 1 := by positivity
    grw [Real.rpow_def_of_pos (pow_pos (pnorm_pos v) k), Real.log_pow, ← Real.add_one_le_exp]
    split_ifs with m
    · grw [← two_le_pnorm v]; dsimp at a; nlinarith
    nlinarith [(div_le_iff₀ h).1 ((Real.le_log_iff_exp_le (pnorm_pos v)).2 (le_of_not_ge (mt mem_primes.2 m)))]
  refine ⟨A ^ #T, by positivity, fun 𝔫 n => ?_⟩
  grw [prod_le_prod₀ (fun _ _ => by positivity) fun v _ => b v _, prod_mul_distrib, prod_ite_mem, prod_const,
    pow_le_pow_right₀ o (card_le_card inter_subset_right), Real.finsetProd_rpow _ _ fun _ _ => by positivity]
  conv_rhs => rw [← prod_primeFactors n]
  simp

theorem norm_euler_le (h : 0 < ε) : ∃ C > 0, ∀ c : Place F → ℕ → ℂ, (∀ v, c v 0 = 1) → (∀ v (k : ℕ), ‖c v k‖ ≤ k + 1) →
    ∀ 𝔫 ≠ ⊥, ‖euler c 𝔫‖ ≤ C * (𝔫.absNorm : ℝ) ^ ε :=
  (prod_mult_le F h).imp fun C ⟨p, b⟩ => ⟨p, fun c one le 𝔫 n => by grw [euler_eq one n, norm_prod, ← b 𝔫 n]; gcongr; apply le⟩

theorem card_divisors_le (h : 0 < ε) : ∃ C > 0, ∀ 𝔫 : Ideal (𝓞 F), #(divisors 𝔫) ≤ C * (𝔫.absNorm : ℝ) ^ ε := by
  classical
  refine (prod_mult_le F h).imp fun C ⟨p, b⟩ => ⟨p, fun 𝔫 => ?_⟩
  obtain rfl | n := eq_or_ne 𝔫 ⊥
  · simp [divisors, ideals_eq_empty, h.ne']
  have : #(divisors 𝔫) ≤ #((primeFactors 𝔫).pi fun v => range (multiplicity v.asIdeal 𝔫 + 1)) := by
    refine card_le_card_of_surjOn (fun k => ∏ v ∈ (primeFactors 𝔫).attach, v.1.asIdeal ^ k v v.2) fun 𝔪 m => ?_
    have d := (mem_divisors n).1 m
    exact ⟨fun v _ => multiplicity v.asIdeal 𝔪, mem_pi.2 fun v _ => mem_range_succ_iff.2
      ((finite_mult v n).le_multiplicity_of_pow_dvd ((pow_multiplicity_dvd ..).trans d)),
      (prod_attach _ fun v : Place F => v.asIdeal ^ multiplicity v.asIdeal 𝔪).trans
        (prod_pow_mult (ne_zero_of_dvd_ne_zero n d) fun v k => (mem_primeFactors n).2 (k.trans d))⟩
  grw [this, ← b 𝔫 n]; simp

theorem card_ofNorm_le (h : 0 < ε) : ∃ C > 0, ∀ n ≠ 0, #(ofNorm F n) ≤ C * (n : ℝ) ^ ε := by
  have d : (0 : ℝ) < Module.finrank ℤ (𝓞 F) := mod_cast Module.finrank_pos
  refine (card_divisors_le F (div_pos h d)).imp fun C ⟨p, b⟩ => ⟨p, fun n z => ?_⟩
  have : ofNorm F n ⊆ divisors (.span {(n : 𝓞 F)}) := fun 𝔫 m =>
    (mem_divisors (by simpa)).2 (Ideal.dvd_span_singleton.2 (mem_ofNorm.1 m ▸ 𝔫.absNorm_mem))
  grw [this, b, Ideal.absNorm_span_natCast, Nat.cast_pow, ← Real.rpow_natCast_mul n.cast_nonneg, mul_div_cancel₀ _ d.ne']

variable {F} in
theorem sum_le_of_summable {g : Ideal (𝓞 F) → ℝ} (p : ∀ 𝔫, 0 ≤ g 𝔫) (h : 0 < ε) (s : Summable fun 𝔫 => g 𝔫 / (𝔫.absNorm : ℝ) ^ (1 + ε)) :
    ∃ C > 0, ∀ X ≥ 1, ∑ 𝔫 ∈ ideals F X, g 𝔫 / 𝔫.absNorm ≤ C * X ^ ε := by
  refine ⟨max (∑' 𝔫, g 𝔫 / (𝔫.absNorm : ℝ) ^ (1 + ε)) 1, by positivity, fun X l => ?_⟩
  grw [← le_max_left, ← s.sum_le_tsum (ideals F X) fun 𝔫 _ => div_nonneg (p 𝔫) (by positivity), sum_mul]
  refine sum_le_sum fun 𝔫 m => ?_
  obtain ⟨n, u⟩ := mem_ideals.1 m
  have := absNorm_pos n
  have := p 𝔫
  grw [← u, Real.rpow_add ‹_›, Real.rpow_one]; field_simp; rfl

theorem sum_inv_absNorm_le (h : 0 < ε) : ∃ C > 0, ∀ X ≥ 1, ∑ 𝔫 ∈ ideals F X, (𝔫.absNorm : ℝ)⁻¹ ≤ C * X ^ ε := by
  simpa using sum_le_of_summable (F := F) (fun _ => zero_le_one) h (by simpa using summable_ideals F (σ := 1 + ε) (by simpa))

variable {F}

theorem moment_iff : Moment b j ↔ ∀ σ > (1 : ℝ), Summable fun 𝔫 => ‖b 𝔫‖ ^ j / (𝔫.absNorm : ℝ) ^ σ := by
  classical
  refine ⟨fun m σ l => ?_, fun s ε h => (sum_le_of_summable (fun _ => by positivity) h (s _ (by simpa))).imp fun _ => And.right⟩
  obtain ⟨ε, rfl⟩ : ∃ ε, σ = 1 + 2 * ε := ⟨(σ - 1) / 2, by ring⟩
  have h : 0 < ε := by linarith
  obtain ⟨C, m⟩ := m ε h
  let g (x : ℕ × Ideal (𝓞 F)) := if x.2 ∈ ideals F (Real.exp x.1) then ‖b x.2‖ ^ j / x.2.absNorm * Real.exp (x.1 * -(2 * ε)) else 0
  have p (x) : 0 ≤ g x := by positivity
  have e (n : ℕ) : HasSum (fun 𝔫 => g (n, 𝔫)) _ := hasSum_sum_of_ne_finset_zero (s := ideals F (Real.exp n)) fun _ m => ite_eq_right m
  have s : Summable g := (summable_prod_of_nonneg p).2 ⟨fun n => (e n).summable,
    ((Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos h)).mul_left C).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => p _) fun n => by
      grw [(e n).tsum_eq, sum_ite_of_true fun _ => id]; dsimp only
      grw [← sum_mul, m _ (by simp), ← Real.exp_mul, mul_assoc, ← Real.exp_add]; ring_nf; rfl⟩
  refine ((s.comp_injective (i := fun 𝔫 => (⌈Real.log 𝔫.absNorm⌉₊, 𝔫)) fun _ _ => congrArg Prod.snd).mul_right (Real.exp (2 * ε))).of_nonneg_of_le
    (fun _ => by positivity) fun 𝔫 => ?_
  obtain rfl | n := eq_or_ne 𝔫 ⊥
  · simp [(one_pos.trans l).ne', g, mem_ideals]
  simp only [Function.comp_apply, g, mem_ideals.2 ⟨n, Real.le_exp_of_log_le (Nat.le_ceil _)⟩, ite_true]
  rw [Real.rpow_add (absNorm_pos n), Real.rpow_one, ← div_div, div_eq_mul_inv, Real.rpow_def_of_pos (absNorm_pos n), ← Real.exp_neg, mul_assoc, ← Real.exp_add]
  gcongr; nlinarith [Nat.ceil_lt_add_one (Real.log_natCast_nonneg 𝔫.absNorm)]

theorem Moment.mono (m : Moment b j) (h : ∀ 𝔫 ≠ ⊥, ‖a 𝔫‖ ≤ ‖b 𝔫‖) : Moment a j := fun ε p =>
  (m ε p).imp fun C k X l => (k X l).trans' (by gcongr with 𝔫 m; exact h _ (mem_ideals.1 m).1)

theorem moment_of_le (h : ∀ ε > (0 : ℝ), ∃ C, ∀ 𝔫 ≠ ⊥, ‖b 𝔫‖ ≤ C * (𝔫.absNorm : ℝ) ^ ε) (j) : Moment b j := by
  intro ε p
  obtain ⟨C, h⟩ := h (ε / (j + 1)) (by positivity)
  obtain ⟨D, -, s⟩ := sum_inv_absNorm_le F (ε := ε / (j + 1)) (by positivity)
  refine ⟨|C| ^ j * D, fun X l => ?_⟩
  calc _ ≤ ∑ 𝔫 ∈ ideals F X, (|C| * X ^ (ε / (j + 1))) ^ j * (𝔫.absNorm : ℝ)⁻¹ := sum_le_sum fun 𝔫 m => by
          grw [← (mem_ideals.1 m).2, (h 𝔫 (mem_ideals.1 m).1).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))]; rfl
    _ ≤ |C| ^ j * D * (X ^ (ε / (j + 1))) ^ (j + 1) := by grw [← mul_sum, s X l]; exact le_of_eq (by ring)
    _ = _ := by rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_succ, div_mul_cancel₀ _ (by positivity)]

theorem moment_euler (one : ∀ v, c v 0 = 1) (le : ∀ v (k : ℕ), ‖c v k‖ ≤ k + 1) (j) : Moment (euler c) j :=
  moment_of_le (fun _ h => (norm_euler_le F h).imp fun _ k => k.2 c one le) j

theorem Tempered.moment (A : Tempered F) (j) : Moment (euler A.c) j := moment_euler A.one A.le j

theorem Moment.exists_pos (m : Moment b j) (h : 0 < ε) : ∃ C > 0, ∀ X ≥ 1, ∑ 𝔫 ∈ ideals F X, ‖b 𝔫‖ ^ j / 𝔫.absNorm ≤ C * X ^ ε :=
  sum_le_of_summable (fun _ => by positivity) h (moment_iff.1 m _ (by simpa))

theorem Moment.of_le (m : Moment b j) (h : i ≤ j) : Moment b i := moment_iff.2 fun σ l =>
  ((moment_iff.1 m σ l).add (summable_ideals F l)).of_nonneg_of_le (fun _ => by positivity) fun 𝔫 => by
    rw [← one_div, ← add_div]; gcongr
    obtain k | k := le_total ‖b 𝔫‖ 1
    exacts [le_add_of_nonneg_of_le (by positivity) (pow_le_one₀ (norm_nonneg _) k), le_add_of_le_of_nonneg (pow_le_pow_right₀ k h) zero_le_one]

theorem Moment.mul (m : Moment a (2 * j)) (n : Moment b (2 * j)) : Moment (fun 𝔫 => a 𝔫 * b 𝔫) j := moment_iff.2 fun σ l =>
  ((moment_iff.1 m σ l).add (moment_iff.1 n σ l)).of_nonneg_of_le (fun _ => by positivity) fun 𝔫 => by
    rw [← add_div, norm_mul, mul_pow, pow_mul', pow_mul']; gcongr ?_ / _
    nlinarith [sq_nonneg (‖a 𝔫‖ ^ j - ‖b 𝔫‖ ^ j), sq_nonneg (‖a 𝔫‖ ^ j), sq_nonneg (‖b 𝔫‖ ^ j)]

theorem Moment.twist (m : Moment b j) (ψ : Hecke F) : Moment (fun 𝔫 => b 𝔫 * ψ.χ 𝔫) j :=
  m.mono fun 𝔫 _ => by grw [norm_mul, ψ.norm_le, mul_one]

theorem Moment.without (m : Moment (euler c) j) (one : ∀ v, c v 0 = 1) (S) : Moment (euler (without S c)) j :=
  m.mono fun _ => norm_euler_without one

theorem Moment.summable (m : Moment b j) (h : 1 ≤ j) {s : ℂ} (l : 1 < s.re) : Summable fun 𝔫 => b 𝔫 / (𝔫.absNorm : ℂ) ^ s :=
  .of_norm ((moment_iff.1 (m.of_le h) _ l).congr fun 𝔫 => by simp [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_pos.trans l).ne'])

end Automorphic
