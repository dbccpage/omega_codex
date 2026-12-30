import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.CuspFormIndependence.GramMatrix

noncomputable section
namespace AutomorphicGLn.Converse.Dual
open AutomorphicGLn.Statement Filter Real Polynomial Finset

theorem exp_le_inv_pow {η B x Y : ℝ} {m : ℕ} (hη : 0 < η) (hB : m / η ≤ B) (one : 1 ≤ Y) (hx : B * log Y ≤ x) :
    exp (-η * x) ≤ (Y ^ m)⁻¹ := by
  rw [← le_log_iff_exp_le (by positivity), log_inv, log_pow]
  nlinarith [(div_le_iff₀ hη).1 hB, log_nonneg one]

variable {k : Type} [Field k] [NumberField k] {F : Forms k} (P : F.ImaginaryQuadraticCuspFormHypotheses)

open Classical in
def HasFormula : Prop :=
  ∀ K, ∃ η > 0, ∃ c : ℕ, ∀ᶠ T : ℝ in atTop, ∀ σ ∈ F.small K T, ∀ τ ∈ F.small K T, ∃ Z : Finset ℂ,
    (∀ ρ ∈ Z, 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T + 2) ∧ ∀ f E, IsSmall f η T⁻¹ T E →
      ‖∑' n, coef F σ τ n * f (deg n) - (if σ = τ then lap f 0 else 0) +
        ∑ ρ ∈ Z, analyticOrderNatAt (P.L σ τ) ρ * lap f (ρ - 1)‖ ≤ T ^ c * E

theorem eq_of_deg_near {n n' : Power k} (e : n.1 = n'.1) (h : |deg n - deg n'| ≤ 1 / 4) : n = n' := by
  have l : log 2 ≤ log (ResidueFieldSize n'.1) := log_le_log two_pos (mod_cast two_le_placeNorm₃ _)
  have := log_two_gt_d9
  rw [deg_eq, deg_eq, e, abs_le] at h
  have a : ((n.2 : ℕ) : ℝ) < (n'.2 : ℕ) + 1 := by nlinarith
  have b : ((n'.2 : ℕ) : ℝ) < (n.2 : ℕ) + 1 := by nlinarith
  exact Prod.ext e (PNat.eq (le_antisymm (Nat.le_of_lt_succ (mod_cast a)) (Nat.le_of_lt_succ (mod_cast b))))

variable [IsImaginaryQuadratic k]

include P in
theorem omitted {K : ℕ} (hK : 1 ≤ K) {σ τ : F.Form} (hσ : F.rank σ ≤ K) (hτ : F.rank τ ≤ K) {ex : Finset ℕ} {x M : ℝ}
    (hex : ∀ p ∈ ex, (p : ℝ) ^ 2 ≤ exp ((j₀ K : ℝ)⁻¹ * x)) {f : ℝ → ℂ} (zero : ∀ y ∉ Set.Ioo x (x + 1 / (4 * K)), f y = 0)
    (hM : ∀ y, ‖f y‖ ≤ M) : ‖∑' n, coef F σ τ n * f (deg n) - ∑ n ∈ bin k K ex x, coef F σ τ n * f (deg n)‖ ≤
      6 * K ^ 2 * exp (-(2 / j₀ K) * x) * M := by
  classical
  have M0 := (norm_nonneg _).trans (hM 0)
  have thin : (1 / (4 * K) : ℝ) ≤ 1 / 4 := by gcongr; exact mod_cast by omega
  have j2 : (2 : ℝ) ≤ j₀ K := mod_cast by unfold j₀; omega
  set b := x + 1 / (4 * K) with hb
  let S := {n ∈ upTo k b | deg n ∈ Set.Ico x b}
  have mem {n} : n ∈ S ↔ deg n ∈ Set.Ico x b := mem_filter.trans (and_iff_right_of_imp fun h => mem_upTo.2 h.2.le)
  rw [tsum_eq_sum (s := S) fun n hn => by rw [zero _ fun h => hn (mem.2 (Set.Ioo_subset_Ico_self h)), mul_zero],
    ← sum_sdiff_eq_sub fun n hn => mem.2 (mem_bin.1 hn).1]
  have low (n : Power k) (hn : n ∈ S \ bin k K ex x) : log (ResidueFieldSize n.1) ≤ (j₀ K : ℝ)⁻¹ * b := by
    rw [Finset.mem_sdiff, mem, mem_bin] at hn
    by_cases e : below n.1 ∈ ex
    · grw [log_le_iff_le_exp (placeNorm_pos₈ _), norm_le_below_sq, Nat.cast_pow, hex _ e, hn.1.1, hn.1.2.le]
    · have : j₀ K ≤ n.2 := le_of_not_ge fun h => hn.2 ⟨hn.1, e, h⟩
      grw [le_inv_mul_iff₀ (by positivity), this, ← deg_eq, hn.1.2.le]
  have card : #(S \ bin k K ex x) ≤ #(upTo k ((j₀ K : ℝ)⁻¹ * b)) :=
    card_le_card_of_injOn (fun n => (n.1, 1)) (fun n hn => by simpa [deg_eq] using low n hn) fun n hn n' hn' e => by
      obtain ⟨_, _⟩ := mem.1 (mem_sdiff.1 hn).1
      obtain ⟨_, _⟩ := mem.1 (mem_sdiff.1 hn').1
      exact eq_of_deg_near (Prod.mk.inj e).1 (abs_le.2 ⟨by linarith, by linarith⟩)
  refine (norm_sum_le_of_le _ (n := fun _ => exp ((j₀ K : ℝ)⁻¹ * b) * (K ^ 2 * exp (-(4 / j₀ K * x))) * M)
    fun n hn => norm_mul_le_of_le ?_ (hM _)).trans ?_
  · simp only [coef, norm_mul, Complex.norm_conj, Complex.norm_real, norm_of_nonneg (weight_nonneg n)]
    rw [weight, mul_assoc]
    refine mul_le_mul ((low n hn).trans (by linarith [add_one_le_exp ((j₀ K : ℝ)⁻¹ * b)])) ?_ (by positivity) (by positivity)
    grw [P.norm_seq_le_of_rank hσ, P.norm_seq_le_of_rank hτ, (mem.1 (mem_sdiff.1 hn).1).1]
    rw [mul_mul_mul_comm, ← sq, mul_left_comm, ← exp_add, ← exp_add, j₀]
    apply le_of_eq; congr 2; push_cast; field_simp; ring
  · grw [sum_const, nsmul_eq_mul, card, card_upTo]
    calc _ = 2 * K ^ 2 * (exp (2 / j₀ K * (b - x)) * exp (-(2 / j₀ K) * x)) * M := by
          rw [← exp_add, show 2 / j₀ K * (b - x) + -(2 / j₀ K) * x = (j₀ K : ℝ)⁻¹ * b + (j₀ K : ℝ)⁻¹ * b + -(4 / j₀ K * x) by ring,
            exp_add, exp_add]; ring
      _ ≤ _ := by
        grw [show b - x ≤ 1 by linarith, mul_one, show exp (2 / j₀ K) ≤ 3 from
          (exp_le_exp.2 (div_le_one_of_le₀ j2 (by positivity))).trans exp_one_lt_three.le]
        exact le_of_eq (by ring)

theorem hasEntries (formula : HasFormula P) (repels : ZeroRepulsion P) : HasEntries F := by
  classical
  intro K hK
  obtain ⟨η, hη, c, formula⟩ := formula K
  obtain ⟨c₁, repels⟩ := repels K
  obtain ⟨c₂, count⟩ := P.count K
  obtain ⟨d₁, h₁⟩ := exists_nat_ge c₁
  obtain ⟨d₂, h₂⟩ := exists_nat_ge c₂
  obtain ⟨m, hm⟩ : ∃ m, m = 7 * d₁ + d₂ + 1 := ⟨_, rfl⟩
  have j0 : (0 : ℝ) < j₀ K := by unfold j₀; positivity
  have ev (r : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop r
  obtain ⟨B, B1, B2, B3, B4⟩ := ((eventually_ge_atTop (7 * d₁ + 1)).and <| (ev ((m + 6 * c + 6 : ℕ) / η)).and <|
    (ev ((m + 3 : ℕ) / (2 / j₀ K))).and (ev (j₀ K))).exists
  refine ⟨m + 6 * c + 11 + 2, B, fun ex => ?_⟩
  filter_upwards [(tendsto_pow_atTop (n := 6) (by simp)).eventually formula, (tendsto_pow_atTop (n := 7) (by simp)).eventually repels,
    count, eventually_ge_atTop 6, eventually_ge_atTop (64 / (1 / (4 * K)) : ℝ), eventually_ge_atTop (384 * K ^ 3 : ℝ),
    (eventually_all_finset ex).2 fun p _ => eventually_ge_atTop ((p : ℝ) ^ 2)] with Y formula repels count six wide big hex
  intro x hx S hS σ hσ
  have one : 1 ≤ Y := by linarith
  have log0 := log_nonneg one
  have up {τ} (hτ : τ ∈ S) (i : ℕ) : τ ∈ F.small K (Y ^ (i + 1)) := F.small_mono le_rfl (le_self_pow₀ one (by simp)) (hS hτ)
  choose! Z hZ formula using fun τ (hτ : τ ∈ S) => formula σ (up hσ 5) τ (up hτ 5)
  refine ⟨fun τ => ∑ ρ ∈ Z τ, analyticOrderNatAt (P.L σ τ) ρ * exp (-(1 - ρ.re) * x) + 2 * (Y ^ m)⁻¹, ?_,
    fun τ hτ => ⟨by positivity, fun φ hφ dvd => ?_⟩⟩
  · have := repels σ (up hσ 6) x (le_trans (by grw [log_pow, ← mul_assoc, h₁]; gcongr; exact mod_cast by omega) hx.1)
      ((S.sigma Z).map (Equiv.sigmaEquivProd _ _).toEmbedding) (forall_mem_map.2 fun z hz =>
        have ⟨a, b, c⟩ := hZ _ (mem_sigma.1 hz).1 _ (mem_sigma.1 hz).2
        ⟨up (mem_sigma.1 hz).1 6, a, b, c.trans (by rw [pow_succ Y 6]; nlinarith only [one_le_pow₀ (n := 6) one, six])⟩)
    simp only [sum_map, sum_sigma, Equiv.coe_toEmbedding, Equiv.sigmaEquivProd_apply] at this
    have card : #S ≤ Y ^ d₂ := by
      grw [← Set.ncard_coe_finset, Set.ncard_le_ncard hS count.1, count.2, rpow_le_rpow_of_exponent_le one h₂, rpow_natCast]
    grw [sum_add_distrib, this, sum_const, nsmul_eq_mul, card, ← pow_le_pow_right₀ one B1,
      ← rpow_le_rpow_of_exponent_le (one_le_pow₀ one) (neg_le_neg h₁), rpow_neg (by positivity), rpow_natCast, hm]
    simp only [pow_add, pow_mul, pow_one]
    field_simp
    linarith
  · set b := x + 1 / (4 * K) with hb
    have hab : x < b := lt_add_of_pos_right _ (by positivity)
    have width : b - x = 1 / (4 * K) := add_sub_cancel_left _ _
    have thin : (1 / (4 * K) : ℝ) ≤ 1 := div_le_self zero_le_one (mod_cast by omega)
    have e : ends x b ∣ φ := (dvd_pow_self _ (by omega)).trans dvd
    have m0 := mass_nonneg (φ := φ) hab.le
    have a₁ := formula τ hτ _ _ (isSmall_cut (E := (Y ^ (m + 6 * c))⁻¹) (le_trans (by positivity) hx.1) hab hφ one (width ▸ wide) dvd hη.le
      (by positivity) (by grw [inv_mul_le_one₀ (by positivity), ← pow_le_pow_right₀ one (show 2 ≤ 6 by simp)]; nlinarith only [hx.2, thin, hb, six])
      le_rfl ((exp_le_inv_pow hη B2 one hx.1).trans_eq (by rw [pow_add _ _ 6, mul_inv]; rfl))
      (by rw [pow_add _ _ 11]; field_simp; exact six))
    rw [lap_cut hab.le e, ← mul_assoc, show (Y ^ 6) ^ c * (Y ^ (m + 6 * c))⁻¹ = (Y ^ m)⁻¹ by rw [pow_add, pow_mul]; field_simp] at a₁
    have a₂ := (omitted P hK (hS hσ).2.1 (hS hτ).2.1 (ex := ex) (fun p hp => (hex p hp).trans (by
        grw [← log_le_iff_le_exp (by positivity), le_inv_mul_iff₀ j0, B4, hx.1])) (fun _ => cut_eq_zero e)
      fun y => markov_integral hab hφ one _ ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩).trans
      (c := (Y ^ m)⁻¹ * mass x b φ) (by
        grw [width, ← mass, exp_le_inv_pow (by positivity) B3 one hx.1, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ m0
        rw [pow_add]; field_simp; linarith only [big])
    have a₃ := norm_sum_le_of_le (Z τ) fun ρ hρ => norm_mul_le_of_le (Complex.norm_natCast (analyticOrderNatAt (P.L σ τ) ρ)).le
      (norm_moment_le (φ := φ) (z := ρ - 1) (r := -(1 - ρ.re) * x) hab.le fun y hy => by
        rw [Complex.sub_re, Complex.one_re]; nlinarith only [hy.1, (hZ τ hτ ρ hρ).2.1])
    convert norm_sub_le_of_le (norm_sub_le_of_le a₁ a₂) a₃ using 1
    · rw [defect, sum_congr rfl fun n (hn : n ∈ bin k K ex x) =>
        congrArg (coef F σ τ n * ·) (cut_of_mem (φ := φ) (Set.Ico_subset_Icc_self (mem_bin.1 hn).1)),
        show moment x b φ 0 = ∫ y in x..b, φ.eval (y : ℂ) by simp [moment]]
      congr 1; ring
    · simp only [add_mul, sum_mul, mul_assoc]; ring

end AutomorphicGLn.Converse.Dual
