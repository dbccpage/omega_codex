import Gln.Reciprocity.FontaineMazur.WeilPairing.RegularFunctions

open MeasureTheory Real Set Filter Topology
open ArithmeticFunction (vonMangoldt)

namespace FontaineMazurTheory.Weil

variable {C : ℝ} {D E N : ℝ → ℝ} {p : ℕ}

noncomputable def growth (u : ℝ) : ℝ := exp (-u / 4) + exp (5 * u / 4)

theorem growth_pos (u : ℝ) : 0 < growth u := by unfold growth; positivity

@[fun_prop] theorem continuous_growth : Continuous growth := by unfold growth; fun_prop

theorem Regular.integrable_growth_mul (hD : Regular D) : Integrable fun u => growth u * D u :=
  ((hD.integrable_exp_const_mul (σ := -1 / 4) (by norm_num)).add
    (hD.integrable_exp_const_mul (σ := 5 / 4) (by norm_num))).congr
    (.of_forall fun u => by simp only [growth, Pi.add_apply]; ring_nf)

private theorem integrable_of_le {f : ℝ → ℝ} (hf : Measurable f) (h : ∀ u, |f u| ≤ C * growth u) (hE : Regular E) :
    Integrable fun u => f u * E u :=
  (hE.abs.integrable_growth_mul.const_mul C).mono' (hf.mul hE.measurable).aestronglyMeasurable
    (.of_forall fun u => by grw [norm_eq_abs, abs_mul, h, mul_assoc]; rfl)

private noncomputable def term (D : ℝ → ℝ) (u t : ℝ) : ℝ := exp u * (D (u + t) + D (u - t) / exp t)

private theorem abs_term_le (hD : RegularBy C D) (u t : ℝ) : |term D u t| ≤ exp (-(5 / 4) * t) * C * growth u := by
  grw [term, abs_mul, abs_exp, abs_add_le, abs_div, abs_exp, hD.abs_le_exp (σ := -(5 / 4)) (by norm_num) (u + t),
    hD.abs_le_exp (σ := 1 / 4) (by norm_num) (u - t)]
  have h1 : exp u * exp (-(5 / 4) * (u + t)) = exp (-(5 / 4) * t) * exp (-u / 4) := by
    simp only [← exp_add]; ring_nf
  have h2 : exp u * exp (1 / 4 * (u - t)) / exp t = exp (-(5 / 4) * t) * exp (5 * u / 4) := by
    simp only [← exp_add, ← exp_sub]; ring_nf
  unfold growth
  linear_combination C * h1 + C * h2

private theorem measurable_term (hD : Regular D) (t : ℝ) : Measurable (term D · t) := by
  have := hD.measurable; unfold term; fun_prop

private theorem integral_term_mul (hD : Regular D) (hE : Regular E) (t : ℝ) :
    ∫ u, term D u t * E u = (∫ u, exp u * (D (u + t) * E u)) + ∫ u, exp u * (E (u + t) * D u) := by
  have int {D E} (hD : Regular D) (hE : Regular E) : Integrable fun u => exp u * (D (u + t) * E u) := by
    simpa only [mul_left_comm] using hE.integrable_exp_mul.bdd_mul (hD.integrable.comp_add_right t).1
      (.of_forall fun u => hD.choose_spec.abs_le_const (u + t))
  rw [← integral_sub_right_eq_self (fun u => exp u * (E (u + t) * D u)) t,
    ← integral_add (int hD hE) ((int hE hD).comp_sub_right t)]
  congr 1; ext u
  rw [term, exp_sub, sub_add_cancel]; ring

private structure Shifts (c t : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ c i
  summable : Summable fun i => c i * exp (-(5 / 4) * t i)

section

variable {c t : ℕ → ℝ} (S : Shifts c t)
include S

private theorem Shifts.le (hD : RegularBy C D) (u : ℝ) (i : ℕ) :
    ‖c i * term D u (t i)‖ ≤ c i * exp (-(5 / 4) * t i) * C * growth u := by
  rw [norm_eq_abs, abs_mul, abs_of_nonneg (S.nonneg i)]
  linarith [mul_le_mul_of_nonneg_left (abs_term_le hD u (t i)) (S.nonneg i)]

private theorem Shifts.terms (hD : Regular D) (u : ℝ) : Summable fun i => c i * term D u (t i) :=
  ((S.summable.mul_right _).mul_right _).of_norm_bounded (S.le hD.choose_spec u)

private theorem Shifts.abs_le (hD : RegularBy C D) (u : ℝ) :
    |∑' i, c i * term D u (t i)| ≤ (∑' i, c i * exp (-(5 / 4) * t i)) * C * growth u :=
  tsum_of_norm_bounded ((S.summable.hasSum.mul_right _).mul_right _) (S.le hD u)

private theorem Shifts.measurable (hD : Regular D) : Measurable fun u => ∑' i, c i * term D u (t i) :=
  measurable_of_tendsto_metrizable' atTop (f := fun (s : Finset ℕ) u => ∑ i ∈ s, c i * term D u (t i))
    (fun s => s.measurable_sum fun _ _ => (measurable_term hD _).const_mul _)
    (tendsto_pi_nhds.2 fun u => (S.terms hD u).hasSum)

private theorem Shifts.continuous (hD : Regular D) (h : Continuous D) :
    Continuous fun u => ∑' i, c i * term D u (t i) := by
  obtain ⟨C, hD⟩ := hD
  refine continuous_iff_continuousAt.2 fun u => tendsto_tsum_of_dominated_convergence
    ((S.summable.mul_right C).mul_right (growth u + 1))
    (fun i => Continuous.tendsto (f := fun u => c i * term D u (t i)) (by unfold term; fun_prop) u) ?_
  filter_upwards [(continuous_growth.tendsto u).eventually_le_const (lt_add_one _)] with v hv i
  have := hD.nonneg; have := S.nonneg i
  grw [S.le hD, hv]

private theorem Shifts.hasSum (hD : Regular D) (hE : Regular E) :
    HasSum (fun i => c i * ((∫ u, exp u * (D (u + t i) * E u)) + ∫ u, exp u * (E (u + t i) * D u)))
      (∫ u, (∑' i, c i * term D u (t i)) * E u) := by
  have h := hasSum_integral_of_dominated_convergence (μ := volume) (F := fun i u => c i * term D u (t i) * E u)
    (fun i u => c i * exp (-(5 / 4) * t i) * (hD.choose * (growth u * |E| u)))
    (fun i => (((measurable_term hD _).const_mul _).mul hE.measurable).aestronglyMeasurable)
    (fun i => .of_forall fun u => by grw [norm_mul, S.le hD.choose_spec]; simp [mul_assoc])
    (.of_forall fun u => S.summable.mul_right _)
    (by simp only [tsum_mul_right]; exact (hE.abs.integrable_growth_mul.const_mul _).const_mul _)
    (.of_forall fun u => (S.terms hD u).hasSum.mul_right (E u))
  simpa only [mul_assoc, integral_const_mul, integral_term_mul hD hE] using h

end

private theorem powers (hp : 2 ≤ p) : Shifts (fun _ => log p) fun i => (i + 1) * log p := by
  have pos : 0 < log p := log_pos (mod_cast hp)
  refine ⟨fun _ => pos.le, .mul_left _ (((summable_nat_add_iff 1).2
    (summable_exp_nat_mul_iff.2 (by linarith : -(5 / 4) * log p < 0))).congr fun i => ?_)⟩
  push_cast; ring_nf

private theorem integers : Shifts (fun n => vonMangoldt n) fun n => log n := by
  refine ⟨fun _ => ArithmeticFunction.vonMangoldt_nonneg,
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 5 / 4) (by norm_num)).norm.congr fun n => ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rw [LSeries.norm_term_eq, if_neg hn.ne', Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
    rpow_def_of_pos (mod_cast hn), neg_mul, exp_neg, mul_comm (log n), ← div_eq_mul_inv]
  norm_num

private theorem term_pow (hp : 2 ≤ p) (u : ℝ) (i : ℕ) : log p * term D u ((i + 1) * log p) =
    exp u * log p * (D (u + (i + 1) * log p) + D (u - (i + 1) * log p) / (p : ℝ) ^ (i + 1)) := by
  rw [term, ← Nat.cast_add_one, exp_nat_mul, exp_log (by positivity)]; ring

private theorem term_log (u : ℝ) (n : ℕ) :
    vonMangoldt n * term D u (log n) = exp u * (vonMangoldt n * (D (u + log n) + D (u - log n) / n)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rw [term, exp_log (by positivity)]; ring

private theorem primeTerm_eq (hp : 2 ≤ p) : primeTerm p D = fun u => ∑' i : ℕ, log p * term D u ((i + 1) * log p) := by
  simp only [term_pow hp, tsum_mul_left]; rfl

private theorem finiteTerm_eq : finiteTerm D = fun u => ∑' n : ℕ, vonMangoldt n * term D u (log n) := by
  simp only [term_log, tsum_mul_left]; rfl

theorem hasSum_primes_of_vonMangoldt (f : ℝ → ℝ) {s : ℝ} (h : HasSum (fun n : ℕ => vonMangoldt n * f (log n)) s) :
    HasSum (fun p : Nat.Primes => ∑' i : ℕ, log (p : ℕ) * f ((i + 1) * log (p : ℕ))) s := by
  have h1 := (hasSum_subtype_iff_of_support_subset (s := {n | IsPrimePow n}) fun n hn =>
    ArithmeticFunction.vonMangoldt_ne_zero_iff.1 (left_ne_zero_of_mul hn)).2 h
  have h2 : HasSum (fun x : Nat.Primes × ℕ => log (x.1 : ℕ) * f ((x.2 + 1) * log (x.1 : ℕ))) s :=
    (Nat.Primes.prodNatEquiv.hasSum_iff.2 h1).congr_fun fun ⟨p, i⟩ => by
      change _ = vonMangoldt (p.1 ^ (i + 1)) * f (log (p.1 ^ (i + 1) : ℕ))
      simp [ArithmeticFunction.vonMangoldt_apply_pow, ArithmeticFunction.vonMangoldt_apply_prime p.2]
  exact h2.prod_fiberwise fun p => (h2.summable.prod_factor p).hasSum

private theorem hasSum_ite {f : ℕ → ℝ} {s : ℝ} (h : HasSum (fun p : Nat.Primes => f p) s) :
    HasSum (fun p => if p.Prime then f p else 0) s :=
  ((hasSum_subtype_iff_indicator (f := f) (s := {p | p.Prime})).1 h).congr_fun fun p => by simp [indicator_apply]

theorem tendsto_sum_primesBelow {f : ℕ → ℝ} {s : ℝ} (h : HasSum (fun p : Nat.Primes => f p) s) :
    Tendsto (fun n : ℕ => ∑ p ∈ n.primesBelow, f p) atTop (𝓝 s) := by
  simpa only [Nat.primesBelow, Finset.sum_filter] using (hasSum_ite h).tendsto_sum_nat

theorem sum_le_of_hasSum_primes {f : ℕ → ℝ} {a : ℝ} (h : HasSum (fun p : Nat.Primes => f p) a)
    (h0 : ∀ p, p.Prime → 0 ≤ f p) {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) : ∑ p ∈ s, f p ≤ a :=
  (Finset.sum_ite_of_true hs _ _).ge.trans (sum_le_hasSum s (fun p _ => by grind) (hasSum_ite h))

theorem Regular.summable_primeTerm (hD : Regular D) (hp : 2 ≤ p) (u : ℝ) :
    Summable fun i : ℕ => D (u + (i + 1) * log p) + D (u - (i + 1) * log p) / (p : ℝ) ^ (i + 1) :=
  (summable_mul_left_iff (mul_pos (exp_pos u) (log_pos (mod_cast hp))).ne').1
    (((powers hp).terms hD u).congr (term_pow hp u))

theorem Regular.summable_finiteTerm (hD : Regular D) (u : ℝ) :
    Summable fun n : ℕ => ArithmeticFunction.vonMangoldt n * (D (u + log n) + D (u - log n) / n) :=
  (summable_mul_left_iff (exp_pos u).ne').1 ((integers.terms hD u).congr (term_log u))

theorem Regular.hasSum_primeTerm (hD : Regular D) (u : ℝ) :
    HasSum (fun p : Nat.Primes => primeTerm p D u) (finiteTerm D u) := by
  rw [finiteTerm_eq]
  exact (hasSum_primes_of_vonMangoldt (term D u) (integers.terms hD u).hasSum).congr_fun fun p => by
    rw [primeTerm_eq p.2.two_le]

theorem exists_abs_finiteTerm_le : ∃ K > 0, ∀ C D, RegularBy C D → ∀ u, |finiteTerm D u| ≤ K * C * growth u := by
  refine ⟨max (∑' n : ℕ, vonMangoldt n * exp (-(5 / 4) * log n)) 1, by positivity, fun C D hD u => ?_⟩
  have := hD.nonneg; have := growth_pos u
  rw [finiteTerm_eq]
  exact (integers.abs_le hD u).trans (by gcongr; exact le_max_left ..)

theorem eventually_abs_finiteTerm_sub_le (C R : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∀ D, RegularBy C D → ∀ u, |u| ≤ R → |finiteTerm D u - ∑ p ∈ n.primesBelow, primeTerm p D u| ≤ ε := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image continuous_growth.continuousOn
  let W (p : ℕ) := (∑' i : ℕ, log p * exp (-(5 / 4) * ((i + 1) * log p))) * C * M
  obtain ⟨a, hW⟩ : ∃ a, HasSum (fun p : Nat.Primes => W p) a :=
    ⟨_, ((hasSum_primes_of_vonMangoldt (fun t => exp (-(5 / 4) * t)) integers.summable.hasSum).mul_right C).mul_right M⟩
  filter_upwards [(tendsto_sum_primesBelow hW).eventually_const_le (sub_lt_self a hε)] with n hn D hD u hu
  have le (p : ℕ) (hp : p.Prime) : |primeTerm p D u| ≤ W p := by
    have := hD.nonneg
    rw [primeTerm_eq hp.two_le]
    exact ((powers hp.two_le).abs_le hD u).trans
      (mul_le_mul_of_nonneg_left (hM ⟨u, abs_le.1 hu, rfl⟩) (by positivity))
  have h1 := sum_le_of_hasSum_primes (f := fun p => W p + primeTerm p D u) (hW.add (hD.regular.hasSum_primeTerm u))
    (fun p hp => by linarith [(abs_le.1 (le p hp)).1]) fun _ => Nat.prime_of_mem_primesBelow (n := n)
  have h2 := sum_le_of_hasSum_primes (f := fun p => W p - primeTerm p D u) (hW.sub (hD.regular.hasSum_primeTerm u))
    (fun p hp => by linarith [(abs_le.1 (le p hp)).2]) fun _ => Nat.prime_of_mem_primesBelow (n := n)
  rw [Finset.sum_add_distrib] at h1
  rw [Finset.sum_sub_distrib] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem primeTerm_nonneg (h : 0 ≤ D) (p : ℕ) (u : ℝ) : 0 ≤ primeTerm p D u :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ => add_nonneg (h _) (div_nonneg (h _) (by positivity)))

theorem finiteTerm_nonneg (h : 0 ≤ D) (u : ℝ) : 0 ≤ finiteTerm D u :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (add_nonneg (h _) (div_nonneg (h _) (by positivity))))

theorem primeTerm_add (hD : Regular D) (hE : Regular E) (hp : 2 ≤ p) (u : ℝ) :
    primeTerm p (D + E) u = primeTerm p D u + primeTerm p E u := by
  simp only [primeTerm, ← mul_add, ← (hD.summable_primeTerm hp u).tsum_add (hE.summable_primeTerm hp u), Pi.add_apply]
  congr 2; ext i; ring

theorem finiteTerm_add (hD : Regular D) (hE : Regular E) (u : ℝ) :
    finiteTerm (D + E) u = finiteTerm D u + finiteTerm E u := by
  simp only [finiteTerm, ← mul_add, ← (hD.summable_finiteTerm u).tsum_add (hE.summable_finiteTerm u), Pi.add_apply]
  congr 2; ext i; ring

@[simp] theorem primeTerm_smul (p : ℕ) (c : ℝ) (D : ℝ → ℝ) (u : ℝ) : primeTerm p (c • D) u = c * primeTerm p D u := by
  simp only [primeTerm, ← tsum_mul_left, Pi.smul_apply, smul_eq_mul]
  congr 1; ext i; ring

@[simp] theorem finiteTerm_smul (c : ℝ) (D : ℝ → ℝ) (u : ℝ) : finiteTerm (c • D) u = c * finiteTerm D u := by
  simp only [finiteTerm, ← tsum_mul_left, Pi.smul_apply, smul_eq_mul]
  congr 1; ext i; ring

theorem primeTerm_translate (p : ℕ) (a : ℝ) (D : ℝ → ℝ) (u : ℝ) :
    primeTerm p (translate a D) u = exp a * primeTerm p D (u - a) := by
  simp only [primeTerm, translate_apply, ← mul_assoc, ← exp_add, add_sub_cancel, sub_add_eq_add_sub, sub_right_comm u a]

theorem finiteTerm_translate (a : ℝ) (D : ℝ → ℝ) (u : ℝ) :
    finiteTerm (translate a D) u = exp a * finiteTerm D (u - a) := by
  simp only [finiteTerm, translate_apply, ← mul_assoc, ← exp_add, add_sub_cancel, sub_add_eq_add_sub, sub_right_comm u a]

theorem primeTerm_mono (hD : Regular D) (hE : Regular E) (h : D ≤ E) (hp : 2 ≤ p) (u : ℝ) :
    primeTerm p D u ≤ primeTerm p E u := by
  rw [← add_sub_cancel D E, primeTerm_add hD (hE.sub hD) hp]
  exact le_add_of_nonneg_right (primeTerm_nonneg (sub_nonneg.2 h) p u)

theorem sum_le_primeTerm (hD : Regular D) (h : 0 ≤ D) (hp : 2 ≤ p) (n : ℕ) (u : ℝ) :
    exp u * log p * ∑ i ∈ Finset.range n, (D (u + (i + 1) * log p) + D (u - (i + 1) * log p) / (p : ℝ) ^ (i + 1)) ≤
      primeTerm p D u :=
  mul_le_mul_of_nonneg_left ((hD.summable_primeTerm hp u).sum_le_tsum _ fun _ _ =>
    add_nonneg (h _) (div_nonneg (h _) (by positivity))) (by positivity)

theorem sum_primeTerm_le (hD : Regular D) (h : 0 ≤ D) {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (u : ℝ) :
    ∑ p ∈ s, primeTerm p D u ≤ finiteTerm D u :=
  sum_le_of_hasSum_primes (hD.hasSum_primeTerm u) (fun p _ => primeTerm_nonneg h p u) hs

theorem Regular.continuous_primeTerm (hD : Regular D) (h : Continuous D) (hp : 2 ≤ p) : Continuous (primeTerm p D) :=
  primeTerm_eq hp ▸ (powers hp).continuous hD h

theorem Regular.continuous_finiteTerm (hD : Regular D) (h : Continuous D) : Continuous (finiteTerm D) :=
  finiteTerm_eq ▸ integers.continuous hD h

theorem Regular.measurable_primeTerm (hD : Regular D) (hp : 2 ≤ p) : Measurable (primeTerm p D) :=
  primeTerm_eq hp ▸ (powers hp).measurable hD

theorem Regular.measurable_finiteTerm (hD : Regular D) : Measurable (finiteTerm D) :=
  finiteTerm_eq ▸ integers.measurable hD

theorem integrable_primeTerm_mul (hD : Regular D) (hE : Regular E) (hp : 2 ≤ p) :
    Integrable fun u => primeTerm p D u * E u := by
  rw [primeTerm_eq hp]
  exact integrable_of_le ((powers hp).measurable hD) ((powers hp).abs_le hD.choose_spec) hE

theorem integrable_finiteTerm_mul (hD : Regular D) (hE : Regular E) : Integrable fun u => finiteTerm D u * E u := by
  rw [finiteTerm_eq]
  exact integrable_of_le (integers.measurable hD) (integers.abs_le hD.choose_spec) hE

theorem hasSum_primeForm_powers (hD : Regular D) (hE : Regular E) (hp : 2 ≤ p) :
    HasSum (fun i : ℕ => log p * ((∫ u, exp u * (D (u + (i + 1) * log p) * E u)) +
      ∫ u, exp u * (E (u + (i + 1) * log p) * D u))) (primeForm p D E) := by
  rw [primeForm, primeTerm_eq hp]
  exact (powers hp).hasSum hD hE

theorem hasSum_integral_finiteTerm (hD : Regular D) (hE : Regular E) :
    HasSum (fun n : ℕ => vonMangoldt n * ((∫ u, exp u * (D (u + log n) * E u)) + ∫ u, exp u * (E (u + log n) * D u)))
      (∫ u, finiteTerm D u * E u) := by
  rw [finiteTerm_eq]
  exact integers.hasSum hD hE

theorem hasSum_primeForm_finiteTerm (hD : Regular D) (hE : Regular E) :
    HasSum (fun p : Nat.Primes => primeForm p D E) (∫ u, finiteTerm D u * E u) :=
  (hasSum_primes_of_vonMangoldt (fun t => (∫ u, exp u * (D (u + t) * E u)) + ∫ u, exp u * (E (u + t) * D u))
    (hasSum_integral_finiteTerm hD hE)).congr_fun fun p => (hasSum_primeForm_powers hD hE p.2.two_le).tsum_eq.symm

theorem integral_finiteTerm_comm (hD : Regular D) (hE : Regular E) :
    ∫ u, finiteTerm D u * E u = ∫ u, finiteTerm E u * D u :=
  (hasSum_integral_finiteTerm hD hE).unique ((hasSum_integral_finiteTerm hE hD).congr_fun fun _ => by ring)

theorem primeForm_comm (hD : Regular D) (hE : Regular E) (hp : 2 ≤ p) : primeForm p D E = primeForm p E D :=
  (hasSum_primeForm_powers hD hE hp).unique ((hasSum_primeForm_powers hE hD hp).congr_fun fun _ => by ring)

theorem primeForm_nonneg (hD : 0 ≤ D) (hE : 0 ≤ E) (p : ℕ) : 0 ≤ primeForm p D E :=
  integral_nonneg fun u => mul_nonneg (primeTerm_nonneg hD p u) (hE u)

theorem primeForm_add_right (hN : Regular N) (hD : Regular D) (hE : Regular E) (hp : 2 ≤ p) :
    primeForm p N (D + E) = primeForm p N D + primeForm p N E := by
  simpa [primeForm, mul_add] using integral_add (integrable_primeTerm_mul hN hD hp) (integrable_primeTerm_mul hN hE hp)

theorem primeForm_add_left (hD : Regular D) (hE : Regular E) (hN : Regular N) (hp : 2 ≤ p) :
    primeForm p (D + E) N = primeForm p D N + primeForm p E N := by
  rw [primeForm_comm (hD.add hE) hN hp, primeForm_add_right hN hD hE hp, primeForm_comm hN hD hp, primeForm_comm hN hE hp]

@[simp] theorem primeForm_smul_left (p : ℕ) (c : ℝ) (D E : ℝ → ℝ) : primeForm p (c • D) E = c * primeForm p D E := by
  simp [primeForm, mul_assoc, integral_const_mul]

@[simp] theorem primeForm_smul_right (p : ℕ) (c : ℝ) (D E : ℝ → ℝ) : primeForm p D (c • E) = c * primeForm p D E := by
  simp [primeForm, mul_left_comm _ c, integral_const_mul]

end FontaineMazurTheory.Weil
