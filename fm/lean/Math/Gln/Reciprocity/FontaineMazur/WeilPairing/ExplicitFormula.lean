import Gln.Reciprocity.FontaineMazur.WeilPairing.PrimeTerms
import Gln.Reciprocity.FontaineMazur.WeilPairing.ArchimedeanTerm
import Gln.Reciprocity.FontaineMazur.WeilPairing.Approximation
import Gln.Reciprocity.FontaineMazur.WeilPairing.ZeroTerm
import Gln.Reciprocity.FontaineMazur.WeilPairing.SmoothFunctions.Plateau
import Gln.Reciprocity.FontaineMazur.WeilPairing.Zeta.Main

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Weil

variable {u : ℝ} {D E N : ℝ → ℝ}

@[simp] theorem pairing_smul (c : ℝ) (D : ℝ → ℝ) (u : ℝ) : pairing (c • D) u = c * pairing D u := by
  simp [pairing, mul_add]

@[simp] theorem pairing_zero (u : ℝ) : pairing 0 u = 0 := by simpa using pairing_smul 0 0 u

theorem pairing_translate (a : ℝ) (D : ℝ → ℝ) (u : ℝ) : pairing (translate a D) u = exp a * pairing D (u - a) := by
  simp only [pairing, finiteTerm_translate, archTerm_translate, mul_add]

theorem pairing_reflect (D : ℝ → ℝ) (u : ℝ) : pairing (reflect D) u = exp u * pairing D (-u) := by
  rw [pairing, pairing, archTerm_reflect, mul_add, finiteTerm, finiteTerm, ← tsum_mul_left (a := exp (-u))]
  congr with n
  obtain rfl | pos := n.eq_zero_or_pos
  · simp
  simp only [reflect, neg_add', show -(u - log n) = -u + log n by ring, exp_add, exp_sub, exp_log (Nat.cast_pos.2 pos)]
  field

theorem pairing_add (hD : IsSmooth D) (hE : IsSmooth E) (u : ℝ) : pairing (D + E) u = pairing D u + pairing E u := by
  simp only [pairing, finiteTerm_add hD.regular hE.regular,
    archTerm_add hD.regular hE.regular (hD.differentiable u) (hE.differentiable u)]
  ring

theorem pairing_sub (hD : IsSmooth D) (hE : IsSmooth E) (u : ℝ) : pairing (D - E) u = pairing D u - pairing E u := by
  rw [eq_sub_iff_add_eq, ← pairing_add (hD.sub hE) hE, sub_add_cancel]

theorem pairing_sum {ι : Type*} (s : Finset ι) {D : ι → ℝ → ℝ} (h : ∀ i ∈ s, IsSmooth (D i)) (u : ℝ) :
    pairing (∑ i ∈ s, D i) u = ∑ i ∈ s, pairing (D i) u := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.sum_cons, Finset.sum_cons, pairing_add h.1 (.sum s h.2), ih h.2]

theorem finiteTerm_le_pairing (h0 : 0 ≤ D) (h : D u = 0) : finiteTerm D u ≤ pairing D u :=
  le_add_of_nonneg_right (archTerm_nonneg h0 h)

theorem pairing_nonneg (h0 : 0 ≤ D) (h : D u = 0) : 0 ≤ pairing D u :=
  (finiteTerm_nonneg h0 u).trans (finiteTerm_le_pairing h0 h)

theorem le_pairing {K M : ℝ} (h0 : 0 ≤ D) (hK : 1 ≤ K) (hM : D u ≤ M) (h : ∀ v, D u - D v ≤ M * (K * |v - u|)) :
    -(exp u * (M * (log K + 3))) ≤ pairing D u :=
  le_add_of_nonneg_of_le (finiteTerm_nonneg h0 u) (le_archTerm h0 hK hM h)

theorem exists_abs_zeroTerm_le : ∃ K > 0, ∀ D, IsSmooth D → ∀ u, |zeroTerm D u| ≤
    K * exp (u / 2) * ∫ v, exp (v / 2) * (|D v| + |deriv D v| + |deriv (deriv D) v|) := by
  refine ⟨8 * (∫ t, (1 + |t|) ^ (-2 : ℝ) ∂zeros) + 1, by positivity, fun D hD u => ?_⟩
  grw [hD.abs_zeroTerm_le_integral,
    integral_mono hD.integrable_hat.norm ((integrable_zeros one_lt_two).mul_const _) hD.norm_hat_le_rpow, integral_mul_const]
  have : 0 ≤ exp (u / 2) * ∫ v, exp (v / 2) * (|D v| + |deriv D v| + |deriv (deriv D) v|) := by positivity
  linarith

theorem IsSmooth.tendsto_zeroTerm_cutoff (hD : IsSmooth D) (u : ℝ) :
    Tendsto (fun n => zeroTerm (cutoff n D) u) atTop (𝓝 (zeroTerm D u)) := by
  obtain ⟨K, -, hK⟩ := exists_abs_zeroTerm_le
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (by simpa only [mul_zero] using hD.tendsto_derivs_sub_cutoff.const_mul (K * exp (u / 2))))
  rw [norm_sub_rev, ← zeroTerm_sub hD (hD.isTest_cutoff n).isSmooth]
  exact hK _ (hD.sub (hD.isTest_cutoff n).isSmooth) u

theorem IsSmooth.tendsto_pairing_cutoff (hD : IsSmooth D) (u : ℝ) :
    Tendsto (fun n => pairing (cutoff n D) u) atTop (𝓝 (pairing D u)) := by
  refine .add (.const_mul _ ?_) ?_
  · refine tendsto_tsum_of_dominated_convergence (hD.regular.abs.summable_finiteTerm u)
      (fun k => ((tendsto_cutoff D _).add ((tendsto_cutoff D _).div_const _)).const_mul _) (.of_forall fun n k => ?_)
    refine norm_mul_le_of_le (norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg).le
      (norm_add_le_of_le (abs_cutoff_le ..) ?_)
    rw [norm_div, Real.norm_natCast]
    gcongr
    exact abs_cutoff_le ..
  have limit := (hD.tendsto_integral_sub_cutoff 0 (σ := 1) (by norm_num)).const_mul 2
  simp only [mul_zero, one_mul, iteratedDeriv_zero] at limit
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ limit)
  filter_upwards [eventually_cutoff_eq D (|u| + log 2)] with n hn
  have test := (hD.isTest_cutoff n).isSmooth
  have rest := hD.sub test
  have := archTerm_add rest.regular test.regular (rest.differentiable u) (test.differentiable u)
  rw [sub_add_cancel] at this
  rw [norm_sub_rev, this, add_sub_cancel_right]
  exact abs_archTerm_le_two_mul rest.regular.abs.integrable_exp_mul (fun v => by gcongr; simp)
    fun v hv => sub_eq_zero.2 (hn v (by linarith [abs_sub_abs_le_abs_sub v u])).symm

theorem IsTest.pairing_eq (hD : IsTest D) (u : ℝ) : pairing D u = exp u * deg D + wt D - zeroTerm D u := by
  have := pairing_zero_eq (hD.translate (-u))
  rw [← zeroTerm_at_zero, pairing_translate, zeroTerm_translate, deg_translate, wt_translate, zero_sub, neg_neg, exp_neg] at this
  field_simp at this
  linarith

theorem IsSmooth.pairing_eq (hD : IsSmooth D) (u : ℝ) : pairing D u = exp u * deg D + wt D - zeroTerm D u := by
  obtain ⟨C, hC⟩ := hD.regular
  have limit : Converges (cutoff · D) atTop D := .of_ae (.of_forall hC.cutoff) hD.regular (.of_forall (tendsto_cutoff D))
  exact tendsto_nhds_unique ((hD.tendsto_pairing_cutoff u).congr fun n => (hD.isTest_cutoff n).pairing_eq u)
    (((limit.tendsto_deg.const_mul _).add limit.tendsto_wt).sub (hD.tendsto_zeroTerm_cutoff u))

theorem IsNull.pairing_eq (hN : IsNull D) (hD : IsSmooth D) (u : ℝ) : pairing D u = exp u * deg D + wt D := by
  rw [hD.pairing_eq, hN.zeroTerm_eq, sub_zero]

theorem IsSmooth.continuous_pairing (hD : IsSmooth D) : Continuous (pairing D) := by
  have := hD.continuous_zeroTerm
  rw [funext hD.pairing_eq]
  fun_prop

theorem two_mul_exp_half_mul_le (u v : ℝ) : 2 * exp (u / 2) * exp (v / 2) ≤ exp u + exp v := by
  simpa only [sq, ← exp_add, add_halves] using two_mul_le_add_sq (exp (u / 2)) (exp (v / 2))

theorem exists_abs_pairing_le : ∃ K > 0, ∀ D c, IsSmooth D → Regular c →
    (∀ k ≤ 2, ∀ v, |iteratedDeriv k D v| ≤ c v) → ∀ u, |pairing D u| ≤ K * (exp u * deg c + wt c) := by
  obtain ⟨K, pos, hK⟩ := exists_abs_zeroTerm_le
  refine ⟨1 + 3 / 2 * K, by positivity, fun D c hD hc le u => ?_⟩
  have h₀ : ∀ v, |D v| ≤ c v := by simpa using le 0
  have h₁ : ∀ v, |deriv D v| ≤ c v := by simpa using le 1
  have h₂ : ∀ v, |deriv (deriv D) v| ≤ c v := by simpa [iteratedDeriv_succ] using le 2
  have degree : |deg D| ≤ deg c := norm_integral_le_of_norm_le (f := D) hc.integrable (.of_forall h₀)
  have weight : |wt D| ≤ wt c := norm_integral_le_of_norm_le (f := fun v => exp v * D v) hc.integrable_exp_mul
    (.of_forall fun v => norm_mul_le_of_le (abs_exp v).le (h₀ v))
  have mean : exp (u / 2) * ∫ v, exp (v / 2) * (|D v| + |deriv D v| + |deriv (deriv D) v|) ≤
      3 / 2 * (exp u * deg c + wt c) := by
    rw [deg, wt, ← integral_const_mul, ← integral_const_mul, ← integral_add (hc.integrable.const_mul _) hc.integrable_exp_mul,
      ← integral_const_mul]
    refine integral_mono (hD.integrable_derivs.const_mul _)
      (((hc.integrable.const_mul _).add hc.integrable_exp_mul).const_mul _) fun v => ?_
    grw [h₀, h₁, h₂]
    nlinarith [two_mul_exp_half_mul_le u v, (abs_nonneg _).trans (h₀ v)]
  grw [hD.pairing_eq, abs_sub, abs_add_le, abs_mul, abs_exp, degree, weight, hK D hD, mul_assoc K, mean]
  linarith

theorem integrable_pairing_mul (hD : Regular D) (hE : Regular E) : Integrable fun u => pairing D u * E u := by
  simp only [pairing, add_mul]
  exact (integrable_finiteTerm_mul hD hE).add (integrable_archTerm_mul hD hE)

theorem form_eq_add (hD : Regular D) (hE : Regular E) : form D E = (∫ u, finiteTerm D u * E u) + archForm D E := by
  simp only [form, pairing, add_mul]
  exact integral_add (integrable_finiteTerm_mul hD hE) (integrable_archTerm_mul hD hE)

theorem hasSum_primeForm (hD : Regular D) (hE : Regular E) :
    HasSum (fun p : Nat.Primes => primeForm p D E) (form D E - archForm D E) := by
  rw [form_eq_add hD hE, add_sub_cancel_right]
  exact hasSum_primeForm_finiteTerm hD hE

theorem tendsto_sum_primeForm (hD : Regular D) (hE : Regular E) :
    Tendsto (fun n : ℕ => ∑ p ∈ n.primesBelow, primeForm p D E) atTop (𝓝 (form D E - archForm D E)) := tendsto_sum_primesBelow (f := fun p => primeForm p D E) (hasSum_primeForm hD hE)

theorem form_comm (hD : Regular D) (hE : Regular E) : form D E = form E D := by
  have := (hasSum_primeForm hD hE).unique ((hasSum_primeForm hE hD).congr_fun fun p => primeForm_comm hD hE p.2.two_le)
  linarith [archForm_comm hD hE]

theorem Regular.exists_test_dominated (hE : Regular E) : ∃ F : ℕ → ℝ → ℝ, (∀ n, IsTest (F n) ∧ ∀ u, |F n u| ≤ |E u|) ∧
    Converges F atTop E ∧ ∀ᵐ u, Tendsto (F · u) atTop (𝓝 (E u)) := by
  obtain ⟨F, hF, limF⟩ := (hE.sup .zero).exists_test_below le_sup_right
  obtain ⟨G, hG, limG⟩ := (hE.neg.sup .zero).exists_test_below le_sup_right
  have limit : Converges (fun n => F n - G n) atTop (E⁺ - E⁻) := limF.sub limG
  rw [posPart_sub_negPart] at limit
  have test (n) := (hF n).1.sub (hG n).1
  have : TendstoInMeasure volume (fun n => F n - G n) atTop E := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
    refine (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal limit.tendsto_integral_abs).congr fun n => ?_
    rw [eLpNorm_one_eq_lintegral_enorm (by exact ((test n).integrable.sub hE.integrable).1)]
    exact ofReal_integral_norm_eq_lintegral_enorm ((test n).integrable.sub hE.integrable)
  obtain ⟨φ, mono, ae⟩ := this.exists_seq_tendsto_ae
  refine ⟨_, fun n => ⟨test (φ n), fun u => ?_⟩, limit.comp mono.tendsto_atTop, ae⟩
  exact abs_sub_le_of_nonneg_of_le ((hF _).2.1 u) (((hF _).2.2 u).trans (max_le (le_abs_self _) (abs_nonneg _)))
    ((hG _).2.1 u) (((hG _).2.2 u).trans (max_le (neg_le_abs _) (abs_nonneg _)))

theorem form_eq (hD : Regular D) (hE : Regular E) : form D E = deg D * wt E + wt D * deg E - 2 * polar D E := by
  have test {F} (hF : IsTest F) : form D F = deg D * wt F + wt D * deg F - 2 * polar D F := by
    have h₁ := hD.integrable.mul_const (wt F)
    have h₂ := hD.integrable_exp_mul.mul_const (deg F)
    rw [form_comm hD hF.regular, polar_comm, ← integral_zeroTerm_mul hF.isSmooth hD, deg.eq_1 D, wt.eq_1 D, ← integral_mul_const,
      ← integral_mul_const, ← integral_add h₁ h₂, ← integral_sub (h₁.fun_add h₂) (integrable_zeroTerm_mul hF.isSmooth hD), form]
    congr with u
    rw [hF.pairing_eq]
    ring
  obtain ⟨F, hF, limit, ae⟩ := hE.exists_test_dominated
  have left : Tendsto (fun n => form D (F n)) atTop (𝓝 (form D E)) :=
    tendsto_integral_of_dominated_convergence _ (fun n => (integrable_pairing_mul hD (hF n).1.regular).1)
      (integrable_pairing_mul hD hE).norm
      (fun n => .of_forall fun u => (norm_mul_le_of_le le_rfl ((hF n).2 u)).trans (norm_mul _ (E u)).ge)
      (ae.mono fun u h => h.const_mul _)
  exact tendsto_nhds_unique (left.congr fun n => test (hF n).1)
    (((limit.tendsto_wt.const_mul _).add (limit.tendsto_deg.const_mul _)).sub (((Converges.const hD).tendsto_polar limit).const_mul 2))

theorem form_self (hD : Regular D) : form D D = 2 * (deg D * wt D - Q D) := by
  rw [form_eq hD hD, polar_self]
  ring

theorem form_add_right (hN : Regular N) (hD : Regular D) (hE : Regular E) : form N (D + E) = form N D + form N E := by
  simp only [form, Pi.add_apply, mul_add]
  exact integral_add (integrable_pairing_mul hN hD) (integrable_pairing_mul hN hE)

theorem form_add_left (hD : Regular D) (hE : Regular E) (hN : Regular N) : form (D + E) N = form D N + form E N := by
  rw [form_comm (hD.add hE) hN, form_add_right hN hD hE, form_comm hN hD, form_comm hN hE]

@[simp] theorem form_smul_left (c : ℝ) (D E : ℝ → ℝ) : form (c • D) E = c * form D E := by
  simp only [form, pairing_smul, mul_assoc, integral_const_mul]

@[simp] theorem form_smul_right (c : ℝ) (D E : ℝ → ℝ) : form D (c • E) = c * form D E := by
  simp only [form, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

theorem form_translate (a : ℝ) (D E : ℝ → ℝ) : form (translate a D) (translate a E) = exp a * form D E := by
  simp only [form, pairing_translate, translate_apply, mul_assoc, integral_const_mul,
    integral_sub_right_eq_self (fun u => pairing D u * E u)]

theorem Converges.tendsto_form {ι : Type*} {F G : ι → ℝ → ℝ} {l : Filter ι} (hF : Converges F l D) (hG : Converges G l E) :
    Tendsto (fun i => form (F i) (G i)) l (𝓝 (form D E)) := by
  rw [form_eq hF.regular hG.regular]
  refine (((hF.tendsto_deg.mul hG.tendsto_wt).add (hF.tendsto_wt.mul hG.tendsto_deg)).sub
    ((hF.tendsto_polar hG).const_mul 2)).congr' ?_
  filter_upwards [hF.eventually_regular, hG.eventually_regular] with i h h' using (form_eq h h').symm

theorem exists_abs_primeTerm_le_exp_half {p : ℕ} (hp : 2 ≤ p) : ∃ K ≥ 0, ∀ (D : ℝ → ℝ) (C : ℝ),
    (∀ v, |D v| ≤ C * exp (-(1 / 2) * v)) → ∀ u, |primeTerm p D u| ≤ K * C * exp (u / 2) := by
  have pos : 0 < log p := log_pos (mod_cast hp)
  have geometric : Summable fun i : ℕ => exp (-(log p / 2)) ^ (i + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (exp_nonneg _) (by simpa))
  refine ⟨2 * log p * ∑' i : ℕ, exp (-(log p / 2)) ^ (i + 1), by positivity, fun D C h u => ?_⟩
  rw [primeTerm, ← tsum_mul_left, ← norm_eq_abs]
  refine tsum_of_norm_bounded (((geometric.hasSum.mul_left _).mul_right _).mul_right _) fun i => ?_
  have power : (p : ℝ) ^ (i + 1) = exp ((i + 1 : ℕ) * log p) := by rw [exp_nat_mul, exp_log (by positivity)]
  grw [norm_eq_abs, abs_mul, abs_add_le, abs_div, h, h, power, abs_exp, abs_of_pos (by positivity), ← exp_nat_mul]
  calc _ = log p * C * (exp (u + -(1 / 2) * (u + (i + 1) * log p)) +
        exp (u + -(1 / 2) * (u - (i + 1) * log p) - (i + 1 : ℕ) * log p)) := by rw [exp_sub, exp_add, exp_add]; ring
    _ = 2 * log p * C * exp ((i + 1 : ℕ) * -(log p / 2) + u / 2) := by push_cast; ring_nf
    _ ≤ _ := by rw [exp_add]; linarith

theorem exists_abs_primeForm_le {p : ℕ} (hp : 2 ≤ p) (C : ℝ) : ∃ K, ∀ D E : ℝ → ℝ, (∀ u, |D u| ≤ C * envelope u) → Regular E →
    |primeForm p D E| ≤ K * weilNorm E := by
  obtain ⟨K, K0, hK⟩ := exists_abs_primeTerm_le_exp_half hp
  refine ⟨K * C, fun D E hD hE => ?_⟩
  have C0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hD 0)) (envelope_pos 0)
  have h₁ : Integrable fun u => |E u| := hE.abs.integrable
  have h₂ : Integrable fun u => exp u * |E u| := hE.abs.integrable_exp_mul
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sqrt_nonneg _)) (by positivity))
  rw [← integral_add h₁ h₂, ← integral_const_mul, ← norm_eq_abs]
  refine norm_integral_le_of_norm_le ((h₁.add h₂).const_mul _) (.of_forall fun u => ?_)
  have : 2 * exp (u / 2) ≤ 1 + exp u := by simpa using two_mul_exp_half_mul_le 0 u
  grw [norm_eq_abs, abs_mul, hK D C (fun v => by grw [hD, envelope_le_exp (σ := -(1 / 2)) (by norm_num)]),
    show exp (u / 2) ≤ 1 + exp u by linarith [exp_pos (u / 2)]]
  linarith

theorem Converges.tendsto_primeForm {ι : Type*} {F G : ι → ℝ → ℝ} {l : Filter ι} {C : ℝ} {p : ℕ}
    (hF : Converges F l D) (hG : Converges G l E) (hC : ∀ᶠ i in l, ∀ u, |F i u| ≤ C * envelope u) (hp : 2 ≤ p) :
    Tendsto (fun i => primeForm p (F i) (G i)) l (𝓝 (primeForm p D E)) := by
  have hD := hF.regular
  have hE := hG.regular
  obtain ⟨B, hB⟩ := hG.regular
  obtain ⟨K, hK⟩ := exists_abs_primeForm_le hp C
  obtain ⟨K', hK'⟩ := exists_abs_primeForm_le hp B
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [mul_zero, add_zero] using (hG.3.const_mul K).add (hF.3.const_mul K')))
  filter_upwards [hF.eventually_regular, hG.eventually_regular, hC] with i f g le
  refine le_of_eq_of_le (congrArg _ ?_) (norm_add_le_of_le (E := ℝ) (hK _ _ le (g.sub hE)) (hK' _ _ hB.abs_le (f.sub hD)))
  have h₁ := primeForm_add_right f (g.sub hE) hE hp
  have h₂ := primeForm_add_left (f.sub hD) hD hE hp
  rw [sub_add_cancel] at h₁ h₂
  linarith [primeForm_comm hE (f.sub hD) hp]

theorem exists_Q_block_le : ∃ K > 0, ∀ a, ∀ h ∈ Ioc (0 : ℝ) 1,
    Q (block a (a + h)) ≤ K * exp a * h * (1 - log h) := by
  refine ⟨10, by norm_num, fun a h ⟨pos, one⟩ => ?_⟩
  suffices Q (block 0 h) ≤ 10 * h * (1 - log h) by
    grw [show block a (a + h) = translate a (block 0 h) by simp [translate_block, add_comm], Q_translate, this]
    linarith
  have three {u} (hu : u ≤ h) : exp u ≤ 3 := by linarith [exp_le_exp.2 (hu.trans one), exp_one_lt_d9]
  have regular := Regular.block 0 h
  have lower (u) (hu : u ∈ Ioo 0 h) : 3 * (log u + log (h - u) - 3) ≤ pairing (block 0 h) u * block 0 h u := by
    have value : block 0 h u = 1 := by simp [block_apply, hu.1, hu.2.le]
    obtain ⟨left, right⟩ := hu
    have gap := sub_pos.2 right
    have large : 1 ≤ (u * (h - u))⁻¹ := (one_le_inv₀ (by positivity)).2 (by nlinarith)
    rw [value, mul_one]
    refine le_trans ?_ (le_pairing (block_nonneg 0 h) large value.le fun v => ?_)
    · have := log_nonneg large
      rw [log_inv, log_mul left.ne' gap.ne'] at this ⊢
      nlinarith [three right.le]
    · rw [value, block_apply]
      split_ifs with out
      · rw [sub_self]
        positivity
      · rw [one_mul, le_inv_mul_iff₀ (by positivity)]
        obtain low | high := not_and_or.1 out
        · nlinarith [neg_abs_le (v - u)]
        · nlinarith [le_abs_self (v - u)]
  have i₁ : IntervalIntegrable log volume 0 h := intervalIntegral.intervalIntegrable_log'
  have i₂ : IntervalIntegrable (fun u => log (h - u)) volume 0 h := by simpa using (i₁.comp_sub_left h).symm
  have total := intervalIntegral.integral_mono_on_of_le_Ioo pos.le (((i₁.add i₂).sub intervalIntegrable_const).const_mul 3)
    (integrable_pairing_mul regular regular).intervalIntegrable lower
  rw [intervalIntegral.integral_eq_integral_of_support_subset (f := fun u => pairing (block 0 h) u * block 0 h u)
    ((Function.support_mul_subset_right _ _).trans support_indicator_subset), ← form, form_self regular, deg_block pos.le,
    wt_block pos.le, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (i₁.add i₂) intervalIntegrable_const,
    intervalIntegral.integral_add i₁ i₂] at total
  simp at total
  nlinarith [three le_rfl, log_nonpos pos.le one]

end FontaineMazurTheory.Weil
