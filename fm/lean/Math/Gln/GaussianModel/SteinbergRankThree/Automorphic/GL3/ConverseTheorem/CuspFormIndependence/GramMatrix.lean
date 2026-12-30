import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.IntervalsDualSums
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Basic
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.CuspFormIndependence.TestPolynomials
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.CuspFormIndependence.RieszRepresentation

noncomputable section
namespace AutomorphicGLn.Converse.Dual
open AutomorphicGLn.Statement Filter Real Polynomial ComplexConjugate Finset

theorem schur {ι : Type} {S : Finset ι} {q A : ι → ι → ℝ} {N : ι → ℝ} {r : ℝ} (hN : ∀ i, 0 ≤ N i) (symm : ∀ i j, q i j = q j i)
    (h : ∀ i ∈ S, ∀ j ∈ S, q i j ≤ A i j * ((N i + N j) / 2)) (row : ∀ i ∈ S, ∑ j ∈ S, A i j ≤ r) :
    ∑ i ∈ S, ∑ j ∈ S, q i j ≤ r * ∑ i ∈ S, N i := calc
  _ ≤ ∑ i ∈ S, ∑ j ∈ S, (A i j * N i + A j i * N j) / 2 := by
    gcongr with i hi j hj
    rcases le_total (A i j) (A j i) with le | le <;> nlinarith [h i hi j hj, h j hj i hi, symm i j, hN i, hN j]
  _ = ∑ i ∈ S, (∑ j ∈ S, A i j) * N i := by
    simp only [← sum_div, sum_add_distrib, sum_mul]; rw [sum_comm (f := fun i j => A j i * N j)]; ring
  _ ≤ _ := by rw [mul_sum]; gcongr with i hi; exacts [hN i, row i hi]

theorem eval_conj (φ : ℂ[X]) (y : ℝ) : (φ.map (starRingEnd ℂ)).eval (y : ℂ) = conj (φ.eval (y : ℂ)) := by
  rw [← eval_map_apply, Complex.conj_ofReal]

theorem norm_le_of_ends {φ : ℂ[X]} {a b Y M : ℝ} {l : ℕ} (hab : a < b) (hY : φ.natDegree ≤ Y) (one : 1 ≤ Y)
    (wide : 8 / (b - a) ≤ Y) (h : ∀ y ∈ Set.Icc a b, ‖(ends a b ^ l * φ).eval (y : ℂ)‖ ≤ M) :
    ∀ y ∈ Set.Icc a b, ‖φ.eval (y : ℂ)‖ ≤ 2 * (Y ^ (6 * l) * M) := by
  have hδ : 8 * Y ^ 2 * (Y ^ 3)⁻¹ ≤ b - a := by
    rw [div_le_iff₀ (sub_pos.2 hab)] at wide; field_simp; exact wide
  have δ0 : 0 < (Y ^ 3)⁻¹ := by positivity
  have e : Y ^ (6 * l) = (((Y ^ 3)⁻¹ * (Y ^ 3)⁻¹) ^ l)⁻¹ := by rw [← mul_inv, inv_pow, inv_inv]; ring
  generalize (Y ^ 3)⁻¹ = δ at *
  have : 2 * δ ≤ b - a := by nlinarith [one_le_pow₀ (n := 2) one]
  refine markov_net hab hY hδ fun x hx => ?_
  obtain ⟨y, y1, y2, y3⟩ : ∃ y, a + δ ≤ y ∧ y ≤ b - δ ∧ |x - y| ≤ δ := ⟨max (a + δ) (min x (b - δ)), by
    clear * - hx this δ0; grind⟩
  have hy : y ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
  refine ⟨y, hy, y3, ?_⟩
  grw [e, le_inv_mul_iff₀ (by positivity), ← h y hy]
  simp only [ends, eval_mul, eval_pow, eval_sub, eval_X, eval_C, norm_mul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real]
  gcongr
  exacts [le_abs.2 (.inl (by linarith)), le_abs.2 (.inr (by linarith))]

variable {k : Type} [Field k] [NumberField k] (F : Forms k)

def weight (n : Power k) : ℝ := log (ResidueFieldSize n.1) * exp (-deg n)

theorem weight_nonneg (n : Power k) : 0 ≤ weight n := by unfold weight; positivity

def coef (σ τ : F.Form) (n : Power k) : ℂ := weight n * (F.seq σ n * conj (F.seq τ n))

open Classical in
def defect (I : Finset (Power k)) (a b : ℝ) (σ τ : F.Form) (φ : ℂ[X]) : ℂ :=
  ∑ n ∈ I, coef F σ τ n * φ.eval (deg n : ℂ) - if σ = τ then ∫ y in a..b, φ.eval (y : ℂ) else 0

def HasRows (S : Finset F.Form) (I : Finset (Power k)) (a b Y r : ℝ) (l : ℕ) : Prop :=
  ∀ σ ∈ S, ∃ A : F.Form → ℝ, ∑ τ ∈ S, A τ ≤ r ∧ ∀ τ ∈ S, 0 ≤ A τ ∧
    ∀ φ : ℂ[X], φ.natDegree ≤ Y → ends a b ^ l ∣ φ → ‖defect F I a b σ τ φ‖ ≤ A τ * mass a b φ

def HasEntries : Prop :=
  ∀ K ≥ 1, ∃ l B : ℕ, ∀ ex, ∀ᶠ Y : ℝ in atTop, ∀ x ∈ Set.Icc (B * log Y) Y, ∀ S : Finset F.Form, ↑S ⊆ F.small K Y →
    HasRows F S (bin k K ex x) x (x + 1 / (4 * K)) Y (1 - (Y ^ B)⁻¹) l

variable {F}

theorem HasRows.lower {S I a b Y r l} (h : HasRows F S I a b Y (1 - r) l) (hab : a ≤ b) {ψ : F.Form → ℂ[X]}
    (hY : ∀ τ, 2 * (ψ τ).natDegree ≤ Y) (dvd : ∀ τ, ends a b ^ l ∣ ψ τ) :
    r * ∑ τ ∈ S, mass a b (ψ τ ^ 2) ≤ ∑ n ∈ I, weight n * ‖∑ τ ∈ S, F.seq τ n * (ψ τ).eval (deg n : ℂ)‖ ^ 2 := by
  classical
  unfold HasRows at h
  choose! A row hA using h
  have := schur (S := S) (q := fun σ τ => ‖defect F I a b σ τ (ψ σ * (ψ τ).map (starRingEnd ℂ))‖) (A := A)
    (N := fun τ => mass a b (ψ τ ^ 2)) (fun _ => mass_nonneg hab) (fun σ τ => ?_) (fun σ hσ τ hτ => ?_) row
  · have e : ∑ σ ∈ S, ∑ τ ∈ S, defect F I a b σ τ (ψ σ * (ψ τ).map (starRingEnd ℂ)) =
        (∑ n ∈ I, weight n * ‖∑ τ ∈ S, F.seq τ n * (ψ τ).eval (deg n : ℂ)‖ ^ 2 - ∑ τ ∈ S, mass a b (ψ τ ^ 2) : ℝ) := by
      simp only [defect, sum_sub_distrib, eval_mul, eval_conj, Complex.ofReal_sub, Complex.ofReal_sum, mass, eval_pow, norm_pow,
        ← intervalIntegral.integral_ofReal, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
      congr 1
      · simp only [sum_comm (t := I), map_sum, sum_mul_sum]
        simp only [mul_sum, map_mul, coef]
        congr! 3; ring
      · exact sum_congr rfl fun σ hσ => by simp [hσ]
    have := (norm_sum_le_of_le _ fun σ _ => norm_sum_le _ _).trans this
    rw [e, Complex.norm_real] at this
    linarith [(abs_le.1 this).1]
  · rw [← Complex.norm_conj]
    simp only [defect, coef, eval_mul, eval_conj, map_sub, map_sum, map_mul, apply_ite (starRingEnd ℂ), map_zero,
      ← intervalIntegral.intervalIntegral_conj, Complex.conj_conj, Complex.conj_ofReal, eq_comm (a := σ), mul_comm (conj _)]
  · refine ((hA σ hσ τ hτ).2 _ ?_ ((dvd σ).mul_right _)).trans (mul_le_mul_of_nonneg_left ?_ (hA σ hσ τ hτ).1)
    · grw [natDegree_mul_le, natDegree_map_le]; push_cast; linarith [hY σ, hY τ]
    · unfold mass
      rw [← intervalIntegral.integral_add, ← intervalIntegral.integral_div]
      · refine intervalIntegral.integral_mono hab ?_ ?_ fun y => ?_
        iterate 2 exact Continuous.intervalIntegrable (by fun_prop) _ _
        simp only [eval_mul, eval_conj, eval_pow, norm_mul, norm_pow, Complex.norm_conj]
        linarith [two_mul_le_add_sq ‖(ψ σ).eval (y : ℂ)‖ ‖(ψ τ).eval (y : ℂ)‖]
      all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem log_Nm_le_deg (n : Power k) : log (ResidueFieldSize n.1) ≤ deg n := log_le_log (placeNorm_pos₈ _) (mod_cast norm_le_primePower_size n)

theorem HasRows.eval_le {S I a b Y l} {B : ℕ} (h : HasRows F S I a b (Y ^ 2) (1 - ((Y ^ 2) ^ B)⁻¹) l) (hab : a < b)
    (big : 2 * l + 4 ≤ Y) (wide : 16 / (b - a) ≤ Y) (thin : b - a ≤ 1) (hb : b ≤ Y ^ 3)
    (hI : ∀ n ∈ I, deg n ∈ Set.Icc a b) {φ : F.Form → ℂ[X]}
    (hY : ∀ τ, (φ τ).natDegree ≤ Y) {τ} (hτ : τ ∈ S) : ∀ ξ ∈ Set.Icc a b, ‖(φ τ).eval (ξ : ℂ)‖ ≤
      2 * (Y ^ (6 * l) * (Y ^ (B + 4) * √(∑ n ∈ I, ‖∑ τ ∈ S, shift (F.seq τ) (1 / 2) n * (φ τ).eval (deg n : ℂ)‖ ^ 2))) := by
  have l0 := l.cast_nonneg (α := ℝ)
  have one : 1 ≤ Y := by linarith
  have d (τ) : 2 * ((ends a b ^ l * φ τ).natDegree : ℝ) ≤ Y ^ 2 := by
    have : (ends a b).natDegree ≤ 2 := by unfold ends; compute_degree
    grw [natDegree_mul_le, natDegree_pow_le, this]; push_cast; nlinarith [hY τ]
  have low := h.lower hab.le d fun _ => dvd_mul_right _ _
  grw [← single_le_sum (f := fun τ => mass a b ((ends a b ^ l * φ τ) ^ 2)) (fun _ _ => mass_nonneg hab.le) hτ,
    inv_mul_le_iff₀ (by positivity)] at low
  set Q := ∑ n ∈ I, ‖∑ τ ∈ S, shift (F.seq τ) (1 / 2) n * (φ τ).eval (deg n : ℂ)‖ ^ 2
  have up : ∑ n ∈ I, weight n * ‖∑ τ ∈ S, F.seq τ n * (ends a b ^ l * φ τ).eval (deg n : ℂ)‖ ^ 2 ≤ Y ^ 3 * Q := by
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨n1, n2⟩ := hI n hn
    have w : ‖(ends a b).eval (deg n : ℂ)‖ ≤ 1 := by
      simp only [ends, eval_mul, eval_sub, eval_X, eval_C, norm_mul, ← Complex.ofReal_sub, Complex.norm_real]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)).trans (abs_le.2 ⟨by linarith, by linarith⟩)
    have e : ‖Complex.exp (-(1 / 2) * deg n)‖ ^ 2 = exp (-deg n) := by rw [Complex.norm_exp, ← exp_nat_mul]; simp
    simp only [eval_mul, eval_pow, shift, ← mul_assoc, mul_right_comm (F.seq _ n) _ ((φ _).eval _), ← sum_mul, norm_mul, norm_pow,
      mul_pow, e, weight]
    grw [(log_Nm_le_deg n).trans (n2.trans hb), w]
    simp [mul_right_comm]
  refine norm_le_of_ends hab (hY τ) one (le_trans (by gcongr; norm_num) wide) fun y hy => ?_
  have := markov_integral (φ := (ends a b ^ l * φ τ) ^ 2) hab (le_trans (mod_cast natDegree_pow_le) (d τ)) (one_le_pow₀ one) y hy
  have := sub_pos.2 hab
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← norm_pow, ← eval_pow, mul_pow _ √Q, sq_sqrt (by positivity)]
  refine le_trans ‹_› ?_
  grw [← mass, low, up, mul_div_right_comm, wide]
  exact le_of_eq (by ring)

theorem HasEntries.hasDualSums (h : HasEntries F) (P : F.ImaginaryQuadraticCuspFormHypotheses) : HasDualSums F := by
  classical
  intro K hK
  obtain ⟨l, B, h⟩ := h K hK
  obtain ⟨c, hc⟩ := P.count K
  obtain ⟨B', big, hB⟩ := ((eventually_ge_atTop (6 * l + 2 * B + 5)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop c)).exists
  refine ⟨B', mod_cast by omega, fun ex => ?_⟩
  filter_upwards [(tendsto_pow_atTop two_ne_zero).eventually (h ex), hc, eventually_ge_atTop (2 * l + 4 : ℝ),
    eventually_ge_atTop (16 / (1 / (4 * K)) : ℝ), eventually_ge_atTop 2] with Y h ⟨fin, card⟩ hl wide two
  have one : 1 ≤ Y := by linarith
  have sq : Y ≤ Y ^ 2 := by nlinarith
  refine ⟨fin, card.trans (rpow_le_rpow_of_exponent_le one hB), fun x hx => ?_⟩
  have rows := h x ⟨le_trans (by
    rw [log_pow, ← mul_assoc]; gcongr; exacts [log_nonneg one, mod_cast by omega]) hx.1, hx.2.trans sq⟩ fin.toFinset
    (by simpa using F.small_mono le_rfl sq)
  have thin : (1 / (4 * K) : ℝ) ≤ 1 := div_le_self zero_le_one (mod_cast by omega)
  have mem {φ : ℂ[X]} : φ ∈ degreeLE ℂ ⌊Y⌋₊ ↔ φ.natDegree ≤ Y := by
    rw [mem_degreeLE, ← natDegree_le_iff_degree_le, Nat.le_floor_iff (by positivity)]
  let ℓ (τ : F.Form) (ξ : ℝ) : (F.Form → degreeLE ℂ ⌊Y⌋₊) →ₗ[ℂ] ℂ := leval (ξ : ℂ) ∘ₗ (degreeLE ℂ ⌊Y⌋₊).subtype ∘ₗ .proj τ
  have hℓ (τ ξ φ) : ℓ τ ξ φ = (φ τ).1.eval (ξ : ℂ) := rfl
  obtain ⟨e, he⟩ := exists_frame (bin k K ex x) fun n => ∑ τ ∈ fin.toFinset, shift (F.seq τ) (1 / 2) n • ℓ τ (deg n)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hℓ] at he
  have key (τ) (hτ : τ ∈ F.small K Y) (ξ) (hξ : ξ ∈ Set.Icc x (x + 1 / (4 * K))) := he (ℓ τ ξ) (Y ^ (B' : ℝ)) (by positivity) fun φ =>
    (rows.eval_le (lt_add_of_pos_right _ (by positivity)) hl (by rwa [add_sub_cancel_left]) (by linarith)
      (by nlinarith [hx.2]) (fun n hn => Set.Ico_subset_Icc_self (mem_bin.1 hn).1) (fun τ => mem.1 (φ τ).2)
      (fin.mem_toFinset.2 hτ) ξ hξ).trans (by
        rw [← mul_assoc, ← mul_assoc, rpow_natCast]
        gcongr
        grw [two, ← pow_succ', ← pow_add]
        exact pow_le_pow_right₀ one (by omega))
  refine ⟨fun τ ξ n => ℓ τ ξ (e n), fun τ hτ ξ hξ τ' hτ' φ hφ => ?_, fun τ hτ ξ hξ => (key τ hτ ξ hξ).2,
    fun τ n => ⟨_, mem.1 (e n τ).2, fun _ => rfl⟩⟩
  convert (key τ hτ ξ hξ).1 (fun σ => if τ' = σ then ⟨φ, mem.2 hφ⟩ else 0) using 1
  all_goals simp [hℓ, apply_ite Subtype.val, apply_ite (eval _), hτ', mul_assoc]

end AutomorphicGLn.Converse.Dual
