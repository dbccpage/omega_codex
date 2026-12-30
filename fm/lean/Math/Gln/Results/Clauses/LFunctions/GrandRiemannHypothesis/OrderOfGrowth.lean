import Gln.Results.Clauses.LFunctions.GrandRiemannHypothesis.Steps

set_option autoImplicit false

open Complex

namespace MainClauses.ArithmeticGeometry.Grand

def Growth (p : ℝ) (S : Set ℂ) (g : ℂ → ℂ) : Prop := ∃ c : ℝ, 0 ≤ c ∧ ∀ s ∈ S, ‖g s‖ ≤ Real.exp (c * (1 + ‖s‖) ^ p)

variable {p : ℝ} {S S' : Set ℂ} {g h : ℂ → ℂ}

theorem Growth.of_linear (hp : 1 ≤ p) {c : ℝ} (hc : 0 ≤ c) (H : ∀ s ∈ S, ‖g s‖ ≤ Real.exp (c * (1 + ‖s‖))) : Growth p S g := by
  refine ⟨c, hc, fun s hs => (H s hs).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hc))⟩
  have := Real.rpow_le_rpow_of_exponent_le (x := 1 + ‖s‖) (by linarith [norm_nonneg s]) hp
  rwa [Real.rpow_one] at this

theorem Growth.of_le (hp : 1 ≤ p) {c : ℝ} (hc : 0 ≤ c) (H : ∀ s ∈ S, ‖g s‖ ≤ c * (1 + ‖s‖)) : Growth p S g :=
  Growth.of_linear hp hc fun s hs => by linarith [H s hs, Real.add_one_le_exp (c * (1 + ‖s‖))]

theorem Growth.mul (a : Growth p S g) (b : Growth p S h) : Growth p S fun s => g s * h s := by
  obtain ⟨c, hc, a⟩ := a
  obtain ⟨d, hd, b⟩ := b
  refine ⟨c + d, add_nonneg hc hd, fun s hs => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (a s hs) (b s hs) (norm_nonneg _) (Real.exp_pos _).le

theorem Growth.mono (a : Growth p S g) (H : ∀ s ∈ S, ‖h s‖ ≤ ‖g s‖) : Growth p S h := by
  obtain ⟨c, hc, a⟩ := a
  exact ⟨c, hc, fun s hs => (H s hs).trans (a s hs)⟩

theorem Growth.union {U : Set ℂ} (a : Growth p S g) (b : Growth p S' g) (H : ∀ s ∈ U, s ∈ S ∨ s ∈ S') : Growth p U g := by
  obtain ⟨c, hc, a⟩ := a
  obtain ⟨d, hd, b⟩ := b
  refine ⟨c + d, add_nonneg hc hd, fun s hs => ?_⟩
  have h0 : 0 ≤ (1 + ‖s‖) ^ p := by positivity
  rcases H s hs with h | h
  · exact (a s h).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) h0))
  · exact (b s h).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) h0))

theorem Growth.const (hp : 1 ≤ p) (a : ℂ) : Growth p S fun _ => a :=
  Growth.of_le hp (norm_nonneg a) fun s _ => by nlinarith [norm_nonneg a, norm_nonneg s]

theorem Growth.sub (hp : 1 ≤ p) (a : ℂ) : Growth p S fun s => s - a :=
  Growth.of_le hp (c := 1 + ‖a‖) (by positivity) fun s _ => by
    nlinarith [norm_nonneg a, norm_nonneg s, norm_sub_le s a, mul_nonneg (norm_nonneg a) (norm_nonneg s)]

theorem Growth.comp (hp : 1 ≤ p) (a : Growth p S g) (φ : ℂ → ℂ) (A : ℝ) (hA : 0 ≤ A) (hS : ∀ s ∈ S', φ s ∈ S)
    (H : ∀ s, ‖φ s‖ ≤ ‖s‖ + A) : Growth p S' fun s => g (φ s) := by
  obtain ⟨c, hc, a⟩ := a
  refine ⟨c * (1 + A) ^ p, by positivity, fun s hs => (a _ (hS s hs)).trans (Real.exp_le_exp.2 ?_)⟩
  rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by linarith)) hc
  nlinarith [H s, mul_nonneg hA (norm_nonneg s)]

theorem Growth.prod (hp : 1 ≤ p) {α : Type} (m : Multiset α) (F : α → ℂ → ℂ) (H : ∀ x ∈ m, Growth p S (F x)) :
    Growth p S fun s => (m.map fun x => F x s).prod := by
  induction m using Multiset.induction_on with
  | empty => simpa using Growth.const (S := S) hp 1
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (H a (Multiset.mem_cons_self _ _)).mul (ih fun x hx => H x (Multiset.mem_cons_of_mem hx))

theorem Growth.cpow (hp : 1 ≤ p) {C : ℝ} (hC : 0 < C) : Growth p S fun s => (C : ℂ) ^ s :=
  Growth.of_linear hp (abs_nonneg (Real.log C)) fun s _ => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hC, Real.rpow_def_of_pos hC]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [Complex.abs_re_le_norm s]) (abs_nonneg _)

theorem norm_Gamma_le {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  simp only [norm_mul]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx', Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  simp

theorem Growth.gamma (hp : 1 < p) : Growth p {s | 1 / 4 ≤ s.re} Complex.Gamma := by
  have hq : 0 < p - 1 := by linarith
  refine ⟨3 + 2 ^ p / (p - 1), by positivity, fun s hs => ?_⟩
  have hs' : 1 / 4 ≤ s.re := hs
  have h0 : 0 < s.re := by linarith
  refine (norm_Gamma_le h0).trans ?_
  have hn := Complex.re_le_norm s
  generalize s.re = σ at *
  generalize ‖s‖ = t at *
  have g0 := Real.Gamma_pos_of_pos h0
  have h1 : Real.Gamma σ ≤ 4 * Real.Gamma (σ + 1 + 1) := by
    rw [Real.Gamma_add_one (by linarith), Real.Gamma_add_one h0.ne']
    have : 0 ≤ 4 * ((σ + 1) * σ) - 1 := by nlinarith
    nlinarith [mul_nonneg this g0.le]
  obtain ⟨n, n1, n2⟩ : ∃ n : ℕ, σ + 1 ≤ n ∧ (n : ℝ) ≤ σ + 2 :=
    ⟨⌈σ + 1⌉₊, Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (a := σ + 1) (by linarith)]⟩
  have n0 : (0 : ℝ) < n := by linarith
  have h2 : Real.Gamma (σ + 1 + 1) ≤ Real.Gamma (n + 1) :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith)) (by linarith)
  have h3 : Real.Gamma (n + 1) ≤ Real.exp (n * Real.log n) := by
    rw [Real.Gamma_nat_eq_factorial, Real.exp_nat_mul, Real.exp_log n0]
    exact_mod_cast Nat.factorial_le_pow n
  have h4 : n * Real.log n ≤ 2 ^ p / (p - 1) * (1 + t) ^ p := by
    have a := Real.log_le_rpow_div n0.le hq
    have b : (n : ℝ) * (n : ℝ) ^ (p - 1) = (n : ℝ) ^ p := by
      rw [Real.rpow_sub_one n0.ne']; field_simp
    have c : (n : ℝ) ^ p ≤ 2 ^ p * (1 + t) ^ p := by
      rw [← Real.mul_rpow (by positivity) (by linarith)]
      exact Real.rpow_le_rpow n0.le (by linarith) (by linarith)
    calc n * Real.log n ≤ n * ((n : ℝ) ^ (p - 1) / (p - 1)) := mul_le_mul_of_nonneg_left a n0.le
      _ = (n : ℝ) ^ p / (p - 1) := by rw [← b, mul_div_assoc]
      _ ≤ 2 ^ p * (1 + t) ^ p / (p - 1) := div_le_div_of_nonneg_right c hq.le
      _ = _ := by ring
  have h5 : 1 ≤ (1 + t) ^ p := Real.one_le_rpow (by linarith) (by linarith)
  have h6 : 4 ≤ Real.exp (3 * (1 + t) ^ p) := by linarith [Real.add_one_le_exp (3 * (1 + t) ^ p)]
  rw [add_mul, Real.exp_add]
  exact h1.trans (mul_le_mul h6 (h2.trans (h3.trans (Real.exp_le_exp.2 h4))) (Real.Gamma_pos_of_pos (by linarith)).le (Real.exp_pos _).le)

theorem norm_half_le (s : ℂ) : ‖s / 2‖ ≤ ‖s‖ + 0 := by
  rw [norm_div, Complex.norm_two]; linarith [norm_nonneg s]

theorem Growth.gammaR (hp : 1 < p) : Growth p {s | 1 / 2 ≤ s.re} Gammaℝ := by
  have a : Growth p {s | 1 / 2 ≤ s.re} fun s => (Real.pi : ℂ) ^ (-s / 2) :=
    (Growth.cpow (S := Set.univ) hp.le Real.pi_pos).comp hp.le (fun s => -s / 2) 0 le_rfl (fun _ _ => trivial)
      fun s => by simpa only [norm_neg] using norm_half_le (-s)
  have b : Growth p {s | 1 / 2 ≤ s.re} fun s => Complex.Gamma (s / 2) :=
    (Growth.gamma hp).comp hp.le (fun s => s / 2) 0 le_rfl (fun s hs => by
      have : 1 / 2 ≤ s.re := hs
      show 1 / 4 ≤ (s / 2).re
      rw [Complex.div_ofNat_re]; linarith) norm_half_le
  exact (a.mul b).mono fun s _ => by rw [Gammaℝ_def]

theorem orderLeOne_of_growth (H : ∀ p : ℝ, 1 < p → Growth p Set.univ g) : OrderLeOne g := by
  intro δ hδ
  obtain ⟨c, hc, a⟩ := H (1 + δ / 2) (by linarith)
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (half_pos hδ)).eventually_ge_atTop (c * 2 ^ (1 + δ / 2)))
  refine ⟨Real.exp (c * (1 + max 1 R) ^ (1 + δ / 2)), fun s => (a s trivial).trans ?_⟩
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have t0 := norm_nonneg s
  generalize ‖s‖ = t at *
  have m1 := le_max_left 1 R
  have m2 := le_max_right 1 R
  rcases le_total t (max 1 R) with h | h
  · have u : (1 + t) ^ (1 + δ / 2) ≤ (1 + max 1 R) ^ (1 + δ / 2) := Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have v : 0 ≤ t ^ (1 + δ) := by positivity
    linarith [mul_le_mul_of_nonneg_left u hc]
  · have u : (1 + t) ^ (1 + δ / 2) ≤ 2 ^ (1 + δ / 2) * t ^ (1 + δ / 2) := by
      rw [← Real.mul_rpow (by positivity) t0]
      exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    have v : t ^ (1 + δ) = t ^ (δ / 2) * t ^ (1 + δ / 2) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    have w : 0 ≤ c * (1 + max 1 R) ^ (1 + δ / 2) := mul_nonneg hc (Real.rpow_nonneg (by linarith) _)
    have x := mul_le_mul_of_nonneg_right (hR t (by linarith)) (Real.rpow_nonneg t0 (1 + δ / 2))
    have y := mul_le_mul_of_nonneg_left u hc
    rw [← mul_assoc] at y
    linarith

theorem order : Grand.St_order := by
  intro μ T C M η Λ f hμ hC hη hfe hP hM hΛ x
  refine orderLeOne_of_growth fun p hp => ?_
  have f1 : Growth p {s | 1 / 2 ≤ s.re ∧ s.re ≤ 2} f := by
    obtain ⟨D, N, hD⟩ := hP (1 / 2) 2
    refine Growth.of_linear hp.le (c := |D| + N) (by positivity) fun s hs => (hD s hs.1 hs.2).trans ?_
    rw [add_mul, Real.exp_add, Real.exp_nat_mul]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity) (Real.exp_pos _).le
    · nlinarith [Real.add_one_le_exp (|D| * (1 + ‖s‖)), le_abs_self D, mul_nonneg (abs_nonneg D) (norm_nonneg s)]
    · linarith [Real.add_one_le_exp (1 + ‖s‖), Complex.abs_im_le_norm s]
  have f2 : Growth p {s | 2 ≤ s.re} f := by
    refine ((Growth.const hp.le (M : ℂ)).mul (Growth.prod hp.le T (fun τ s => s - (1 + τ * I)) fun τ _ => Growth.sub hp.le _)).mono
      fun s hs => (hM s hs).trans ?_
    simp only [norm_mul, sub_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _)
  have f3 : Growth p {s | 1 / 2 ≤ s.re} f := f1.union f2 fun s hs => (le_total s.re 2).imp (fun h => ⟨hs, h⟩) id
  have c1 : Growth p {s | 1 / 2 ≤ s.re} fun s => (C : ℂ) ^ (s / 2) :=
    (Growth.cpow (S := Set.univ) hp.le hC).comp hp.le (fun s => s / 2) 0 le_rfl (fun _ _ => trivial) norm_half_le
  have l1 : Growth p {s | 1 / 2 ≤ s.re} Λ := by
    refine (((f3.mul c1).mul (Growth.prod hp.le T (fun τ s => s - τ * I) fun τ _ => Growth.sub hp.le _)).mul
      (Growth.prod hp.le μ (fun y s => Gammaℝ (s + y)) fun y hy => ?_)).mono fun s hs => ?_
    · refine (Growth.gammaR hp).comp hp.le (fun s => s + y) ‖y‖ (norm_nonneg _) (fun s hs => ?_) fun s => norm_add_le _ _
      have : 1 / 2 ≤ s.re := hs
      show 1 / 2 ≤ (s + y).re
      rw [Complex.add_re]; linarith [hμ y hy]
    · have : 1 / 2 ≤ s.re := hs
      rw [hΛ s (by linarith)]
  have l2 : Growth p {s | s.re ≤ 1 / 2} Λ := by
    refine (l1.comp hp.le (fun s => 1 - starRingEnd ℂ s) 1 zero_le_one (fun s hs => ?_) fun s => ?_).mono fun s _ => ?_
    · have : s.re ≤ 1 / 2 := hs
      show 1 / 2 ≤ (1 - starRingEnd ℂ s).re
      rw [Complex.sub_re, Complex.conj_re, Complex.one_re]; linarith
    · have := norm_sub_le 1 (starRingEnd ℂ s)
      rw [norm_one, Complex.norm_conj] at this
      linarith
    · rw [hfe s, norm_mul, hη, one_mul, Complex.norm_conj]
  have l3 : Growth p Set.univ Λ := l1.union l2 fun s _ => le_total (1 / 2) s.re
  have c2 : Growth p Set.univ fun s => (C : ℂ) ^ (-(s / 2)) :=
    (Growth.cpow (S := Set.univ) hp.le hC).comp hp.le (fun s => -(s / 2)) 0 le_rfl (fun _ _ => trivial)
      fun s => by simpa only [norm_neg] using norm_half_le s
  refine ((l3.mul c2).comp hp.le (fun s => s + x) ‖(x : ℂ)‖ (norm_nonneg _) (fun _ _ => trivial) fun s => norm_add_le _ _).mono fun s _ => ?_
  rw [Complex.cpow_neg, div_eq_mul_inv]

end MainClauses.ArithmeticGeometry.Grand
