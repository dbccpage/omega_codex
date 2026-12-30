import Gln.Results.Clauses.LFunctions.Growth.FunctionalEquationSteps

set_option autoImplicit false

open Complex
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Growth
open MainClauses.ArithmeticGeometry.Grand

variable {p : ℝ} {S S' : Set ℂ} {g h : ℂ → ℂ}

theorem growth_of_order (H : OrderLeOne g) (hp : 1 < p) : Grand.Growth p Set.univ g := by
  obtain ⟨K, hK⟩ := H (p - 1) (by linarith)
  refine ⟨|K| + 1, by positivity, fun s _ => (hK s).trans ?_⟩
  have e : 1 + (p - 1) = p := by ring
  have t0 := norm_nonneg s
  have u : 1 ≤ (1 + ‖s‖) ^ p := Real.one_le_rpow (by linarith) (by linarith)
  have v : ‖s‖ ^ p ≤ (1 + ‖s‖) ^ p := Real.rpow_le_rpow t0 (by linarith) (by linarith)
  rw [e, add_mul, one_mul, Real.exp_add]
  refine mul_le_mul ?_ (Real.exp_le_exp.2 v) (Real.exp_pos _).le (Real.exp_pos _).le
  nlinarith [Real.add_one_le_exp (|K| * (1 + ‖s‖) ^ p), le_abs_self K, abs_nonneg K]

theorem order_mul (a : OrderLeOne g) (b : OrderLeOne h) : OrderLeOne fun s => g s * h s :=
  orderLeOne_of_growth fun _ hp => (growth_of_order a hp).mul (growth_of_order b hp)

theorem order_shift (a : OrderLeOne g) (c : ℂ) : OrderLeOne fun s => g (s + c) :=
  orderLeOne_of_growth fun _ hp => (growth_of_order a hp).comp hp.le (fun s => s + c) ‖c‖ (norm_nonneg _)
    (fun _ _ => trivial) fun _ => norm_add_le _ _

theorem order_const (c : ℂ) : OrderLeOne fun _ => c := orderLeOne_of_growth fun _ hp => Grand.Growth.const hp.le c

def PolyOn (S : Set ℂ) (g : ℂ → ℂ) : Prop := ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ s ∈ S, ‖g s‖ ≤ K * (1 + ‖s‖) ^ N

def DecayOn (S : Set ℂ) (g : ℂ → ℂ) : Prop := ∀ N : ℕ, ∃ K : ℝ, ∀ s ∈ S, (1 + ‖s‖) ^ N * ‖g s‖ ≤ K

theorem DecayOn.poly (a : DecayOn S g) : PolyOn S g := by
  obtain ⟨K, a⟩ := a 0
  refine ⟨|K|, 0, abs_nonneg _, fun s hs => ?_⟩
  have := a s hs
  simp only [pow_zero, one_mul, mul_one] at this ⊢
  exact this.trans (le_abs_self K)

theorem PolyOn.mul (a : PolyOn S g) (b : PolyOn S h) : PolyOn S fun s => g s * h s := by
  obtain ⟨K, N, hK, a⟩ := a
  obtain ⟨L, M, hL, b⟩ := b
  refine ⟨K * L, N + M, mul_nonneg hK hL, fun s hs => ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (a s hs) (b s hs) (norm_nonneg _) (by positivity)

theorem PolyOn.sub (a : ℂ) : PolyOn S fun s => s - a :=
  ⟨1 + ‖a‖, 1, by positivity, fun s _ => by
    rw [pow_one]
    nlinarith [norm_nonneg a, norm_nonneg s, norm_sub_le s a, mul_nonneg (norm_nonneg a) (norm_nonneg s)]⟩

theorem PolyOn.prod {α : Type} (m : Multiset α) (F : α → ℂ → ℂ) (H : ∀ x ∈ m, PolyOn S (F x)) :
    PolyOn S fun s => (m.map fun x => F x s).prod := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨1, 0, zero_le_one, fun s _ => by simp⟩
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (H a (Multiset.mem_cons_self _ _)).mul (ih fun x hx => H x (Multiset.mem_cons_of_mem hx))

theorem PolyOn.cpow {C : ℝ} (hC : 0 < C) (φ : ℂ → ℂ) (B : ℝ) (H : ∀ s ∈ S, |(φ s).re| ≤ B) : PolyOn S fun s => (C : ℂ) ^ φ s := by
  refine ⟨Real.exp (|Real.log C| * B), 0, (Real.exp_pos _).le, fun s hs => ?_⟩
  rw [pow_zero, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos hC, Real.rpow_def_of_pos hC]
  refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (H s hs) (abs_nonneg _)

theorem PolyOn.mul_decay (a : PolyOn S g) (b : DecayOn S h) : DecayOn S fun s => g s * h s := by
  obtain ⟨K, M, hK, a⟩ := a
  intro N
  obtain ⟨L, b⟩ := b (N + M)
  refine ⟨K * L, fun s hs => ?_⟩
  calc (1 + ‖s‖) ^ N * ‖g s * h s‖ ≤ (1 + ‖s‖) ^ N * (K * (1 + ‖s‖) ^ M * ‖h s‖) := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (a s hs) (norm_nonneg _)) (by positivity)
    _ = K * ((1 + ‖s‖) ^ (N + M) * ‖h s‖) := by ring
    _ ≤ K * L := mul_le_mul_of_nonneg_left (b s hs) hK

theorem DecayOn.mono (a : DecayOn S g) (H : ∀ s ∈ S, ‖h s‖ ≤ ‖g s‖) : DecayOn S h := fun N => by
  obtain ⟨K, a⟩ := a N
  exact ⟨K, fun s hs => (mul_le_mul_of_nonneg_left (H s hs) (by positivity)).trans (a s hs)⟩

theorem DecayOn.comp (a : DecayOn S g) (φ : ℂ → ℂ) (A : ℝ) (hA : 0 ≤ A) (hS : ∀ s ∈ S', φ s ∈ S)
    (H : ∀ s, 1 + ‖s‖ ≤ A * (1 + ‖φ s‖)) : DecayOn S' fun s => g (φ s) := fun N => by
  obtain ⟨K, a⟩ := a N
  refine ⟨A ^ N * K, fun s hs => ?_⟩
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (H s) N) (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (a _ (hS s hs)) (by positivity)

theorem decay_gamma (b : ℝ) : DecayOn {s | 1 / 4 ≤ s.re ∧ s.re ≤ b} Complex.Gamma := by
  intro N
  induction N generalizing b with
  | zero =>
    have c : ContinuousOn Real.Gamma (Set.Icc (1 / 4) b) := fun x hx =>
      (Real.differentiableAt_Gamma fun m => by
        have := hx.1
        have : (0 : ℝ) ≤ m := m.cast_nonneg
        intro e; linarith).continuousAt.continuousWithinAt
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn c
    refine ⟨K, fun s hs => ?_⟩
    have h1 : 1 / 4 ≤ s.re := hs.1
    rw [pow_zero, one_mul]
    exact (norm_Gamma_le (by linarith)).trans ((le_abs_self _).trans (hK s.re hs))
  | succ N ih =>
    obtain ⟨K, hK⟩ := ih (b + 1)
    refine ⟨5 * 2 ^ N * K, fun s hs => ?_⟩
    have h1 : 1 / 4 ≤ s.re := hs.1
    have h2 : s.re ≤ b := hs.2
    have h3 := Complex.re_le_norm s
    have s0 : s ≠ 0 := norm_pos_iff.1 (by linarith)
    have k := hK (s + 1) ⟨by rw [Complex.add_re, Complex.one_re]; linarith, by rw [Complex.add_re, Complex.one_re]; linarith⟩
    rw [Complex.Gamma_add_one s s0, norm_mul] at k
    have u : 1 + ‖s‖ ≤ 2 * (1 + ‖s + 1‖) := by
      have := norm_sub_le (s + 1) 1
      rw [add_sub_cancel_right, norm_one] at this
      linarith [norm_nonneg (s + 1)]
    calc (1 + ‖s‖) ^ (N + 1) * ‖Complex.Gamma s‖ ≤ (2 * (1 + ‖s + 1‖)) ^ N * (5 * ‖s‖) * ‖Complex.Gamma s‖ := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (pow_le_pow_left₀ (by positivity) u N) (by linarith) (by positivity) (by positivity)) (norm_nonneg _)
      _ = 5 * 2 ^ N * ((1 + ‖s + 1‖) ^ N * (‖s‖ * ‖Complex.Gamma s‖)) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k (by positivity)

theorem decay_gammaR (b : ℝ) {x : ℂ} (hx : 0 ≤ x.re) : DecayOn {s | 1 / 2 ≤ s.re ∧ s.re ≤ b} fun s => Gammaℝ (s + x) := by
  refine ((PolyOn.cpow Real.pi_pos (fun s => -(s + x) / 2) (b + x.re) fun s hs => ?_).mul_decay
    ((decay_gamma (b + x.re)).comp (fun s => (s + x) / 2) (2 + ‖x‖) (by positivity) (fun s hs => ?_) fun s => ?_)).mono
    fun s _ => by rw [Gammaℝ_def]
  · have h1 : 1 / 2 ≤ s.re := hs.1
    have h2 : s.re ≤ b := hs.2
    rw [Complex.div_ofNat_re, Complex.neg_re, Complex.add_re, abs_le]
    constructor <;> linarith
  · have h1 : 1 / 2 ≤ s.re := hs.1
    have h2 : s.re ≤ b := hs.2
    show 1 / 4 ≤ ((s + x) / 2).re ∧ ((s + x) / 2).re ≤ b + x.re
    rw [Complex.div_ofNat_re, Complex.add_re]
    constructor <;> linarith
  · have := norm_sub_le (s + x) x
    rw [add_sub_cancel_right] at this
    rw [norm_div, Complex.norm_two]
    nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg (s + x))]

theorem norm_sin_le (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp ‖w‖ := by
  have a := Complex.norm_exp_le_exp_norm (-w * I)
  have b := Complex.norm_exp_le_exp_norm (w * I)
  rw [norm_mul, Complex.norm_I, mul_one] at a b
  rw [norm_neg] at a
  have c := norm_sub_le (exp (-w * I)) (exp (w * I))
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, Complex.norm_two]
  linarith

theorem growth_inv_gamma (hp : 1 < p) : Grand.Growth p {s | s.re ≤ 0} fun s => (Complex.Gamma s)⁻¹ := by
  have a : Grand.Growth p {s | s.re ≤ 0} fun s => Complex.Gamma (1 - s) :=
    (Grand.Growth.gamma hp).comp hp.le (fun s => 1 - s) 1 zero_le_one (fun s hs => by
      have : s.re ≤ 0 := hs
      show 1 / 4 ≤ (1 - s).re
      rw [Complex.sub_re, Complex.one_re]; linarith) fun s => by
      have := norm_sub_le 1 s
      rw [norm_one] at this
      linarith
  have b : Grand.Growth p {s | s.re ≤ 0} fun s => Complex.sin (Real.pi * s) :=
    Grand.Growth.of_linear hp.le Real.pi_pos.le fun s _ => (norm_sin_le _).trans (Real.exp_le_exp.2 (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      linarith [Real.pi_pos]))
  refine ((a.mul b).mul (Grand.Growth.const hp.le (Real.pi : ℂ)⁻¹)).mono fun s hs => le_of_eq ?_
  have h0 : s.re ≤ 0 := hs
  have n : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.sub_re, Complex.one_re]; linarith)
  rw [eq_div_of_mul_eq n (Complex.Gamma_mul_Gamma_one_sub s), inv_div, div_div_eq_mul_div, div_eq_mul_inv]

theorem growth_inv_gammaR (hp : 1 < p) : Grand.Growth p {s | s.re ≤ 0} fun s => (Gammaℝ s)⁻¹ := by
  have a : Grand.Growth p {s | s.re ≤ 0} fun s => (Real.pi : ℂ) ^ (s / 2) :=
    (Grand.Growth.cpow (S := Set.univ) hp.le Real.pi_pos).comp hp.le (fun s => s / 2) 0 le_rfl (fun _ _ => trivial) norm_half_le
  have b : Grand.Growth p {s | s.re ≤ 0} fun s => (Complex.Gamma (s / 2))⁻¹ :=
    (growth_inv_gamma hp).comp hp.le (fun s => s / 2) 0 le_rfl (fun s hs => by
      have : s.re ≤ 0 := hs
      show (s / 2).re ≤ 0
      rw [Complex.div_ofNat_re]; linarith) norm_half_le
  refine (a.mul b).mono fun s _ => le_of_eq ?_
  rw [Gammaℝ_def, mul_inv, neg_div, Complex.cpow_neg, inv_inv]

theorem one_le_prod (T : Multiset ℝ) {s : ℂ} (hs : s.re ≤ -1) : 1 ≤ ‖(T.map fun τ : ℝ => s - τ * I).prod‖ := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    refine one_le_mul_of_one_le_of_one_le ?_ ih
    have u := Complex.abs_re_le_norm (s - a * I)
    have v : (s - a * I).re = s.re := by simp
    rw [v] at u
    linarith [neg_le_abs s.re]

variable {μ : Multiset ℂ} {T : Multiset ℝ} {C : ℝ} {η : ℂ} {Λ f : ℂ → ℂ}

theorem Data.eq (D : Data μ T C η Λ f) (s : ℂ) (hs : 0 < s.re) :
    Λ s = f s * (C : ℂ) ^ (s / 2) * (T.map fun τ : ℝ => s - τ * I).prod * (μ.map fun x => Gammaℝ (s + x)).prod := by
  have n : (μ.map fun x => Gammaℝ (s + x)).prod ≠ 0 := Multiset.prod_ne_zero fun h => by
    obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 h
    exact Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re]; linarith [D.re x hx]) e
  rw [← D.product s, Multiset.prod_map_inv, inv_mul_cancel_right₀ n]

theorem Data.cpow_ne (D : Data μ T C η Λ f) (s : ℂ) : (C : ℂ) ^ s ≠ 0 := fun h =>
  D.pos.ne' (Complex.ofReal_eq_zero.1 ((Complex.cpow_eq_zero_iff _ _).1 h).1)

theorem Data.order_complete (D : Data μ T C η Λ f) : OrderLeOne Λ := by
  obtain ⟨M, hM⟩ := D.right
  have o := Grand.order μ T C M η Λ f D.re D.pos D.norm D.equation D.poly hM D.eq 0
  refine orderLeOne_of_growth fun p hp => ((growth_of_order o hp).mul
    ((Grand.Growth.cpow (S := Set.univ) hp.le D.pos).comp hp.le (fun s => s / 2) 0 le_rfl (fun _ _ => trivial) norm_half_le)).mono
    fun s _ => le_of_eq ?_
  rw [Complex.ofReal_zero, add_zero, div_mul_cancel₀ _ (D.cpow_ne _)]

theorem Data.order_finite (D : Data μ T C η Λ f) : OrderLeOne f := by
  classical
  obtain ⟨M, hM⟩ := D.right
  obtain ⟨A, hA⟩ := (μ.map Complex.re).toFinset.exists_le
  refine orderLeOne_of_growth fun p hp => ?_
  have f1 : Grand.Growth p {s | -(1 + |A|) ≤ s.re ∧ s.re ≤ 2} f := by
    obtain ⟨E, N, hE⟩ := D.poly (-(1 + |A|)) 2
    refine Grand.Growth.of_linear hp.le (c := |E| + N) (by positivity) fun s hs => (hE s hs.1 hs.2).trans ?_
    rw [add_mul, Real.exp_add, Real.exp_nat_mul]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity) (Real.exp_pos _).le
    · nlinarith [Real.add_one_le_exp (|E| * (1 + ‖s‖)), le_abs_self E, mul_nonneg (abs_nonneg E) (norm_nonneg s)]
    · linarith [Real.add_one_le_exp (1 + ‖s‖), Complex.abs_im_le_norm s]
  have f2 : Grand.Growth p {s | 2 ≤ s.re} f := by
    refine ((Grand.Growth.const hp.le (M : ℂ)).mul
      (Grand.Growth.prod hp.le T (fun τ s => s - (1 + τ * I)) fun τ _ => Grand.Growth.sub hp.le _)).mono fun s hs => (hM s hs).trans ?_
    simp only [norm_mul, sub_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _)
  have f3 : Grand.Growth p {s | -(1 + |A|) ≤ s.re} f := f1.union f2 fun s hs => (le_total s.re 2).imp (fun h => ⟨hs, h⟩) id
  have l : Grand.Growth p {s | s.re ≤ -(1 + |A|)} Λ :=
    (growth_of_order D.order_complete hp).union (growth_of_order D.order_complete hp) fun _ _ => Or.inl trivial
  have c : Grand.Growth p {s | s.re ≤ -(1 + |A|)} fun s => (C : ℂ) ^ (-(s / 2)) :=
    (Grand.Growth.cpow (S := Set.univ) hp.le D.pos).comp hp.le (fun s => -(s / 2)) 0 le_rfl (fun _ _ => trivial)
      fun s => by simpa only [norm_neg] using norm_half_le s
  have f4 : Grand.Growth p {s | s.re ≤ -(1 + |A|)} f := by
    refine ((l.mul (Grand.Growth.prod hp.le μ (fun y s => (Gammaℝ (s + y))⁻¹) fun y hy => ?_)).mul c).mono fun s hs => ?_
    · refine (growth_inv_gammaR hp).comp hp.le (fun s => s + y) ‖y‖ (norm_nonneg _) (fun s hs => ?_) fun s => norm_add_le _ _
      have h1 : s.re ≤ -(1 + |A|) := hs
      have h2 := hA y.re (Multiset.mem_toFinset.2 (Multiset.mem_map_of_mem _ hy))
      show (s + y).re ≤ 0
      rw [Complex.add_re]; linarith [le_abs_self A]
    · have h1 : s.re ≤ -(1 + |A|) := hs
      rw [D.product s, Complex.cpow_neg, mul_right_comm, mul_inv_cancel_right₀ (D.cpow_ne _), norm_mul]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_prod T (by linarith [abs_nonneg A]))
  exact f3.union f4 fun s _ => le_total _ s.re

theorem Data.decay_right (D : Data μ T C η Λ f) (hμ : μ ≠ 0) (b : ℝ) : DecayOn {s | 1 / 2 ≤ s.re ∧ s.re ≤ b} Λ := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hμ
  obtain ⟨ν, rfl⟩ := Multiset.exists_cons_of_mem hx
  have f1 : PolyOn {s | 1 / 2 ≤ s.re ∧ s.re ≤ b} f := by
    obtain ⟨E, N, hE⟩ := D.poly (1 / 2) b
    refine ⟨|E|, N, abs_nonneg _, fun s hs => (hE s hs.1 hs.2).trans ?_⟩
    exact mul_le_mul (le_abs_self E) (pow_le_pow_left₀ (by positivity) (by linarith [Complex.abs_im_le_norm s]) _)
      (by positivity) (abs_nonneg _)
  refine ((((f1.mul (PolyOn.cpow D.pos (fun s => s / 2) b fun s hs => ?_)).mul
    (PolyOn.prod T (fun τ s => s - τ * I) fun τ _ => PolyOn.sub _)).mul
    (PolyOn.prod ν (fun y s => Gammaℝ (s + y)) fun y hy => (decay_gammaR b (D.re y (Multiset.mem_cons_of_mem hy))).poly)).mul_decay
    (decay_gammaR b (D.re x hx))).mono fun s hs => le_of_eq ?_
  · have h1 : 1 / 2 ≤ s.re := hs.1
    have h2 : s.re ≤ b := hs.2
    rw [Complex.div_ofNat_re, abs_le]
    constructor <;> linarith
  · have h1 : 1 / 2 ≤ s.re := hs.1
    rw [D.eq s (by linarith), Multiset.map_cons, Multiset.prod_cons]
    congr 1; ring

theorem Data.decay_left (D : Data μ T C η Λ f) (hμ : μ ≠ 0) (a : ℝ) : DecayOn {s | a ≤ s.re ∧ s.re ≤ 1 / 2} Λ := by
  refine ((D.decay_right hμ (1 - a)).comp (fun s => 1 - conj s) 2 zero_le_two (fun s hs => ?_) fun s => ?_).mono fun s _ => le_of_eq ?_
  · have h1 : a ≤ s.re := hs.1
    have h2 : s.re ≤ 1 / 2 := hs.2
    show 1 / 2 ≤ (1 - conj s).re ∧ (1 - conj s).re ≤ 1 - a
    rw [Complex.sub_re, Complex.conj_re, Complex.one_re]
    constructor <;> linarith
  · have := norm_sub_le 1 (1 - conj s)
    rw [sub_sub_cancel, norm_one, Complex.norm_conj] at this
    linarith [norm_nonneg (1 - conj s)]
  · rw [D.equation s, norm_mul, D.norm, one_mul, Complex.norm_conj]

theorem strips : St_strips := by
  intro μ T C η Λ f D
  refine ⟨D.order_complete, D.order_finite, fun hμ N a b => ?_⟩
  obtain ⟨K, hK⟩ := D.decay_right hμ b N
  obtain ⟨L, hL⟩ := D.decay_left hμ a N
  refine ⟨max K L, fun s h1 h2 => ?_⟩
  rw [norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg s) (b := 1 + ‖s‖) (by linarith) N) (norm_nonneg _)).trans ?_
  rcases le_total (1 / 2) s.re with h | h
  · exact (hK s ⟨h, h2⟩).trans (le_max_left _ _)
  · exact (hL s ⟨h1, h⟩).trans (le_max_right _ _)

end MainClauses.ArithmeticGeometry.Growth
