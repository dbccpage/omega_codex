import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Induced
import Gln.Reciprocity.FontaineMazur.Automorphy.CuspForms
import Gln.Reciprocity.FontaineMazur.Automorphy.WhittakerFunctions.Basic

noncomputable section

open Filter Topology Real Finset
open scoped Nat

namespace FontaineMazurTheory.Automorphy.Poles

variable {K : Type} [Field K] [NumberField K] {n k k' N m p : ℕ} {a : Place K → Fin n → ℂ} {β : Place K → Fin k → ℂ}
  {τ : Place K → Fin k' → ℂ} {v : Place K}

theorem eventually_two_le : ∀ᶠ N in divisible, 2 ≤ N := divisible_le_atTop (eventually_ge_atTop 2)

theorem eventually_le_log (M : ℝ) : ∀ᶠ N : ℕ in divisible, M ≤ log N :=
  divisible_le_atTop ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M)

theorem lt_q_of_sq {x : ℝ} (h : x ^ 2 < RamanujanSelberg.q v) : x < RamanujanSelberg.q v := by nlinarith [two_le_q v]

theorem bounded_tensor (ha : IsUnitary a) (h : HasComplexity N m β) : Bounded 1 (off N (tensor a β)) :=
  .of_off fun v hv i => by simpa [tensor, ha v] using (lt_q_of_sq (h.norm_sq_lt hv i.2)).le

theorem exists_exponent_of_complexity (hτ : IsUnitary τ) (h : HasComplexity N m β) (hp : p.Prime) (hN : ¬p ∣ N) {γ : ℂ}
    (mem : γ ∈ induced p (tensor τ β⁻¹)) : ∃ z : ℂ, ‖z‖ ≤ 10 ∧ Complex.exp ((z + 1) * (log p : ℝ)) = γ := by
  refine exists_exponent hp (fun v hv i => ?_) mem
  have hv := not_divides hp hN hv
  have pos : 0 < ‖β v i.2‖ := (norm_nonneg _).lt_of_ne' fun k =>
    one_ne_zero ((h.prod_norm_eq_one hv).symm.trans (prod_eq_zero (mem_univ i.2) k))
  have h₁ := log_le_log pos (lt_q_of_sq (h.norm_sq_lt hv i.2)).le
  have h₂ := log_le_log (by rwa [norm_inv, inv_pos]) (lt_q_of_sq (h.norm_inv_sq_lt hv i.2)).le
  rw [norm_inv, log_inv] at h₂
  rw [← norm_pos_iff, show ‖tensor τ β⁻¹ v i‖ = ‖β v i.2‖⁻¹ by simp [tensor, hτ v], log_inv, abs_neg]
  exact ⟨inv_pos.2 pos, abs_le'.2 ⟨h₁, h₂⟩⟩

theorem exists_decay (ha : IsUnitary a) (h : SmallSums (off · a) k) {c : ℕ} (hc : 0 < c) :
    ∃ c₀ : ℕ, ∀ α, Weil.IsTest α → (∀ t < -1, (α t : ℂ) = 0) → ∀ B : ℕ, (1 : ℝ) ≤ B → ∃ m, ∀ᶠ N : ℕ in divisible,
      ∀ β : Place K → Fin k → ℂ, HasComplexity (N ^ c) m β →
        HalfLineExponentialBound (-1) (B * (c₀ * log N)) (-B) (shiftSum logNorm (coefficient (off N (tensor a β))) fun t => α t) := by
  obtain ⟨c₀, h⟩ := h c hc
  refine ⟨4 * c₀ + 1, fun α hα zero B hB => (h α hα B).imp fun m h => ?_⟩
  obtain ⟨_, M, cα⟩ := halfLineExponentialBound_of_isTest hα 3
  filter_upwards [h, eventually_le_log (eulerBound K (Fin n × Fin k) + M)] with N h large β hβ
  have bd := bounded_tensor ha hβ
  rw [off_pow hc] at bd
  have L0 := log_natCast_nonneg N
  have L1 : 0 ≤ c₀ * log N := by positivity
  refine (((bd.absSumLEExp_coefficient.causal ⟨cα.1, zero, cα.3⟩).mono (M' := log N) le_rfl (by linarith)).of_decay (B := B) L1 (by linarith)
    fun x hx => ?_).mono le_rfl (by push_cast; nlinarith)
  rw [← smoothSum_eq hα, ← tensor_off]
  exact (h β hβ x hx).trans (exp_le_exp.2 (by linarith))

theorem HalfLineExponentialBound.exists_prod {r M σ : ℝ} {g : ℝ → ℂ} (h : HalfLineExponentialBound r M σ g) (hσ : σ ≤ 0) {ι : Type} (s : Finset ι) {c : ι → ℂ}
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, ‖c i‖ ≤ 1) : ∃ f, HalfLineExponentialBound r (M + ∑ i ∈ s, (1 - σ * x i)) σ f ∧
      ∀ z : ℂ, σ < z.re → laplace f z = (∏ i ∈ s, (1 - c i * Complex.exp (-z * x i))) * laplace g z := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨g, by simpa, by simp⟩
  | cons i s hi ih =>
    obtain ⟨f, hf, eq⟩ := ih
    obtain ⟨f', hf', eq'⟩ := hf.sub_shift (hx i) hσ (hc i)
    exact ⟨f', hf'.mono le_rfl (by rw [sum_cons]; linarith), fun z hz => by rw [eq' z hz, eq z hz, prod_cons, mul_assoc]⟩

theorem exists_omitted {ι : Type} [Fintype ι] {c : Place K → ι → ℂ} (bd : Bounded 1 (off N c)) (hp : p.Prime) (hN : ¬p ∣ N)
    {α : ℝ → ℝ} (hα : Weil.IsTest α) {M B : ℝ} (hB : 16 ≤ B)
    (h : HalfLineExponentialBound (-1) M (-B) (shiftSum logNorm (coefficient (off N c)) fun t => (exp * α) t)) :
    ∃ l, HalfLineExponentialBound (-1) (M + 1 + B * (3 * Fintype.card ι * Module.finrank ℚ K * log p)) (-B) l ∧
      (∀ z : ℂ, z.re = 4 → laplace l z = euler (off (N * p) c) (z + 1) * laplace (fun t => α t) z) ∧
      ∀ z : ℂ, ‖z‖ ≤ 14 → (induced p c).count (Complex.exp ((z + 1) * (log p : ℝ))) ≤ analyticOrderAt (laplace l) z := by
  have shift (g : ℝ → ℂ) (z : ℂ) : laplace (fun t => Complex.exp (-t) * g t) z = laplace g (z + 1) := by
    simp only [laplace, neg_add, add_mul, Complex.exp_add, neg_one_mul, mul_assoc]
  have h₁ : HalfLineExponentialBound (-1) (M + 1) (-B) fun t => Complex.exp (-t) *
      shiftSum logNorm (coefficient (off N c)) (fun t => (exp * α) t) t :=
    .of_le (.mul (by fun_prop) h.1) (fun t ht => by rw [h.2 t ht, mul_zero]) fun t ht => by
      grw [norm_mul, h.3, Complex.norm_exp, ← exp_add, exp_le_exp, Complex.neg_re, Complex.ofReal_re]; linarith
  obtain ⟨l, hl, eq⟩ := h₁.exists_prod (by linarith) (above K p ×ˢ (univ : Finset ι)) (fun i => (log_q_pos i.1).le)
    fun i => (bd.norm_le (s := 1) (σ := 0) (by simp) i.1 i.2).trans (by simp)
  have fac (z : ℂ) : ∏ i ∈ above K p ×ˢ univ, (1 - off N c i.1 i.2 * power i.1 1 * Complex.exp (-z * log (RamanujanSelberg.q i.1))) =
      factor p (off N c) (z + 1) := by
    simp only [factor, prod_product, add_comm z, power_add, mul_assoc]; rfl
  simp only [fac] at eq
  refine ⟨l, hl.mono le_rfl ?_, fun z hz => ?_, fun z hz => ?_⟩
  · gcongr _ + ?_ + _
    grw [mul_assoc _ _ (log p), ← sum_log_above K hp.pos, sum_product, mul_sum, mul_sum]
    refine sum_le_sum fun v _ => ?_
    have : 1 ≤ 2 * B * log (RamanujanSelberg.q v) := by nlinarith [half_le_log (two_le_q v)]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    nlinarith [(Fintype.card ι).cast_nonneg (α := ℝ)]
  · obtain ⟨_, _, cα⟩ := halfLineExponentialBound_of_isTest (hα.mul_left contDiff_exp) 0
    have re : (z + 1).re = 5 := by norm_num [hz]
    rw [eq z (by linarith), shift, bd.absSumLEExp_coefficient.laplace_eq cα (by linarith) (by linarith), bd.dirichlet_eq (by linarith),
      bd.euler_mul hp.pos (by linarith), ← shift, ← mul_assoc, mul_comm (factor ..)]
    simp [Complex.exp_neg]
  · have nb := (isOpen_right (-B + 1)).mem_nhds (show -B + 1 < z.re by linarith [(abs_le.1 (Complex.abs_re_le_norm z)).1])
    rw [← order_factor hp hN, analyticOrderAt_congr (f := laplace l)
      (eventually_of_mem nb fun (s : ℂ) (hs : -B + 1 < s.re) => eq s (by linarith))]
    exact le_self_add.trans (analyticOrderAt_mul (Differentiable.analyticAt (by fun_prop) z)
      (DifferentiableOn.analyticAt (fun s hs => (h₁.differentiableAt hs).differentiableWithinAt) nb)).ge

variable (a k τ) in
structure IsAuxiliary : Prop where
  system : IsUnitary a
  pos : 0 < k
  pos' : 0 < k'
  unitary : IsUnitary τ
  cuspidal : IsCuspidal τ
  sums : SmallSums (off · a) k'
  sums' : SmallSums (off · τ) k
  double : SmallDoubleSums a k k'

namespace IsAuxiliary

variable (h : IsAuxiliary k a τ)
include h

theorem exists_fixed {R : ℝ} (hR : 20 ≤ R) : ∃ (N₀ : ℕ) (E : ℂ → ℂ), DifferentiableOn ℂ E (Metric.ball 0 R) ∧ E 19 ≠ 0 ∧
    ∀ᶠ N in divisible, ∀ p > 0, Extends R 3 (euler (off (N * p) (tensor a τ)))
      (E * factor N (off N₀ (tensor a τ)) * factor p (off N (tensor a τ))) := by
  obtain ⟨α, hα, w⟩ := exists_isWeight (R := R) (by linarith)
  obtain ⟨B, hB⟩ := exists_nat_ge (R + 1)
  obtain ⟨m, decay⟩ := (exists_decay h.system h.sums one_pos).choose_spec α hα w.left B (by linarith)
  obtain ⟨N₀, decay, hτ, two⟩ := (decay.and ((h.cuspidal.hasComplexity h.pos' m).and eventually_two_le)).exists
  have decay := decay τ (by rwa [pow_one])
  have bd := bounded_of_unitary (unitary_tensor h.system h.unitary)
  obtain ⟨E, hE⟩ : ∃ E, Extends R 3 (euler (off N₀ (tensor a τ))) E := by
    refine ⟨_, fun s hs => ((decay.differentiableAt ?_).div (w.differentiable s)
      (w.ne_zero (mem_ball_zero_iff.1 hs).le)).differentiableWithinAt, fun s hs k => ?_⟩
    · linarith [(abs_le.1 (Complex.abs_re_le_norm s)).1, mem_ball_zero_iff.1 hs]
    · rw [Pi.div_apply, (bd.off _).absSumLEExp_coefficient.laplace_eq (w.causal 3).choose_spec k.le k, (bd.off _).dirichlet_eq k.le,
        mul_div_cancel_right₀ _ (w.ne_zero (mem_ball_zero_iff.1 hs).le)]
  refine ⟨N₀, E, hE.1, hE.2 19 (base_mem hR) (by norm_num) ▸ euler_ne_zero _ _,
    eventually_divisible.2 ⟨N₀, by omega, fun N pos dvd p hp => ?_⟩⟩
  refine (hE.mul (differentiable_factor _ _) fun s hs => ?_).mul (differentiable_factor _ _)
    fun s hs => (bd.off N).euler_mul hp (by linarith)
  obtain ⟨M, rfl⟩ := dvd
  rw [← (bd.off _).euler_mul pos (by linarith), ← mul_assoc, ← sq, off_pow_mul two_pos]

theorem exists_continuation : ∃ C : ℕ, ∀ R ≥ (20 : ℝ), ∃ m, ∀ᶠ N : ℕ in divisible, ∀ β : Place K → Fin k → ℂ,
    HasComplexity N m β → ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ z : ℂ, ‖z‖ ≤ 14 →
    ∀ i < (induced p (tensor τ β⁻¹)).count (Complex.exp ((z + 1) * (log p : ℝ))), ∃ G,
      Extends R 18 (fun s => euler (off (N * p) (tensor a β)) s * iteratedDeriv i (euler (off (N * p) (tensor a τ))) (s + z)) G ∧
      ∀ s ∈ Metric.ball (0 : ℂ) R, ‖G s‖ ≤ i ! * exp (C * R * (log N + log p)) := by
  obtain ⟨η, η0, c₀, double⟩ := h.double
  obtain ⟨c, hc, inv⟩ := exists_hasComplexity_inv K k
  obtain ⟨c₁, decay⟩ := exists_decay h.unitary h.sums' hc
  obtain ⟨D, D₁, D₂, D₃⟩ := ((eventually_ge_atTop (c₀ : ℝ)).and ((eventually_ge_atTop (c₁ + 1 : ℝ)).and
    (eventually_ge_atTop (3 * Fintype.card (Fin k' × Fin k) * Module.finrank ℚ K : ℝ)))).exists
  obtain ⟨C, hC⟩ := exists_nat_ge (40 / min η 1 * D)
  refine ⟨C, fun R hR => ?_⟩
  obtain ⟨α, hα, w⟩ := exists_isWeight (R := R) (by linarith)
  obtain ⟨B, hB⟩ := exists_nat_ge ((2 * R + 70) / min η 1)
  rw [div_le_iff₀ (by positivity)] at hB
  have B0 : (16 : ℝ) ≤ B := by linarith [mul_le_of_le_one_right B.cast_nonneg (min_le_right η 1)]
  obtain ⟨m₁, double⟩ := double α hα B
  obtain ⟨m₂, decay⟩ := decay _ (hα.mul_left contDiff_exp) (fun t ht => by simpa using w.left t ht) B (by linarith)
  obtain ⟨M, cα⟩ := w.causal 3
  refine ⟨max m₁ m₂, ?_⟩
  filter_upwards [eventually_multiples (double.and (h.cuspidal.hasComplexity h.pos' m₁)), decay,
    (inv m₂).filter_mono divisible_le_atTop, eventually_two_le, eventually_le_log 1,
    eventually_le_log (eulerBound K (Fin n × Fin k')), eventually_le_log (eulerBound K (Fin n × Fin k) + M),
    eventually_le_log (eulerBound K (Fin k' × Fin k) + M)] with N double decay inv two L₀ L₁ L₂ L₃ β hβ p hp hN z hz i hi
  have p0 := hp.pos
  have P0 := log_natCast_nonneg p
  have c₁0 := c₁.cast_nonneg (α := ℝ)
  have hY : log N ≤ D * (log N + log p) := by clear * - D₂ L₀ P0 c₁0; nlinarith
  obtain ⟨double, hτ⟩ := double (N * p) (by positivity) (dvd_mul_right ..)
  have inv := inv β (hβ.mono (by omega) dvd_rfl (le_max_right ..))
  have bA := (bounded_tensor h.system hβ).mul p
  have bE := bounded_tensor h.system hτ
  have bL := bounded_tensor h.unitary inv
  rw [off_pow hc] at bL
  obtain ⟨l, hl, eq, order⟩ := exists_omitted bL hp hN hα B0 (decay _ inv)
  have sw := (bL.mul p).absSumLEExp_invCoefficient.mul (k := fun e => exp (-logNorm e)) (M' := eulerBound K (Fin k' × Fin k)) (σ' := 3)
    fun e => by simpa [Complex.norm_exp] using logNorm_nonneg e
  obtain ⟨G, dG, le, hG⟩ := Band.exists_continuation (Y := D * (log N + log p))
    { radius := hR, one_le := by linarith, pos := by positivity, le_one := min_le_right η 1, precision := hB, weight := w
      series := bE.absSumLEExp_coefficient.mono (by linarith) le_rfl
      first := (bA.absSumLEExp_coefficient.causal cα).mono le_rfl (by linarith)
      inverse := (sw.causal cα).mono le_rfl (by linarith)
      decay := hl.mono le_rfl (by
        grw [D₃, le_sub_iff_add_le.2 D₂]; linarith [one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ B) L₀])
      mul_eq := fun z hz => by
        have : dirichlet logNorm (fun e => invCoefficient (off (N * p) (tensor τ β⁻¹)) e * exp (-logNorm e)) z = _ :=
          (tsum_congr fun e => by simp [add_mul, Complex.exp_add, mul_assoc]).trans
            ((bL.mul p).dirichlet_inv (s := z + 1) (by norm_num [hz]))
        rw [eq z hz, sw.laplace_eq cα (by linarith) (by linarith), this, mul_mul_mul_comm,
          mul_inv_cancel₀ (euler_ne_zero _ _), one_mul, sq]
      small := fun x hx t ht => by
        have x0 : 0 ≤ x := by linarith
        have := double β τ (hβ.mono (by positivity) (dvd_mul_right ..) (le_max_left ..)) hτ x
          (le_trans (by rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]; gcongr) hx) t
          (by grw [ht, min_le_left])
        rw [← (sw.causal cα).finsum_eq]
        simpa only [doubleSum, tensor_off, smoothSum_eq hα, finsum_test hα, mul_comm _ (invCoefficient _ _)] using this }
    hz ((Nat.cast_lt.2 hi).trans_le (order z hz))
  refine ⟨G, ⟨dG, fun s hs k => ?_⟩, fun s hs => (le s hs).trans ?_⟩
  · rw [hG s k, bA.absSumLEExp_coefficient.laplace_eq cα (by linarith) (by linarith), bA.dirichlet_eq (by linarith),
      mul_div_cancel_right₀ _ (w.ne_zero (mem_ball_zero_iff.1 hs).le)]
    exact congrArg _ (EventuallyEq.iteratedDeriv_eq i (eventually_of_mem ((isOpen_right 3).mem_nhds
      (show 3 < s.re + z.re by linarith [(abs_le.1 (Complex.abs_re_le_norm z)).1])) fun s hs => bE.dirichlet_eq (le_of_lt hs)))
  · gcongr _ * exp ?_
    grw [← hC]; linarith

end IsAuxiliary

end FontaineMazurTheory.Automorphy.Poles
