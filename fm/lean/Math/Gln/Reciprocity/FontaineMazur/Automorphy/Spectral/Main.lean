import Gln.Reciprocity.FontaineMazur.Automorphy.Spectral.Bound
import Gln.Reciprocity.FontaineMazur.Automorphy.Spectral.HeckeOperators
import Gln.Reciprocity.FontaineMazur.WeilPairing.SmoothFunctions.Plateau

open Filter Real Set FontaineMazurTheory.Weil

namespace FontaineMazurTheory.Automorphy.Spectral

variable {K : Type} [Field K] [NumberField K] {n k l d : ℕ}

def SmallWeighted (b : ℕ → Place K → Fin d → ℂ) (P : (G K n → ℂ) → Prop) : Prop :=
  ∀ c > 0, ∀ᶠ c₀ : ℕ in atTop, ∀ α, IsTest α → ∀ B c' : ℕ, ∀ᶠ m in atTop, ∀ᶠ N : ℕ in divisible,
    ∀ x ∈ Icc (c₀ * log N) (c' * log N), ∀ F M, P F → HasOscillation (N ^ c) m M F →
      ∀ g, ‖weighted (fun t => α (x - t)) (b N) F g‖ ≤ ((N : ℝ) ^ B)⁻¹ * M

private theorem eventually_le_log (R : ℝ) : ∀ᶠ N : ℕ in divisible, R ≤ log N :=
  divisible_le_atTop ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop R)

private theorem eventually_pow {P : ℕ → Prop} (h : ∀ᶠ N in divisible, P N) {c : ℕ} (hc : 0 < c) : ∀ᶠ N in divisible, P (N ^ c) :=
  (tendsto_pow_divisible hc.ne').eventually h

omit [NumberField K] in
private theorem divides_of_pow {v : Place K} {N c : ℕ} (h : Divides v (N ^ c)) : Divides v N :=
  v.isPrime.mem_of_pow_mem c (by simpa [Divides] using h)

private theorem pow_eq_exp {N : ℕ} (h : 2 ≤ N) (c : ℕ) : (N : ℝ) ^ c = exp (c * log N) := by
  rw [exp_nat_mul, exp_log (by positivity)]

variable (K k l d) in
private theorem exists_double_le {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 0) : ∃ C : ℕ, ∀ (b : Place K → Fin d → ℂ) (α : ℝ → ℝ)
    (x δ : ℝ) (f : G K k → G K l → ℂ) (g₁ g₂), (∀ v i, ‖b v i‖ ≤ 1) → 6 ≤ x → (∀ s ≤ -(x / 6), α s = 0) →
    (∀ x' ∈ Icc (x / 3) x, ∀ z, ‖weighted (fun t => (exp (-p * (x' - t)) * α (x' - t) : ℝ)) b
      (fun y => smoothTransition (degree y - (degree g₁ + x / 2)) * f y z) g₁‖ ≤ δ) →
    (∀ x' ∈ Icc (x / 3) x, ∀ y, ‖weighted (fun t => (exp (-q * (x' - t)) * α (x' - t) : ℝ)) b (f y) g₂‖ ≤ δ) →
    ‖raise b (fun y => raise b (fun z => exp (p * (degree y - degree g₁) + q * (degree z - degree g₂)) *
      (α (x - (degree y - degree g₁ + (degree z - degree g₂))) : ℂ) * f y z) g₂) g₁‖ ≤ exp (C * x) * δ := by
  obtain ⟨C₁, h₁⟩ := Facts.exists_truncation K k d
  obtain ⟨C₂, h₂⟩ := Facts.exists_truncation K l d
  refine ⟨2 * (C₁ + C₂) + ⌈p⌉₊ + 1, fun b α x δ f g₁ g₂ hb hx hα small₁ small₂ => ?_⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (small₂ x ⟨by linarith, le_rfl⟩ 1)
  obtain ⟨_, ⟨ι, s₁, w₁, r₁, pos₁, mass₁, rfl⟩, e₁⟩ := h₁ b hb (2 * x) (by linarith)
  obtain ⟨_, ⟨κ, s₂, w₂, r₂, pos₂, mass₂, rfl⟩, e₂⟩ := h₂ b hb (2 * x) (by linarith)
  simp only [mem_setOf_eq] at pos₁ pos₂ e₁ e₂
  let χ (i : ι) := smoothTransition (degree (r₁ i) - x / 2)
  let A (i : ι) (j : κ) : ℂ := exp (p * degree (r₁ i) + q * degree (r₂ j)) *
    (α (x - (degree (r₁ i) + degree (r₂ j))) : ℂ) * f (g₁ * r₁ i) (g₂ * r₂ j)
  have first (j) (hj : j ∈ s₂) : ‖∑ i ∈ s₁, w₁ i * (χ i * A i j)‖ ≤ exp (p * x) * δ := by
    have := pos₂ j hj
    rcases le_total (degree (r₂ j)) (2 * x / 3) with h | h
    · have le := small₁ (x - degree (r₂ j)) ⟨by linarith, by linarith⟩ (g₂ * r₂ j)
      rw [weighted, e₁ _ _ fun y hy => by rw [hα _ (by linarith)]; simp] at le
      refine le_of_eq_of_le (congrArg _ ?_) (norm_mul_le_of_le (a₁ := (exp (p * (x - degree (r₂ j)) + q * degree (r₂ j)) : ℂ))
        (by rw [Complex.norm_of_nonneg (exp_nonneg _), exp_le_exp]; nlinarith) le)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [χ, A, degree_mul, add_sub_cancel_left, add_sub_add_left_eq_sub, sub_add_eq_sub_sub_swap x]
      rw [show p * degree (r₁ i) + q * degree (r₂ j) =
        p * (x - degree (r₂ j)) + q * degree (r₂ j) + -p * (x - degree (r₂ j) - degree (r₁ i)) by ring, exp_add]
      simp only [Complex.ofReal_mul]; ring
    · rw [Finset.sum_eq_zero fun i _ => ?_, norm_zero]
      · positivity
      rcases le_total (degree (r₁ i)) (x / 2) with h' | h'
      · simp [χ, h']
      · simp only [A]; rw [hα _ (by linarith)]; simp
  have second (i) (hi : i ∈ s₁) : ‖(1 - χ i : ℝ) * ∑ j ∈ s₂, w₂ j * A i j‖ ≤ exp (p * x) * δ := by
    have := pos₁ i hi
    rcases le_total (degree (r₁ i)) (2 * x / 3) with h | h
    · rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.2 (smoothTransition.le_one _))]
      refine (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (smoothTransition.nonneg _))).trans ?_
      have le := small₂ (x - degree (r₁ i)) ⟨by linarith, by linarith⟩ (g₁ * r₁ i)
      rw [weighted, e₂ _ _ fun y hy => by rw [hα _ (by linarith)]; simp] at le
      refine le_of_eq_of_le (congrArg _ ?_) (norm_mul_le_of_le (a₁ := (exp (p * degree (r₁ i) + q * (x - degree (r₁ i))) : ℂ))
        (by rw [Complex.norm_of_nonneg (exp_nonneg _), exp_le_exp]; nlinarith) le)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [A, degree_mul, add_sub_cancel_left, ← sub_sub x]
      rw [show p * degree (r₁ i) + q * degree (r₂ j) =
        p * degree (r₁ i) + q * (x - degree (r₁ i)) + -q * (x - degree (r₁ i) - degree (r₂ j)) by ring, exp_add]
      simp only [Complex.ofReal_mul]; ring
    · rw [show χ i = 1 from smoothTransition.one_of_one_le (by linarith), sub_self, Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_add_le_of_le
    (norm_sum_le_of_le s₂ fun j hj => norm_mul_le_of_le (le_refl ‖w₂ j‖) (first j hj))
    (norm_sum_le_of_le s₁ fun i hi => norm_mul_le_of_le (le_refl ‖w₁ i‖) (second i hi))).trans ?_)
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, e₁ _ _ fun y hy => ?_]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [degree_mul, add_sub_cancel_left]
      rw [e₂ _ _ fun z hz => by rw [hα _ (by linarith [pos₁ i hi])]; simp, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [A, degree_mul, add_sub_cancel_left, Complex.ofReal_sub, Complex.ofReal_one]; ring
    · rw [e₂ _ _ fun z hz => by rw [hα _ (by linarith)]; simp]
      exact Finset.sum_eq_zero fun j hj => by rw [degree_mul, hα _ (by linarith [pos₂ j hj])]; simp
  · rw [← Finset.sum_mul, ← Finset.sum_mul]
    calc _ ≤ exp ((C₁ + C₂) * (2 * x)) * (exp (⌈p⌉₊ * x) * δ) + exp ((C₁ + C₂) * (2 * x)) * (exp (⌈p⌉₊ * x) * δ) := by
          grw [mass₁, mass₂, ← Nat.le_ceil p]; gcongr <;> simp
      _ ≤ exp x * (exp ((C₁ + C₂) * (2 * x)) * (exp (⌈p⌉₊ * x) * δ)) := by
          rw [← two_mul]; gcongr; linarith [add_one_le_exp x]
      _ = _ := by simp only [← mul_assoc, ← exp_add]; push_cast; ring_nf

variable {b : ℕ → Place K → Fin d → ℂ} (le : ∀ N v i, ‖b N v i‖ ≤ 1) (zero : ∀ N v, Divides v N → b N v = 0)
include le

theorem SmallWeighted.smallOperators (h : SmallWeighted (n := n) b IsAutomorphic) : SmallOperators b n := by
  intro c hc
  obtain ⟨e, he, dualOsc⟩ := Facts.oscillation_comp_dual K n
  obtain ⟨c₀, h⟩ := (h (c * e) (by positivity)).exists
  refine ⟨c₀, fun B c' => ?_⟩
  obtain ⟨m, h⟩ := (h _ (isTest_plateau one_pos 0 1) (B + (c' + 1)) (c₀ + c' + 1)).exists
  refine ⟨m, ?_⟩
  filter_upwards [h, eventually_pow (dualOsc m) hc, eventually_le_log 3, divisible_le_atTop (eventually_ge_atTop 2)]
    with N h dualOsc big two F aut osc g supp
  have p₀ : 0 ≤ c₀ * log N := by positivity
  have p' : 0 ≤ c' * log N := by positivity
  obtain ⟨I, low, up⟩ : ∃ I : ℕ, c' * log N + 2 ≤ I ∧ I ≤ (c' + 1) * log N :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)⟩
  have supp' (y) (hy : F (dual y) ≠ 0) : degree y - degree (dual g) ∈ Icc (c₀ * log N) (c' * log N) := by
    simpa only [degree_dual, sub_neg_eq_add, add_comm] using supp _ hy
  have far (y) (hy : I < degree y - degree (dual g)) : F (dual y) = 0 := by_contra fun ne => by linarith [(supp' y ne).2]
  obtain ⟨_, ⟨ι, s, w, r, -, -, rfl⟩, eq⟩ := (Facts.exists_truncation K n d).choose_spec (b N) (le N) I (by linarith)
  have sum : lower (b N) F g =
      ∑ i ∈ Finset.range I, weighted (fun t => plateau 1 0 1 (c₀ * log N + i - t)) (b N) (fun y => F (dual y)) (dual g) := by
    unfold weighted
    rw [Facts.lower_eq, eq _ _ far, Finset.sum_congr rfl fun i _ => eq _ _ fun y hy => mul_eq_zero_of_right _ (far y hy),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
    by_cases ne : F (dual (dual g * r j)) = 0
    · simp only [ne, mul_zero]
    obtain ⟨h1, h2⟩ := supp' _ ne
    generalize degree (dual g * r j) - degree (dual g) = t at h1 h2
    have tele := Finset.sum_range_sub (fun i : ℕ => smoothTransition (c₀ * log N + i - t - 1)) I
    rw [smoothTransition.one_of_one_le (by linarith), smoothTransition.zero_of_nonpos (by push_cast; linarith)] at tele
    rw [(Finset.sum_congr rfl fun i _ => by simp only [plateau]; push_cast; ring_nf).trans tele
      (a := ∑ i ∈ Finset.range I, plateau 1 0 1 (c₀ * log N + i - t))]
    simp
  rw [sum]
  refine (norm_sum_le_of_le _ fun (i : ℕ) hi => h _ ⟨by simp, ?_⟩ _ 1 (Facts.automorphic_dual aut)
    (pow_mul N c e ▸ dualOsc 1 F osc) _).trans ?_
  · have : (i : ℝ) < I := mod_cast Finset.mem_range.1 hi
    push_cast; linarith
  · have : (I : ℝ) ≤ N ^ (c' + 1) := by rw [pow_eq_exp two]; push_cast; linarith [add_one_le_exp ((c' + 1) * log N)]
    grw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, this, pow_add _ B]
    exact le_of_eq (by field_simp)

include zero

theorem SmallWeighted.parabolic (h₁ : SmallWeighted (n := k) b IsAutomorphic) (h₂ : SmallWeighted (n := l) b IsAutomorphic) :
    SmallWeighted (n := k + l) b (IsParabolic k) := by
  intro c hc
  obtain ⟨e, he, descent⟩ := Facts.exists_descent K k l d
  obtain ⟨e', he', cut⟩ := Facts.oscillation_smoothTransition_mul K k
  obtain ⟨C, double⟩ := exists_double_le K k l d (p := l / 2) (q := -(k / 2)) (by positivity) (neg_nonpos.2 (by positivity))
  obtain ⟨c₁, h₁, h₂⟩ := ((h₁ (c * e * e') (by positivity)).and (h₂ (c * e) (by positivity))).exists
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (3 * c₁ + 6 : ℝ)] with c₀ big α hα B c'
  obtain ⟨R, -, hR⟩ := hα.exists_eq_zero
  have test (p : ℝ) : IsTest fun s => exp (-p * s) * α s := hα.mul_left (g := fun s => exp (-p * s)) (by fun_prop)
  filter_upwards [h₁ _ (test (l / 2)) (B + C * c') c', h₂ _ (test (-(k / 2))) (B + C * c') c', eventually_gt_atTop 0]
    with m h₁ h₂ hm
  filter_upwards [h₁, h₂, eventually_pow (descent m hm) hc, eventually_pow (cut m) (Nat.mul_pos hc he), eventually_le_log R,
    eventually_le_log 1, divisible_le_atTop (eventually_ge_atTop 2)] with N h₁ h₂ descent cut bigR one two x hx F M par osc g
  have low := (mul_le_mul_of_nonneg_right big (log_natCast_nonneg N)).trans hx.1
  have p₁ : 0 ≤ c₁ * log N := by positivity
  have sub : Icc (x / 3) x ⊆ Icc (c₁ * log N) (c' * log N) := Icc_subset_Icc (by linarith) hx.2
  obtain ⟨f, g₁, g₂, f₁, f₂, eq⟩ := descent (b N) (fun t => α (x - t)) F M (fun v h => zero N v (divides_of_pow h))
    ⟨x + R, fun t ht => by rw [hR _ (le_abs.2 (.inr (by linarith)))]; rfl⟩ par osc g
  rw [← pow_mul] at f₁ f₂ cut
  rw [eq]
  refine (double (b N) α x _ f g₁ g₂ (le N) (by linarith) (fun s hs => hR s (le_abs.2 (.inr (by linarith))))
    (fun x' hx' z => h₁ x' (sub hx') _ M (fun γ y => ?_) (cut _ M _ (f₁ z).2) g₁)
    fun x' hx' y => h₂ x' (sub hx') _ M (f₂ y).1 (f₂ y).2 g₂).trans ?_
  · simp only [degree_mul, degree_rat, zero_add, (f₁ z).1 γ]
  · have := (norm_nonneg _).trans (HasOscillation.norm_le osc g)
    simp only [pow_eq_exp two, ← exp_neg, ← mul_assoc, ← exp_add]
    gcongr exp ?_ * _
    grw [hx.2]; push_cast; linarith

theorem smallWeighted_of_parabolic (hn : 0 < n) (sums : SmallSums b n)
    (par : ∀ k ∈ Finset.Ioo 0 n, SmallWeighted (n := n) b (IsParabolic k)) : SmallWeighted (n := n) b IsAutomorphic := by
  intro c hc
  obtain ⟨e, he, bound⟩ := exists_bound K n hn
  obtain ⟨C, hecke⟩ := Facts.exists_hecke K n d
  obtain ⟨c₁, sums⟩ := sums (c * e) (by positivity)
  filter_upwards [(eventually_all_finset _).2 fun k hk => par k hk (c * e) (by positivity),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (c₁ + 1 : ℝ)] with c₀ par big α hα B c'
  obtain ⟨R, -, hR⟩ := hα.exists_eq_zero
  obtain ⟨A, hA⟩ := hα.exists_abs_le
  obtain ⟨j, bound⟩ := bound B (C * (c' + 1))
  obtain ⟨m₁, sums⟩ := sums α hα (c * j)
  obtain ⟨m', par, hm'⟩ := (((eventually_all_finset _).2 fun k hk => par k hk α hα (c * j) c').and
    (eventually_ge_atTop m₁)).exists
  filter_upwards [eventually_ge_atTop (B + C * (c' + 1) + 1)] with m hm
  filter_upwards [sums, (eventually_all_finset _).2 par, eventually_pow (bound m') hc, eventually_le_log R,
    eventually_le_log A, eventually_le_log 1, divisible_le_atTop (eventually_ge_atTop 2)]
    with N sums par bound bigR bigA one (two : 2 ≤ N) x hx F M aut osc g
  have low := (mul_le_mul_of_nonneg_right big (log_natCast_nonneg N)).trans hx.1
  have p₁ : 0 ≤ c₁ * log N := by positivity
  have self := Nat.le_self_pow hc.ne' N
  have X : (c' + 1) * log N ≤ (c' + 1) * log (N ^ c : ℕ) := by gcongr
  have up := hx.2
  obtain ⟨H', h, h', adj⟩ := hecke (b N) (N ^ c) (fun t => α (x - t)) ((c' + 1) * log (N ^ c : ℕ))
    (by linarith) (le N) (fun v h => zero N v (divides_of_pow h))
    (fun t => by rw [Complex.norm_real]; exact (hA _).trans (by linarith))
    fun t ht => by rw [hR _ (le_abs.2 (.inr (by linarith)))]; rfl
  rw [← mul_assoc, ← Nat.cast_add_one, ← Nat.cast_mul, ← pow_eq_exp (two.trans self)] at h h'
  have := (norm_nonneg _).trans (HasOscillation.norm_le osc g)
  refine (bound _ H' h h' adj ?_ F M aut (Facts.oscillation_mono osc hm le_rfl) g).trans (by gcongr)
  rw [Nat.cast_pow, ← pow_mul, ← pow_mul]
  refine ⟨fun k h0 lt => par k (Finset.mem_Ioo.2 ⟨h0, lt⟩) x hx, fun β φ ⟨ψ, form, osc, large⟩ hφ g => ?_⟩
  rw [Facts.weighted_eigen hφ (fun v h => zero N v (divides_of_pow h)) hα]
  refine norm_mul_le_of_le ((sums β ⟨ψ, form, Facts.oscillation_mono osc hm' le_rfl, large⟩ x (by linarith)).trans ?_) le_rfl
  rw [pow_eq_exp two, ← exp_neg, neg_mul]
  gcongr; linarith

theorem smallWeighted (hn : 0 < n) (sums : ∀ k, 0 < k → k ≤ n → SmallSums b k) : SmallWeighted (n := n) b IsAutomorphic := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  refine smallWeighted_of_parabolic le zero hn (sums n hn le_rfl) fun k hk => ?_
  obtain ⟨h0, lt⟩ := Finset.mem_Ioo.1 hk
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le lt.le
  exact .parabolic le zero (ih k lt h0 fun i h _ => sums i h (by omega))
    (ih l (by omega) (by omega) fun i h _ => sums i h (by omega))

theorem _root_.FontaineMazurTheory.Automorphy.smallOperators_of_smallSums (hn : 0 < n) (sums : ∀ k, 0 < k → k ≤ n → SmallSums b k) :
    SmallOperators b n :=
  (smallWeighted le zero hn sums).smallOperators le

end FontaineMazurTheory.Automorphy.Spectral
