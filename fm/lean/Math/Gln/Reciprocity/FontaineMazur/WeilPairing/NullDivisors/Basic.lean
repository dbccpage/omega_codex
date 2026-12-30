import Gln.Reciprocity.FontaineMazur.WeilPairing.SmoothFunctions
import Gln.Reciprocity.FontaineMazur.WeilPairing.QuadraticForm
import Gln.Reciprocity.FontaineMazur.WeilPairing.Fold

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Weil

variable {a b c C : ℝ} {k D E N M : ℝ → ℝ} {p : ℕ}

structure IsNullDivisor (N : ℝ → ℝ) : Prop where
  smooth : IsSmooth N
  isNull : IsNull N
  nonneg : 0 ≤ N

structure IsBalancedDivisor (N : ℝ → ℝ) : Prop extends IsNullDivisor N where
  fold_eq : ∀ u, fold 2 N u = deg N / log 2

theorem fold_eq_of_sub {F : ℝ → ℝ} (hD : Regular D) (hp : 2 ≤ p)
    (h : ∀ u, D u = F u - F (u - log p)) (bot : Tendsto F atBot (𝓝 a))
    (top : Tendsto F atTop (𝓝 b)) (u : ℝ) : fold p D u = b - a := by
  have pos : 0 < log p := log_pos (by exact_mod_cast hp)
  have sum := (hD.summable_fold hp u).hasSum.nat_add_neg_add_one.tendsto_sum_nat
  have far : Tendsto (fun n : ℕ => n * log p) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const pos
  refine tendsto_nhds_unique sum (((top.comp (tendsto_atTop_add_const_left _ (u - log p) far)).sub
    (bot.comp (tendsto_atBot_add_const_left _ (u - log p)
      (tendsto_neg_atTop_atBot.comp far)))).congr fun n => ?_)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [h, Function.comp_apply]
    push_cast
    ring_nf

theorem fold_plateau {w : ℝ} (hw : 0 < w) (hp : 2 ≤ p) (a u : ℝ) :
    fold p (plateau w a (a + log p)) u = 1 := by
  refine (fold_eq_of_sub (F := fun u => smoothTransition ((u - a) / w))
    (isTest_plateau hw _ _).regular hp (fun u => ?_) ?_ ?_ u).trans (sub_zero 1)
  · simp only [plateau, sub_sub, add_comm]
  · exact tendsto_nhds_of_eventually_eq
      ((eventually_le_atBot a).mono fun _ => smoothTransition_div_of_le hw)
  · exact tendsto_nhds_of_eventually_eq
      ((eventually_ge_atTop _).mono fun _ => smoothTransition_div_of_ge hw)

theorem Regular.integrable_conv (hD : Regular D) (hk : Integrable k) (u : ℝ) :
    Integrable fun v => k v * D (u - v) :=
  have ⟨_, h⟩ := hD.exists_abs_le
  hk.mul_bdd (hD.integrable.comp_sub_left u).1 (.of_forall fun _ => h _)

theorem fold_conv (hk : Integrable k) (hD : Regular D) (hp : 2 ≤ p) (u : ℝ) :
    fold p (conv k D) u = conv k (fold p D) u := by
  obtain ⟨C, hC⟩ := hD.abs
  have int (i : ℤ) : Integrable fun v => k v * D (u - v + i * log p) := by
    simpa only [add_sub_right_comm] using hD.integrable_conv hk (u + i * log p)
  have sum : Summable fun i : ℤ => ∫ v, ‖k v * D (u - v + i * log p)‖ := by
    refine summable_of_sum_le (c := ∫ v, |k v| * (8 * C))
      (fun i => integral_nonneg fun _ => norm_nonneg _) fun s => ?_
    rw [← integral_finsetSum _ fun i _ => (int i).norm]
    refine integral_mono (integrable_finsetSum _ fun i _ => (int i).norm) (hk.abs.mul_const _)
      fun v => ?_
    simp only [norm_mul, ← Finset.mul_sum, Real.norm_eq_abs]
    gcongr
    exact ((hD.abs.summable_fold hp (u - v)).sum_le_tsum s fun _ _ => abs_nonneg (D _)).trans
      (le_of_abs_le (hC.abs_fold_le hp _))
  simp only [fold, conv, add_sub_right_comm, integral_tsum_of_summable_integral_norm int sum,
    tsum_mul_left]

theorem fold_conv_of_eq (hk : Integrable k) (hD : Regular D) (hp : 2 ≤ p)
    (h : ∀ u, fold p D u = c) (u : ℝ) : fold p (conv k D) u = deg k * c := by
  simp only [fold_conv hk hD hp, conv, h, integral_mul_const, deg]

theorem exists_le_envelope_of_le_exp (h : ∀ u, |D u| ≤ C * exp u) (zero : ∀ᶠ u in atTop, D u = 0) :
    ∃ K, ∀ u, |D u| ≤ K * envelope u := by
  obtain ⟨b, hb⟩ := eventually_atTop.1 zero
  have C0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (h 0)
  refine ⟨C * exp (3 * |b|), fun u => ?_⟩
  obtain le | le := le_total b u
  · rw [hb u le, abs_zero, envelope]
    positivity
  · rw [mul_assoc, envelope, ← exp_add]
    refine (h u).trans ?_
    gcongr
    grind

theorem IsTest.exists_abs_conv_le_exp (hk : IsTest k) (hD : ∀ u, |D u| ≤ exp u) :
    ∃ K > 0, ∀ u, |conv k D u| ≤ K * exp u := by
  have int := (hk.integrable_mul (g := fun v => exp (-v)) (by fun_prop)).abs
  refine ⟨(∫ v, |k v * exp (-v)|) + 1, by positivity, fun u => ?_⟩
  refine (norm_integral_le_of_norm_le (f := fun v => k v * D (u - v)) (int.mul_const (exp u))
    (.of_forall fun v => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_exp, mul_assoc, ← exp_add, neg_add_eq_sub]
    grw [hD]
  · rw [integral_mul_const]
    gcongr
    linarith

theorem Regular.converges_cutoff (hD : Regular D) : Converges (cutoff · D) atTop D :=
  have ⟨_, h⟩ := hD
  .of_ae (.of_forall h.cutoff) hD (.of_forall (tendsto_cutoff D))

theorem isNull_of_hat_eq_zero (hD : Regular D)
    (h : ∀ t : ℝ, riemannZeta (1 / 2 + t * Complex.I) = 0 → hat D t = 0) : IsNull D := by
  refine isNull_iff.2 ⟨hD, (Measure.ae_sum_iff'
    (isClosed_eq hD.continuous_hat continuous_const).measurableSet).2 fun t => ?_⟩
  by_cases ht : riemannZeta (1 / 2 + t * Complex.I) = 0
  · exact Measure.ae_smul_measure (by simpa using h t ht) _
  · rw [analyticOrderNatAt, analyticOrderAt_eq_zero.2 (.inr ht)]
    simp

protected theorem IsNull.conv (hD : IsNull D) (hk : IsTest k) : IsNull (conv k D) :=
  isNull_iff.2 ⟨(hk.isSmooth_conv hD.regular).regular, (isNull_iff.1 hD).2.mono fun t ht => by
    rw [hat_conv hk.regular hD.regular, ht, mul_zero]⟩

namespace IsBalanced

theorem of_fold_eq (hD : IsNull D) (cont : Continuous D) (h : ∀ u, fold 2 D u = c) : IsBalanced D :=
  ⟨hD, cont, fun u => by
    rw [h, deg_eq_of_fold_eq hD.regular le_rfl h, Nat.cast_ofNat,
      mul_div_cancel_right₀ _ (by positivity)]⟩

theorem zero : IsBalanced 0 := of_fold_eq .zero continuous_const (fold_zero 2)

theorem add (hD : IsBalanced D) (hE : IsBalanced E) : IsBalanced (D + E) :=
  ⟨hD.1.add hE.1, hD.2.add hE.2, fun u => by
    rw [fold_add hD.regular hE.regular le_rfl, hD.3, hE.3, deg_add hD.regular hE.regular, add_div]⟩

theorem smul (hD : IsBalanced D) (c : ℝ) : IsBalanced (c • D) :=
  ⟨hD.1.smul c, hD.2.const_smul c, fun u => by simp [hD.3, mul_div_assoc]⟩

theorem sub (hD : IsBalanced D) (hE : IsBalanced E) : IsBalanced (D - E) := by
  simpa [sub_eq_add_neg] using hD.add (hE.smul (-1))

theorem sum {ι : Type*} (s : Finset ι) {D : ι → ℝ → ℝ} (h : ∀ i ∈ s, IsBalanced (D i)) :
    IsBalanced (∑ i ∈ s, D i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

protected theorem translate (hD : IsBalanced D) (a : ℝ) : IsBalanced (translate a D) :=
  ⟨hD.1.translate a, hD.2.comp (continuous_sub_right a), fun u => by simp [hD.3]⟩

protected theorem conv (hD : IsBalanced D) (hk : IsTest k) : IsBalanced (conv k D) :=
  of_fold_eq (hD.1.conv hk) (hk.isSmooth_conv hD.regular).continuous
    (fold_conv_of_eq hk.integrable hD.regular le_rfl hD.3)

theorem le_deg_div (hD : IsBalanced D) (h0 : 0 ≤ D) (u : ℝ) : D u ≤ deg D / log 2 :=
  hD.3 u ▸ le_fold hD.regular h0 le_rfl u

theorem divisor (hD : IsBalanced D) (hs : IsSmooth D) (h0 : 0 ≤ D) : IsBalancedDivisor D :=
  ⟨⟨hs, hD.1, h0⟩, hD.3⟩

end IsBalanced

namespace IsNullDivisor

theorem regular (hN : IsNullDivisor N) : Regular N := hN.isNull.regular

protected theorem continuous (hN : IsNullDivisor N) : Continuous N := hN.smooth.continuous

protected theorem integrable (hN : IsNullDivisor N) : Integrable N := hN.regular.integrable

theorem zero : IsNullDivisor 0 := ⟨.zero, .zero, le_rfl⟩

theorem add (hN : IsNullDivisor N) (hM : IsNullDivisor M) : IsNullDivisor (N + M) :=
  ⟨hN.1.add hM.1, hN.2.add hM.2, add_nonneg hN.3 hM.3⟩

theorem sub (hN : IsNullDivisor N) (hM : IsNullDivisor M) (h : M ≤ N) : IsNullDivisor (N - M) :=
  ⟨hN.1.sub hM.1, hN.2.sub hM.2, sub_nonneg.2 h⟩

theorem smul (hN : IsNullDivisor N) (hc : 0 ≤ c) : IsNullDivisor (c • N) :=
  ⟨hN.1.smul c, hN.2.smul c, smul_nonneg hc hN.3⟩

theorem sum {ι : Type*} (s : Finset ι) {N : ι → ℝ → ℝ} (h : ∀ i ∈ s, IsNullDivisor (N i)) :
    IsNullDivisor (∑ i ∈ s, N i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

protected theorem translate (hN : IsNullDivisor N) (a : ℝ) : IsNullDivisor (translate a N) :=
  ⟨hN.1.translate a, hN.2.translate a, fun u => hN.3 (u - a)⟩

protected theorem reflect (hN : IsNullDivisor N) : IsNullDivisor (reflect N) :=
  ⟨hN.1.reflect, hN.2.reflect, reflect_nonneg hN.3⟩

protected theorem conv (hN : IsNullDivisor N) (hk : IsTest k) (h0 : 0 ≤ k) :
    IsNullDivisor (conv k N) :=
  ⟨hk.isSmooth_conv hN.regular, hN.2.conv hk, conv_nonneg h0 hN.3⟩

end IsNullDivisor

namespace IsBalancedDivisor

theorem isBalanced (hN : IsBalancedDivisor N) : IsBalanced N := ⟨hN.isNull, hN.continuous, hN.2⟩

theorem le_deg_div (hN : IsBalancedDivisor N) (u : ℝ) : N u ≤ deg N / log 2 :=
  hN.isBalanced.le_deg_div hN.nonneg u

theorem zero : IsBalancedDivisor 0 := ⟨.zero, IsBalanced.zero.3⟩

theorem add (hN : IsBalancedDivisor N) (hM : IsBalancedDivisor M) : IsBalancedDivisor (N + M) :=
  ⟨hN.1.add hM.1, (hN.isBalanced.add hM.isBalanced).3⟩

theorem sub (hN : IsBalancedDivisor N) (hM : IsBalancedDivisor M) (h : M ≤ N) :
    IsBalancedDivisor (N - M) :=
  ⟨hN.1.sub hM.1 h, (hN.isBalanced.sub hM.isBalanced).3⟩

theorem smul (hN : IsBalancedDivisor N) (hc : 0 ≤ c) : IsBalancedDivisor (c • N) :=
  ⟨hN.1.smul hc, (hN.isBalanced.smul c).3⟩

theorem sum {ι : Type*} (s : Finset ι) {N : ι → ℝ → ℝ} (h : ∀ i ∈ s, IsBalancedDivisor (N i)) :
    IsBalancedDivisor (∑ i ∈ s, N i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

protected theorem translate (hN : IsBalancedDivisor N) (a : ℝ) : IsBalancedDivisor (translate a N) :=
  ⟨hN.1.translate a, (hN.isBalanced.translate a).3⟩

end IsBalancedDivisor

end FontaineMazurTheory.Weil
