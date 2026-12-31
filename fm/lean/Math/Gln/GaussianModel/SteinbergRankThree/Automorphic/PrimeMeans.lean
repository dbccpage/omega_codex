import Gln.GaussianModel.SteinbergRankThree.Automorphic.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.DegreeOnePrimes
import Gln.GaussianModel.RankTwo.Lattices.PrimeSums

noncomputable section

namespace SteinbergRankThree.Analysis

open Filter Topology Finset ComplexConjugate MeasureTheory
open Automorphic (mem_primes weight_pos pnorm_pos two_le_pnorm)

variable {F V V' : Type} [Field F] [NumberField F] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']

def mertensSum (g : Place F → V) (x : ℝ) : V := ∑ v ∈ primes F x, (Real.log (pnorm v) / pnorm v) • g v

section General

variable {g h : Place F → V} {m n : V}

theorem hasMean_iff : HasMean g m ↔ Tendsto (fun x => (Real.log x)⁻¹ • mertensSum g x) atTop (𝓝 m) := .rfl

theorem mertensSum_sub (g : Place F → V) {y x : ℝ} (l : y ≤ x) :
    mertensSum g x - mertensSum g y = ∑ v ∈ primes F x with y < pnorm v, (Real.log (pnorm v) / pnorm v) • g v := by
  rw [sub_eq_iff_eq_add, mertensSum, ← sum_filter_add_sum_filter_not _ fun v : Place F => y < pnorm v]
  exact congrArg _ (sum_congr (by ext; simp only [mem_filter, mem_primes]; grind) fun _ _ => rfl)

variable (F) in
theorem mertens_first : ∃ C > 0, ∀ x ≥ 1, |∑ v ∈ primes F x, Real.log (pnorm v) / pnorm v - Real.log x| ≤ C :=
  RankTwoForms.Lattices.PrimeSums.mertens (v := id) Function.injective_id (by simp) fun _ _ => mem_primes

theorem hasMean_of_error {C : ℝ} (h : ∀ᶠ x in atTop, ‖mertensSum g x - Real.log x • m‖ ≤ C) : HasMean g m := by
  refine tendsto_sub_nhds_zero_iff.1 ((Real.tendsto_log_atTop.inv_tendsto_atTop.zero_smul_isBoundedUnder_le
    (g := fun x => mertensSum g x - Real.log x • m) ⟨C, h⟩).congr' ?_)
  filter_upwards [eventually_gt_atTop 1] with x l
  simp [smul_sub, (Real.log_pos l).ne', mertensSum]

theorem hasMean_const (m : V) : HasMean (fun _ : Place F => m) m := by
  obtain ⟨C, -, h⟩ := mertens_first F
  refine hasMean_of_error (C := C * ‖m‖) ((eventually_ge_atTop 1).mono fun x l => ?_)
  grw [mertensSum, ← sum_smul, ← sub_smul, norm_smul, Real.norm_eq_abs, h x l]

theorem hasMean_of_summable (s : Summable fun v => Real.log (pnorm v) / pnorm v * ‖g v‖) : HasMean g 0 :=
  hasMean_of_error (.of_forall fun x => le_trans (by
    rw [smul_zero, sub_zero]
    exact norm_sum_le_of_le _ fun v _ => (norm_smul_of_nonneg (weight_pos v).le _).le) (s.sum_le_tsum (primes F x) fun _ _ => by positivity))

variable (F) in
theorem summable_weight_higher : Summable fun v : Place F => if (pnorm v).Prime then 0 else Real.log (pnorm v) / pnorm v := by
  obtain ⟨C, -, a⟩ := mertens_first F
  obtain ⟨D, -, b⟩ := RankTwoForms.Lattices.PrimeSums.mertens (v := Subtype.val (p := fun v : Place F => (pnorm v).Prime)) Subtype.val_injective
    (Set.finite_empty.subset fun v h => h.2 ⟨⟨v, h.1⟩, rfl⟩) (S := fun x => (primes F x).subtype _) fun _ _ => mem_subtype.trans mem_primes
  refine summable_of_sum_le (c := C + D) (fun _ => by dsimp; positivity) fun P => ?_
  obtain ⟨x, l, k⟩ := ((eventually_ge_atTop 1).and (P.eventually_all.2 fun v _ => eventually_ge_atTop (pnorm v : ℝ))).exists
  have b := (abs_le.1 (b x l)).1
  erw [sum_subtype_eq_sum_filter fun v : Place F => Real.log (pnorm v) / pnorm v] at b
  grw [sum_le_sum_of_subset_of_nonneg (t := primes F x) (fun v m => mem_primes.2 (k v m)) fun _ _ _ => by positivity, sum_ite, sum_const_zero]
  linarith [(abs_le.1 (a x l)).2, sum_filter_add_sum_filter_not (primes F x) (fun v => (pnorm v).Prime) fun v => Real.log (pnorm v) / pnorm v]

namespace HasMean

theorem unique (a : HasMean g m) (b : HasMean g n) : m = n := tendsto_nhds_unique a b

theorem of_eq (a : HasMean g m) (e : ∀ v, g v = h v) (k : m = n) : HasMean h n := k ▸ funext e ▸ a

theorem add (a : HasMean g m) (b : HasMean h n) : HasMean (fun v => g v + h v) (m + n) := by
  simpa only [HasMean, smul_add, sum_add_distrib] using Tendsto.add a b

theorem map (a : HasMean g m) (L : V →L[ℝ] V') : HasMean (fun v => L (g v)) (L m) :=
  ((L.continuous.tendsto m).comp a).congr fun _ => by simp

theorem neg (a : HasMean g m) : HasMean (fun v => -g v) (-m) := by simpa using a.map (-ContinuousLinearMap.id ℝ V)

theorem sub (a : HasMean g m) (b : HasMean h n) : HasMean (fun v => g v - h v) (m - n) := by simpa only [sub_eq_add_neg] using a.add b.neg

theorem sum {ι : Type} (s : Finset ι) {g : ι → Place F → V} {m : ι → V} (a : ∀ i ∈ s, HasMean (g i) (m i)) :
    HasMean (fun v => ∑ i ∈ s, g i v) (∑ i ∈ s, m i) :=
  (tendsto_finsetSum s a).congr fun _ => by simp only [smul_sum]; exact sum_comm

theorem const_mul {𝕜 : Type} [NormedRing 𝕜] [NormedAlgebra ℝ 𝕜] {g : Place F → 𝕜} {m} (a : HasMean g m) (c : 𝕜) :
    HasMean (fun v => c * g v) (c * m) := a.map (.mul ℝ 𝕜 c)

theorem re {g : Place F → ℂ} {m} (a : HasMean g m) : HasMean (fun v => (g v).re) m.re := a.map Complex.reCLM

theorem star {g : Place F → ℂ} {m} (a : HasMean g m) : HasMean (fun v => conj (g v)) (conj m) := a.map Complex.conjCLE.toContinuousLinearMap

theorem ofReal {g : Place F → ℝ} {m} (a : HasMean g m) : HasMean (fun v => (g v : ℂ)) m := a.map Complex.ofRealCLM

theorem congr (a : HasMean g m) (e : ∀ᶠ v in cofinite, g v = h v) : HasMean h m :=
  (a.add (hasMean_of_summable (g := h - g) (summable_zero.congr_cofinite (e.mono fun v e => by simp [e])))).of_eq (by simp) (by simp)

theorem le {g h : Place F → ℝ} {m n} (a : HasMean g m) (b : HasMean h n) (l : ∀ᶠ v in cofinite, g v ≤ h v) : m ≤ n := by
  refine le_of_tendsto_of_tendsto a (b.congr (l.mono fun v l => (max_eq_right l).symm)) ((eventually_ge_atTop 1).mono fun x l => ?_)
  have := Real.log_nonneg l
  dsimp only; gcongr; exact le_max_left ..

end HasMean

theorem hasMean_of_approx (a : ∀ ε > (0 : ℝ), ∃ (h : Place F → V) (n : V) (e : Place F → ℝ) (r : ℝ), HasMean h n ∧ HasMean e r ∧
    ‖n - m‖ ≤ ε ∧ r ≤ ε ∧ ∀ᶠ v in cofinite, ‖g v - h v‖ ≤ e v) : HasMean g m := by
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨h, n, e, r, a, b, c, d, l⟩ := a (ε / 4) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 a (ε / 4) (by positivity), eventually_ge_atTop 1,
    Tendsto.eventually_lt_const (u := ε / 2) (by linarith) (b.congr (l.mono fun v l => (max_eq_right l).symm))] with x a o b
  have := Real.log_nonneg o
  refine (dist_triangle4 _ ((Real.log x)⁻¹ • mertensSum h x) n _).trans_lt ((add_lt_add_of_lt_of_le (add_lt_add (lt_of_le_of_lt ?_ b) a)
    ((dist_eq_norm ..).trans_le c)).trans_eq (by ring))
  rw [dist_eq_norm, ← smul_sub, norm_smul_of_nonneg (by positivity), mertensSum, ← sum_sub_distrib, smul_eq_mul]
  gcongr
  exact norm_sum_le_of_le _ fun v _ => by grw [← smul_sub, norm_smul_of_nonneg (by positivity), smul_eq_mul, ← le_max_left]

theorem hasMean_zero_of_le (a : ∀ ε > (0 : ℝ), ∃ (e : Place F → ℝ) (r : ℝ), HasMean e r ∧ r ≤ ε ∧ ∀ᶠ v in cofinite, ‖g v‖ ≤ e v) : HasMean g 0 :=
  hasMean_of_approx fun ε p => let ⟨e, r, a, b, c⟩ := a ε p; ⟨_, _, e, r, hasMean_const 0, a, by simp [p.le], b, by simpa using c⟩

theorem HasMean.of_norm_le {e : Place F → ℝ} (a : HasMean e 0) (l : ∀ᶠ v in cofinite, ‖g v‖ ≤ e v) : HasMean g 0 :=
  hasMean_zero_of_le fun _ p => ⟨e, 0, a, p.le, l⟩

theorem hasMean_of_tendsto {C : ℝ} (b : ∀ v, ‖g v‖ ≤ C) (t : Tendsto g (Automorphic.degOne F) (𝓝 m)) : HasMean g m := by
  have z : HasMean (fun v : Place F => if (pnorm v).Prime then (0 : ℝ) else 1) 0 :=
    hasMean_of_summable ((summable_weight_higher F).congr fun v => by split_ifs <;> simp)
  refine hasMean_of_approx fun ε p => ⟨_, _, _, _, hasMean_const m, (z.const_mul (C + ‖m‖)).add (hasMean_const ε), by simp [p.le], by simp, ?_⟩
  filter_upwards [Automorphic.eventually_degOne.1 (Metric.tendsto_nhds.1 t ε p)] with v l
  split_ifs with k
  · simpa [dist_eq_norm] using (l k).le
  linarith [norm_sub_le (g v) m, b v]

theorem hasMean_indicator_zero {T : Set (Place F)} (h : ∀ᶠ v : Place F in cofinite, (pnorm v).Prime → v ∉ T) : HasMean (T.indicator 1) (0 : ℝ) :=
  hasMean_of_tendsto (C := 1) (fun v => (norm_indicator_le_norm_self ..).trans (by simp))
    (tendsto_nhds_of_eventually_eq ((Automorphic.eventually_degOne.2 h).mono fun v h => by simp [h]))

theorem HasMean.tendsto_rpow (a : HasMean g m) {b : ℝ} (p : 0 ≤ b) : Tendsto (fun Q => (Real.log Q)⁻¹ • mertensSum g (Q ^ b)) atTop (𝓝 (b • m)) := by
  rcases p.eq_or_lt with rfl | p
  · have : primes F 1 = ∅ := eq_empty_of_forall_notMem fun v m => by linarith [mem_primes.1 m, two_le_pnorm v]
    simp [mertensSum, this]
  refine (((hasMean_iff.1 a).comp (tendsto_rpow_atTop p)).const_smul b).congr' ((eventually_gt_atTop 0).mono fun Q l => ?_)
  simp only [Function.comp, smul_smul, Real.log_rpow l]; congr 1; field_simp

end General

namespace HasMean

variable {g : Place F → ℝ} {m a b : ℝ} (h : HasMean g m) (pos : ∀ v, 0 ≤ g v)
include h pos

theorem tendsto_integral [CompleteSpace V] {φ : ℝ → V} (p : 0 ≤ a) (l : a ≤ b) (c : ContinuousOn φ (Set.Icc a b)) :
    Tendsto (fun Q : ℝ => (Real.log Q)⁻¹ • ∑ v ∈ primes F (Q ^ b) with Q ^ a < pnorm v,
      (Real.log (pnorm v) / pnorm v * g v) • φ (Real.log (pnorm v) / Real.log Q)) atTop (𝓝 (m • ∫ x in a..b, φ x)) := by
  let A (x Q : ℝ) := (Real.log Q)⁻¹ • mertensSum (fun v => g v • φ (Real.log (pnorm v) / Real.log Q)) (Q ^ x)
  suffices Tendsto (fun Q => A b Q - A a Q) atTop (𝓝 (m • ∫ x in a..b, φ x)) from this.congr' <| (eventually_ge_atTop 1).mono fun Q o => by
    simp only [A, ← smul_sub, mertensSum_sub _ (Real.rpow_le_rpow_of_exponent_le o l), smul_smul]
  have m0 : 0 ≤ m := (hasMean_const 0).le h (.of_forall pos)
  have int {x y} (u : a ≤ x) (v : x ≤ y) (w : y ≤ b) : IntervalIntegrable φ volume x y := (c.mono (Set.Icc_subset_Icc u w)).intervalIntegrable_of_Icc v
  refine Metric.tendsto_nhds.2 fun η η0 => ?_
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt η0 ((2 * m + 1) * (b - a))
  obtain ⟨δ, δ0, near⟩ := Metric.uniformContinuousOn_iff_le.1 (isCompact_Icc.uniformContinuousOn_of_continuous c) ε ε0
  let P (x y : ℝ) := ∀ᶠ Q in atTop, ‖A y Q - A x Q - m • ∫ t in x..y, φ t‖ ≤ (2 * m + 1) * (y - x) * ε
  have step {x y} (u : a ≤ x) (v : x ≤ y) (w : y ≤ b) (d : y ≤ x + δ) : P x y := by
    rcases v.eq_or_lt with rfl | lt
    · exact .of_forall fun Q => by rw [sub_self, intervalIntegral.integral_same]; simp
    have near {t} (i : x ≤ t) (j : t ≤ y) : ‖φ t - φ x‖ ≤ ε :=
      dist_eq_norm (φ t) _ ▸ near t ⟨u.trans i, j.trans w⟩ x ⟨u, v.trans w⟩ (abs_le.2 ⟨by linarith, by linarith⟩)
    have t := (h.tendsto_rpow (p.trans (u.trans v))).sub (h.tendsto_rpow (p.trans u))
    have e : ‖(y • m - x • m) • φ x - m • ∫ t in x..y, φ t‖ ≤ m * (ε * |y - x|) := by
      grw [← intervalIntegral.norm_integral_le_of_norm_le_const (f := (φ · - φ x)) fun t i => near (Set.uIoc_of_le v ▸ i).1.le (Set.uIoc_of_le v ▸ i).2,
        ← norm_smul_of_nonneg m0, intervalIntegral.integral_sub (int u v w) (by simp), intervalIntegral.integral_const, norm_sub_rev]
      refine le_of_eq (congrArg norm ?_); simp only [smul_eq_mul]; module
    rw [abs_of_nonneg (by linarith)] at e
    filter_upwards [eventually_gt_atTop 1, ((t.mul_const ε).add ((t.smul_const (φ x)).sub_const (m • ∫ t in x..y, φ t)).norm).eventually_le_const
      (u := (2 * m + 1) * (y - x) * ε) (by grw [e]; simp only [smul_eq_mul]; nlinarith)] with Q o k
    have L := Real.log_pos o
    refine le_trans ?_ k
    grw [norm_sub_le_norm_sub_add_norm_sub (A y Q - A x Q) (((Real.log Q)⁻¹ • mertensSum g (Q ^ y) - (Real.log Q)⁻¹ • mertensSum g (Q ^ x)) • φ x), add_le_add_iff_right]
    simp only [A, ← smul_sub, mertensSum_sub _ (Real.rpow_le_rpow_of_exponent_le o.le v), smul_assoc, sum_smul, ← sum_sub_distrib]
    rw [norm_smul_of_nonneg (by positivity), smul_eq_mul, mul_assoc, sum_mul]
    gcongr
    refine norm_sum_le_of_le _ fun v i => ?_
    rw [mem_filter, mem_primes, Real.le_rpow_iff_log_le (pnorm_pos v) (by positivity), Real.rpow_lt_iff_lt_log (by positivity) (pnorm_pos v)] at i
    have := pos v
    grw [smul_smul, norm_smul_of_nonneg (by positivity), near ((le_div_iff₀ L).2 i.2.le) ((div_le_iff₀ L).2 i.1), smul_eq_mul]
  have all (n : ℕ) : ∀ y, a ≤ y → y ≤ b → y ≤ a + n * δ → P a y := by
    induction n with
    | zero => exact fun y u v w => step le_rfl u v (by simp at w; linarith)
    | succ n ih =>
      intro y u v w
      obtain ⟨x, i, j, k, d⟩ : ∃ x, a ≤ x ∧ x ≤ y ∧ x ≤ a + n * δ ∧ y ≤ x + δ :=
        ⟨min y (a + n * δ), le_min u (by simp; positivity), by simp, by simp, by push_cast at w; rw [← min_add_add_right]; exact le_min (by linarith) (by linarith)⟩
      filter_upwards [ih x i (j.trans v) k, step i j v d] with Q r s
      rw [← intervalIntegral.integral_add_adjacent_intervals (int le_rfl i (j.trans v)) (int i j v)]
      rw [← sub_add_sub_cancel' (A x Q) (A a Q) (A y Q), smul_add, add_sub_add_comm]
      exact (norm_add_le_of_le r s).trans_eq (by ring)
  obtain ⟨n, k⟩ := Archimedean.arch (b - a) δ0
  exact (all n b l le_rfl (by simp at k; linarith)).mono fun Q k => (dist_eq_norm ..).trans_lt (k.trans_lt small)

theorem tendsto_integral₀ [CompleteSpace V] {φ : ℝ → V} (l : 0 ≤ b) (c : ContinuousOn φ (Set.Icc 0 b)) :
    Tendsto (fun Q : ℝ => (Real.log Q)⁻¹ • ∑ v ∈ primes F (Q ^ b),
      (Real.log (pnorm v) / pnorm v * g v) • φ (Real.log (pnorm v) / Real.log Q)) atTop (𝓝 (m • ∫ x in 0..b, φ x)) :=
  (h.tendsto_integral pos le_rfl l c).congr fun Q => by rw [filter_true_of_mem fun v _ => (Real.rpow_zero Q).trans_lt (one_lt_two.trans_le (two_le_pnorm v))]

theorem tendsto_div [CompleteSpace V] {φ : ℝ → V} (p : 0 < a) (l : a ≤ b) (c : ContinuousOn φ (Set.Icc a b)) :
    Tendsto (fun Q : ℝ => ∑ v ∈ primes F (Q ^ b) with Q ^ a < pnorm v, (g v / pnorm v) • φ (Real.log (pnorm v) / Real.log Q)) atTop
      (𝓝 (m • ∫ x in a..b, x⁻¹ • φ x)) := by
  refine (h.tendsto_integral pos p.le l ((continuousOn_id.inv₀ fun x i => (p.trans_le i.1).ne').smul c)).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with Q o
  refine smul_sum.trans (sum_congr rfl fun v _ => ?_)
  have := Real.log_pos o; have := Real.log_pos (one_lt_two.trans_le (two_le_pnorm v))
  simp only [Pi.smul_apply', Pi.inv_apply, id, smul_smul]; congr 1; field_simp

theorem sum_le : ∃ C > 0, ∀ x ≥ 1, mertensSum g x ≤ C * Real.log x := by
  obtain ⟨y, k⟩ := eventually_atTop.1 (((hasMean_iff.1 h).eventually_le_const (lt_add_one m)).and (eventually_gt_atTop 1))
  have nn x : 0 ≤ mertensSum g x := sum_nonneg fun v _ => mul_nonneg (weight_pos v).le (pos v)
  have := nn y
  refine ⟨max (m + 1) (mertensSum g y / Real.log 2 + 1), by positivity, fun x o => ?_⟩
  have := Real.log_nonneg o
  rcases le_total y x with l | l
  · grw [← le_max_left, mul_comm]; exact (inv_mul_le_iff₀ (Real.log_pos (k x l).2)).1 (k x l).1
  rcases lt_or_ge x 2 with t | t
  · rw [mertensSum, sum_eq_zero fun v i => by linarith [mem_primes.1 i, two_le_pnorm v]]; positivity
  calc _ ≤ mertensSum g y := sub_nonneg.1 (mertensSum_sub g l ▸ sum_nonneg fun v _ => mul_nonneg (weight_pos v).le (pos v))
    _ = mertensSum g y / Real.log 2 * Real.log 2 := by field_simp
    _ ≤ _ := by gcongr; simp

end HasMean

theorem sum_div_pnorm_near {g : Place F → ℝ} {m a b ε C : ℝ} (p : 0 < a) (l : a ≤ b)
    (h : ∀ u ∈ Set.Icc a b, |mertensSum g (Real.exp u) - m * u| ≤ ε * u + C) :
    |∑ v ∈ primes F (Real.exp b) with Real.exp a < pnorm v, g v / pnorm v - m * Real.log (b / a)| ≤ ε * (2 + Real.log (b / a)) + 2 * C / a := by
  have q := p.trans_le l
  have ne {c} (i : a ≤ c) (j : c ≤ b) : ∀ u ∈ Set.uIcc c b, u ≠ 0 := by rw [Set.uIcc_of_le j]; grind
  have int {c} (i : a ≤ c) (j : c ≤ b) (r s : ℝ) : IntervalIntegrable (fun u => (r * u + s) / u ^ 2) volume c b :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun u k => pow_ne_zero _ (ne i j u k)).intervalIntegrable
  have val {c} (i : a ≤ c) (j : c ≤ b) (r s : ℝ) : ∫ u in c..b, (r * u + s) / u ^ 2 = r * Real.log b - s * b⁻¹ - (r * Real.log c - s * c⁻¹) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => r * Real.log u - s * u⁻¹) (fun u k => have z := ne i j u k
      (((Real.hasDerivAt_log z).const_mul r).sub ((hasDerivAt_inv z).const_mul s)).congr_deriv (by field_simp; ring)) (int i j r s)
  let f (v : Place F) := (Set.Ici (Real.log (pnorm v))).indicator fun u => (0 * u + Real.log (pnorm v) / pnorm v * g v) / u ^ 2
  have fi v : IntervalIntegrable (f v) volume a b := ⟨(int le_rfl l _ _).1.indicator measurableSet_Ici, (int le_rfl l _ _).2.indicator measurableSet_Ici⟩
  have cut {u} (i : u ≤ b) : mertensSum g (Real.exp u) =
      ∑ v ∈ primes F (Real.exp b), if Real.log (pnorm v) ≤ u then Real.log (pnorm v) / pnorm v * g v else 0 := by
    rw [← sum_filter]
    exact sum_congr (by ext v; simp only [mem_filter, mem_primes, ← Real.log_le_iff_le_exp (pnorm_pos v)]; grind) fun _ _ => rfl
  have abel : ∑ v ∈ primes F (Real.exp b) with Real.exp a < pnorm v, g v / pnorm v =
      mertensSum g (Real.exp b) / b - mertensSum g (Real.exp a) / a + ∫ u in a..b, ∑ v ∈ primes F (Real.exp b), f v u := by
    rw [intervalIntegral.integral_finsetSum fun v _ => fi v, cut l, cut le_rfl, sum_div, sum_div, ← sum_sub_distrib, ← sum_add_distrib, sum_filter]
    refine sum_congr rfl fun v i => ?_
    rw [mem_primes, ← Real.log_le_iff_le_exp (pnorm_pos v)] at i
    have := Real.log_pos (one_lt_two.trans_le (two_le_pnorm v))
    rw [intervalIntegral.integral_of_le l, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_comm, Set.Ioc_inter_Ioi, ← intervalIntegral.integral_of_le (max_le l i), val (le_max_left ..) (max_le l i), ite_eq_left i]
    simp only [← Real.lt_log_iff_exp_lt (pnorm_pos v)]
    rcases le_or_gt (Real.log (pnorm v)) a with k | k
    · rw [ite_eq_right k.not_gt, ite_eq_left k, max_eq_left k]; ring
    rw [ite_eq_left k, ite_eq_right k.not_ge, max_eq_right k.le]; field_simp; ring
  have bound := intervalIntegral.norm_integral_le_of_norm_le (f := fun u => ∑ v ∈ primes F (Real.exp b), f v u - (m * u + 0) / u ^ 2) l
    (.of_forall fun u i => by
      grw [← h u ⟨i.1.le, i.2⟩, cut i.2, ← abs_sq u, ← abs_div, sub_div, sum_div]
      simp [f, Set.indicator, ite_div]) (int le_rfl l ε C)
  rw [intervalIntegral.integral_sub (by simpa only [sum_fn] using IntervalIntegrable.sum _ fun v _ => fi v) (int le_rfl l _ _), val le_rfl l, val le_rfl l] at bound
  have edge u (i : u ∈ Set.Icc a b) : |mertensSum g (Real.exp u) / u - m| ≤ ε + C * u⁻¹ := by
    have := p.trans_le i.1
    grw [div_sub' this.ne', abs_div, abs_of_pos this, mul_comm u, h u i]; exact le_of_eq (by field_simp)
  obtain ⟨_, _⟩ := abs_le.1 (edge a ⟨le_rfl, l⟩); obtain ⟨_, _⟩ := abs_le.1 (edge b ⟨l, le_rfl⟩); obtain ⟨_, _⟩ := abs_le.1 bound
  rw [abel, Real.log_div q.ne' p.ne', abs_le, div_eq_mul_inv (2 * C)]
  constructor <;> linarith

theorem HasMean.sum_div_le {g : Place F → ℝ} {m} (h : HasMean g m) (pos : ∀ v, 0 ≤ g v) : ∃ C > 0, ∀ y x : ℝ, 1 < y → y ≤ x →
    ∑ v ∈ primes F x with y < pnorm v, g v / pnorm v ≤ C * (2 + Real.log (Real.log x / Real.log y)) := by
  obtain ⟨C, p, k⟩ := h.sum_le pos
  refine ⟨C, p, fun y x o l => ?_⟩
  have := sum_div_pnorm_near (g := g) (m := 0) (ε := C) (C := 0) (Real.log_pos o) (Real.log_le_log (by positivity) l) fun u i => by
    rw [zero_mul, sub_zero, abs_of_nonneg (a := mertensSum ..) (sum_nonneg fun v _ => mul_nonneg (weight_pos v).le (pos v))]
    simpa using k _ (Real.one_le_exp ((Real.log_pos o).le.trans i.1))
  rw [Real.exp_log (by linarith), Real.exp_log (by linarith)] at this
  simpa using le_of_abs_le this

theorem sum_div_pnorm_loglog {g : Place F → ℝ} {m ε C : ℝ} (h : ∀ᶠ x in atTop, |mertensSum g x - m * Real.log x| ≤ ε * Real.log x + C) :
    ∃ D, ∀ᶠ x in atTop, |∑ v ∈ primes F x, g v / pnorm v - m * Real.log (Real.log x)| ≤ ε * Real.log (Real.log x) + D := by
  obtain ⟨a, p, k⟩ := (atTop_basis' 1).eventually_iff.1 (Real.tendsto_exp_atTop.eventually h)
  have p : 0 < a := by positivity
  refine ⟨ε * (2 - Real.log a) + 2 * C / a + |∑ v ∈ primes F (Real.exp a), g v / pnorm v - m * Real.log a|, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp a)] with x l
  have x0 := (Real.exp_pos a).trans_le l
  have le := (Real.le_log_iff_exp_le x0).2 l
  have := sum_div_pnorm_near (g := g) (m := m) (ε := ε) (C := C) p le fun u i => by simpa using k i.1
  rw [Real.exp_log x0, Real.log_div (by linarith) p.ne'] at this
  rw [← sum_filter_add_sum_filter_not (primes F x) fun v => Real.exp a < pnorm v,
    show {v ∈ primes F x | ¬Real.exp a < pnorm v} = primes F (Real.exp a) by ext; simp only [mem_filter, mem_primes]; grind]
  grind

variable (F) in
theorem mertens_second : ∃ C, ∀ᶠ x in atTop, |∑ v ∈ primes F x, (pnorm v : ℝ)⁻¹ - Real.log (Real.log x)| ≤ C := by
  obtain ⟨C, -, h⟩ := mertens_first F
  simpa using sum_div_pnorm_loglog (g := fun _ : Place F => 1) (m := 1) (ε := 0) (C := C)
    ((eventually_ge_atTop 1).mono fun x l => by simpa [mertensSum] using h x l)

theorem HasMean.loglog {g : Place F → ℝ} {m ε : ℝ} (h : HasMean g m) (p : 0 < ε) :
    ∀ᶠ x in atTop, |∑ v ∈ primes F x, g v / pnorm v - m * Real.log (Real.log x)| ≤ ε * Real.log (Real.log x) := by
  obtain ⟨D, k⟩ := sum_div_pnorm_loglog (g := g) (m := m) (ε := ε / 2) (C := 0) <| by
    filter_upwards [Metric.tendsto_nhds.1 (hasMean_iff.1 h) _ (half_pos p), eventually_gt_atTop 1] with x k o
    have := Real.log_pos o
    rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div, div_sub' this.ne', abs_div, abs_of_pos this, div_lt_iff₀ this, mul_comm] at k
    linarith
  filter_upwards [k, ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop (half_pos p)).eventually_ge_atTop D] with x k l
  dsimp at l; linarith

end SteinbergRankThree.Analysis
