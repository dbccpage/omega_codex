import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ErrorEulerProduct.LFunctionProperties
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.IntervalsDualSums

noncomputable section
namespace AutomorphicGLn.Converse.Error
open AutomorphicGLn.Statement Filter MeasureTheory Real Finset

variable {k ι : Type} [Field k] [NumberField k] {η : ℝ}

theorem partial_summation (hη : 0 < η) {T : Finset (Power k)} {G : Finset ι} {w : ι → ℝ} {b : ι → Power k → ℂ} {C : ℝ}
    (h : ∀ T' ⊆ T, ∑ σ ∈ G, w σ * ‖∑ n ∈ T', b σ n‖ ≤ C) : ∃ Z : ι → ℝ, 0 ≤ Z ∧ ∑ σ ∈ G, w σ * Z σ ≤ C / η ∧
      ∀ σ (s : ℂ), η ≤ s.re → ‖∑ n ∈ T, b σ n * Complex.exp (-s * deg n)‖ ≤ Z σ * ‖s‖ := by
  obtain ⟨f, hf⟩ : ∃ f : ι → ℂ → ℝ → ℂ, ∀ σ s x, f σ s x = (∑ n ∈ T with deg n < x, b σ n) * Complex.exp (-s * x) :=
    ⟨_, fun _ _ _ => rfl⟩
  have int (σ) {s : ℂ} (hs : 0 < s.re) :
      IntegrableOn (f σ s) (Set.Ioi 0) ∧ ∫ x in Set.Ioi 0, f σ s x = (∑ n ∈ T, b σ n * Complex.exp (-s * deg n)) / s := by
    have neg : (-s).re < 0 := by simpa
    have i (n) (_ : n ∈ T) :=
      ((integrableOn_exp_mul_complex_Ioi neg 0).const_mul (b σ n)).indicator (measurableSet_Ioi (a := deg n))
    rw [show f σ s = fun x => ∑ n ∈ T, (Set.Ioi (deg n)).indicator (fun x : ℝ => b σ n * Complex.exp (-s * x)) x by
      ext x; simp [hf, sum_filter, sum_mul, Set.indicator_apply]]
    refine ⟨integrable_finsetSum _ i, ?_⟩
    rw [integral_finsetSum _ i, sum_div]
    refine sum_congr rfl fun n _ => ?_
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right (deg_pos n).le, integral_const_mul,
      integral_exp_mul_complex_Ioi neg, neg_div_neg_eq, mul_div_assoc]
  have i (σ) := (int σ (s := η) hη).1.norm
  have nm (σ s x) : ‖f σ s x‖ = ‖∑ n ∈ T with deg n < x, b σ n‖ * exp (-s.re * x) := by simp [hf, Complex.norm_exp]
  refine ⟨fun σ => ∫ x in Set.Ioi 0, ‖f σ η x‖, fun _ => integral_nonneg fun _ => norm_nonneg _, ?_, fun σ s hs => ?_⟩
  · simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun σ _ => (i σ).const_mul _]
    refine (integral_mono (integrable_finsetSum _ fun σ _ => (i σ).const_mul _)
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hη) 0).const_mul C) fun x => ?_).trans_eq ?_
    · simp only [nm, ← mul_assoc, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (h _ (filter_subset _ _)) (exp_pos _).le
    · rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hη)]; simp [div_eq_mul_inv]
  · have pos := hη.trans_le hs
    rw [← div_le_iff₀ (pos.trans_le (Complex.re_le_norm s)), ← norm_div, ← (int σ pos).2]
    refine norm_integral_le_of_norm_le (i σ) (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) => ?_)
    rw [nm, nm, Complex.ofReal_re]; gcongr

theorem summable_exp_nat {a : ℝ} (ha : 0 < a) : Summable fun i : ℕ => exp (-a * i) := by
  simpa only [mul_comm] using summable_exp_nat_mul_iff.2 (neg_lt_zero.2 ha)

variable (k) in
theorem summable_outside (hη : 0 < η) {j : ℕ} (hj : 4 ≤ η * j) (ex : Finset ℕ) :
    Summable fun n : Power k => if below n.1 ∉ ex ∧ n.2 ≤ j then 0 else exp (-η * deg n) := by
  have a : Summable fun v : Place k => if below v ∈ ex then 1 else (ResidueFieldSize v : ℝ) ^ (-2 : ℝ) :=
    (Weights.Field.summable_Nm_rpow_neg k one_lt_two).congr_cofinite
      (((Nat.cofinite_eq_atTop ▸ Weights.Field.tendsto_below).eventually ex.eventually_cofinite_notMem).mono
        fun v (hv : below v ∉ ex) => by simp [hv])
  have b := (summable_exp_nat (mul_pos (half_pos hη) (log_pos one_lt_two))).comp_injective PNat.coe_injective
  refine (a.mul_of_nonneg b (fun _ => by dsimp only [Pi.zero_apply]; positivity) fun _ => (exp_pos _).le).of_nonneg_of_le
    (fun _ => by positivity) fun n => ?_
  have l : log 2 ≤ log (ResidueFieldSize n.1) := log_le_log two_pos (mod_cast two_le_placeNorm₃ _)
  have l₀ := (log_pos one_lt_two).le.trans l
  have x := mul_le_mul_of_nonneg_left l (show 0 ≤ η * (n.2 : ℕ) by positivity)
  rw [deg_eq, Function.comp_apply]
  by_cases p : below n.1 ∈ ex
  · simp only [p, not_true, false_and, ↓reduceIte, one_mul, exp_le_exp]
    linarith [show 0 ≤ η * (n.2 : ℕ) * log (ResidueFieldSize n.1) by positivity]
  simp only [p, not_false_eq_true, true_and, ↓reduceIte]
  split_ifs with q
  · positivity
  rw [rpow_def_of_pos (placeNorm_pos₈ _), ← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right (hj.trans (show η * j ≤ η * (n.2 : ℕ) by gcongr; omega)) l₀]

structure ObeysLargeSieve (η : ℝ) (K : ℕ) (ex : Finset ℕ) (E : Power k → ℂ) (c C X : ℝ) (G : Finset ι) (w : ι → ℝ)
    (v b : ι → Power k → ℂ) : Prop where
  nonneg (σ) : 0 ≤ w σ
  total : ∑ σ ∈ G, w σ ≤ 1
  bound : ∀ σ ∈ G, ∀ n, ‖b σ n‖ ≤ c * exp ((1 / 2 - 3 * η) * deg n)
  eq : ∀ σ ∈ G, ∀ n, below n.1 ∉ ex → b σ n = E n * v σ n
  sieve (i : ℕ) (x : ℝ) : x = i / (4 * K) → x ≤ X → ∀ u : Power k → ℂ,
    ∑ σ ∈ G, w σ * ‖∑ n ∈ bin k K ex x, u n * v σ n‖ ≤ C * exp (η * x) * √(∑ n ∈ bin k K ex x, ‖u n‖ ^ 2)

variable {K : ℕ} {ex : Finset ℕ} {E : Power k → ℂ} {c C X : ℝ} {G : Finset ι} {w : ι → ℝ} {v b : ι → Power k → ℂ}

theorem ObeysLargeSieve.one_bin (h : ObeysLargeSieve η K ex E c C X G w v b) (hη : 0 < η) {S : ℝ}
    (hE : HasSum (fun n => ‖E n‖ ^ 2 * exp ((8 * η - 1) * deg n)) S) {i : ℕ} {x : ℝ} (hx : x = i / (4 * K))
    {T : Finset (Power k)} (sub : T ⊆ bin k K ex x) (hT : T ⊆ upTo k X) :
    ∑ σ ∈ G, w σ * ‖∑ n ∈ T, term (b σ) (1 / 2 - 2 * η : ℝ) n‖ ≤ |C| * √S * exp (-η * x) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨m, hm⟩
  · simp only [sum_empty, norm_zero, mul_zero, sum_const_zero]; positivity
  refine le_trans (le_of_eq (sum_congr rfl fun σ hσ => ?_)) ((h.sieve i x hx ((mem_bin.1 (sub hm)).1.1.trans (mem_upTo.1 (hT hm)))
    fun n => if n ∈ T then term E (1 / 2 - 2 * η : ℝ) n else 0).trans ?_)
  · simp only [ite_mul, zero_mul, sum_ite_mem, inter_eq_right.2 sub]
    congr 2
    exact sum_congr rfl fun n hn => by rw [term, term, h.eq σ hσ n (mem_bin.1 (sub hn)).2.1]; ring
  calc _ ≤ |C| * exp (η * x) * √(exp (-2 * η * x) ^ 2 * S) := by
        refine mul_le_mul (by gcongr; exact le_abs_self C) (sqrt_le_sqrt ?_) (sqrt_nonneg _) (by positivity)
        refine le_trans (sum_le_sum fun n hn => ?_) (sum_le_hasSum (bin k K ex x) (fun _ _ => by positivity) (hE.mul_left _))
        split_ifs
        · grw [norm_term_le, mul_pow, mul_left_comm, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, Complex.ofReal_re]
          gcongr; push_cast; nlinarith [(mem_bin.1 hn).1.1]
        · rw [norm_zero, zero_pow two_ne_zero]; positivity
    _ = _ := by
        rw [sqrt_mul (sq_nonneg _), sqrt_sq (exp_pos _).le, show -η * x = η * x + -2 * η * x by ring, exp_add]; ring

variable (hη : 0 < η) (hK : 0 < K) (hj : 4 ≤ η * j₀ K) (hE : Summable fun n => ‖E n‖ ^ 2 * exp ((8 * η - 1) * deg n))
include hη hK hj hE

variable (ι ex c C)

theorem sums_bounded : ∃ C', ∀ X (G : Finset ι) w v b, ObeysLargeSieve η K ex E c C X G w v b →
    ∀ T ⊆ upTo k X, ∑ σ ∈ G, w σ * ‖∑ n ∈ T, term (b σ) (1 / 2 - 2 * η : ℝ) n‖ ≤ C' := by
  classical
  obtain ⟨S, hE⟩ := hE
  have K₀ : (0 : ℝ) < 4 * K := by positivity
  obtain ⟨A, hA⟩ := (summable_exp_nat (div_pos hη K₀)).mul_left (|C| * √S)
  obtain ⟨A', hA'⟩ := (summable_outside k hη hj ex).mul_left |c|
  refine ⟨A + A', fun X G w v b h T hT => ?_⟩
  let T' := {n ∈ T | below n.1 ∉ ex ∧ n.2 ≤ j₀ K}
  let g (n : Power k) := ⌊deg n * (4 * K)⌋₊
  calc _ ≤ ∑ σ ∈ G, w σ * (∑ i ∈ T'.image g, ‖∑ n ∈ T' with g n = i, term (b σ) (1 / 2 - 2 * η : ℝ) n‖ + A') := by
        refine sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left ?_ (h.nonneg σ)
        rw [← sum_filter_add_sum_filter_not T fun n => below n.1 ∉ ex ∧ n.2 ≤ j₀ K]
        refine norm_add_le_of_le (le_trans (by rw [sum_fiberwise_of_maps_to fun _ => mem_image_of_mem g]) (norm_sum_le _ _))
          ((norm_sum_le_of_le _ fun n hn => ?_).trans (sum_le_hasSum _ (fun _ _ => by positivity) hA'))
        simp only [(mem_filter.1 hn).2, ↓reduceIte]
        grw [norm_term_le, h.bound σ hσ, mul_assoc, ← exp_add, Complex.ofReal_re]
        exact mul_le_mul (le_abs_self c) (exp_le_exp.2 (by linarith)) (exp_pos _).le (abs_nonneg c)
    _ ≤ _ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, mul_sum]
        refine add_le_add ?_ (mul_le_of_le_one_left (hA'.nonneg fun _ => by positivity) h.total)
        rw [sum_comm]
        refine (sum_le_sum fun i _ => ?_).trans (sum_le_hasSum _ (fun _ _ => by positivity) hA)
        refine (h.one_bin hη hE (i := i) rfl (fun n hn => ?_) ((filter_subset _ _).trans ((filter_subset _ _).trans hT))).trans_eq
          (by congr 2; ring)
        obtain ⟨m, rfl⟩ := mem_filter.1 hn
        refine mem_bin.2 ⟨⟨(div_le_iff₀ K₀).2 (Nat.floor_le (mul_pos (deg_pos n) K₀).le), ?_⟩, (mem_filter.1 m).2⟩
        rw [← add_div, lt_div_iff₀ K₀]; exact Nat.lt_floor_add_one _

theorem mostly_bounded (half : η ≤ 1 / 2) {ε : ℝ} (hε : 0 < ε) : ∃ B ≥ 0, ∀ X (G : Finset ι) w v b,
    ObeysLargeSieve η K ex E c C X G w v b → ∃ G' ⊆ G, ∑ σ ∈ G, w σ - ε ≤ ∑ σ ∈ G', w σ ∧
      ∀ σ ∈ G', ∀ s : ℂ, 1 / 2 - η ≤ s.re → ‖partialSum (b σ) X s‖ ≤ B * (1 + ‖s‖) := by
  obtain ⟨A, hA⟩ := sums_bounded ι ex c C hη hK hj hE
  obtain ⟨B, hB, large⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop (A / η / ε))).exists
  refine ⟨B, hB.le, fun X G w v b h => ?_⟩
  obtain ⟨Z, pos, mean, bound⟩ := partial_summation hη (hA X G w v b h)
  refine ⟨{σ ∈ G | Z σ ≤ B}, filter_subset _ _, ?_, fun σ hσ s hs => ?_⟩
  · rw [← sum_filter_add_sum_filter_not G (Z · ≤ B), sub_le_iff_le_add, add_le_add_iff_left]
    refine le_of_mul_le_mul_right (le_trans ?_ (mean.trans ((div_le_iff₀' hε).1 large))) hB
    rw [sum_mul, sum_filter]
    refine sum_le_sum fun σ _ => ?_
    split_ifs with l
    exacts [mul_nonneg (h.nonneg σ) (pos σ), mul_le_mul_of_nonneg_left (not_le.1 l).le (h.nonneg σ)]
  · refine le_trans (le_of_eq ?_) ((bound σ (s - (1 / 2 - 2 * η : ℝ)) (by rw [Complex.sub_re, Complex.ofReal_re]; linarith)).trans
      (mul_le_mul (mem_filter.1 hσ).2 ((norm_sub_le_of_le le_rfl ?_).trans_eq (add_comm _ _)) (norm_nonneg _) hB.le))
    · simp only [partialSum, term, mul_assoc, ← Complex.exp_add, ← add_mul, ← neg_add, add_sub_cancel]
    · rw [Complex.norm_real]; exact abs_le.2 ⟨by linarith, by linarith⟩

end AutomorphicGLn.Converse.Error
