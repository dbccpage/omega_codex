import Gln.GaussianModel.Foundations.Motives.EllipticExample.EulerProducts

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Elliptic
open Polynomial Filter Topology ArithmeticFunction Finset
open Motives.Series (Hasse)

variable {ι : Type*} {s : ℂ}

theorem hasSum_local {q : ℕ} (hq : 1 < q) {f : PowerSeries ℤ} {a} (h : HasSum (fun k => (f.coeff k : ℤ) * ((q : ℂ) ^ (-s)) ^ k) a) :
    LSeriesHasSum ((↑) ∘ ofPowerSeries q f) s a := by
  have t (n) := LSeries.term_def₀ (f := (↑) ∘ ofPowerSeries q f) (by simp) s n
  refine ((Nat.pow_right_injective hq).hasSum_iff fun n h => ?_).1 (h.congr_fun fun k => ?_)
  · simp [t, ofPowerSeries_apply hq, Function.extend_apply' _ _ _ h]
  · simp only [Function.comp, t, ofPowerSeries_apply_pow hq]
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

theorem hasSum_prod {f : ι → ArithmeticFunction ℤ} {a : ι → ℂ} (h : ∀ i, LSeriesHasSum ((↑) ∘ f i) s (a i)) (t : Finset ι) :
    LSeriesHasSum ((↑) ∘ ⇑(∏ i ∈ t, f i)) s (∏ i ∈ t, a i) := by
  induction t using Finset.cons_induction with
  | empty => simpa [LSeriesHasSum] using hasSum_single (f := LSeries.term ((↑) ∘ (1 : ArithmeticFunction ℤ)) s) 1 (by simp +contextual [LSeries.term])
  | cons i t _ ih =>
    have := LSeriesHasSum_mul (f := (f i : ArithmeticFunction ℂ)) (g := ((∏ i ∈ t, f i : ArithmeticFunction ℤ) : ArithmeticFunction ℂ)) (h i) ih
    rw [← intCoe_mul] at this
    rwa [prod_cons, prod_cons]

theorem hasProd_euler {q : ι → ℕ} [Northcott q] (hq : ∀ i, 1 < q i) {f : ι → PowerSeries ℤ} (one : ∀ i, (f i).constantCoeff = 1) {b : ι → ℝ} {B}
    (hb : ∀ i, HasSum (fun k => ‖((f i).coeff k : ℤ) * ((q i : ℂ) ^ (-s)) ^ k‖) (b i)) (hB : ∀ t, ∏ i ∈ t, b i ≤ B) :
    ∃ a, LSeriesHasSum ((↑) ∘ eulerProduct fun i => ofPowerSeries (q i) (f i)) s a ∧
      HasProd (fun i => ∑' k, ((f i).coeff k : ℤ) * ((q i : ℂ) ^ (-s)) ^ k) a := by
  classical
  let g (i) := PowerSeries.mk fun k => |(f i).coeff k|
  have one' (i) : (g i).constantCoeff = 1 := by simp [g, one]
  have abs (i n) : ofPowerSeries (q i) (g i) n = |ofPowerSeries (q i) (f i) n| := by
    simp only [ofPowerSeries_apply (hq i), Function.extend]; split_ifs <;> simp [g]
  have limF := tendsTo_eulerProduct_ofPowerSeries q f one
  have limG := tendsTo_eulerProduct_ofPowerSeries q g one'
  have sumF := hasSum_prod fun i => hasSum_local (hq i) (hb i).summable.of_norm.hasSum
  have sumG := hasSum_prod fun i => hasSum_local (s := s.re) (f := g i) (hq i) <| (Complex.hasSum_ofReal.2 (hb i)).congr_fun fun k => by
    simp [g, Complex.norm_natCast_cpow_of_pos (hq i).le, Complex.ofReal_cpow, ← Int.cast_abs]
  generalize eulerProduct (fun i => ofPowerSeries (q i) (f i)) = F, eulerProduct (fun i => ofPowerSeries (q i) (g i)) = G at *
  have le (t n) : |(∏ i ∈ t, ofPowerSeries (q i) (f i)) n| ≤ G n := by
    obtain ⟨u, e, l⟩ := ((limG n).and (eventually_ge_atTop t)).exists
    rw [← e, ← inter_eq_right.2 l, ← prod_ite_mem]
    refine prod_hom_rel (r := fun a b : ArithmeticFunction ℤ => ∀ n, |a n| ≤ b n) (fun n => by by_cases h : n = 1 <;> simp [h]) (fun i a c h n => ?_) n
    rw [mul_apply, mul_apply]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => (abs_mul ..).trans_le (mul_le_mul ?_ (h _) (abs_nonneg _) (by simp [abs])))
    rw [abs]; split_ifs; · rfl
    rw [one_apply]; split_ifs with e <;> simp [e, one]
  have dom (t n) : ‖LSeries.term ((↑) ∘ ⇑(∏ i ∈ t, ofPowerSeries (q i) (f i))) s n‖ ≤ ‖LSeries.term ((↑) ∘ G) s n‖ :=
    LSeries.norm_term_le s (by simpa [← Int.cast_abs] using (le t n).trans (le_abs_self _))
  have sum : Summable fun n => ‖LSeries.term ((↑) ∘ G) s n‖ := summable_of_sum_le (c := B) (fun _ => norm_nonneg _) fun T => by
    obtain ⟨t, e⟩ := (T.eventually_all.2 fun n _ => limG n).exists
    have pos : ∀ n, 0 ≤ (∏ i ∈ t, ofPowerSeries (q i) (g i)) n := prod_induction _ (fun a : ArithmeticFunction ℤ => ∀ n, 0 ≤ a n)
      (fun _ _ a b _ => by rw [mul_apply]; exact sum_nonneg fun _ _ => mul_nonneg (a _) (b _))
      (fun n => by by_cases h : n = 1 <;> simp [h]) (by simp [abs])
    have := Complex.hasSum_re (sumG t)
    generalize ∏ i ∈ t, ofPowerSeries (q i) (g i) = A at e pos this
    rw [← Complex.ofReal_prod] at this
    refine le_trans (.trans (sum_le_sum fun n m => by simp [LSeries.term, e n m])
      (sum_le_hasSum T (fun n _ => norm_nonneg (LSeries.term ((↑) ∘ A) s n)) (this.congr_fun fun n => ?_))) (hB t)
    rw [LSeries.norm_term_eq, LSeries.term]; split_ifs; · rfl
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow n.cast_nonneg, Complex.div_ofReal_re]
    simp [← Int.cast_abs, abs_of_nonneg (pos n)]
  refine ⟨_, (sum.of_norm_bounded fun n => ?_).hasSum, (tendsto_tsum_of_dominated_convergence sum (fun n => ?_) (.of_forall dom)).congr
    fun t => HasSum.tsum_eq (sumF t)⟩
  · obtain ⟨t, e⟩ := (limF n).exists
    simpa only [LSeries.term, Function.comp, e] using dom t n
  · exact tendsto_const_nhds.congr' ((limF n).mono fun t e => by simp only [LSeries.term, Function.comp, e])

theorem small {q : ℕ} (hq : 1 < q) (h : 1 / 2 < s.re) : √q * ‖(q : ℂ) ^ (-s)‖ = ((q : ℝ) ^ (s.re - 1 / 2))⁻¹ ∧ √q * ‖(q : ℂ) ^ (-s)‖ < 1 := by
  have one : (1 : ℝ) < q := mod_cast hq
  rw [Complex.norm_natCast_cpow_of_pos hq.le, Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith), ← Real.rpow_neg q.cast_nonneg, Complex.neg_re]
  exact ⟨by ring_nf, Real.rpow_lt_one_of_one_lt_of_neg one (by linarith)⟩

theorem hasProd_of_hasse {q : ι → ℕ} [Northcott q] (hq : ∀ i, 1 < q i) {P : ι → ℤ[X]} (h : ∀ i, Hasse (q i) (P i)) (hs : 1 / 2 < s.re)
    (sum : Summable fun i => ((q i : ℝ) ^ (s.re - 1 / 2))⁻¹) :
    ∃ a, LSeriesHasSum ((↑) ∘ eulerProduct fun i => ofPowerSeries (q i) (PowerSeries.invOfUnit (P i : PowerSeries ℤ) 1)) s a ∧
      HasProd (fun i => (aeval ((q i : ℂ) ^ (-s)) (P i))⁻¹) a := by
  let x (i) := √(q i) * ‖(q i : ℂ) ^ (-s)‖
  have x0 (i) : 0 ≤ x i := by positivity
  have x1 (i) : x i < 1 := (small (hq i) hs).2
  have geom (i) := hasSum_choose_mul_geometric_of_norm_lt_one 1 ((Real.norm_of_nonneg (x0 i)).trans_lt (x1 i))
  have le (i k) : ‖((PowerSeries.invOfUnit (P i : PowerSeries ℤ) 1).coeff k : ℤ) * ((q i : ℂ) ^ (-s)) ^ k‖ ≤ (k + 1).choose 1 * x i ^ k := by
    grw [norm_mul, (h i).series.1 k]
    simp [x, mul_pow, mul_assoc]
  have loc (i) := ((geom i).summable.of_nonneg_of_le (fun _ => norm_nonneg _) (le i)).hasSum
  have log := (Real.summable_log_one_add_of_summable (f := fun i => -x i) (sum.congr fun i => (small (hq i) hs).1.symm).neg).mul_left (-2)
  obtain ⟨a, S, T⟩ := hasProd_euler (B := Real.exp (∑' i, -2 * Real.log (1 + -x i))) hq (by simp) loc fun t => by
    grw [← log.sum_le_tsum t fun i _ => by linarith [Real.log_nonpos (x := 1 + -x i) (by linarith [x1 i]) (by linarith [x0 i])], Real.exp_sum]
    gcongr with i
    refine (hasSum_le (le i) (loc i) (geom i)).trans_eq ?_
    rw [mul_comm, Real.exp_mul, Real.exp_log (by linarith [x1 i])]
    simp [sub_eq_add_neg]
  exact ⟨a, S, T.congr_fun fun i => ((h i).series.2 _ (x1 i)).2.symm⟩

end GaussianFoundations.SlidingFunctions.Elliptic
