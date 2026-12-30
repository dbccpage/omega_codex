import Gln.GaussianModel.Foundations.Hecke.Residues
import Gln.GaussianModel.Foundations.Hecke.LFunctions.PrimePowers

noncomputable section
namespace SteinbergForms.Analysis
open Filter Topology Finset LSeries
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log)

variable {x y : ℕ → ℂ} {s : ℂ} {σ τ : ℝ}

def mangoldt : Submodule ℂ (ℕ → ℂ) where
  carrier := {x | ∃ C, ∀ n, ‖x n‖ ≤ C * vonMangoldt n}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨C, h⟩ ⟨D, k⟩ => ⟨C + D, fun n => add_mul C D _ ▸ norm_add_le_of_le (h n) (k n)⟩
  smul_mem' := fun c _ ⟨C, h⟩ => ⟨‖c‖ * C, fun n => mul_assoc ‖c‖ C _ ▸ norm_mul_le_of_le le_rfl (h n)⟩

theorem mangoldt_self : (fun n => (vonMangoldt n : ℂ)) ∈ mangoldt := ⟨1, by simp [abs_of_nonneg vonMangoldt_nonneg]⟩

theorem mangoldt_mul {D : ℝ} (h : x ∈ mangoldt) (k : ∀ n, ‖y n‖ ≤ D) : x * y ∈ mangoldt :=
  have ⟨C, h⟩ := h; ⟨C * D, fun n => mul_right_comm C _ D ▸ norm_mul_le_of_le (h n) (k n)⟩

theorem summable_mangoldt (h : x ∈ mangoldt) (l : 1 < s.re) : LSeriesSummable x s :=
  have ⟨C, h⟩ := h
  .of_norm_bounded ((ArithmeticFunction.LSeriesSummable_vonMangoldt l).smul C).norm fun n => norm_term_le s <| (h n).trans <| by
    simpa using le_abs_self (C * vonMangoldt n)

theorem abscissa_lt (h : ∀ ⦃s : ℂ⦄, 1 < s.re → LSeriesSummable x s) (l : 1 < s.re) : abscissaOfAbsConv x < s.re :=
  (abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := 1) fun _ l => h l).trans_lt (mod_cast l)

theorem analytic_mangoldt (h : x ∈ mangoldt) (l : 1 < s.re) : AnalyticAt ℂ (LSeries x) s :=
  LSeries_analyticOnNhd x s (abscissa_lt (fun _ => summable_mangoldt h) l)

theorem term_shift (z : ℂ) : term (fun n => x n * Complex.exp (z * Real.log n)) s = term x (s - z) := by
  ext n; by_cases h : n = 0
  · simp [h]
  · simp [h, Complex.cpow_def, mul_sub, Complex.exp_sub, div_div_eq_mul_div, mul_comm z]

def Continues (σ : ℝ) (x : ℕ → ℂ) : Prop := ∃ (P : Polynomial ℂ) (g : ℂ → ℂ), P ≠ 0 ∧ (∀ s : ℂ, σ < s.re → AnalyticAt ℂ g s) ∧
  ∀ s : ℂ, 1 < s.re → LSeriesSummable x s ∧ g s = P.eval s * LSeries x s

@[fun_prop] theorem analytic_eval (P : Polynomial ℂ) : AnalyticAt ℂ (fun s => P.eval s) s := P.differentiable.analyticAt s

theorem Continues.mono (l : σ ≤ τ) : Continues σ x → Continues τ x := fun ⟨P, g, n, a, e⟩ => ⟨P, g, n, fun s k => a s (l.trans_lt k), e⟩

theorem Continues.logMul (l : σ ≤ 1) : Continues σ x → Continues σ (logMul x) := fun ⟨P, g, n, a, e⟩ => by
  refine ⟨P ^ 2, fun s => P.derivative.eval s * g s - P.eval s * deriv g s, pow_ne_zero _ n, fun s k => ?_, fun s k => ?_⟩
  · exact ((analytic_eval _).mul (a s k)).sub ((analytic_eval _).mul (a s k).deriv)
  have c := abscissa_lt (fun s k => (e s k).1) k
  refine ⟨LSeriesSummable_logMul_of_lt_re c, ?_⟩
  simp only [(((P.hasDerivAt s).fun_mul (LSeries_hasDerivAt c)).congr_of_eventuallyEq ((GaussianFoundations.HeckeCharacters₂.eventually_re k).mono fun s k => (e s k).2)).deriv, (e s k).2,
    Polynomial.eval_pow]
  ring

theorem Continues.shift (l : τ ≤ 0) : Continues σ x → Continues (σ + τ) fun n => x n * Complex.exp (τ * Real.log n) := fun ⟨P, g, n, a, e⟩ =>
  ⟨P.taylor (-τ : ℂ), fun s => g (s - τ), by simpa, fun s k => (a _ (by simp; linarith)).comp (f := (· - (τ : ℂ))) (by fun_prop), fun s k => by
    simpa only [LSeriesSummable, LSeries, term_shift, Polynomial.taylor_eval, ← sub_eq_add_neg] using e (s - τ) (by simp; linarith)⟩

def tame : Submodule ℂ (ℕ → ℂ) where
  carrier := {x | ∃ σ < 1 / 2, Continues σ x}
  zero_mem' := ⟨0, by simp, 1, 0, one_ne_zero, fun _ _ => analyticAt_const, by simp⟩
  add_mem' := fun ⟨σ, l, P, g, n, a, e⟩ ⟨τ, l', Q, h, n', a', e'⟩ => ⟨σ ⊔ τ, max_lt l l', P * Q, fun s => Q.eval s * g s + P.eval s * h s, mul_ne_zero n n',
    fun s k => ((analytic_eval Q).mul (a s (max_lt_iff.1 k).1)).add ((analytic_eval P).mul (a' s (max_lt_iff.1 k).2)), fun s k =>
      ⟨(e s k).1.add (e' s k).1, by simp only [LSeries_add (e s k).1 (e' s k).1, (e s k).2, (e' s k).2, Polynomial.eval_mul]; ring⟩⟩
  smul_mem' := fun c _ ⟨σ, l, P, g, n, a, e⟩ => ⟨σ, l, P, (c * g ·), n, fun s k => analyticAt_const.mul (a s k), fun s k =>
    ⟨(e s k).1.smul c, by simp only [LSeries_smul, (e s k).2]; ring⟩⟩

theorem tame_of_higher (h : x ∈ mangoldt) (one : ∀ᶠ p : ℕ in atTop, p.Prime → x p = 0) (two : ∀ n, x (n ^ 2) = 0) : x ∈ tame := by
  suffices k : LSeriesSummable x (2 / 5 : ℝ) from ⟨2 / 5, by norm_num, 1, LSeries x, one_ne_zero,
    fun s l => LSeries_analyticOnNhd x s (k.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe l)), fun s l => ⟨k.of_re_le_re (by rw [Complex.ofReal_re]; linarith), by simp⟩⟩
  obtain ⟨C, h⟩ := h
  let i (z : Nat.Primes × ℕ) := z.1.1 ^ (z.2 + 3)
  have inj : i.Injective := fun a b e => by
    have := a.1.2.pow_inj b.1.2 e
    exact Prod.ext (Subtype.ext this.1) (by omega)
  have sum : Summable ((Set.range i).indicator fun n : ℕ => (n : ℝ) ^ (-7 / 20 : ℝ)) := by
    refine (inj.summable_iff fun _ m => Set.indicator_of_notMem m _).1 <| .of_nonneg_of_le (fun _ => by rw [Function.comp, Set.indicator_of_mem (Set.mem_range_self _)]; positivity) (fun z => ?_) <|
      (Nat.Primes.summable_rpow (r := -7 / 20 * 3).2 (by norm_num)).mul_of_nonneg
        (summable_geometric_of_lt_one (r := 2 ^ (-7 / 20 : ℝ)) (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)))
        (fun _ => by positivity) fun _ => by positivity
    rw [Function.comp, Set.indicator_of_mem (Set.mem_range_self _), Nat.cast_pow, ← Real.rpow_pow_comm (by simp), Real.rpow_mul (by simp), pow_add, mul_comm, Real.rpow_ofNat]
    gcongr _ * ?_ ^ _
    exact Real.rpow_le_rpow_of_nonpos two_pos (mod_cast z.1.2.two_le) (by norm_num)
  refine (sum.mul_left (|C| * 20)).of_norm_bounded_eventually_nat (one.mono fun n one => ?_)
  by_cases z : x n = 0
  · simpa [term, z] using mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _)
  obtain ⟨p, k, prime, pos, e⟩ := (isPrimePow_nat_iff n).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 fun e => z (by simpa [e] using h n))
  have m : n ∈ Set.range i := by
    subst e
    match k with
    | 1 => simp_all
    | 2 => exact (z (two p)).elim
    | k + 3 => exact ⟨(⟨p, prime⟩, k), rfl⟩
  replace pos : 0 < n := e ▸ pow_pos prime.pos _
  grw [Set.indicator_of_mem m, norm_term_eq, ite_eq_right pos.ne', h, le_abs_self C, vonMangoldt_le_log, Real.log_le_rpow_div (ε := 1 / 20) (by simp) (by simp),
    show (-7 / 20 : ℝ) = 1 / 20 - 2 / 5 by norm_num, Real.rpow_sub (mod_cast pos), Complex.ofReal_re]
  apply le_of_eq; ring

theorem exists_squares (h : x ∈ mangoldt) (one : ∀ᶠ p : ℕ in atTop, p.Prime → x p = 0) :
    ∃ y ∈ mangoldt, ∃ z ∈ tame ⊓ mangoldt, ∀ s : ℂ, 1 < s.re → LSeries x s = LSeries z s + LSeries y (2 * s) := by
  have ⟨C, b⟩ := h
  have m (S : Set ℕ) : S.indicator x ∈ mangoldt := ⟨C, fun n => (norm_indicator_le_norm_self ..).trans (b n)⟩
  refine ⟨fun n => x (n ^ 2), ⟨C, fun n => (b _).trans_eq (by rw [ArithmeticFunction.vonMangoldt_apply_pow two_ne_zero])⟩, _,
    ⟨tame_of_higher (m (Set.range (· ^ 2))ᶜ) (one.mono fun p e k => by simp [e k]) (by simp), m _⟩, fun s l => ?_⟩
  conv_lhs => rw [← Set.indicator_compl_add_self (Set.range (· ^ 2)) x, LSeries_add (summable_mangoldt (m _) l) (summable_mangoldt (m _) l)]
  congr 1
  refine ((Nat.pow_left_injective two_ne_zero).tsum_eq fun n => not_imp_comm.1 fun k => by simp [term, Set.indicator_of_notMem k]).symm.trans (tsum_congr fun n => ?_)
  simp [term, two_mul, sq, Complex.natCast_mul_natCast_cpow]
  split_ifs with z <;> simp [Complex.cpow_add, z]

open ComplexConjugate Complex

def imaginaryPower (t : ℝ) (n : ℕ) : ℂ := exp (t * I * Real.log n)

@[simp] theorem norm_imaginaryPower (t n) : ‖imaginaryPower t n‖ = 1 := by rw [imaginaryPower, mul_right_comm, ← ofReal_mul, norm_exp_ofReal_mul_I]
theorem imaginaryPower_sub (t u n) : imaginaryPower (t - u) n = imaginaryPower t n * conj (imaginaryPower u n) := by
  simp only [imaginaryPower, ← exp_conj, ← exp_add, map_mul, conj_ofReal, conj_I, ofReal_sub]; ring_nf
theorem lSeries_mul_imaginaryPower (t : ℝ) : LSeries (x * imaginaryPower t) s = LSeries x (s - t * I) := congrArg tsum (term_shift _)

def residues : Submodule ℂ ((ℕ → ℂ) × ℂ) where
  carrier := {z | z.1 ∈ mangoldt ∧ Tendsto (fun δ : ℝ => δ * LSeries z.1 (1 + δ)) (𝓝[>] 0) (𝓝 z.2)}
  zero_mem' := by simp
  add_mem' a b := ⟨add_mem a.1 b.1, tendsto_nhdsWithin_congr (fun δ p => by
    rw [Prod.fst_add, LSeries_add (summable_mangoldt a.1 (by simpa using p)) (summable_mangoldt b.1 (by simpa using p)), mul_add]) (a.2.add b.2)⟩
  smul_mem' c _ a := ⟨mangoldt.smul_mem c a.1, by simpa [mul_left_comm c] using a.2.const_mul c⟩

open ArithmeticFunction.vonMangoldt in
theorem vonMangoldt_mul_imaginaryPower_mem_residues (t : ℝ) : ((fun n => (vonMangoldt n : ℂ)) * imaginaryPower t, if t = 0 then 1 else 0) ∈ residues := by
  refine ⟨mangoldt_mul mangoldt_self fun n => (norm_imaginaryPower t n).le, ?_⟩
  have z : Tendsto ofReal (𝓝[>] 0) (𝓝 0) := continuous_ofReal.continuousWithinAt
  have a := z.mul ((continuousOn_LFunctionResidueClassAux (1 : ZMod 1) (1 + 0 - t * I) (by simp)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨(z.const_add 1).sub_const _, eventually_mem_nhdsWithin.mono fun δ p => by simpa using p.out.le⟩))
  have b : Tendsto (fun δ : ℝ => δ / (δ - t * I)) (𝓝[>] 0) (𝓝 (if t = 0 then 1 else 0)) := by
    split_ifs with h
    · exact tendsto_nhdsWithin_congr (fun δ p => by simp [h, p.out.ne']) tendsto_const_nhds
    · simpa using! z.div (z.sub_const (t * I)) (by simpa)
  refine tendsto_nhdsWithin_congr (fun δ p => ?_) (by simpa only [zero_mul, zero_add] using a.add b)
  rw [Function.comp, eqOn_LFunctionResidueClassAux isUnit_one (by simpa using p), lSeries_mul_imaginaryPower]
  simp [residueClass, eq_iff_true_of_subsingleton]; ring

theorem bessel {C : ℝ} (h : ∀ n, ‖x n‖ ≤ C * vonMangoldt n) {T : Finset ℝ} {r : ℝ → ℂ}
    (k : ∀ t ∈ T, Tendsto (fun δ : ℝ => δ * LSeries x (1 + δ + t * I)) (𝓝[>] 0) (𝓝 (r t))) : ∑ t ∈ T, ‖r t‖ ^ 2 ≤ C ^ 2 := by
  have m := sub_mem (add_mem (residues.smul_mem (C ^ 2 : ℝ) (vonMangoldt_mul_imaginaryPower_mem_residues 0))
    (sum_mem fun t (_ : t ∈ T) => sum_mem fun u (_ : u ∈ T) => residues.smul_mem (r t * conj (r u)) (vonMangoldt_mul_imaginaryPower_mem_residues (t - u))))
    (sum_mem fun t m => residues.smul_mem (2 * conj (r t)) (x := (x * imaginaryPower (0 - t), r t))
      ⟨mangoldt_mul ⟨C, h⟩ fun n => (norm_imaginaryPower _ n).le, by simpa [lSeries_mul_imaginaryPower] using k t m⟩)
  obtain ⟨P, e⟩ : ∃ P : ℕ → ℂ, ∀ n, P n = ∑ t ∈ T, r t * imaginaryPower t n := ⟨_, fun _ => rfl⟩
  replace m : (fun n => (C ^ 2 * vonMangoldt n + ‖P n‖ ^ 2 * vonMangoldt n : ℝ) - 2 * (x n * conj (P n)), ((C ^ 2 - ∑ t ∈ T, ‖r t‖ ^ 2 : ℝ) : ℂ)) ∈ residues := by
    convert m using 1
    ext n
    · have : imaginaryPower 0 n = 1 := by simp [imaginaryPower]
      simp only [Prod.fst_sub, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, imaginaryPower_sub, this,
        ofReal_add, ofReal_mul, ofReal_pow, ← mul_conj', smul_eq_mul, mul_one]
      rw [e, map_sum, sum_mul_sum]
      simp only [sum_mul, mul_sum, map_mul]
      congr! 2
      · congr! 2; ring
      · ring
    · simp +contextual [Prod.snd_sum, sub_eq_zero, mul_conj', mul_assoc, conj_mul', ← mul_sum]; ring
  refine sub_nonneg.1 (ge_of_tendsto ((continuous_re.tendsto _).comp m.2) (eventually_mem_nhdsWithin.mono fun δ p => ?_))
  rw [Function.comp, re_ofReal_mul]
  refine mul_nonneg p.out.le ((hasSum_re (summable_mangoldt m.1 (by simpa using p)).hasSum).nonneg fun n => ?_)
  rw [term]; split_ifs; rfl
  rw [← ofReal_one, ← ofReal_add, ← ofReal_natCast, ← ofReal_cpow (by simp), div_ofReal_re]
  refine div_nonneg ?_ (by positivity)
  have := (re_le_norm _).trans (norm_mul_le_of_le (h n) (norm_conj (P n)).le)
  simp only [sub_re, ofReal_re, two_mul, add_re]
  nlinarith [mul_nonneg (sq_nonneg (C - ‖P n‖)) (vonMangoldt_nonneg (n := n))]

end SteinbergForms.Analysis
