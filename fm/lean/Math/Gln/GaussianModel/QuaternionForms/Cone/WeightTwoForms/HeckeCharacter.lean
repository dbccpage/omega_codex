import Gln.GaussianModel.QuaternionForms.Cone.WeightTwoForms.CubicPointCount
import Gln.GaussianModel.QuaternionForms.Cone.WeightTwoForms.Defs
import Gln.GaussianModel.Foundations.Hecke.LFunctions.FunctionalEquation

noncomputable section
namespace QuaternionForms.Cone.Forms
open NumberField IsDedekindDomain Ideal GaussianFoundations.Statement Complex ComplexConjugate IsCyclotomicExtension.Rat
open Units.dirichletUnitTheorem (w₀)

namespace Eisenstein
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K] {a b : 𝓞 K} {𝔞 : Ideal (𝓞 K)} {q : ℕ} {s : ℂ}

local instance instIsPrincipalIdealRingRingOfIntegers_gaussianModel : IsPrincipalIdealRing (𝓞 K) := three_pid K
local instance instIsTotallyComplex_gaussianModel : IsTotallyComplex K := isTotallyComplex (n := 3) K (by simp)

variable (K) in
theorem rank : Module.finrank ℚ K = 2 := IsCyclotomicExtension.Rat.finrank 3 K

local instance instSubsingletonInfinitePlace_gaussianModel_1 : Subsingleton (InfinitePlace K) := Fintype.card_le_one_iff_subsingleton.1 <| by
  have := InfinitePlace.sum_mult_eq (K := K); simp [rank] at this; omega

variable (K) in
def ω : 𝓞 K := (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger

theorem root : IsPrimitiveRoot (ω K) 3 := (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger_isPrimitiveRoot
theorem root_sum : 1 + ω K + ω K ^ 2 = 0 := by simpa [Finset.sum_range_succ] using (root (K := K)).geom_sum_eq_zero

theorem norm_span (a : 𝓞 K) : ((span {a}).absNorm : ℝ) = w₀ (a : K) ^ 2 := by
  have := InfinitePlace.prod_eq_abs_norm (a : K)
  rw [← Hecke.absNorm_span, Fintype.prod_subsingleton _ w₀] at this
  simpa [-absNorm_span_singleton] using this.symm

theorem norm_nat (q : ℕ) : (span {(q : 𝓞 K)}).absNorm = q ^ 2 := by rw [absNorm_span_natCast, RingOfIntegers.rank, rank]

theorem not_dvd {q : ℕ} (h : ¬9 ∣ q ^ 2) : ¬(3 : 𝓞 K) ∣ q := fun d => h <| by
  simpa only [norm_nat] using! absNorm_dvd_absNorm_of_le (span_singleton_le_span_singleton (y := ((3 : ℕ) : 𝓞 K)) |>.2 d)

theorem ne_zero (h : 3 ∣ a - 1) : a ≠ 0 := fun e => not_dvd (K := K) (q := 1) (by simp) (by simpa [e] using h)
theorem primary_mul (h : 3 ∣ a - 1) (k : 3 ∣ b - 1) : 3 ∣ a * b - 1 := by convert (h.mul_right b).add k using 1; ring

theorem unique (h : 3 ∣ a - 1) (k : 3 ∣ b - 1) (e : span {a} = span {b}) : a = b := by
  obtain ⟨u, rfl⟩ := span_singleton_eq_span_singleton.1 e
  have d : (3 : 𝓞 K) ∣ u - 1 := by convert k.sub (h.mul_right u) using 1; ring
  obtain rfl | rfl := Three.eq_one_or_neg_one_of_unit_of_congruent (IsCyclotomicExtension.zeta_spec 3 ℚ K) u
    ⟨1, .trans (a := (ω K - 1) ^ 2) ⟨1 + ω K, by linear_combination (2 - ω K) * root_sum (K := K)⟩ (Int.cast_one (R := 𝓞 K) ▸ d)⟩
  · simp
  · exact (not_dvd (K := K) (q := 2) (by simp) (by convert d.neg_right using 1; simp; norm_num)).elim

theorem coprime_iff : IsCoprime 𝔞 (span {3}) ↔ ∃ a, 3 ∣ a - 1 ∧ span {a} = 𝔞 := by
  refine ⟨fun c => ?_, fun ⟨a, h, e⟩ => e ▸ Hecke.coprime_of_sub (mem_span_singleton.2 h)⟩
  have three (x : 𝓞 K) : ω K - 1 ∣ x ∨ ω K - 1 ∣ x - 1 ∨ ω K - 1 ∣ x + 1 := 
    Three.lambda_dvd_or_dvd_sub_one_or_dvd_add_one (IsCyclotomicExtension.zeta_spec 3 ℚ K) x
  have r := root_sum (K := K)
  have u := (root (K := K)).isUnit (by simp)
  have step {a : 𝓞 K} : ω K - 1 ∣ a - 1 → ∃ b, 3 ∣ b - 1 ∧ span {b} = span {a} := fun ⟨y, e⟩ => by
    obtain ⟨z, f⟩ | ⟨z, f⟩ | ⟨z, f⟩ := three y
    · exact ⟨a, ⟨-ω K * z, by grind⟩, rfl⟩
    · exact ⟨ω K ^ 2 * a, ⟨-z, by grind⟩, span_singleton_mul_left_unit (u.pow 2) a⟩
    · exact ⟨ω K * a, ⟨ω K - ω K ^ 2 * z, by grind⟩, span_singleton_mul_left_unit u a⟩
  obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.principal 𝔞).1
  obtain d | d | d := three a
  · have := ((isCoprime_span_singleton_iff ..).1 c).symm.pow_right (n := 2) |>.isUnit_of_dvd (.trans ⟨-ω K, by grind⟩ (pow_dvd_pow_of_dvd d 2))
    exact (not_dvd (q := 1) (by simp) this.dvd).elim
  · exact step d
  · simpa using step (a := -a) (by convert d.neg_right using 1; ring)

open Classical in
def value (𝔞 : Ideal (𝓞 K)) : ℂ := if h : ∃ a, 3 ∣ a - 1 ∧ span {a} = 𝔞 then Hecke.arch 0 1 (h.choose : K) else 0

theorem value_span (h : 3 ∣ a - 1) : value (span {a}) = Hecke.arch 0 1 (a : K) := by
  have e : ∃ b, 3 ∣ b - 1 ∧ span {b} = span {a} := ⟨a, h, rfl⟩
  rw [value, dite_eq_left e, unique e.choose_spec.1 h e.choose_spec.2]

theorem value_zero (h : ¬IsCoprime 𝔞 (span {3})) : value 𝔞 = 0 := dite_eq_right (coprime_iff.not.1 h)

variable (K) in
def char : Hecke K where
  χ.toFun := value
  χ.map_zero' := dite_eq_right fun ⟨a, h, e⟩ => ne_zero h (by simpa using e)
  χ.map_one' := by simpa using value_span (a := (1 : 𝓞 K))
  χ.map_mul' 𝔞 𝔟 := by
    by_cases c : IsCoprime (𝔞 * 𝔟) (span {3})
    · obtain ⟨⟨a, h, rfl⟩, b, k, rfl⟩ := (IsCoprime.mul_left_iff.1 c).imp coprime_iff.1 coprime_iff.1
      simp [span_singleton_mul_span_singleton, value_span, h, k, primary_mul h k]
    obtain d | d := not_and_or.1 (IsCoprime.mul_left_iff.not.1 c) <;> simp [value_zero c, value_zero d]
  𝔪 := span {3}
  ne_bot := by simp
  norm_eq 𝔞 _ c := by obtain ⟨a, h, rfl⟩ := coprime_iff.1 c; exact (congrArg _ (value_span h)).trans (Hecke.norm_arch (by simpa using ne_zero h))
  eq_zero _ := value_zero
  t := 0
  n := 1
  principal a _ m := (value_span (mem_span_singleton.1 m)).trans Hecke.arch_eq

theorem term_span (h : 3 ∣ a - 1) : (char K).term s (span {a}) = w₀.embedding (a : K) * ((span {a}).absNorm : ℂ) ^ (-(s + 1 / 2)) := by
  have e : ((span {a}).absNorm : ℂ) ^ (1 / 2 : ℂ) = w₀ (a : K) := by
    rw [← Real.sqrt_sq (apply_nonneg w₀ (a : K)), ← norm_span, Real.sqrt_eq_rpow, ofReal_cpow (Nat.cast_nonneg _)]; push_cast; rfl
  rw [cpow_neg, cpow_add _ _ (by simpa [-absNorm_span_singleton, absNorm_eq_zero_iff] using ne_zero h), e, Hecke.term_apply,
    show (char K).χ _ = _ from value_span h, Hecke.arch_eq, Fintype.prod_subsingleton _ w₀]
  simp; ring

theorem primitive : (char K).Primitive := by
  intro 𝔫 le h
  have r := root_sum (K := K)
  have u := (root (K := K)).isUnit (by simp)
  obtain ⟨a, rfl⟩ := (IsPrincipalIdealRing.principal 𝔫).1
  have d : 3 ∣ (ω K - 1) ^ 2 := ⟨-ω K, by grind⟩
  obtain ⟨i, -, e⟩ := (dvd_prime_pow (p := ω K - 1) (IsCyclotomicExtension.zeta_spec 3 ℚ K).zeta_sub_one_prime' 2).1 ((span_singleton_le_span_singleton.1 le).trans d)
  obtain l | l := le_or_gt i 1
  · have := h (ω K) u.ne_zero (by simp [span_singleton_eq_top.2 u, (Hecke.coprime_top _).symm])
      (mem_span_singleton.2 (by simpa using e.dvd.trans (pow_dvd_pow _ l)))
    have one : w₀ (ω K : K) = 1 := (pow_eq_one_iff_of_nonneg (apply_nonneg ..) two_ne_zero).1 (by simp [← norm_span, span_singleton_eq_top.2 u])
    rw [span_singleton_eq_top.2 u, Hecke.χ_top, Hecke.arch_eq, Fintype.prod_subsingleton _ w₀, one, eq_comm] at this
    exact (root.ne_one (by simp) (by simpa [char, map_eq_one_iff _ (RingHom.injective _)] using this : ω K = 1)).elim
  · exact span_singleton_le_span_singleton.2 (d.trans ((pow_dvd_pow _ l).trans e.dvd'))

theorem eq_of_norm (v : HeightOneSpectrum (𝓞 K)) (le : 𝔞 ≤ v.asIdeal) (e : v.asIdeal.absNorm = 𝔞.absNorm) : v.asIdeal = 𝔞 := by
  obtain ⟨𝔟, rfl⟩ := dvd_iff_le.2 le
  rw [map_mul, left_eq_mul₀ (absNorm_eq_zero_iff.not.2 v.ne_bot), absNorm_eq_one_iff] at e
  simp [e]

theorem factor (hq : q.Prime) (s : ℂ) : HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // (q : 𝓞 K) ∈ v.asIdeal} => (1 - (char K).term (s - 1 / 2) v.1.asIdeal)⁻¹)
    (1 - frobTrace cubic q * (q : ℂ) ^ (-s) + if q ∣ 3 then 0 else (q : ℂ) ^ (1 - 2 * s))⁻¹ := by
  classical
  have := Fact.mk hq
  have pow : (q : ℂ) ^ (1 - 2 * s) = q * ((q : ℂ) ^ (-s)) ^ 2 := by
    rw [sub_eq_add_neg, cpow_add _ _ (mod_cast hq.ne_zero), ← cpow_nat_mul]; simp
  simp only [Nat.prime_dvd_prime_iff_eq hq Nat.prime_three, pow]
  split_ifs with three
  · subst three
    rw [trace_inert (by simp)]
    convert hasProd_one using 1
    · ext v
      simp [Hecke.term_apply, (char K).eq_zero v.1.asIdeal fun c => v.1.isPrime.ne_top (by
        rw [← c.sup_eq, left_eq_sup]; exact (span_singleton_le_iff_mem _).2 v.2)]
    · simp
  by_cases split : q % 3 = 1
  · obtain ⟨a, b, h, k, mul, add⟩ := trace_split (root (K := K)) split
    have big {a b : 𝓞 K} (h : 3 ∣ a - 1) (mul : a * b = q) (add : a + b = frobTrace cubic q) : (span {a}).absNorm ≠ 1 := fun e => by
      obtain rfl : a = 1 := unique h (by simp) (by simpa using absNorm_eq_one_iff.1 e)
      have : 1 + q = frobTrace cubic q := Int.cast_injective (α := 𝓞 K) (by simpa [← mul])
      rw [frobTrace] at this; omega
    obtain ⟨x, y⟩ := (hq.mul_eq_prime_sq_iff (big h mul add) (big k (mul_comm a b ▸ mul) (add_comm a b ▸ add))).1
      (by rw [← map_mul, span_singleton_mul_span_singleton, mul, norm_nat])
    let place {a : 𝓞 K} (h : 3 ∣ a - 1) (x : (span {a}).absNorm = q) : {v : HeightOneSpectrum (𝓞 K) // (q : 𝓞 K) ∈ v.asIdeal} :=
      ⟨⟨span {a}, isPrime_of_irreducible_absNorm (x ▸ hq), by simpa using ne_zero h⟩, by simpa only [x] using absNorm_mem (span {a})⟩
    convert hasProd_prod_of_ne_finset_one (L := .unconditional _) (s := {place h x, place k y}) fun v n => (n ?_).elim using 1
    · rw [Finset.prod_pair fun e => ?_]
      · have m := congrArg (fun x : 𝓞 K => w₀.embedding (x : K)) mul
        have n := congrArg (fun x : 𝓞 K => w₀.embedding (x : K)) add
        simp at m n
        simp only [place, term_span h, term_span k, x, y, ← mul_inv, sub_add_cancel]; congr 1
        linear_combination (q : ℂ) ^ (-s) * n - ((q : ℂ) ^ (-s)) ^ 2 * m
      obtain rfl := unique h k (congrArg (·.1.asIdeal) e)
      have : frobTrace cubic q ^ 2 = 4 * q := Int.cast_injective (α := 𝓞 K) (by push_cast; rw [← add, ← mul]; ring)
      exact hq.prime.not_isSquare (Rat.isSquare_natCast_iff.1 ⟨frobTrace cubic q / 2, by qify at this; linarith⟩)
    have eq {a} (h x) (m : a ∈ v.1.asIdeal) : v = @place a h x :=
      Subtype.ext (HeightOneSpectrum.ext ((place h x).1.isMaximal.eq_of_le v.1.isPrime.ne_top ((span_singleton_le_iff_mem _).2 m)).symm)
    simpa using (v.1.isPrime.mem_or_mem (x := a) (y := b) (by rw [mul]; exact v.2)).imp (eq h x) (eq k y)
  obtain ⟨k, e⟩ : ∃ k, q = 3 * k + 2 := ⟨q / 3, by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1; omega⟩
  have eq (v : HeightOneSpectrum (𝓞 K)) (m : (q : 𝓞 K) ∈ v.asIdeal) : v.asIdeal = span {(q : 𝓞 K)} := by
    have le := (span_singleton_le_iff_mem _).2 m
    obtain ⟨i, l, f⟩ := (Nat.dvd_prime_pow hq).1 (norm_nat (K := K) q ▸ absNorm_dvd_absNorm_of_le le)
    interval_cases i
    · exact (v.isPrime.ne_top (absNorm_eq_one_iff.1 f)).elim
    · let := Quotient.field v.asIdeal
      have := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
      let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
      have p := FiniteField.pow_card (Ideal.Quotient.mk v.asIdeal (ω K))
      rw [← Nat.card_eq_fintype_card, show Nat.card (𝓞 K ⧸ v.asIdeal) = _ from f, ← map_pow, pow_one, e, pow_add, pow_mul, root.pow_eq_one,
        one_pow, one_mul, Ideal.Quotient.eq] at p
      refine (v.isPrime.ne_top ((eq_top_iff_one _).2 ?_)).elim
      convert sub_mem (mul_mem_left _ ((k + 1) * (ω K - ω K ^ 2)) p) m
      have r := root_sum (K := K)
      rw [e]; push_cast; clear * - r; grind
    · exact eq_of_norm v le (f.trans (norm_nat q).symm)
  obtain ⟨𝔭, max, le⟩ := exists_le_maximal (span {(q : 𝓞 K)}) (absNorm_eq_one_iff.not.1 (by rw [norm_nat]; simpa using hq.ne_one))
  let v : {v : HeightOneSpectrum (𝓞 K) // (q : 𝓞 K) ∈ v.asIdeal} :=
    ⟨⟨𝔭, max.isPrime, ne_bot_of_le_ne_bot (by simpa using hq.ne_zero) le⟩, (span_singleton_le_iff_mem _).1 le⟩
  convert hasProd_single v fun w n => (n (Subtype.ext (HeightOneSpectrum.ext ((eq _ w.2).trans (eq _ v.2).symm)))).elim using 2
  rw [eq _ v.2, ← span_singleton_neg, term_span ⟨-(k + 1), by rw [e]; push_cast; ring⟩, span_singleton_neg, norm_nat, trace_inert split]
  simp [sq, natCast_mul_natCast_cpow]

theorem hasProd (l : 3 / 2 < s.re) : HasProd (fun q : Nat.Primes => (1 - frobTrace cubic q * (q : ℂ) ^ (-s) + if q.1 ∣ 3 then 0 else (q : ℂ) ^ (1 - 2 * s))⁻¹)
    ((char K).series (s - 1 / 2)) := by
  have under (v : HeightOneSpectrum (𝓞 K)) : ∃! q : Nat.Primes, (q.1 : 𝓞 K) ∈ v.asIdeal := by
    have := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
    have p := CharP.prime_ringChar (𝓞 K ⧸ v.asIdeal)
    simp only [← Quotient.eq_zero_iff_mem, map_natCast, ringChar.spec]
    exact ⟨⟨_, p⟩, dvd_rfl, fun q d => Subtype.ext ((Nat.prime_dvd_prime_iff_eq p q.2).1 d).symm⟩
  exact ((Set.sigmaEquiv (fun q : Nat.Primes => {v : HeightOneSpectrum (𝓞 K) | (q.1 : 𝓞 K) ∈ v.asIdeal}) under).hasProd_iff.2
    ((char K).hasProd (by simp; linarith))).sigma fun q => factor q.2 s

variable (K) in
include K in
theorem weightTwo : WeightTwo (frobTrace cubic ·) 3 := by
  obtain ⟨m, ξ, h⟩ := (char K).exists_xi_zero primitive rfl
  have shift (v) : (char K).shift v = 1 / 2 := by simp [Hecke.shift, Hecke.order, char]
  obtain rfl : m = 0 := by_contra fun n => by simpa [shift] using (h.power n).2
  obtain ⟨ε, sym⟩ := h.symm
  have ent := h.entire
  obtain ⟨B, A, eq⟩ : ∃ B A : ℝ, ∀ s : ℂ, 3 / 2 < s.re → exp A * ξ (s - 1 / 2) = exp (B * s) * Gamma s * (char K).series (s - 1 / 2) := by
    refine ⟨Real.log (char K).level / 2 - Real.log (2 * Real.pi), Real.log (char K).level / 4 - Real.log 2, fun s l => ?_⟩
    have g : (char K).gamma (s - 1 / 2) = Gammaℂ s := by
      simp [Hecke.gamma, Fintype.prod_subsingleton _ (w₀ : InfinitePlace K), Hecke.gammaAt, shift, Finset.prod_range_succ, ← add_assoc, Gammaℝ_mul_Gammaℝ_add_one,
        -Finset.prod_const]
    rw [h.eq (by simp; linarith), Hecke.factor, g, show Gammaℂ s = exp (Real.log 2 + Real.log (2 * Real.pi) * -s) * Gamma s by
      rw [exp_add, ← Hecke.ofReal_cpow_eq (by positivity), ← ofReal_exp, Real.exp_log two_pos]; simp [Gammaℂ]]
    simp only [pow_zero, one_mul, ← mul_assoc, ← exp_add]; congr 3; push_cast; ring
  have real : (fun s => conj (exp A * ξ (conj s - 1 / 2))) = fun s => exp A * ξ (s - 1 / 2) := by
    have d : Differentiable ℂ fun s => exp A * ξ (s - 1 / 2) := by fun_prop
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := 2) (analyticOnNhd_univ_iff_differentiable.2 fun s => conj_conj s ▸ (d (conj s)).conj_conj)
      (analyticOnNhd_univ_iff_differentiable.2 d) (((isOpen_lt (continuous_const (y := 3 / 2)) continuous_re).eventually_mem (by norm_num)).mono fun s l => ?_)
    have := (hasProd (K := K) l).unique (((hasProd (K := K) (s := conj s) l).map conj continuous_conj).congr_fun fun q => by
      simp [cpow_def_of_ne_zero (Nat.cast_ne_zero.2 q.2.ne_zero), ← exp_conj, ← natCast_log, apply_ite conj, map_ofNat])
    simp only [eq s l, eq (conj s) l, this]
    simp [← exp_conj, ← Gamma_conj]
  refine ⟨by simp, fun s => exp A * ξ (s - 1 / 2), ε, B, 3 / 2, by fun_prop, fun s => ?_, fun s l => ?_⟩
  · beta_reduce
    rw [← congrFun real (2 - s), sym, map_mul, ← exp_conj]; simp [map_ofNat]; ring_nf
  simp only [eq s l]
  rw [mul_div_cancel_left₀ _ (mul_ne_zero (exp_ne_zero _) (Gamma_ne_zero_of_re_pos (by linarith)))]
  exact hasProd l

end Eisenstein

theorem weightTwo_cubic : WeightTwo (frobTrace cubic ·) 3 :=
  @Eisenstein.weightTwo (CyclotomicField 3 ℚ) _ _ (CyclotomicField.isCyclotomicExtension 3 ℚ)

end QuaternionForms.Cone.Forms
