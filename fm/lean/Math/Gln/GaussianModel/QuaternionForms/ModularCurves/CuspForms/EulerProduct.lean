import Gln.GaussianModel.QuaternionForms.ModularCurves.CuspForms.HeckeOnCoefficients
import Gln.GaussianModel.QuaternionForms.Cone.WeightTwoForms.Defs

noncomputable section
namespace QuaternionForms.Modular.Forms
open CongruenceSubgroup Filter Function Complex
open UpperHalfPlane hiding I
open scoped Real

variable {N q : ℕ} {f : ℍ → ℂ} {a c : ℕ → ℂ}

def EigenSeq (N : ℕ) (a c : ℕ → ℂ) : Prop := c 0 = 0 ∧ ∀ q, q.Prime → ∀ n, heckeSeq N q c n = a q * c n

theorem EigenSeq.mul (h : EigenSeq N a c) {n : ℕ} {u : ℂ} (hu : c n = c 1 * u) (m : ℕ) (hm : m.Coprime n) : c (m * n) = c m * u := by
  induction m using Nat.strong_induction_on with | _ m ih =>
  rcases eq_or_ne m 1 with rfl | h1
  · simpa
  obtain ⟨q, hq, k, rfl⟩ := Nat.exists_prime_and_dvd h1
  rcases k.eq_zero_or_pos with rfl | h0
  · simp [h.1]
  have lt : k < q * k := lt_mul_left h0 hq.one_lt
  have e1 := h.2 q hq (k * n)
  have e2 := h.2 q hq k
  simp only [heckeSeq, hm.coprime_mul_right.dvd_mul_right, ih k lt hm.coprime_mul_left, ← mul_assoc] at e1 e2
  by_cases d : q ∣ k
  · rw [Nat.mul_div_right_comm d, ih _ ((k.div_le_self q).trans_lt lt) (hm.coprime_mul_left.coprime_div_left d)] at e1
    rw [ite_eq_left d] at e1 e2
    linear_combination e1 - u * e2
  · rw [ite_eq_right d] at e1 e2
    linear_combination e1 - u * e2

theorem EigenSeq.factor (h : EigenSeq N a c) (h1 : c 1 = 1) (hq : q.Prime) {x S : ℂ} (hS : HasSum (fun k => c (q ^ k) * x ^ k) S) :
    S = (1 - a q * x + (if q ∣ N then 0 else q : ℂ) * x ^ 2)⁻¹ := by
  have e : c q = a q := by simpa [heckeSeq, hq.ne_one, h1] using h.2 q hq 1
  have r (k : ℕ) := h.2 q hq (q * q ^ k)
  simp only [heckeSeq, dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hq.pos] at r
  generalize (if q ∣ N then 0 else q : ℂ) = y at r
  have := (((hasSum_nat_add_iff' 2).2 hS).add (hS.mul_left (y * x ^ 2))).unique
    ((((hasSum_nat_add_iff' 1).2 hS).mul_left (a q * x)).congr_fun fun k => by simp only [pow_succ' q]; linear_combination x ^ (k + 2) * r k)
  simp [Finset.sum_range_succ, h1, e] at this
  exact eq_inv_of_mul_eq_one_left (by linear_combination this)

theorem EigenSeq.hasProd (h : EigenSeq N a c) (h1 : c 1 = 1) {s L : ℂ} (hL : HasSum (fun n => c n * (n : ℂ) ^ (-s)) L) :
    HasProd (fun q : Nat.Primes => (1 - a q * (q : ℂ) ^ (-s) + if q.1 ∣ N then 0 else (q : ℂ) ^ (1 - 2 * s))⁻¹) L := by
  rw [← hL.tsum_eq]
  refine (EulerProduct.eulerProduct_hasProd (f := fun n => c n * (n : ℂ) ^ (-s)) (by simp [h1]) (fun {m n} k => ?_)
    hL.summable.norm (by simp [h.1])).congr_fun fun q => ?_
  · rw [h.mul (u := c n) (by simp [h1]) m k, Nat.cast_mul, natCast_mul_natCast_cpow]; ring
  have e (k : ℕ) : ((q.1 ^ k : ℕ) : ℂ) ^ (-s) = ((q : ℂ) ^ (-s)) ^ k := by rw [Nat.cast_pow, ← natCast_cpow_natCast_mul, cpow_nat_mul]
  have := hL.summable.comp_injective (Nat.pow_right_injective q.2.two_le)
  simp only [comp_def, e] at this ⊢
  rw [h.factor h1 q.2 this.hasSum, sub_eq_add_neg 1 (2 * s), cpow_add _ _ (mod_cast q.2.ne_zero), ← mul_neg, cpow_ofNat_mul]
  simp

theorem mellin_fricke [NeZero N] {w : ℂ} (h : sl (fricke N) f = w • f) (s : ℂ) :
    mellin (fun t => f (ofComplex (I * t))) s = -w * N * (N : ℂ) ^ (-s) * mellin (fun t => f (ofComplex (I * t))) (2 - s) := by
  have h0 := NeZero.pos N
  have hN : (N : ℂ) ≠ 0 := NeZero.ne _
  set F := fun t : ℝ => f (ofComplex (I * t))
  have e (t : ℝ) (ht : 0 < t) : F (N * t)⁻¹ = (-w * N) • (t : ℂ) ^ (2 : ℂ) • F t := by
    have k := congrFun h (ofComplex (I * t))
    have ht' : (t : ℂ) ≠ 0 := mod_cast ht.ne'
    have e1 : (ofComplex (I * t) : ℂ) = I * t := by rw [ofComplex_apply_of_im_pos (by simpa)]
    have e2 : gl (fricke N) • ofComplex (I * t) = ofComplex (I * ((N * t)⁻¹ : ℝ)) := by
      ext1
      rw [coe_act ((atkinLehner_fricke N).pos h0), den, e1, ofComplex_apply_of_im_pos (by rw [I_mul_im, ofReal_re]; positivity)]
      simp [fricke]; field_simp; simp
    rw [sl_apply, e2, den, e1] at k
    change F _ * _ = w * F t at k
    generalize F (N * t)⁻¹ = u at k
    simp [fricke, mul_pow] at k ⊢
    field_simp at k
    linear_combination -k
  have : mellin (fun t => F (N * t)⁻¹) (-s) = mellin (fun t : ℝ => (-w * N) • (t : ℂ) ^ (2 : ℂ) • F t) (-s) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp only [e t ht]
  rw [mellin_comp_mul_left (fun t => F t⁻¹) _ (mod_cast h0), mellin_comp_inv F, mellin_const_smul, mellin_cpow_smul] at this
  simp only [neg_neg, ofReal_natCast, smul_eq_mul, neg_add_eq_sub] at this
  have h1 : (N : ℂ) ^ s ≠ 0 := by simp [h0.ne']
  rw [cpow_neg]; field_simp; linear_combination this

theorem weightTwo [NeZero N] (hf : f ∈ cusp N) (h0 : f ≠ 0) (ha : ∀ q, q.Prime → hecke N q f = a q • f) {w : ℂ} (hw : sl (fricke N) f = w • f) :
    Cone.WeightTwo a N := by
  have hc (u : ℂ) : HasCoef (u • f) fun n => u * coef f n := fun τ => by simpa [mul_assoc] using (hasCoef hf τ).mul_left u
  have he (u : ℂ) : EigenSeq N a fun n => u * coef f n := by
    refine ⟨mul_eq_zero_of_right _ (CuspFormClass.qExpansion_coeff_zero (toCuspForm hf) one_pos (by simp)), fun q hq n => ?_⟩
    rw [((hc u).hecke hq.pos).eq (hecke_mem hq ((cusp N).smul_mem _ hf)), map_smul, ha q hq, smul_smul, ← (hc _).eq ((cusp N).smul_mem _ hf)]
    ring
  have h1 : coef f 1 ≠ 0 := fun h1 => h0 <| funext fun τ => (hasCoef hf τ).unique <| hasSum_zero.congr_fun fun n =>
    mul_eq_zero_of_left (by simpa using (he 1).mul (n := 1) (u := 0) (by simpa) n (by simp)) _
  refine ⟨NeZero.pos N, fun s => exp (log N / 2 * s) * (coef f 1)⁻¹ * ModularForm.Λ two_pos (toCuspForm hf) s, -w, log N / 2 - log (2 * π), 2,
    by fun_prop, fun s => ?_, fun s hs => (he (coef f 1)⁻¹).hasProd (inv_mul_cancel₀ h1) ?_⟩
  · have e : exp (log N / 2 * (2 - s)) = exp (log N / 2 * s) * exp (log N) * (N : ℂ) ^ (-s) := by
      rw [cpow_def_of_ne_zero (NeZero.ne _), ← exp_add, ← exp_add]; congr 1; ring
    simp only [CuspForm.Λ_eq_mellin, show ⇑(toCuspForm hf) = f from rfl]
    rw [mellin_fricke hw s, e, exp_log (NeZero.ne _)]
    ring
  · convert (CuspForm.hasSum_L two_pos (toCuspForm hf) (s := s) (by norm_num; linarith)).mul_left (coef f 1)⁻¹ using 1
    · ext n; rw [mul_assoc, cpow_neg, strictWidthInfty_Gamma0]; rfl
    · rw [ModularForm.L, Gammaℂ, strictWidthInfty_Gamma0, ofReal_one, one_cpow, cpow_neg, cpow_def_of_ne_zero (by simp), sub_mul, exp_sub]
      field_simp

end QuaternionForms.Modular.Forms
