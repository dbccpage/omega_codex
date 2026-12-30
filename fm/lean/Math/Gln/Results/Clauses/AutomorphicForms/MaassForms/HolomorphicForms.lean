import Gln.Results.Clauses.AutomorphicForms.MaassForms.ComplementsStatement
import Gln.Results.Clauses.AutomorphicForms.MaassForms.HeckeOperators
import Gln.Results.Clauses.AutomorphicForms.MaassForms.FourierExpansion
import Gln.Results.Clauses.AutomorphicForms.MaassForms.HeckeRelations
import Gln.Results.Clauses.AutomorphicForms.MaassForms.EulerProduct
import Gln.Results.Clauses.AutomorphicForms.Newforms.Assembly
import Gln.Results.Clauses.GaloisRepresentations.DeligneNewforms.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Statement

set_option autoImplicit false

open Complex
open UpperHalfPlane hiding I
open scoped Real

namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic
open GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Classical2
open Quarter (maassHecke)
open _root_.MainClauses.ArithmeticGeometry.MaassFormsAdelic.Relation Expansion

namespace HolomorphicNewforms
variable {w N : ℕ} {χ : DirichletCharacter ℂ N}

theorem hecke_hol (f : ℍ → ℂ) (p : ℕ) (z : ℍ) : hecke (.hol w) χ f p z =
    (χ p * (p : ℂ) ^ w * f (ofComplex (p * z)) + (∑ j ∈ .range p, f (ofComplex ((z + j) / p))) / p) / rt p ^ w := by
  simp only [hecke, Kind.k, add_sub_cancel_right, zpow_natCast]

noncomputable def unitary (w : ℕ) (f : ℍ → ℂ) (z : ℍ) : ℂ := (√z.im : ℂ) ^ (w + 1) * f z

theorem ex {f : ℍ → ℂ} {c : ℤ → ℂ} (h : Expands (.hol w) f c) : HasWeightZeroExpansion (Kind.hol w).W (unitary w f) c :=
  ⟨h.1, h.2.1, fun z => by
    have := h.2.2 z
    rwa [show (Kind.hol w).k = ((w + 1 : ℕ) : ℤ) from rfl, zpow_natCast] at this⟩

theorem hecke_unitary (f : ℍ → ℂ) {p : ℕ} (hp : p.Prime) : maassHecke χ p (unitary w f) = unitary w (hecke (.hol w) χ f p) := funext fun z => by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
  have a : (ofComplex (p * (z : ℂ))).im = p * z.im := by
    have e : ((p : ℂ) * z).im = p * z.im := by simp
    rw [ofComplex_apply_of_im_pos (e ▸ mul_pos p0 z.im_pos)]
    exact e
  have b (j : ℕ) : (ofComplex (((z : ℂ) + j) / p)).im = z.im / p := by
    have e : (((z : ℂ) + j) / p).im = z.im / p := by simp [div_natCast_im]
    rw [ofComplex_apply_of_im_pos (e ▸ div_pos z.im_pos p0)]
    exact e
  rw [← hecke_eq χ _ hp 0, unitary, hecke_hol]
  simp only [hecke, unitary, a, b, Kind.k, zero_sub, zpow_neg, zpow_one, ← Finset.mul_sum, Real.sqrt_mul p0.le, Real.sqrt_div' _ p0.le, ofReal_mul, ofReal_div]
  have s0 := rt_ne_zero₃ hp.ne_zero
  have sq := rt_mul_self_eq p
  simp only [rt] at s0 sq ⊢
  generalize f (ofComplex (p * z)) = A
  generalize ∑ j ∈ Finset.range p, f (ofComplex ((z + j) / p)) = B
  generalize χ p = c
  generalize ((√(p : ℝ) : ℝ) : ℂ) = s at *
  rw [← sq]
  simp only [mul_pow, div_pow]
  field_simp
  ring

theorem product {c : ℤ → ℂ} {b : ℕ → ℂ} (b1 : b 1 = 1) (hb : ∀ n : ℕ, b n = rt n * c n) (hp : ∀ p : ℕ, p.Prime → act χ p c = b p • c) (m n : ℕ) :
    b m * b n = ∑ d ∈ (m.gcd n).divisors, χ d * b (m * n / d ^ 2) := by
  have all : ∀ n, ∃ x : ℂ, act χ n c = x • c := by
    intro n
    induction n using Nat.strong_induction_on with | _ n ih => ?_
    rcases eq_or_ne n 0 with rfl | h0
    · exact ⟨0, funext fun k => by simp [act]⟩
    rcases eq_or_ne n 1 with rfl | h1
    · exact ⟨1, funext fun k => by simp [act, rt]⟩
    obtain ⟨p, pp, m, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hm : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)) pp.one_lt
    obtain ⟨x, hx⟩ := ih m hm
    obtain ⟨y, hy⟩ := ih (m / p) ((Nat.div_le_self _ _).trans_lt hm)
    refine ⟨x * b p - (if p ∣ m then χ p else 0) * y, funext fun k => ?_⟩
    have u := act_act χ pp m c k
    have v := congrFun (hp p pp) k
    rw [hx, hy, act_prime χ pp] at u
    rw [act_prime χ pp] at v
    simp only [Pi.smul_apply, smul_eq_mul] at u v ⊢
    generalize (if p ∣ m then χ p else 0) = t at u ⊢
    split_ifs at u v <;> linear_combination x * v - u
  obtain ⟨x, hx⟩ := all n
  have key (m : ℕ) : b m * x = ∑ d ∈ (m.gcd n).divisors, χ d * b (m * n / d ^ 2) := by
    rw [← act_nat χ c b hb, hx, hb, Pi.smul_apply, smul_eq_mul]
    ring
  have := key 1
  simp [b1] at this
  exact this ▸ key m

theorem coeff_eq (f : CuspForm (CongruenceSubgroup.Gamma1 N) (w + 1)) {c : ℤ → ℂ} (h : Expands (.hol w) f c) (m : ℕ) :
    (qExpansion 1 f).coeff m = rt m * c m * rt m ^ w := by
  have per : (1 : ℝ) ∈ (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (CongruenceSubgroup.Gamma1 N : Subgroup (GL (Fin 2) ℝ))) := ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos per⟩
  have z := coeff_zero (fun n => c n * (Kind.hol w).W |(n : ℝ)| - if 0 ≤ n then (qExpansion 1 f).coeff n.toNat * exp (-2 * π * n) else 0) (fun x => by
    have u : HasSum (fun n : ℤ => c n * (Kind.hol w).W (|(n : ℝ)| * 1) * exp (2 * π * I * n * x)) ((√1 : ℂ) ^ (w + 1) * f ⟨⟨x, 1⟩, one_pos⟩) :=
      (ex h).2.2 ⟨⟨x, 1⟩, one_pos⟩
    have v : HasSum (fun n : ℤ => (if 0 ≤ n then (qExpansion 1 f).coeff n.toNat * exp (-2 * π * n) else 0) * exp (2 * π * I * n * x)) (f ⟨⟨x, 1⟩, one_pos⟩) := by
      refine ((Nat.cast_injective (R := ℤ)).hasSum_iff fun n hn => ?_).1 ?_
      · rw [ite_eq_right fun l => hn ⟨n.toNat, Int.toNat_of_nonneg l⟩, zero_mul]
      refine (congrArg (fun F => HasSum F _) (funext fun n => ?_)).mp (ModularForm.hasSum_qExpansion f one_pos per ⟨⟨x, 1⟩, one_pos⟩)
      rw [Function.comp_apply, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast, mul_assoc, ← exp_add, Function.Periodic.qParam, ← exp_nat_mul]
      congr 2
      rw [show (((⟨⟨x, 1⟩, one_pos⟩ : ℍ) : ℂ)) = x + I from Complex.ext (by simp) (by simp)]
      push_cast
      linear_combination 2 * π * n * I_mul_I
    have := u.sub v
    simpa only [mul_one, Real.sqrt_one, ofReal_one, one_pow, one_mul, sub_self, sub_mul] using this) m
  simp only [ite_eq_left (Int.natCast_nonneg m), Int.toNat_natCast, Int.cast_natCast, Nat.abs_cast, Kind.W] at z
  push_cast at z
  refine mul_right_cancel₀ (exp_ne_zero (-2 * π * m)) ?_
  simp only [rt]
  linear_combination -z

theorem mem {σ : Type} [SetLike σ ℂ] [SubringClass σ ℂ] (S : σ) {a : ℕ → ℂ} (a0 : a 0 = 0) (a1 : a 1 = 1)
    (h : ∀ m n, a m * a n = ∑ d ∈ (m.gcd n).divisors, χ d * d ^ w * a (m * n / d ^ 2)) (hp : ∀ p : ℕ, p.Prime → a p ∈ S ∧ χ p ∈ S) (n : ℕ) : a n ∈ S := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  rcases eq_or_ne n 0 with rfl | h0
  · exact a0 ▸ zero_mem S
  rcases eq_or_ne n 1 with rfl | h1
  · exact a1 ▸ one_mem S
  obtain ⟨p, pp, m, rfl⟩ := Nat.exists_prime_and_dvd h1
  have u := mul_mem (hp p pp).1 (ih m (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)) pp.one_lt))
  rw [h] at u
  rcases (Nat.dvd_prime pp).1 (Nat.gcd_dvd_left p m) with e | e
  · simpa [e] using u
  · rw [e, pp.sum_divisors] at u
    simpa using sub_mem u (mul_mem (mul_mem (hp p pp).2 (pow_mem (natCast_mem S p) w))
      (ih _ (Nat.div_lt_self h0.bot_lt (Nat.one_lt_pow two_ne_zero pp.one_lt))))

theorem integral (pos : 0 < N) (x : ZMod N) : IsIntegral ℤ (χ x) := by
  by_cases h : IsUnit x
  · obtain ⟨u, rfl⟩ := h
    refine .of_pow (Nat.totient_pos.2 pos) ?_
    rw [← map_pow, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one, map_one]
    exact isIntegral_one
  · rw [χ.map_nonunit h]
    exact isIntegral_zero

theorem small (T : Newforms) {κ f b e η} (h : Normal κ χ f b e η) (p : ℕ) (hp : p.Prime) : ∃ x y : ℂ, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ x + y = b p ∧ x * y = χ p := by
  obtain ⟨bad, good⟩ := T.table κ N χ f b e η h
  by_cases d : p ∣ N
  · refine ⟨b p, 0, ?_, by simp, add_zero _, (mul_zero _).trans (χ.map_nonunit fun u => hp.coprime_iff_not_dvd.1 ((ZMod.isUnit_iff_coprime p N).1 u) d).symm⟩
    have := bad p (Nat.mem_primeFactors.2 ⟨hp, d, h.pos.ne'⟩)
    split_ifs at this
    · exact this.le
    · have le := χ.primitiveCharacter.norm_le_one p
      rw [← this, norm_mul, norm_pow, Complex.norm_natCast] at le
      have : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp.pos
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((le_mul_of_one_le_left (sq_nonneg _) this).trans le)
    · simp [this]
  have le (z) (m : z ∈ two (b p) (χ p)) : ‖z‖ ≤ 1 := by
    by_cases z0 : z = 0
    · simp [z0]
    exact (good p hp d z (by classical exact Multiset.mem_filter.2 ⟨m, z0⟩)).le
  obtain ⟨x, y, s, t, c⟩ := Newform.two_eq (b p) (χ p)
  exact ⟨x, y, le x (by simp [c]), le y (by simp [c]), s, t⟩

end HolomorphicNewforms
open HolomorphicNewforms

theorem s_holomorphic (F : GeneralLinearForms.MainStatements₂.AllFieldsComplements) (D : MainClauses.ArithmeticGeometry.Deligne.Newforms) : Holomorphic := by
  intro w N χ f b
  refine ⟨fun pos => ?_, fun e η h a ha => ?_⟩
  · have pw (u : ℂ) : u ^ ((w : ℤ) + 1) = u ^ (w + 1) := zpow_natCast u (w + 1)
    have ne : (f : ℍ → ℂ) = 0 ↔ f = 0 := ⟨fun z => DFunLike.ext' z, fun z => z ▸ rfl⟩
    refine ⟨fun h => ⟨pos, ⟨⟨f, rfl⟩, fun γ m z => pw _ ▸ h.modular γ m z⟩, fun z => h.ne_zero (ne.1 z), fun p hp no => funext fun z => ?_⟩,
      fun h => ⟨fun γ m z => (pw _).symm ▸ h.form.2 γ m z, fun z => h.ne (ne.2 z), fun p hp no z => ?_⟩⟩
    · have := h.hecke p hp no z
      rw [add_sub_cancel_right, zpow_natCast] at this
      rw [hecke_hol, this, mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero w (rt_ne_zero₃ hp.ne_zero))]
      rfl
    · have := congrFun (h.eigen p hp no) z
      rw [hecke_hol, div_eq_iff (pow_ne_zero w (rt_ne_zero₃ hp.ne_zero))] at this
      rw [add_sub_cancel_right, zpow_natCast, this, mul_right_comm]
      rfl
  obtain ⟨b1, c, hc, hb⟩ := h.coeff
  have b0 : b 0 = 0 := by simp [hb 0]
  have ab (n) : a n = b n * rt n ^ w := by rw [ha, coeff_eq f hc, hb]
  have f0 : unitary w f ≠ 0 := fun z => h.ne (funext fun x => (mul_eq_zero.1 (congrFun z x)).resolve_left
    (pow_ne_zero _ (ofReal_ne_zero.2 (Real.sqrt_pos.2 x.im_pos).ne')))
  have pb := product (χ := χ) b1 hb fun p hp => (ex hc).unique f0 ((ex hc).hecke χ p) (by
    rw [hecke_unitary _ hp, h.all p hp, show unitary w (b p • (f : ℍ → ℂ)) = b p • unitary w f from funext fun z => mul_left_comm _ _ _]
    exact (ex hc).smul _)
  have pa (m n) : a m * a n = ∑ d ∈ (m.gcd n).divisors, χ d * d ^ w * a (m * n / d ^ 2) := by
    rw [ab, ab, mul_mul_mul_comm, pb, Finset.sum_mul, ← mul_pow, ← sqrtNat_map_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨u, v⟩ := Nat.dvd_gcd_iff.1 (Nat.dvd_of_mem_divisors hd)
    have : rt (m * n) = d * rt (m * n / d ^ 2) := by
      rw [← rt_mul_self_eq d, ← sqrtNat_map_mul, ← sqrtNat_map_mul, sq, Nat.mul_div_cancel' (mul_dvd_mul u v)]
    rw [ab, this]
    ring
  have a0 : a 0 = 0 := by rw [ab, b0, zero_mul]
  have a1 : a 1 = 1 := by simp [ab, b1, rt]
  obtain ⟨⟨k, _, hk⟩, -, -, all⟩ := D
  obtain ⟨⟨i⟩, -, ov⟩ := all k hk
  obtain ⟨-, 𝒮, -, sys, -⟩ := (ov i).galois _ w N χ f b e η (.inl rfl) h
  refine ⟨ab, pa, fun n => ?_, mem (integralClosure ℤ ℂ) a0 a1 pa fun p hp => ⟨ab p ▸ sys.integral p hp, integral h.pos _⟩, ?_⟩
  · rw [ab, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right ((s_series N χ b b0 b1 pb (small F.free.classical.newforms h)).1 n) (by positivity)
  · have := 𝒮.finite
    have le : IntermediateField.adjoin ℚ (Set.range a) ≤ 𝒮.E :=
      IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 (mem 𝒮.E a0 a1 pa fun p hp => ab p ▸ sys.field p hp))
    exact .of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
