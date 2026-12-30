import Gln.GaussianModel.Foundations.Hecke.Equidistribution
import Gln.GaussianModel.Foundations.Ideles.Main
import Gln.GaussianModel.SteinbergForms.Legs.Heights.IntegralFormalGroup
import Mathlib.NumberTheory.RamificationInertia.Galois

noncomputable section
namespace SteinbergForms.Theta.Many
open Abelian Legs.Heights NumberField Filter Topology Finset Polynomial
open GaussianFoundations.Ideles (DegOne pnorm)
open scoped NNReal Pointwise

variable (P : QPlace) {x : Qbar}

theorem v_int_le (z : ℤ) : P.v z ≤ 1 := intCast_mem P.v.integer z

theorem v_int_lt {z : ℤ} : P.v z < 1 ↔ (P.p : ℤ) ∣ z := by
  obtain ⟨k, rfl | rfl⟩ := z.eq_nat_or_neg <;> simpa [Int.natCast_dvd_natCast] using P.v_natCast_lt

theorem v_p_pos : 0 < P.v P.p := by simp [pos_iff_ne_zero, P.prime.ne_zero]

def padic : Subring Qbar where
  carrier := {x | ∀ ε > 0, ∃ z : ℤ, P.v (x - z) ≤ ε}
  zero_mem' _ _ := ⟨0, by simp⟩
  one_mem' _ _ := ⟨1, by simp⟩
  neg_mem' h ε p := let ⟨z, h⟩ := h ε p; ⟨-z, by rwa [Int.cast_neg, neg_sub_neg, P.v.map_sub_swap]⟩
  add_mem' h k ε p := let ⟨a, h⟩ := h ε p; let ⟨b, k⟩ := k ε p; ⟨a + b, by rw [Int.cast_add, add_sub_add_comm]; exact P.v.map_add_le h k⟩
  mul_mem' {x y} h k ε p := by
    have o : P.v x ≤ 1 := let ⟨z, h⟩ := h 1 one_pos; by simpa using P.v.map_add_le h (v_int_le P z)
    obtain ⟨⟨a, h⟩, b, k⟩ := And.intro (h ε p) (k ε p)
    use a * b
    rw [show x * y - (a * b : ℤ) = x * (y - b) + (x - a) * b by push_cast; ring]
    exact P.v.map_add_le (by grw [map_mul, o, k, one_mul]) (by grw [map_mul, h, v_int_le, mul_one])

variable {P}

theorem v_le_of_padic (h : x ∈ padic P) : P.v x ≤ 1 := let ⟨z, h⟩ := h 1 one_pos; by simpa using P.v.map_add_le h (v_int_le P z)

theorem exists_inverse {z : ℤ} (u : P.v x = 1) {ε} (p : 0 < ε) (o : ε < 1) (h : P.v (x - z) ≤ ε) : ∃ u : ℤ, P.v (1 - u * x) ≤ ε := by
  obtain ⟨k, l⟩ := exists_pow_lt_of_lt_one p P.v_lt
  obtain ⟨a, b, e⟩ := ((Nat.prime_iff_prime_int.1 P.prime).coprime_iff_not_dvd.2 fun d : _ ∣ z => u.not_lt (by
    simpa using P.v.map_add_lt (h.trans_lt o) ((v_int_lt P).2 d))).pow_left (m := k)
  use b
  rw [show 1 - b * x = a * P.p ^ k - b * (x - z) by linear_combination (norm := (push_cast; ring)) -congr(($e : Qbar))]
  exact P.v.map_sub_le (by grw [map_mul, v_int_le, map_pow, l, one_mul]) (by grw [map_mul, v_int_le, h, one_mul])

theorem inv_mem_padic (h : x ∈ padic P) (u : P.v x = 1) : x⁻¹ ∈ padic P := fun ε p => by
  have p := lt_min p (v_p_pos P)
  obtain ⟨z, h⟩ := h _ p
  obtain ⟨a, h⟩ := exists_inverse u p (min_lt_of_right_lt P.v_lt) h
  have : x ≠ 0 := by rintro rfl; simp at u
  exact ⟨a, by grw [show x⁻¹ - a = (1 - a * x) / x by field, map_div₀, u, div_one, h, min_le_left]⟩

theorem eventually_padic (i : IsIntegral ℤ x) : ∀ᶠ P in large, (∀ f : ℤ[X], ∃ z : ℤ, P.v (aeval x f - z) < 1) → x ∈ padic P := by
  have n : aeval x (minpoly ℤ x).derivative ≠ 0 := by
    simpa [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i, -algebraMap_int_eq] using
      (minpoly.irreducible (i.tower_top (A := ℚ))).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ x)
  filter_upwards [eventually_v_eq n] with P unit h
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (h X) (h (minpoly ℤ x).derivative)
  rw [aeval_X] at ha
  obtain ⟨c, l, o⟩ := exists_between (max_lt ha hb)
  obtain ⟨ha, hb⟩ := max_lt_iff.1 l
  obtain ⟨u, hu⟩ := exists_inverse unit l.pos o hb.le
  suffices ∀ k, ∃ z : ℤ, P.v (x - z) ≤ c ^ k * c from fun ε p =>
    let ⟨k, l⟩ := exists_pow_lt_of_lt_one p o; (this k).imp fun _ h => by grw [h, l, o, mul_one]
  intro k
  induction k with
  | zero => exact ⟨a, by simpa using ha.le⟩
  | succ k ih =>
    obtain ⟨z, h⟩ := ih
    obtain ⟨t, e⟩ := ((minpoly ℤ x).map (algebraMap ℤ P.v.integer)).binomExpansion ⟨x, P.v_le_of_isIntegral i⟩ (z - ⟨x, P.v_le_of_isIntegral i⟩)
    replace e := congrArg P.v.integer.subtype e
    have ev (f : ℤ[X]) (y) : P.v.integer.subtype (aeval y f) = aeval (P.v.integer.subtype y) f := (aeval_algHom_apply P.v.integer.subtype.toIntAlgHom y f).symm
    simp only [add_sub_cancel, derivative_map, eval_map_algebraMap, map_add, map_mul, map_pow, map_sub, ev, map_intCast] at e
    simp only [Subring.subtype_apply, minpoly.aeval] at e
    use z - u * (minpoly ℤ x).eval z
    rw [show x - (z - u * (minpoly ℤ x).eval z : ℤ) = (x - z) * (1 - u * aeval x (minpoly ℤ x).derivative + u * t.1 * (x - z)) by
      have := aeval_algebraMap_apply_eq_algebraMap_eval (A := Qbar) z (minpoly ℤ x)
      simp only [eq_intCast] at this; push_cast; linear_combination u * e - u * this, map_mul, pow_succ]
    exact mul_le_mul' h (P.v.map_add_le hu (by grw [map_mul, map_mul, v_int_le, show P.v t.1 ≤ 1 from t.2, h, pow_le_one' o.le]; simp))

variable {K : Type} [Field K] [NumberField K]

theorem exists_extension (j : K →+* Qbar) (σ : K →+* ℂ) : ∃ e : Qbar →+* ℂ, e.comp j = σ := by
  algebraize [j, σ]
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K Qbar := .tower_top (K := ℚ) K
  exact ⟨(IsAlgClosed.lift : Qbar →ₐ[K] ℂ), AlgHom.comp_algebraMap _⟩

theorem exists_smul_eq [IsGalois ℚ K] {p : ℕ} (prime : p.Prime) (I J : Ideal (𝓞 K)) [i : I.IsPrime] [j : J.IsPrime] (a : ↑p ∈ I) (b : ↑p ∈ J) : ∃ σ : K ≃ₐ[ℚ] K, σ • I = J :=
  have := Fact.mk prime
  have e {I : Ideal (𝓞 K)} (i : I.IsPrime) (a : ↑p ∈ I) : I.LiesOver (.span {(p : ℤ)}) :=
    ⟨(Int.ideal_span_isMaximal_of_prime p).eq_of_le (Ideal.comap_ne_top _ i.ne_top) (by simpa)⟩
  have := e i a; have := e j b
  Ideal.exists_smul_eq_of_isGaloisGroup (.span {(p : ℤ)}) I J _

theorem exists_residue [IsGalois ℚ K] (j : K →+* Qbar) (v : DegOne K) (e : P.p = pnorm v.1) (x : 𝓞 K) : ∃ z : ℤ, P.v (j x - z) < 1 := by
  let f : 𝓞 K →+* P.v.valuationSubring := (j.comp (algebraMap _ _)).codRestrict _ fun x => P.v_le_of_isIntegral (map_isIntegral_int j x.2)
  have mem (x) : x ∈ (IsLocalRing.maximalIdeal _).comap f ↔ P.v (j x) < 1 := Valuation.mem_maximalIdeal_iff ..
  obtain ⟨σ, h⟩ := exists_smul_eq P.prime v.1.asIdeal _ (e ▸ v.1.asIdeal.absNorm_mem) ((mem P.p).2 (by simpa using P.v_lt))
  have := Fact.mk v.2
  obtain ⟨z, e⟩ := mem_zmultiples_of_prime_card (G := 𝓞 K ⧸ v.1.asIdeal) (p := pnorm v.1) rfl (g' := Ideal.Quotient.mk _ (σ⁻¹ • x)) one_ne_zero
  refine ⟨z, by simpa using (mem (x - z)).1 (h ▸ Ideal.mem_pointwise_smul_iff_inv_smul_mem.2 (by
    rw [smul_sub, ← Ideal.Quotient.eq, ← e, show σ⁻¹ • (z : 𝓞 K) = z from map_intCast (MulSemiringAction.toRingHom _ (𝓞 K) σ⁻¹) z]; simp))⟩

theorem exists_splitting (s : Finset Qbar) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K) (N : ℕ),
    ∀ P : QPlace, N < P.p → ∀ x ∈ s, ∀ v : DegOne K, P.p = pnorm v.1 → x ∈ padic P := by
  classical
  obtain ⟨K, _, _, _, j, sub⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K) (j : K →+* Qbar), ∀ x ∈ s, ∃ y, j y = x := by
    have : IsAlgClosure ℚ Qbar := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
    let K := FiniteGaloisIntermediateField.adjoin ℚ (s : Set Qbar)
    exact ⟨K, _, ⟨⟩, by convert K.isGalois, algebraMap _ _, fun x m => ⟨⟨x, FiniteGaloisIntermediateField.subset_adjoin _ _ m⟩, rfl⟩⟩
  obtain ⟨N, good⟩ := large_iff.1 <| (eventually_all_finset s (p := fun x P => ∀ v : DegOne K, P.p = pnorm v.1 → x ∈ padic P)).2 fun x m => by
    obtain ⟨y, rfl⟩ := sub x m
    obtain ⟨N, p, i⟩ := exists_den fun _ : Unit => j y
    have n : (N : Qbar) ≠ 0 := mod_cast p.ne'
    filter_upwards [eventually_padic (i ()), eventually_v_eq n] with P h u v e
    rw [← inv_mul_cancel_left₀ n (j y)]
    refine mul_mem (inv_mem_padic (natCast_mem ..) u) (h fun f => ?_)
    let z : 𝓞 K := ⟨N * y, (isIntegral_algHom_iff j.toIntAlgHom j.injective).1 (by simpa using! i ())⟩
    rw [show N * j y = (j.comp (algebraMap (𝓞 K) K)).toIntAlgHom z from show _ = j (N * y) by simp, aeval_algHom_apply]
    exact exists_residue j v e _
  exact ⟨K, _, ‹_›, ‹_›, N, good⟩

theorem card_fibre_le [IsGalois ℚ K] (t : Finset (DegOne K)) (v : DegOne K) : #{u ∈ t | pnorm u.1 = pnorm v.1} ≤ Fintype.card (K ≃ₐ[ℚ] K) := by
  choose! σ e using fun (u : DegOne K) (e : pnorm u.1 = pnorm v.1) =>
    exists_smul_eq v.2 v.1.asIdeal u.1.asIdeal v.1.asIdeal.absNorm_mem (by rw [← e]; exact u.1.asIdeal.absNorm_mem)
  exact card_le_card_of_injOn σ (fun _ _ => mem_univ _) fun a x b y h => Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext (by
    rw [← e a (mem_filter.1 x).2, ← e b (mem_filter.1 y).2, h]))

theorem exists_primes (s : Finset Qbar) : ∃ c > 0, ∀ᶠ X : ℝ in atTop, ∃ t : Finset ℕ, c * X ≤ ∑ p ∈ t, Real.log p ∧
    ∀ p ∈ t, p.Prime ∧ X < p ∧ p ≤ 3 * X ∧ ∀ P : QPlace, P.p = p → ∀ x ∈ s, x ∈ padic P := by
  classical
  obtain ⟨K, _, _, _, N, good⟩ := exists_splitting s
  have d : (0 : ℝ) < Fintype.card (K ≃ₐ[ℚ] K) := mod_cast Fintype.card_pos
  refine ⟨2⁻¹ / Fintype.card (K ≃ₐ[ℚ] K), by positivity, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually (GaussianFoundations.PrimeFacts.mertens (K := K) 4⁻¹ (by simp)), eventually_gt_atTop (N : ℝ)] with X mass big
  have pX : 0 < X := big.trans_le' (by simp)
  have fin : {v : DegOne K | Real.log (pnorm v.1) ∈ Set.Ioc (Real.log X) (Real.log X + 1)} ⊆ {v | X < pnorm v.1 ∧ pnorm v.1 ≤ 3 * X} := fun v m =>
    have p : (0 : ℝ) < pnorm v.1 := mod_cast v.2.pos
    ⟨(Real.log_lt_log_iff pX p).1 m.1, by grw [(Real.log_le_iff_le_exp p).1 m.2, Real.exp_add, Real.exp_log pX, Real.exp_one_lt_three, mul_comm]⟩
  obtain ⟨t, e⟩ := ((GaussianFoundations.finite_pnorm_le (K := K) (3 * X)).subset fun _ m => (fin m).2).exists_finset_coe
  replace mass := (abs_le.1 (mass (Real.log X + 1) (by simp))).1
  rw [← e] at mass fin
  rw [GaussianFoundations.primeMass, finsum_mem_coe_finset] at mass
  replace fin {v} (m : v ∈ t) : X < pnorm v.1 ∧ pnorm v.1 ≤ 3 * X := fin (mem_coe.2 m)
  refine ⟨t.image fun v => pnorm v.1, ?_, ?_⟩; swap
  · rw [forall_mem_image]
    exact fun v m => ⟨v.2, (fin m).1, (fin m).2, fun P e x k => good P (e.ge.trans_lt' (Nat.cast_lt.1 (big.trans (fin m).1))) x k v e⟩
  rw [div_mul_eq_mul_div, div_le_iff₀' d, mul_sum]
  calc _ ≤ (∑ v ∈ t, Real.log (pnorm v.1) / pnorm v.1) * X := by gcongr; linarith
    _ ≤ ∑ v ∈ t, Real.log (pnorm v.1) := by rw [sum_mul]; exact sum_le_sum fun v m => by grw [(fin m).1]; simp [v.2.ne_zero]
    _ ≤ _ := by
      rw [sum_comp (fun p : ℕ => Real.log p) fun v : DegOne K => pnorm v.1]
      refine sum_le_sum fun p m => ?_
      obtain ⟨v, -, rfl⟩ := mem_image.1 m
      grw [nsmul_eq_mul, card_fibre_le]

theorem exists_bad (K : Finset Qbar) (m : x ∈ fieldIntegers K) (n : x ≠ 0) {B : ℝ} (h : ∀ e : Qbar →+* ℂ, ‖e x‖ ≤ B) :
    ∃ N : ℕ, 0 < N ∧ N ≤ B ^ Module.finrank ℚ (fld K) ∧ ∀ P : QPlace, ¬P.p ∣ N → P.v x = 1 := by
  let y : 𝓞 (fld K) := ⟨⟨x, m.1⟩, (isIntegral_algHom_iff (fld K).subtype.toIntAlgHom Subtype.val_injective).1 m.2⟩
  refine ⟨(Ideal.span {y}).absNorm, Nat.pos_of_ne_zero fun e => n congr($(Ideal.span_singleton_eq_bot.1 (Ideal.absNorm_eq_zero_iff.1 e)).1.1), ?_, fun P d => ?_⟩
  · have e := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ y.1)
    rw [show Algebra.norm ℚ y.1 = _ from (Algebra.coe_norm_int y).symm, norm_prod, map_intCast, Complex.norm_intCast] at e
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, e, ← AlgHom.card ℚ _ ℂ, ← card_univ, ← prod_const]
    gcongr with σ
    obtain ⟨e, k⟩ := exists_extension (fld K).subtype σ.toRingHom
    exact (congr(‖$k y.1‖)).ge.trans (h e)
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (Ideal.span {y}).absNorm_mem
  refine (P.v_le_of_isIntegral m.2).eq_of_not_lt fun l => d (P.v_natCast_lt.1 (lt_of_le_of_lt ?_ l))
  rw [← map_natCast ((fld K).subtype.comp (algebraMap (𝓞 (fld K)) _)), e, map_mul, map_mul]
  exact mul_le_of_le_one_right' (P.v_le_of_isIntegral (map_isIntegral_int (fld K).subtype c.2))

theorem sum_log_le (t : Finset ℕ) (h : ∀ p ∈ t, p.Prime) {N : ℕ} (p : 0 < N) : ∑ p ∈ t, Real.log p ≤ Real.log N + ∑ p ∈ t with ¬p ∣ N, Real.log p := by
  rw [← sum_filter_add_sum_filter_not t (· ∣ N), add_le_add_iff_right, ← Real.log_prod fun p m => mod_cast (h p (mem_filter.1 m).1).ne_zero, ← Nat.cast_prod]
  have d : ∏ p ∈ t with p ∣ N, p ∣ N := prod_primes_dvd _ (fun p m => (h p (mem_filter.1 m).1).prime) (by simp)
  exact Real.log_le_log (mod_cast Nat.pos_of_dvd_of_pos d p) (mod_cast Nat.le_of_dvd p d)

end SteinbergForms.Theta.Many
