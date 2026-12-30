import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.LocalRing.Module

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open NumberField Module

theorem trace_idempotent {R ι : Type} [CommRing R] [IsLocalRing R] [Fintype ι] [DecidableEq ι] {E : Matrix ι ι R}
    (h : E * E = E) (h0 : E ≠ 0) : ∃ r : ℕ, 0 < r ∧ r ≤ Fintype.card ι ∧ E.trace = r := by
  let f := Matrix.toLin' E
  have ff : ∀ v, f (f v) = f v := fun v => by
    simp only [f, Matrix.toLin'_apply, Matrix.mulVec_mulVec, h]
  have H : f.rangeRestrict.comp (LinearMap.range f).subtype = LinearMap.id := by
    ext1 ⟨_, v, rfl⟩
    exact Subtype.ext (ff v)
  have := Module.Projective.of_split _ _ H
  have : Module.Free R (LinearMap.range f) := Module.free_of_flat_of_isLocalRing
  refine ⟨finrank R (LinearMap.range f), ?_, ?_, ?_⟩
  · rw [Nat.pos_iff_ne_zero, Ne, Module.finrank_eq_zero_iff_of_free, Submodule.subsingleton_iff_eq_bot,
      LinearMap.range_eq_bot]
    exact fun e => h0 (Matrix.toLin'.map_eq_zero_iff.mp e)
  · simpa using (LinearMap.range f).finrank_le
  · rw [← LinearMap.trace_id, ← H, LinearMap.trace_comp_comm', ← Matrix.trace_toLin'_eq]
    rfl

theorem isLocalRing_zmod {q a : ℕ} (hq : q.Prime) (ha : 0 < a) : IsLocalRing (ZMod (q ^ a)) := by
  have : Fact (1 < q ^ a) := ⟨Nat.one_lt_pow ha.ne' hq.one_lt⟩
  refine IsLocalRing.of_nonunits_add fun x y hx hy => ?_
  obtain ⟨x, rfl⟩ := ZMod.natCast_zmod_surjective x
  obtain ⟨y, rfl⟩ := ZMod.natCast_zmod_surjective y
  rw [← Nat.cast_add]
  rw [mem_nonunits_iff, ZMod.isUnit_natCast_iff_not_dvd_pow hq ha, not_not] at hx hy ⊢
  exact dvd_add hx hy

variable {k : Type} [Field k] [NumberField k]

theorem not_dvd_trace {q a : ℕ} (hq : q.Prime) (ha : finrank ℚ k < q ^ a) {x : 𝓞 k}
    (h : ((q ^ a : ℕ) : 𝓞 k) ∣ x * x - x) (h0 : ¬ ((q ^ a : ℕ) : 𝓞 k) ∣ x) :
    ¬ ((q ^ a : ℕ) : ℤ) ∣ Algebra.trace ℤ (𝓞 k) x := by
  classical
  have a0 : 0 < a := Nat.pos_of_ne_zero fun e => h0 (by simp [e])
  have := isLocalRing_zmod hq a0
  generalize q ^ a = n at *
  let b := RingOfIntegers.basis k
  let φ : 𝓞 k →+* Matrix _ _ (ZMod n) := (Int.castRingHom (ZMod n)).mapMatrix.comp (Algebra.leftMulMatrix b).toRingHom
  have e1 : φ x * φ x = φ x := by
    obtain ⟨y, hy⟩ := h
    rw [← sub_eq_zero, ← map_mul, ← map_sub, hy, map_mul, map_natCast, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod n),
      ZMod.natCast_self, zero_smul]
  have e2 : φ x ≠ 0 := fun e => h0 (by
    have d : ∀ i j, (n : ℤ) ∣ Algebra.leftMulMatrix b x i j := fun i j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (congrFun e i) j)
    have r := Algebra.leftMulMatrix_mulVec_repr b x 1
    rw [mul_one] at r
    rw [← b.sum_repr x]
    refine Finset.dvd_sum fun i _ => ?_
    obtain ⟨c, hc⟩ : (n : ℤ) ∣ b.repr x i := by
      rw [← r]
      exact Finset.dvd_sum fun j _ => (d i j).mul_right _
    rw [hc, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]
    exact dvd_mul_right _ _)
  obtain ⟨r, r0, r1, hr⟩ := trace_idempotent e1 e2
  rw [← finrank_eq_card_basis b, RingOfIntegers.rank] at r1
  intro d
  have : (φ x).trace = (Algebra.trace ℤ (𝓞 k) x : ℤ) := by
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace, Matrix.trace, Int.cast_sum]
    rfl
  rw [hr, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d, ZMod.natCast_eq_zero_iff] at this
  exact absurd (Nat.le_of_dvd r0 this) (by omega)

attribute [local instance] FractionRing.liftAlgebra in
theorem not_dvd_different {q a : ℕ} (hq : q.Prime) (ha : finrank ℚ k < q ^ a) {P Q : Ideal (𝓞 k)} (hP : P ≠ ⊤)
    (co : P ⊔ Q = ⊤) (e : P * Q = Ideal.span {((q ^ a : ℕ) : 𝓞 k)}) : ¬ P ∣ differentIdeal ℤ (𝓞 k) := by
  obtain ⟨y, hy, x, hx, s⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp co)
  refine not_dvd_differentIdeal_of_intTrace_not_mem ℤ (p := Ideal.span {((q ^ a : ℕ) : ℤ)}) P Q ?_ x hx ?_
  · rw [e, Ideal.map_span, Set.image_singleton, map_natCast]
  · rw [Algebra.intTrace_eq_trace, Ideal.mem_span_singleton]
    refine not_dvd_trace hq ha ?_ fun d => hP ?_
    · rw [← Ideal.mem_span_singleton, ← e, show x * x - x = -(y * x) by linear_combination x * s]
      exact neg_mem (Ideal.mul_mem_mul hy hx)
    · rw [← Ideal.mem_span_singleton, ← e] at d
      rw [Ideal.eq_top_iff_one, ← s]
      exact add_mem hy (Ideal.mul_le_left d)

theorem different_dvd : differentIdeal ℤ (𝓞 k) ∣
    Ideal.span {((∏ q ∈ (discr k).natAbs.primeFactors, q ^ (Nat.log q (finrank ℚ k) + 1) : ℕ) : 𝓞 k)} := by
  classical
  have D0 : (discr k).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero k)
  have nm := absNorm_differentIdeal k (𝓞 k)
  have d0 : differentIdeal ℤ (𝓞 k) ≠ 0 := fun e => D0 (by rw [← nm, e, map_zero])
  rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le d0]
  intro P hP
  by_contra! lt
  have pr : P.IsPrime := Ideal.isPrime_of_prime hP
  have mx : P.IsMaximal := pr.isMaximal hP.ne_zero
  have d1 : P ∣ differentIdeal ℤ (𝓞 k) := dvd_of_emultiplicity_pos (lt_of_le_of_lt bot_le lt)
  have m1 : (((discr k).natAbs : ℕ) : 𝓞 k) ∈ P := nm ▸ Ideal.le_of_dvd d1 (Ideal.absNorm_mem _)
  rw [← Nat.prod_factorization_pow_eq_self D0, Finsupp.prod, Nat.cast_prod, Ideal.IsPrime.prod_mem_iff] at m1
  obtain ⟨q, hq, m2⟩ := m1
  rw [Nat.support_factorization] at hq
  have qp := Nat.prime_of_mem_primeFactors hq
  rw [Nat.cast_pow] at m2
  have m3 := pr.mem_of_pow_mem _ m2
  have ne : Ideal.span {((q ^ (Nat.log q (finrank ℚ k) + 1) : ℕ) : 𝓞 k)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
    exact pow_ne_zero _ qp.ne_zero
  obtain ⟨Q, co, e⟩ := Ideal.eq_prime_pow_mul_coprime ne P
  generalize Multiset.count P _ = m at e
  have m0 : m ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at e
    refine pr.ne_top ?_
    rw [← co, eq_comm, sup_eq_left, ← e, Ideal.span_singleton_le_iff_mem, Nat.cast_pow]
    exact Ideal.pow_mem_of_mem _ m3 _ (Nat.succ_pos _)
  refine not_dvd_different qp (Nat.lt_pow_succ_log_self qp.one_lt _) (P := P ^ m) (Q := Q)
    (ne_top_of_le_ne_top pr.ne_top (Ideal.pow_le_self m0)) (Ideal.pow_sup_eq_top co) e.symm ?_
  refine pow_dvd_of_le_emultiplicity (le_trans (le_emultiplicity_of_pow_dvd ?_) lt.le)
  refine (Dvd.intro _ e.symm).trans ?_
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
  exact Nat.cast_dvd_cast (Finset.dvd_prod_of_mem (fun q => q ^ (Nat.log q (finrank ℚ k) + 1)) hq)

theorem aHensel : AHensel := by
  intro k _ _
  have d0 : 0 < finrank ℚ k := finrank_pos
  have h := map_dvd Ideal.absNorm (different_dvd (k := k))
  rw [absNorm_differentIdeal k, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h
  have pos : ∀ q ∈ (discr k).natAbs.primeFactors, 0 < q := fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  have h1 := Nat.le_of_dvd (pow_pos (Finset.prod_pos fun q hq => pow_pos (pos q hq) _) _) h
  have h2 : (discr k).natAbs ≤ (∏ q ∈ (discr k).natAbs.primeFactors, q * finrank ℚ k) ^ finrank ℚ k :=
    h1.trans (Nat.pow_le_pow_left (Finset.prod_le_prod' fun q _ => by
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self q d0.ne')) _)
  have h3 : |(discr k : ℝ)| ≤ (∏ q ∈ (discr k).natAbs.primeFactors, ((q : ℝ) * finrank ℚ k)) ^ finrank ℚ k := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h2
  have d1 : (finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d0.ne'
  refine (Real.log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero k))) h3).trans_eq ?_
  rw [Real.log_pow, Real.log_prod fun q hq => mul_ne_zero (Nat.cast_ne_zero.mpr (pos q hq).ne') d1]
  exact congrArg _ (Finset.sum_congr rfl fun q hq => Real.log_mul (Nat.cast_ne_zero.mpr (pos q hq).ne') d1)

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
