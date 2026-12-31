import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.LFunctionHypotheses
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ExplicitFormula.QuadraticInduction

noncomputable section
namespace AutomorphicGLn.Converse.Rational
open AutomorphicGLn.Statement NumberField Finset AutomorphicGLn.Input
open Weights.Field (resDegree resDegree_pos)

variable {k : Type} [Field k] [NumberField k] {p : ℕ}

theorem quadChar_eq (hp : p.Prime) : quadChar k p = #{v ∈ placesOver k p | resDegree v = 1} - 1 := by
  rw [quadChar, Nat.subtype_card {v ∈ placesOver k p | resDegree v = 1} fun v => ?_]
  simpa [size] using (size_eq_iff hp (n := (v, 1)) (j := 1)).symm

variable [IsImaginaryQuadratic k]

theorem quadChar_cases (hp : p.Prime) (h : ¬p ∣ (discr k).natAbs) :
    quadChar k p = -1 ∧ #(placesOver k p) = 1 ∧ (∀ v ∈ placesOver k p, resDegree v = 2) ∨
      quadChar k p = 1 ∧ #(placesOver k p) = 2 ∧ ∀ v ∈ placesOver k p, resDegree v = 1 := by
  classical
  obtain ⟨v, rfl⟩ : ∃ v : Place k, below v = p := Weights.Field.exists_below k hp
  obtain ⟨a, b, c⟩ := inert_or_split v h
  rw [quadChar_eq hp, a]
  split_ifs at c with e
  · left; simp [e, c, filter_singleton]
  · right; norm_num [b, c, filter_singleton, filter_insert, card_pair (Ne.symm e)]

theorem split_of_ne (hp : p.Prime) {v w : Place k} (hv : below v = p) (hw : below w = p) (ne : v ≠ w) :
    ¬p ∣ (discr k).natAbs ∧ quadChar k p = 1 := by
  classical
  have two : 1 < #(placesOver k p) := one_lt_card.2 ⟨v, by simpa, w, by simpa, ne⟩
  have h : ¬p ∣ (discr k).natAbs := by
    rw [← Int.natCast_dvd, not_dvd_discr_iff_forall_liesOver k (𝓞 k) (Nat.prime_iff_prime_int.1 hp)]
    intro P hP lies
    have m : (p : 𝓞 k) ∈ P := by simpa using lies.1.le (Ideal.mem_span_singleton_self _)
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ placesOver k p, u.asIdeal = P :=
      ⟨_, mem_placesOver.2 (Weights.Field.below_placeOf (.id _) P hp m), rfl⟩
    obtain ⟨u', hu', n⟩ := exists_mem_ne two u
    have sum := sum_placesOver k hp
    rw [IsImaginaryQuadratic.degree, ← add_sum_erase _ _ hu, ← add_sum_erase _ _ (mem_erase.2 ⟨n, hu'⟩)] at sum
    have pos (u : Place k) := Nat.mul_pos (Ideal.ramificationIdx_pos u.asIdeal ℤ) (resDegree_pos u)
    have := pos u; have := pos u'
    exact Ideal.ramificationIdx_eq_one_iff.1 (Nat.eq_one_of_mul_eq_one_right (n := resDegree u) (by omega))
  exact ⟨h, ((quadChar_cases hp h).resolve_left fun h => two.ne' h.2.1).1⟩

theorem quadChar_of_sq (hp : p.Prime) {δ : 𝓞 k} (h : (p : 𝓞 k) = -δ ^ 2) : quadChar k p = 0 := by
  have n : Ideal.absNorm (.span {δ}) = p := by
    refine Nat.pow_left_injective two_ne_zero ?_
    simp only [← map_pow, Ideal.span_singleton_pow]
    rw [← Ideal.span_singleton_neg, ← h, Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 k)),
      Algebra.norm_algebraMap, RingOfIntegers.rank, IsImaginaryQuadratic.degree]
    simp
  let v : Place k := ⟨.span {δ}, Ideal.isPrime_of_irreducible_absNorm (n ▸ hp), fun e => hp.ne_zero (by rw [← n, e]; simp)⟩
  rw [quadChar, Nat.subtype_card {v} fun w => ⟨fun e => mem_singleton.1 e ▸ n, fun e => ?_⟩]
  · simp
  have m : (ResidueFieldSize w : 𝓞 k) ∈ w.asIdeal := Ideal.absNorm_mem _
  rw [e, h, neg_mem_iff] at m
  exact mem_singleton.2 (IsDedekindDomain.HeightOneSpectrum.ext
    (v.isMaximal.eq_of_le w.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 (w.isPrime.mem_of_pow_mem _ m))).symm)

theorem split_of_dvd (hp : p.Prime) (c : 𝓞 k →+* 𝓞 k) {x : 𝓞 k} (hc : c x = 1 - x) (h : (p : 𝓞 k) ∣ x * (1 - x)) :
    ¬p ∣ (discr k).natAbs ∧ quadChar k p = 1 := by
  obtain ⟨v, hv⟩ := Weights.Field.exists_below k hp
  have m := (Weights.Field.natCast_mem_iff hp v).2 hv
  refine split_of_ne hp (Weights.Field.below_placeOf c v.asIdeal hp m) hv fun e => v.isPrime.one_notMem ?_
  have i : c x ∈ v.asIdeal ↔ x ∈ v.asIdeal := .of_eq (congrArg (x ∈ ·.asIdeal) e)
  rw [hc] at i
  have := (v.isPrime.mem_or_mem (Ideal.mem_of_dvd _ h m)).elim id i.1
  simpa using add_mem this (i.2 this)

open QuadraticAlgebra in
theorem exists_field (B : ℕ) : ∃ (k : Type) (_ : Field k) (_ : NumberField k) (_ : IsImaginaryQuadratic k),
    (∀ p ≤ B, p.Prime → ¬p ∣ (NumberField.discr k).natAbs ∧ quadChar k p = 1) ∧ ∃ l > B, l.Prime ∧ quadChar k l = 0 := by
  have : NeZero (4 * B.factorial) := ⟨by positivity⟩
  obtain ⟨l, large, hl, e⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * B.factorial) isUnit_one.neg B
  obtain ⟨m, hm, dvd⟩ : ∃ m, l + 1 = 4 * m ∧ B.factorial ∣ m := by
    obtain ⟨a, ha⟩ := (ZMod.natCast_eq_zero_iff (l + 1) (4 * B.factorial)).1 (by simp [e])
    exact ⟨_, ha.trans (mul_assoc ..), dvd_mul_right ..⟩
  have real (r : ℝ) : r * (1 - r) ≠ m := by
    have : (1 : ℝ) ≤ m := by norm_cast; omega
    nlinarith [sq_nonneg (2 * r - 1)]
  obtain ⟨k, _, _, two, c, x, hc, hx⟩ : ∃ (k : Type) (_ : Field k) (_ : NumberField k), Module.finrank ℚ k = 2 ∧
      ∃ (c : k →+* k) (x : k), c x = 1 - x ∧ x * (1 - x) = m := by
    have : Fact (∀ r : ℚ, r ^ 2 ≠ -m + 1 * r) := ⟨fun r h => real r (mod_cast (by linear_combination -h : r * (1 - r) = m))⟩
    exact ⟨QuadraticAlgebra ℚ (-m) 1, inferInstance, {}, finrank_eq_two _ _, starRingEnd _, omega,
      by ext <;> simp [starRingEnd_apply], by ext <;> simp⟩
  have : IsImaginaryQuadratic k := ⟨two, ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.1 fun h =>
    real (InfinitePlace.embedding_of_isReal h x) (by simpa using congrArg (InfinitePlace.embedding_of_isReal h) hx)⟩⟩
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 k, (y : k) = x :=
    ⟨⟨x, .X ^ 2 - .X + .C (m : ℤ), by monicity!, by simp [← hx]; ring⟩, rfl⟩
  have hy : y * (1 - y) = m := RingOfIntegers.ext (by simpa using hx)
  refine ⟨k, _, inferInstance, this, fun p le hp => split_of_dvd hp (RingOfIntegers.mapRingHom c) (x := y)
    (RingOfIntegers.ext (by simpa using hc)) (hy ▸ Nat.cast_dvd_cast ((Nat.dvd_factorial hp.pos le).trans dvd)),
    l, large, hl, quadChar_of_sq hl (δ := 2 * y - 1) ?_⟩
  have : (l + 1 : 𝓞 k) = 4 * m := mod_cast hm
  linear_combination this - 4 * hy

end AutomorphicGLn.Converse.Rational
