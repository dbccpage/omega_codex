import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Polynomial

namespace Connected
variable {p : ℕ} {v : AbsoluteValue Qbar ℝ}

theorem int_le (hv : IsPrimeOver p v) (n : ℤ) : v n ≤ 1 := (mem_integers hv.ultra).1 (intCast_mem _ n)

theorem inv_lt (hv : IsPrimeOver p v) : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hv.prime.one_lt)

theorem not_coprime (hv : IsPrimeOver p v) {m n : ℤ} (a : v m < 1) (b : v n < 1) : ¬ IsCoprime m n := by
  rintro ⟨x, y, h⟩
  have e : (x : Qbar) * m + y * n = 1 := by exact_mod_cast h
  have mul (c d : ℤ) (k : v d < 1) : v ((c : Qbar) * d) < 1 := by
    rw [map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) (int_le hv c)).trans_lt k
  have := (hv.ultra _ _).trans_lt (max_lt (mul x m a) (mul y n b))
  rw [e, map_one] at this
  exact this.false

theorem rat_le (hv : IsPrimeOver p v) (q : ℚ) (h : v (algebraMap ℚ Qbar q) < 1) : v (algebraMap ℚ Qbar q) ≤ (p : ℝ)⁻¹ := by
  have e : algebraMap ℚ Qbar q * ((q.den : ℤ) : Qbar) = (q.num : Qbar) := by
    rw [← map_intCast (algebraMap ℚ Qbar), ← map_mul, Int.cast_natCast, Rat.mul_den_eq_num, map_intCast]
  have e := congrArg v e
  rw [map_mul] at e
  have num : v q.num < 1 := e ▸ (mul_le_of_le_one_right (v.nonneg _) (int_le hv _)).trans_lt h
  have den : v (q.den : ℤ) = 1 := by
    refine (int_le hv _).eq_of_not_lt fun l => not_coprime hv num l ?_
    exact Int.isCoprime_iff_gcd_eq_one.2 q.reduced
  have vp : v (p : ℤ) = (p : ℝ)⁻¹ := by rw [Int.cast_natCast, hv.apply_eq]
  obtain ⟨c, hc⟩ : (p : ℤ) ∣ q.num := by
    by_contra n
    exact not_coprime hv (vp ▸ inv_lt hv) num ((Nat.prime_iff_prime_int.1 hv.prime).irreducible.coprime_iff_not_dvd.2 n)
  rw [den, mul_one, hc, Int.cast_mul, map_mul, vp] at e
  rw [e]
  exact mul_le_of_le_one_right (by positivity) (int_le hv c)

theorem pow_le (hv : IsPrimeOver p v) {a : Qbar} {P : ℚ[X]} (h0 : P ≠ 0) (h : aeval a P = 0) {N : ℕ}
    (hN : P.natDegree ≤ N) (a0 : a ≠ 0) (ha : v a < 1) : v a ^ N ≤ (p : ℝ)⁻¹ := by
  let t : ℕ → Qbar := fun i => algebraMap ℚ Qbar (P.coeff i) * a ^ i
  have pos : 0 < v a := v.pos a0
  have tie {j k} (l : j < k) (hk : k ∈ P.support) (e : v (t j) = v (t k)) : v a ^ N ≤ (p : ℝ)⁻¹ := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt l
    have n : v (algebraMap ℚ Qbar (P.coeff (j + s + 1))) ≠ 0 := v.ne_zero (by simpa using hk)
    have q : v (algebraMap ℚ Qbar (P.coeff j / P.coeff (j + s + 1))) = v a ^ (s + 1) := by
      rw [map_div₀, map_div₀, div_eq_iff n]
      simp only [t, map_mul, map_pow] at e
      refine mul_right_cancel₀ (pow_pos pos j).ne' ?_
      rw [e]; ring
    have := rat_le hv _ (q ▸ pow_lt_one₀ pos.le ha s.succ_ne_zero)
    rw [q] at this
    have le := le_natDegree_of_mem_supp _ hk
    exact (pow_le_pow_of_le_one pos.le ha.le (by omega)).trans this
  obtain ⟨k, hk, top⟩ := P.support.exists_max_image (fun i => v (t i)) (support_nonempty.2 h0)
  by_contra c
  have := hv.ultra.apply_sum_eq_of_lt (g := t) v.map_neg hk fun j hj n => (top j hj).lt_of_ne fun e => by
    rcases n.lt_or_gt with l | l
    exacts [c (tie l hk e), c (tie l hj e.symm)]
  rw [aeval_def, eval₂_eq_sum, sum_def] at h
  rw [h, map_zero] at this
  exact v.ne_zero (mul_ne_zero (by simpa using hk) (pow_ne_zero _ a0)) this.symm

theorem discrete (hv : IsPrimeOver p v) (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] :
    ∃ ϖ : Qbar, ϖ ≠ 0 ∧ v ϖ < 1 ∧ ∀ a ∈ K, v a < 1 → v a ≤ v ϖ := by
  have N : 0 < Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨ϖ, h⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qbar) N
  have e : v ϖ ^ Module.finrank ℚ K = (p : ℝ)⁻¹ := by rw [← map_pow, h, hv.apply_eq]
  refine ⟨ϖ, ?_, ?_, fun a ha l => ?_⟩
  · rintro rfl
    rw [zero_pow N.ne'] at h
    exact hv.prime.ne_zero (by exact_mod_cast h.symm)
  · rw [← pow_lt_one_iff_of_nonneg (v.nonneg _) N.ne', e]; exact inv_lt hv
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  rw [← pow_le_pow_iff_left₀ (v.nonneg _) (v.nonneg _) N.ne', e]
  refine pow_le hv (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (⟨a, ha⟩ : K))) ?_ (minpoly.natDegree_le _) a0 l
  have := aeval_algHom_apply K.val (⟨a, ha⟩ : K) (minpoly ℚ (⟨a, ha⟩ : K))
  rw [minpoly.aeval, map_zero] at this
  exact this

def max (u : IsNonarchimedean v) : Ideal (integers v) where
  carrier := {a | v a < 1}
  add_mem' a b := (u _ _).trans_lt (max_lt a b)
  zero_mem' := by simp
  smul_mem' c a h := by
    change v ((c : Qbar) * a) < 1
    rw [map_mul]; exact (mul_le_of_le_one_left (v.nonneg _) ((mem_integers u).1 c.2)).trans_lt h

theorem mem_max (u : IsNonarchimedean v) {a : integers v} : a ∈ max u ↔ v a < 1 := Iff.rfl

theorem max_isPrime (u : IsNonarchimedean v) : (max u).IsPrime where
  ne_top' := by rw [Ideal.ne_top_iff_one, mem_max]; simp
  mem_or_mem' {a b} h := by
    simp only [mem_max, Subring.coe_mul, map_mul] at h ⊢
    by_contra! c
    exact (one_le_mul_of_one_le_of_one_le c.1 c.2).not_gt h

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r : ℕ}

theorem exists_lift (C : Tower ℓ g r) (u : IsNonarchimedean v) (j : ℕ) :
    ∃ φ : C.model v j →+* PowerSeries (integers v), ∀ f n, ((φ f).coeff n : Qbar) = (C.taylor f).coeff n := by
  let F : C.model v j → PowerSeries (integers v) := fun f =>
    PowerSeries.mk fun n => ⟨_, (mem_integers u).2 (((Tower.mem_model u).1 f.2).2 n)⟩
  have h (f) : PowerSeries.map (integers v).subtype (F f) = C.taylor f := by ext n; simp [F]
  have i := PowerSeries.map_injective (integers v).subtype Subtype.val_injective
  exact ⟨⟨⟨⟨F, i (by simp [h])⟩, fun a b => i (by simp [h])⟩, i (by simp [h]), fun a b => i (by simp [h])⟩,
    fun f n => by simp [F]⟩

end Connected
open Connected

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r : ℕ}

theorem lConnected : LConnected ℓ g r := by
  intro C d δ G p v j hv
  have u := hv.ultra
  obtain ⟨φ, hφ⟩ := exists_lift C u j
  have := max_isPrime u
  let ψ := (PowerSeries.map (Ideal.Quotient.mk (Connected.max u))).comp φ
  have ker (f) : f ∈ RingHom.ker ψ ↔ ∀ n, v ((C.taylor f).coeff n) < 1 := by
    simp only [ψ, RingHom.mem_ker, RingHom.comp_apply, PowerSeries.ext_iff, PowerSeries.coeff_map, map_zero,
      Ideal.Quotient.eq_zero_iff_mem, mem_max, hφ]
  convert RingHom.ker_isPrime ψ
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    intro a ha
    refine Ideal.mem_comap.2 ((ker _).2 fun n => ?_)
    change v ((C.taylor (algebraMap Qbar _ a.1)).coeff n) < 1
    rw [AlgHom.commutes, ← PowerSeries.C_eq_algebraMap, PowerSeries.coeff_C]
    split_ifs
    exacts [ha, by simp]
  · intro f hf
    obtain ⟨K, fin, hK⟩ := (G.defined f).1
    obtain ⟨ϖ, n0, lt, h⟩ := discrete hv K
    have m : ϖ⁻¹ • (f : C.A) ∈ C.model v j := by
      refine (Tower.mem_model u).2 ⟨Subalgebra.smul_mem _ ((Tower.mem_model u).1 f.2).1 _, fun n => ?_⟩
      rw [map_smul, map_smul, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ (v.pos n0), mul_one]
      exact h _ (hK n) ((ker f).1 hf n)
    have e : f = algebraMap (integers v) (C.model v j) ⟨ϖ, (mem_integers u).2 lt.le⟩ * ⟨_, m⟩ := by
      apply Subtype.ext
      change (f : C.A) = algebraMap Qbar C.A ϖ * ϖ⁻¹ • (f : C.A)
      rw [← Algebra.smul_def, smul_inv_smul₀ n0]
    rw [e]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span lt))

end AbelianMotives.ClassicalResults₂.Curves
