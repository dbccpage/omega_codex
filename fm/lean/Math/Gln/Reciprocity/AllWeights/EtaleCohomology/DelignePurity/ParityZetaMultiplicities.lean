import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.FrobeniusFixedPoints
import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.HyperplaneVariance

noncomputable section

open AlgebraicGeometry Finset

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

local notation "Qb" => AlgebraicClosure ℚ

variable {ℓ : ℕ} {R K : Type} [CommRing R] [Field K] {φ : R →+* Qb} {res : R →+* K} {g : Gal(Qb/ℚ)}

variable (𝓣 : Theory ℓ) {X : Scheme.{0}} {f : X ⟶ Spec (.of R)} {d : ℕ} {A : ℕ → Multiset ℂ}

namespace ZetaMultiplicityParity

open scoped Classical in
theorem alternating_eq_sum {T : Finset ℂ} (d : ℕ) {E : ℕ → Multiset ℂ} (h : ∀ i ∈ range (2 * d + 1), ∀ z ∈ E i, z ∈ T) (n : ℕ) :
    alternating d E n = ∑ z ∈ T, ((∑ i ∈ range (2 * d + 1), (-1 : ℤ) ^ i * (E i).count z : ℤ) : ℂ) * z ^ n := by
  push_cast
  simp only [sum_mul]
  rw [sum_comm, alternating]
  refine sum_congr rfl fun i hi => ?_
  rw [HyperplaneVariance.sum_pow_eq (h i hi), mul_sum]
  simp only [mul_assoc]

theorem exists_support (d : ℕ) (E A : ℕ → Multiset ℂ) (z : ℂ) : ∃ T : Finset ℂ, z ∈ T ∧
    (∀ i ∈ range (2 * d + 1), ∀ z ∈ E i, z ∈ T) ∧ ∀ i ∈ range (2 * d + 1), ∀ z ∈ A i, z ∈ T := by
  classical
  refine ⟨insert z ((range (2 * d + 1)).biUnion fun i => (E i + A i).toFinset), mem_insert_self _ _, ?_, ?_⟩ <;>
  exact fun i hi y hy => mem_insert_of_mem (mem_biUnion.2 ⟨i, hi, by simp [hy]⟩)

theorem one_lt_sqrt (K : Type) [Field K] [Finite K] : 1 < √(Nat.card K) :=
  Real.lt_sqrt_of_sq_lt (by rw [one_pow]; exact_mod_cast Finite.one_lt_card)

end ZetaMultiplicityParity

open scoped Classical in
theorem Theory.count_eq (h : IsVariety d f) (δ : IsDatum ℓ φ res g) (weil : AreWeilNumbers d f res A) (z : ℂ) :
    ∑ i ∈ range (2 * d + 1), (-1 : ℤ) ^ i * (𝓣.E f φ g i).count z = ∑ i ∈ range (2 * d + 1), (-1 : ℤ) ^ i * (A i).count z := by
  have : Finite K := δ.choose_spec.choose_spec.finite
  by_cases hz : z = 0
  · refine sum_congr rfl fun i _ => ?_
    rw [hz, Multiset.count_eq_zero_of_notMem (𝓣.zero_notMem f φ g i), Multiset.count_eq_zero_of_notMem]
    intro mem
    have := weil.norm i 0 mem
    rw [norm_zero] at this
    exact (pow_pos (one_pos.trans (ZetaMultiplicityParity.one_lt_sqrt K)) i).ne this
  obtain ⟨T, mem, hE, hA⟩ := ZetaMultiplicityParity.exists_support d (𝓣.E f φ g) A z
  have := HyperplaneVariance.coeff_eq_zero (T := T)
    (c := fun z => ((∑ i ∈ range (2 * d + 1), (-1 : ℤ) ^ i * (𝓣.E f φ g i).count z : ℤ) : ℂ) -
      ((∑ i ∈ range (2 * d + 1), (-1 : ℤ) ^ i * (A i).count z : ℤ) : ℂ)) ?_ mem hz
  · exact Int.cast_injective (α := ℂ) (sub_eq_zero.1 this)
  · filter_upwards [𝓣.trace h δ, Filter.eventually_gt_atTop 0] with n hn pos
    obtain ⟨K', _, e, card⟩ := exists_extension K pos
    simp only [sub_mul, sum_sub_distrib]
    rw [← ZetaMultiplicityParity.alternating_eq_sum d hE, ← ZetaMultiplicityParity.alternating_eq_sum d hA, ← hn K' e card,
      ← weil.counts n K' e card, sub_self]

theorem Theory.alternating_eq (h : IsVariety d f) (δ : IsDatum ℓ φ res g) (weil : AreWeilNumbers d f res A) (n : ℕ) :
    alternating d (𝓣.E f φ g) n = alternating d A n := by
  obtain ⟨T, -, hE, hA⟩ := ZetaMultiplicityParity.exists_support d (𝓣.E f φ g) A 0
  rw [ZetaMultiplicityParity.alternating_eq_sum d hE, ZetaMultiplicityParity.alternating_eq_sum d hA]
  exact sum_congr rfl fun z _ => by rw [𝓣.count_eq h δ weil z]

theorem Theory.parity (h : IsVariety d f) (δ : IsDatum ℓ φ res g) (weil : AreWeilNumbers d f res A) {i : ℕ} {z : ℂ}
    (mem : z ∈ 𝓣.E f φ g i) (alone : ∀ i' ≤ 2 * d, i' ≠ i → z ∉ 𝓣.E f φ g i') : ∃ j, j % 2 = i % 2 ∧ ‖z‖ = √(Nat.card K) ^ j := by
  have hi : i ≤ 2 * d := by
    by_contra lt
    rw [𝓣.above h φ g i (not_le.1 lt)] at mem
    exact Multiset.notMem_zero _ mem
  have eq := 𝓣.count_eq h δ weil z
  rw [sum_eq_single_of_mem i (mem_range.2 (Nat.lt_succ_of_le hi)) fun j hj ne => by
    rw [Multiset.count_eq_zero_of_notMem (alone j (Nat.le_of_lt_succ (mem_range.1 hj)) ne), Nat.cast_zero, mul_zero]] at eq
  by_contra none
  have eq' := congrArg ((-1 : ℤ) ^ i * ·) eq
  beta_reduce at eq'
  rw [← mul_assoc, ← pow_add, Even.neg_one_pow ⟨i, rfl⟩, one_mul, mul_sum] at eq'
  refine absurd (eq'.trans_le (sum_nonpos fun j _ => ?_)) (not_le.2 ?_)
  · by_cases hj : j % 2 = i % 2
    · rw [Multiset.count_eq_zero_of_notMem fun m => none ⟨j, hj, weil.norm j z m⟩, Nat.cast_zero, mul_zero, mul_zero]
    · rw [← mul_assoc, ← pow_add, Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]
      simp
  · rw [Nat.cast_pos, Multiset.count_pos]
    exact mem

theorem Theory.eq_of_norm (h : IsVariety d f) (δ : IsDatum ℓ φ res g) (weil : AreWeilNumbers d f res A)
    (norm : ∀ i, ∀ z ∈ 𝓣.E f φ g i, ‖z‖ = √(Nat.card K) ^ i) (i : ℕ) : 𝓣.E f φ g i = A i := by
  have : Finite K := δ.choose_spec.choose_spec.finite
  rcases lt_or_ge (2 * d) i with hi | hi
  · rw [𝓣.above h φ g i hi, weil.above i hi]
  classical
  refine Multiset.ext.2 fun z => ?_
  by_cases hz : ‖z‖ = √(Nat.card K) ^ i
  · have other (j : ℕ) (ne : j ≠ i) : ‖z‖ ≠ √(Nat.card K) ^ j := fun e =>
      ne ((pow_right_strictMono₀ (ZetaMultiplicityParity.one_lt_sqrt K)).injective (e.symm.trans hz))
    have eq := 𝓣.count_eq h δ weil z
    rw [sum_eq_single_of_mem i (mem_range.2 (Nat.lt_succ_of_le hi)) fun j _ ne => by
        rw [Multiset.count_eq_zero_of_notMem fun m => other j ne (norm j z m), Nat.cast_zero, mul_zero],
      sum_eq_single_of_mem i (mem_range.2 (Nat.lt_succ_of_le hi)) fun j _ ne => by
        rw [Multiset.count_eq_zero_of_notMem fun m => other j ne (weil.norm j z m), Nat.cast_zero, mul_zero]] at eq
    have := Nat.cast_injective (R := ℤ) (mul_left_cancel₀ (pow_ne_zero i (by norm_num)) eq)
    convert this
  · rw [Multiset.count_eq_zero_of_notMem fun m => hz (norm i z m),
      Multiset.count_eq_zero_of_notMem fun m => hz (weil.norm i z m)]

theorem AreWeilNumbers.exists_bound [Finite K] (weil : AreWeilNumbers d f res A) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n, ‖alternating d A n‖ ≤ c * ((Nat.card K : ℝ) ^ n) ^ d := by
  refine ⟨∑ i ∈ range (2 * d + 1), ((A i).card : ℝ), sum_nonneg fun _ _ => Nat.cast_nonneg _, fun n => ?_⟩
  rw [sum_mul]
  refine norm_sum_le_of_le _ fun i hi => ?_
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine (norm_multiset_sum_le _).trans ?_
  have := Multiset.sum_le_card_nsmul (((A i).map (· ^ n)).map fun x => ‖x‖) (((Nat.card K : ℝ) ^ n) ^ d) ?_
  · rwa [Multiset.card_map, Multiset.card_map, nsmul_eq_mul] at this
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
    rw [norm_pow, weil.norm i a ha, pow_right_comm (Nat.card K : ℝ) n d]
    refine pow_le_pow_left₀ (by positivity) ?_ n
    refine (pow_le_pow_right₀ (ZetaMultiplicityParity.one_lt_sqrt K).le (Nat.le_of_lt_succ (mem_range.1 hi))).trans_eq ?_
    rw [pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
