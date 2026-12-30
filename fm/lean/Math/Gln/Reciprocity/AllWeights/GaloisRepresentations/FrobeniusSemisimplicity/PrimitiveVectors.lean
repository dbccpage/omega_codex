import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurePairs

open Matrix
open IsNilpotent (exp)

namespace ReciprocityAllWeights.FrobeniusSemisimplicity₂

variable {k n m : Type} [Field k] [CharZero k] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

open ReciprocityAllWeights.WeightMonodromy₂ (weightPart IsPure)

omit [CharZero k] in
theorem iSupIndep_weightPart (e : k →+* ℂ) (Φ : Matrix n n k) {Q : ℕ} (two : 2 ≤ Q) : iSupIndep (weightPart Φ Q) := by
  have one : (1 : ℝ) < Q := by exact_mod_cast two
  intro i
  have h := (Module.End.independent_maxGenEigenspace Φ.mulVecLin).disjoint_biSup_biSup
    (s := {α : k | ∀ e : k →+* ℂ, ‖e α‖ ^ 2 = (Q : ℝ) ^ i}) (t := {α : k | ‖e α‖ ^ 2 ≠ (Q : ℝ) ^ i})
    (Set.disjoint_left.2 fun α hα h => h (hα e))
  refine h.mono_right (iSup₂_le fun j hj => iSup₂_le fun α hα => ?_)
  refine le_iSup₂_of_le (f := fun α (_ : α ∈ {α : k | ‖e α‖ ^ 2 ≠ (Q : ℝ) ^ i}) => Module.End.maxGenEigenspace Φ.mulVecLin α) α
    (fun h => hj ?_) le_rfl
  exact zpow_right_injective₀ (zero_lt_one.trans one) one.ne' ((hα e).symm.trans h)

theorem pow_mulVec_mem {Φ N : Matrix n n k} {Q : ℕ} (hQ : Q ≠ 0) (rel : N * Φ = (Q : k) • (Φ * N)) (M : ℕ) {i j : ℤ} (h : i = j + 2 * M)
    {v : n → k} (hv : v ∈ weightPart Φ Q i) : N ^ M *ᵥ v ∈ weightPart Φ Q j := by
  have move (M : ℕ) : ((Q : k) ^ M • Φ) * N ^ M = N ^ M * Φ := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [pow_succ N, mul_assoc (N ^ M), rel, mul_smul_comm, ← mul_assoc (N ^ M), ← ih, pow_succ' (Q : k), mul_smul, smul_mul_assoc, mul_assoc]
  rw [← ReciprocityAllWeights.WeightMonodromy₂.weightPart_smul Φ hQ M j, ← h]
  exact ReciprocityAllWeights.WeightMonodromy₂.mulVec_mem (move M) hv

theorem exists_mem_pow_mulVec_eq (e : k →+* ℂ) {Φ N : Matrix n n k} {Q : ℕ} {w : ℤ} (pure : IsPure Φ N Q w) (two : 2 ≤ Q)
    (rel : N * Φ = (Q : k) • (Φ * N)) (M : ℕ) {i j : ℤ} (h : i = j + 2 * M) {y : n → k} (hy : N ^ M *ᵥ y ∈ weightPart Φ Q j) :
    ∃ y' ∈ weightPart Φ Q i, N ^ M *ᵥ y' = N ^ M *ᵥ y := by
  have hQ : Q ≠ 0 := by omega
  have top : ⨆ l : ℤ, weightPart Φ Q (w + l) ≤ weightPart Φ Q i ⊔ (⨆ (l : ℤ) (_ : l ≠ j), weightPart Φ Q l).comap (N ^ M).mulVecLin := by
    refine iSup_le fun l => ?_
    by_cases hl : w + l = i
    · rw [hl]; exact le_sup_left
    · refine le_sup_of_le_right fun v hv => ?_
      exact Submodule.mem_iSup_of_mem (w + l - 2 * M) (Submodule.mem_iSup_of_mem (by omega) (pow_mulVec_mem hQ rel M (by ring) hv))
  obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := Submodule.mem_sup.1 (top (x := y) (by rw [pure.1]; trivial))
  have mem : N ^ M *ᵥ y₂ ∈ weightPart Φ Q j := by
    rw [mulVec_add] at hy
    exact (Submodule.add_mem_iff_right _ (pow_mulVec_mem hQ rel M h h₁)).1 hy
  have zero : N ^ M *ᵥ y₂ = 0 := Submodule.disjoint_def.1 (iSupIndep_weightPart e Φ two j) _ mem h₂
  exact ⟨y₁, h₁, by rw [mulVec_add, zero, add_zero]⟩

omit [CharZero k] in
theorem exists_top_weight (e : k →+* ℂ) {Φ N ν : Matrix n n k} {Q : ℕ} {w : ℤ} (pure : IsPure Φ N Q w) (two : 2 ≤ Q) (ne : ν ≠ 0)
    (b : Commute ν N) : ∃ j : ℕ, (∃ v ∈ weightPart Φ Q (w + j), ν *ᵥ v ≠ 0) ∧ ∀ y ∈ weightPart Φ Q (w + (j + 2 : ℕ)), ν *ᵥ y = 0 := by
  have fin : {j : ℕ | ∃ v ∈ weightPart Φ Q (w + j), ν *ᵥ v ≠ 0}.Finite := by
    refine ((Submodule.finite_ne_bot_of_iSupIndep (iSupIndep_weightPart e Φ two)).preimage (f := fun j : ℕ => w + j)
      fun x _ y _ h => by simpa using h).subset ?_
    rintro j ⟨v, hv, h⟩ bot
    have bot' : weightPart Φ Q (w + j) = ⊥ := bot
    rw [bot', Submodule.mem_bot] at hv
    exact h (by rw [hv, mulVec_zero])
  have non : {j : ℕ | ∃ v ∈ weightPart Φ Q (w + j), ν *ᵥ v ≠ 0}.Nonempty := by
    by_contra no
    have kill (j : ℕ) (v : n → k) (hv : v ∈ weightPart Φ Q (w + j)) : ν *ᵥ v = 0 := by
      by_contra h
      exact no ⟨j, v, hv, h⟩
    have le : ⨆ l : ℤ, weightPart Φ Q (w + l) ≤ LinearMap.ker ν.mulVecLin := by
      refine iSup_le fun l v hv => ?_
      change ν *ᵥ v = 0
      obtain ⟨j, rfl | rfl⟩ := l.eq_nat_or_neg
      · exact kill j v hv
      · rw [← sub_eq_add_neg] at hv
        obtain ⟨u, hu, rfl⟩ := (pure.2 j).surjOn hv
        rw [mulVec_mulVec, (b.pow_right j).eq, ← mulVec_mulVec, kill j u hu, mulVec_zero]
    refine ne (ext_iff_mulVec.2 fun v => ?_)
    rw [zero_mulVec]
    exact le (x := v) (by rw [pure.1]; trivial)
  obtain ⟨j, hj, top⟩ := Set.exists_max_image _ id fin non
  refine ⟨j, hj, fun y hy => ?_⟩
  by_contra h
  have : j + 2 ≤ j := top (j + 2) ⟨y, hy, h⟩
  omega

theorem exists_primitive (e : k →+* ℂ) {Φ N ν : Matrix n n k} {Q : ℕ} {w : ℤ} (pure : IsPure Φ N Q w) (two : 2 ≤ Q)
    (rel : N * Φ = (Q : k) • (Φ * N)) (ne : ν ≠ 0) (a : Commute ν Φ) (b : Commute ν N) :
    ∃ (j : ℕ) (v : n → k), N ^ (j + 1) *ᵥ v = 0 ∧ ∀ y, N ^ (j + 1) *ᵥ y ≠ N ^ j *ᵥ ν *ᵥ v := by
  have hQ : Q ≠ 0 := by omega
  obtain ⟨j, ⟨v₀, mem, hv⟩, top⟩ := exists_top_weight e pure two ne b
  obtain ⟨y, hy, eq⟩ := (pure.2 (j + 2)).surjOn (pow_mulVec_mem hQ rel (j + 1) (j := w - (j + 2 : ℕ)) (by push_cast; ring) mem)
  have prim : N ^ (j + 1) *ᵥ (v₀ - N *ᵥ y) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, ← pow_succ, ← eq, sub_self]
  have same : ν *ᵥ (v₀ - N *ᵥ y) = ν *ᵥ v₀ := by
    rw [mulVec_sub, mulVec_mulVec, b.eq, ← mulVec_mulVec, top y hy, mulVec_zero, sub_zero]
  have mem' : ν *ᵥ v₀ ∈ weightPart Φ Q (w + j) := ReciprocityAllWeights.WeightMonodromy₂.mulVec_mem a.symm.eq mem
  refine ⟨j, v₀ - N *ᵥ y, prim, fun x hx => hv ?_⟩
  have low : N ^ (j + 1) *ᵥ x ∈ weightPart Φ Q (w - j) := by
    rw [hx, same]
    exact (pure.2 j).mapsTo mem'
  obtain ⟨x', hx', eq'⟩ := exists_mem_pow_mulVec_eq e pure two rel (j + 1) (i := w + (j + 2 : ℕ)) (by push_cast; ring) low
  have kill : N ^ (j + 2) *ᵥ x' = 0 := by
    rw [pow_succ' N (j + 1), ← mulVec_mulVec, eq', hx, mulVec_mulVec _ N, ← pow_succ', mulVec_mulVec _ _ ν, ← (b.pow_right (j + 1)).eq,
      ← mulVec_mulVec, prim, mulVec_zero]
  have zero : x' = 0 := (pure.2 (j + 2)).injOn hx' (zero_mem _) (kill.trans (mulVec_zero _).symm)
  refine (pure.2 j).injOn mem' (zero_mem _) ?_
  rw [← same, ← hx, ← eq', zero, mulVec_zero, mulVec_zero]

theorem commute_sum {R : Type} [Ring R] {N P : R} {j : ℕ} (left : N ^ (j + 1) * P = 0) (right : P * N ^ (j + 1) = 0) :
    Commute (∑ i ∈ Finset.range (j + 1), N ^ i * P * N ^ (j - i)) N := by
  have h₀ : N ^ 0 * P * N ^ (j - 0) * N = 0 := by rw [pow_zero, one_mul, Nat.sub_zero, mul_assoc, ← pow_succ, right]
  have h₁ : N * (N ^ j * P * N ^ (j - j)) = 0 := by rw [← mul_assoc, ← mul_assoc, ← pow_succ', left, zero_mul]
  change _ * N = N * _
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_range_succ', Finset.sum_range_succ, h₀, h₁]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have : j - i = j - (i + 1) + 1 := by have := Finset.mem_range.1 hi; omega
  rw [this, pow_succ' N i, pow_succ N (j - (i + 1))]
  simp only [mul_assoc]

omit [CharZero k] in
theorem trace_mul_sum {N ν : Matrix n n k} (b : Commute ν N) (P : Matrix n n k) (j : ℕ) :
    (ν * ∑ i ∈ Finset.range (j + 1), N ^ i * P * N ^ (j - i)).trace = ((j + 1 : ℕ) : k) * (N ^ j * (ν * P)).trace := by
  have term : ∀ i ∈ Finset.range (j + 1), (ν * (N ^ i * P * N ^ (j - i))).trace = (N ^ j * (ν * P)).trace := fun i hi => by
    have : j - i + i = j := by have := Finset.mem_range.1 hi; omega
    rw [← mul_assoc, trace_mul_comm, ← mul_assoc ν, (b.pow_right i).eq, mul_assoc (N ^ i), ← mul_assoc (N ^ (j - i)), ← pow_add, this]
  rw [Finset.mul_sum, trace_sum, Finset.sum_congr rfl term, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem exists_commute_trace_ne_zero (e : k →+* ℂ) {Φ N ν : Matrix n n k} {Q : ℕ} {w : ℤ} (pure : ReciprocityAllWeights.WeightMonodromy₂.IsPure Φ N Q w) (two : 2 ≤ Q)
    (rel : N * Φ = (Q : k) • (Φ * N)) (ne : ν ≠ 0) (a : Commute ν Φ) (b : Commute ν N) : ∃ z, Commute z N ∧ (ν * z).trace ≠ 0 := by
  obtain ⟨j, v, prim, out⟩ := exists_primitive e pure two rel ne a b
  obtain ⟨f, hf, bot⟩ := (LinearMap.range (N ^ (j + 1)).mulVecLin).exists_dual_map_eq_bot_of_notMem (x := N ^ j *ᵥ ν *ᵥ v)
    (fun ⟨y, hy⟩ => out y hy) inferInstance
  obtain ⟨g, rfl⟩ := (dotProductEquiv k n).surjective f
  have hg : g ⬝ᵥ N ^ j *ᵥ ν *ᵥ v ≠ 0 := hf
  have row : g ᵥ* N ^ (j + 1) = 0 := by
    ext i
    have : g ⬝ᵥ N ^ (j + 1) *ᵥ Pi.single i 1 = 0 := LinearMap.le_ker_iff_map.2 bot ⟨Pi.single i 1, rfl⟩
    rwa [dotProduct_mulVec, dotProduct_single, mul_one] at this
  refine ⟨_, commute_sum (P := vecMulVec v g) (j := j) ?_ ?_, ?_⟩
  · rw [mul_vecMulVec, prim, zero_vecMulVec]
  · rw [vecMulVec_mul, row, vecMulVec_zero]
  · rw [trace_mul_sum b, mul_vecMulVec, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    exact mul_ne_zero (Nat.cast_ne_zero.2 j.succ_ne_zero) hg

omit [CharZero k] in
theorem trace_special : ((1 : Matrix (Fin 2) (Fin 2) k) * ∑ i ∈ Finset.range (1 + 1),
    !![0, 0; 1, 0] ^ i * vecMulVec ![1, 0] ![0, 1] * !![0, 0; 1, 0] ^ (1 - i)).trace = 2 := by
  rw [trace_mul_sum (Commute.one_left _), one_mul, pow_one, mul_vecMulVec, trace_vecMulVec]
  simp [dotProduct, mulVec, Fin.sum_univ_two]

end ReciprocityAllWeights.FrobeniusSemisimplicity₂
