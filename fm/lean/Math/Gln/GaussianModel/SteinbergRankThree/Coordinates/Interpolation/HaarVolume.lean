import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Nodes

noncomputable section

namespace SteinbergRankThree.Coordinates
open MeasureTheory Metric Set

variable [Datum] {S T : Set Row} {m s : ℕ} {r : ℝ}

namespace RowVol

local instance : MeasurableSpace ℚ_[ℓ] := borel _

local instance : BorelSpace ℚ_[ℓ] := ⟨rfl⟩

theorem one_lt : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt

theorem pos : (0 : ℝ) < ℓ := one_pos.trans one_lt

def line : Measure ℚ_[ℓ] := .addHaarMeasure ⟨⟨closedBall 0 1, isCompact_closedBall ..⟩, 0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ one_pos)⟩

instance : line.IsAddHaarMeasure := Measure.isAddHaarMeasure_addHaarMeasure _

abbrev haar : Measure Row := .pi fun _ => line

def _root_.SteinbergRankThree.Coordinates.rowVol (S : Set Row) : ℝ := haar.real S

theorem nonneg (S) : 0 ≤ rowVol S := measureReal_nonneg

@[simp] theorem empty : rowVol ∅ = 0 := measureReal_empty

theorem mono (l : S ⊆ T) (b : T ⊆ closedBall 0 r) : rowVol S ≤ rowVol T := measureReal_mono l (isBounded_closedBall.subset b).measure_lt_top.ne

theorem translate (x : Row) (S) : rowVol ((· - x) ⁻¹' S) = rowVol S := by
  simp only [sub_eq_add_neg, rowVol, Measure.real, measure_preimage_add_right]

theorem box (r : Fin 3 → ℝ) : rowVol (.pi univ fun j => closedBall 0 (r j)) = ∏ j, line.real (closedBall 0 (r j)) := by
  simp [rowVol, Measure.real]

theorem cube (p : 0 ≤ r) : rowVol (closedBall 0 r) = line.real (closedBall 0 r) ^ 3 := by
  rw [closedBall_pi _ p]; simpa using box fun _ => r

open Classical in
theorem eq_count' (c : S ⊆ levelSubgroup₈ m) (h : ∀ x ∈ S, ∀ y, ‖y - x‖ ≤ (ℓ : ℝ) ^ m / ℓ ^ s → y ∈ S) :
    rowVol S = Nat.count (node m · ∈ S) (ℓ ^ (3 * s)) * rowVol (closedBall 0 (ℓ ^ m / ℓ ^ s)) := by
  have e : S = ⋃ k ∈ (Finset.range (ℓ ^ (3 * s))).filter (node m · ∈ S), closedBall (node m k) (ℓ ^ m / ℓ ^ s) := by
    ext x
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_range, mem_closedBall_iff_norm]
    refine ⟨fun a => ?_, fun ⟨k, a, b⟩ => h _ a.2 _ b⟩
    obtain ⟨k, l, b⟩ := exists_node (c a) s
    exact ⟨k, ⟨l, h _ a _ (by rwa [norm_sub_rev])⟩, b⟩
  conv_lhs => rw [e]
  rw [rowVol, measureReal_biUnion_finset _ (fun _ _ => measurableSet_closedBall) fun _ _ => measure_closedBall_lt_top.ne,
    Nat.count_eq_card_filter_range, ← nsmul_eq_mul, ← Finset.sum_const]
  · refine Finset.sum_congr rfl fun k _ => .trans (congrArg _ ?_) (translate (node m k) _)
    ext; simp [dist_eq_norm]
  · intro k a i b n
    simp only [Finset.coe_filter, Finset.mem_range] at a b
    refine disjoint_left.2 fun x u v => n ((norm_node_sub_le (m := m).1 ?_).eq_of_lt_of_lt a.1 b.1)
    rw [← dist_eq_norm]
    exact (IsUltrametricDist.dist_triangle_max _ x _).trans (max_le (mem_closedBall'.1 u) v)

theorem coe_levelSubgroup_eq_closedBall (m) : (levelSubgroup₈ m : Set Row) = closedBall 0 (ℓ ^ m) := by ext; simp [mem_rowBall_iff_norm_le]

theorem mem_rowBall_of_norm_sub_le {x y : Row} (h : x ∈ levelSubgroup₈ m) (l : ‖y - x‖ ≤ (ℓ : ℝ) ^ m / ℓ ^ s) : y ∈ levelSubgroup₈ m := by
  simpa using add_mem h (mem_rowBall_iff_norm_le.2 (l.trans (div_le_self (by positivity) (one_le_pow₀ one_lt.le))))

theorem ball (m s : ℕ) : rowVol (closedBall 0 (ℓ ^ m / ℓ ^ s)) = (ℓ ^ m / ℓ ^ s) ^ 3 := by
  classical
  have p := pos
  have e (s : ℕ) : rowVol (levelSubgroup₈ m) = ℓ ^ (3 * s) * rowVol (closedBall 0 (ℓ ^ m / ℓ ^ s)) := by
    simpa [node_mem] using eq_count' (m := m) (s := s) subset_rfl fun _ h _ => mem_rowBall_of_norm_sub_le h
  have o : line (closedBall 0 1) = 1 := Measure.addHaarMeasure_self (G := ℚ_[ℓ])
  have := (e s).symm.trans (e m)
  rw [div_self (by positivity), cube zero_le_one, Measure.real, o] at this
  rw [div_pow, eq_div_iff (by positivity), ← pow_mul', ← pow_mul', mul_comm, this]; simp

theorem rowVol_rowBall (m) : rowVol (levelSubgroup₈ m) = ℓ ^ (3 * m) := by simpa [coe_levelSubgroup_eq_closedBall, pow_mul'] using ball m 0

theorem ball_zpow (j : ℤ) : rowVol (closedBall 0 (ℓ ^ j)) = (ℓ ^ j) ^ 3 := by
  rw [← Int.toNat_sub_toNat_neg j, zpow_sub₀ pos.ne', zpow_natCast, zpow_natCast, ball]

open Classical in
theorem eq_count (c : S ⊆ levelSubgroup₈ m) (h : ∀ x ∈ S, ∀ y, ‖y - x‖ ≤ (ℓ : ℝ) ^ m / ℓ ^ s → y ∈ S) :
    rowVol S = Nat.count (node m · ∈ S) (ℓ ^ (3 * s)) * (ℓ ^ m / ℓ ^ s) ^ 3 := by rw [eq_count' c h, ball]

theorem ball_bounds (p : 0 ≤ r) : (r / ℓ) ^ 3 ≤ rowVol (closedBall 0 r) ∧ rowVol (closedBall 0 r) ≤ r ^ 3 := by
  obtain rfl | p := p.eq_or_lt
  · simp [rowVol, Measure.real]
  obtain ⟨j, a, b⟩ := exists_mem_Ico_zpow p one_lt
  have q := pos
  have e : closedBall (0 : ℚ_[ℓ]) r = closedBall 0 (ℓ ^ j) := by
    ext x; simp only [mem_closedBall_zero_iff]
    exact ⟨fun h => (Padic.norm_le_pow_iff_norm_lt_pow_add_one ..).2 (h.trans_lt b), fun h => h.trans a⟩
  rw [cube p.le, e, ← cube (by positivity), ball_zpow]
  rw [zpow_add_one₀ q.ne', ← div_lt_iff₀ q] at b
  constructor <;> gcongr

theorem line_norm {c : ℚ_[ℓ]} (n : c ≠ 0) : line.real (closedBall 0 ‖c‖) = ‖c‖ := by
  refine (pow_left_inj₀ measureReal_nonneg (norm_nonneg _) three_ne_zero).1 ?_
  rw [← cube (norm_nonneg _), Padic.norm_eq_zpow_neg_valuation n, ball_zpow]

open Matrix

theorem vecMul_of {γ : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]} (d : γ.det ≠ 0) (n : rowVol T ≠ 0) (h : ‖γ.det‖ * rowVol ((· ᵥ* γ) ⁻¹' T) = rowVol T) (S) :
    ‖γ.det‖ * rowVol ((· ᵥ* γ) ⁻¹' S) = rowVol S := by
  let e : Row ≃L[ℚ_[ℓ]] Row := (LinearEquiv.ofInjectiveEndo γ.vecMulLinear
    (vecMul_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit))).toContinuousLinearEquiv
  have k (S) : rowVol ((· ᵥ* γ) ⁻¹' S) = (haar.map e).addHaarScalarFactor haar * rowVol S := by
    have a : haar.map e S = haar ((· ᵥ* γ) ⁻¹' S) := e.toHomeomorph.toMeasurableEquiv.map_apply S
    rw [rowVol, Measure.real, ← a]
    conv_lhs => rw [(haar.map e).isAddLeftInvariant_eq_smul haar]
    simp [rowVol, Measure.real]
  rw [k, ← mul_assoc] at h ⊢
  rw [(mul_eq_right₀ n).1 h, one_mul]

theorem vecMul {γ : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]} (d : γ.det ≠ 0) : ∀ S, ‖γ.det‖ * rowVol ((· ᵥ* γ) ⁻¹' S) = rowVol S := by
  have n {r : Fin 3 → ℝ} (p : ∀ j, 0 < r j) : rowVol (.pi univ fun j => closedBall 0 (r j)) ≠ 0 := by
    rw [box]
    exact (Finset.prod_pos fun j _ => ENNReal.toReal_pos (measure_closedBall_pos _ _ (p j)).ne' measure_closedBall_lt_top.ne).ne'
  refine diagonal_transvection_induction_of_det_ne_zero (fun γ => ∀ S, ‖γ.det‖ * rowVol ((· ᵥ* γ) ⁻¹' S) = rowVol S) γ d ?_ ?_ ?_
  · intro c d
    have z (j) : c j ≠ 0 := Finset.prod_ne_zero_iff.1 (det_diagonal (d := c) ▸ d) j (Finset.mem_univ _)
    refine vecMul_of d (n fun j => norm_pos_iff.2 (z j)) ?_
    have e : (· ᵥ* diagonal c) ⁻¹' (.pi univ fun j => closedBall 0 ‖c j‖) = (levelSubgroup₈ 0 : Set Row) := by
      ext x; simp [vecMul_diagonal, mem_rowBall_iff_norm_le, pi_norm_le_iff_of_nonneg, z]
    simp [e, rowVol_rowBall, box, line_norm (z _)]
  · rintro ⟨i, j, d, c⟩
    refine vecMul_of (by simp [d]) (n (r := fun k => if k = j then ‖c‖ + 1 else 1) fun k => by positivity) ?_
    rw [TransvectionStruct.det, norm_one, one_mul]
    congr 1
    have e (x : Row) (k) : (x ᵥ* transvection i j c) k = x k + if k = j then x i * c else 0 := by
      rw [transvection, vecMul_add, vecMul_one]
      simp [Matrix.vecMul, dotProduct, single_apply, ite_and, eq_comm]
    ext x
    simp only [mem_preimage, mem_univ_pi, mem_closedBall_zero_iff, TransvectionStruct.toMatrix_mk, e]
    have a (h : ‖x i‖ ≤ 1) (k) : ‖if k = j then x i * c else 0‖ ≤ if k = j then ‖c‖ + 1 else 1 := by
      split_ifs
      · grw [norm_mul, h]; simp
      · simp
    refine ⟨fun h k => ?_, fun h k => (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h k) (a (by simpa [d] using h i) k))⟩
    simpa only [add_neg_cancel_right] using
      (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h k) ((norm_neg _).trans_le (a (by simpa [d] using h i) k)))
  · intro a b _ _ h h' S
    rw [← h' S, ← h ((· ᵥ* b) ⁻¹' S), det_mul, norm_mul, preimage_preimage]
    simp only [vecMul_vecMul]; ring

end RowVol

end SteinbergRankThree.Coordinates
