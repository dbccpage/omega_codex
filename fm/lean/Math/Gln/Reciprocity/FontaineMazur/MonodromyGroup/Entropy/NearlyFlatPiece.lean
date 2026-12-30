import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Entropy.LevelClosure

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open CompleteMetricLattice

namespace Coefficients

variable {Λ : DepthSpace} {H : Ground Λ} (𝓡 : Coefficients H) {y A R T T' : H.Sub} {q σ t ε : ℝ} {M m : ℕ}

def entropy (q : ℝ) (M : ℕ) (y : H.Sub) : ℝ := (∑ i ∈ Finset.range M, relVal y (𝓡.hull y (q ^ (i + 1)))) / val y

theorem entropy_nonneg : 0 ≤ 𝓡.entropy q M y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => relVal_nonneg _ _) (val_nonneg _)

theorem entropy_le (room : Roomy y) (pos : 0 < val y) (hq : q ∈ Icc 0 1) (hε : 0 ≤ ε) (hR : R ∈ 𝓡.carrier)
    (small : q ^ m * val R ≤ ε * val y) (holds : relVal (H.tensor.left y) R ≤ ε * val y) :
    𝓡.entropy q M y ≤ m + M * (2 * ε) := by
  have each (i : ℕ) : relVal y (𝓡.hull y (q ^ (i + 1))) ≤ (if i < m then val y else 0) + 2 * ε * val y := by
    split_ifs with lt
    · unfold relVal; nlinarith [val_nonneg (y ⊓ 𝓡.hull y (q ^ (i + 1)))]
    · have := ((𝓡.isHull y (q ^ (i + 1))).left room).cost_relVal_le_mul_val_add_relVal (pow_nonneg hq.1 _) hR
      rw [Tensor.relVal_left, H.dim_eq] at this
      nlinarith [val_nonneg R, pow_le_pow_of_le_one hq.1 hq.2 (show m ≤ i + 1 by omega)]
  have card : (((Finset.range M).filter (· < m)).card : ℝ) ≤ m := by
    exact_mod_cast (Finset.card_le_card (t := .range m) fun i h => by simp_all).trans_eq (Finset.card_range m)
  rw [entropy, div_le_iff₀ pos]
  refine (Finset.sum_le_sum fun i _ => each i).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  nlinarith

structure IsPiece (σ t : ℝ) (y A T' T R : H.Sub) : Prop where
  pos : 0 < t
  mem_lower : T' ∈ 𝓡.carrier
  mem_upper : T ∈ 𝓡.carrier
  mem : R ∈ 𝓡.carrier
  le : T' ≤ T
  upper : 𝓡.IsHull (H.tensor.left y) t (H.tensor.left T)
  lower : 𝓡.IsHull (H.tensor.left y) ((1 + σ) * t) (H.tensor.left T')
  holds : relVal (H.tensor.left (y ⊓ T) ⊓ H.tensor.right A) R ≤ σ * relVal (y ⊓ T) T'
  small : t * relVal R (H.tensor.left T') ≤ val A * relVal (y ⊓ T) T'

theorem exists_isPiece (room : Roomy y) (hσ : 0 < σ) (hA : 0 < val A) (deep : (1 + σ)⁻¹ ^ M ≤ val y / 2)
    (flat : 𝓡.entropy (1 + σ)⁻¹ M (H.tensor.left y ⊓ H.tensor.right A) ≤ 𝓡.entropy (1 + σ)⁻¹ M y + σ / 4) :
    ∃ t T' T R, 𝓡.IsPiece σ t y A T' T R ∧ val y / (4 * M) ≤ relVal (y ⊓ T) T' := by
  have le_one (S : H.Sub) : val S ≤ 1 := (val_le_mass S).trans_eq H.dim_eq
  set q := (1 + σ)⁻¹ with hq
  have q_pos : 0 < q := by positivity
  have pos : 0 < val y := by linarith [pow_pos q_pos M]
  have hM : M ≠ 0 := by rintro rfl; linarith [le_one y, pow_zero q]
  have step (i : ℕ) : (1 + σ) * q ^ (i + 1) = q ^ i := by rw [pow_succ, hq]; field_simp
  set z := H.tensor.left y ⊓ H.tensor.right A with hz
  let T (i : ℕ) := 𝓡.hull y (q ^ i)
  let R (i : ℕ) := 𝓡.hull z (q ^ i)
  have hT (i) : 𝓡.IsHull y (q ^ i) (T i) := 𝓡.isHull ..
  have hR (i) : 𝓡.IsHull z (q ^ i) (R i) := 𝓡.isHull ..
  have nested (i) : T i ≤ T (i + 1) := (hT i).mono (hT _) le_rfl (by rw [← step i]; nlinarith [pow_pos q_pos (i + 1)])
  have inside (i) : H.tensor.left (y ⊓ T i) ⊓ H.tensor.right A ⊓ R i = z ⊓ R i := by
    have := (hR i).mono ((hT i).left room) inf_le_left le_rfl
    rw [InfHomClass.map_inf, hz]; order
  let e (i : ℕ) := relVal (H.tensor.left (y ⊓ T i) ⊓ H.tensor.right A) (R i)
  have loss (i) : e i = relVal z (R i) - val A * relVal y (T i) := by
    simp only [e, relVal, inside, hz, Tensor.val_inf]; ring
  have size (i) : relVal (y ⊓ T (i + 1)) (T i) = relVal y (T i) - relVal y (T (i + 1)) := by
    simp only [relVal, inf_assoc, inf_eq_right.2 (nested i)]; ring
  have total : ∑ i ∈ Finset.range M, e (i + 1) ≤ σ / 4 * val y := by
    rw [entropy, entropy, show val z = val y * val A from Tensor.val_inf .., div_le_iff₀ (by positivity), add_mul,
      ← mul_assoc, div_mul_cancel₀ _ pos.ne'] at flat
    simp only [loss, Finset.sum_sub_distrib, ← Finset.mul_sum]
    nlinarith [mul_le_of_le_one_right (mul_pos hσ pos).le (le_one A)]
  have last : relVal y (T M) ≤ val y / 2 := by
    have := (hT M).cost_relVal_le_mul_val_add_relVal (pow_pos q_pos M).le 𝓡.top
    rw [relVal_eq_zero_iff.2 le_top] at this
    nlinarith [le_one ⊤, pow_pos q_pos M]
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 hM)
    (f := fun i => e (i + 1) + σ * (val y / (4 * M))) (g := fun i => σ * relVal (y ⊓ T (i + 1)) (T i)) (by
      have first : relVal y (T 0) = val y := by simp [T, hull_one, relVal, val_bot]
      have : M * (σ * (val y / (4 * M))) = σ / 4 * val y := by field_simp
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, this, ← Finset.mul_sum]
      simp only [size]
      rw [Finset.sum_range_sub' fun i => relVal y (T i), first]
      nlinarith)
  refine ⟨q ^ (i + 1), T i, T (i + 1), R (i + 1), ⟨by positivity, (hT _).mem, (hT _).mem, (hR _).mem, nested i,
    (hT _).left room, step i ▸ (hT i).left room, (le_add_of_nonneg_right (by positivity)).trans hi, ?_⟩,
    le_of_mul_le_mul_left ((le_add_of_nonneg_left (relVal_nonneg _ _)).trans hi) hσ⟩
  refine ((hR _).le_relVal (𝓡.left (hT i).mem)).trans ?_
  rw [← inside, mul_comm, ← H.tensor.relVal_inf_left]
  exact relVal_mono inf_le_left le_rfl

variable {𝓡}

theorem IsPiece.dist_le (h : 𝓡.IsPiece σ t y A T' T R) (hσ : 0 ≤ σ) :
    dist (H.tensor.left y ⊓ R ⊔ H.tensor.left T') (H.tensor.left T' ⊔ H.tensor.left (y ⊓ T) ⊓ H.tensor.right A) ≤
      3 * σ * relVal (y ⊓ T) T' := by
  have large := h.lower.relVal_le h.mem
  rw [relVal_eq_val_sup_sub, Tensor.val_left] at large
  have holds := (relVal_sup_sup_le (H.tensor.left (y ⊓ T) ⊓ H.tensor.right A) (R ⊓ H.tensor.left y) (H.tensor.left T'))
  rw [relVal_inf_eq_of_le (inf_le_left.trans (H.tensor.left_mono inf_le_left)), inf_comm R, sup_comm] at holds
  have diff := val_sub_val (H.tensor.left y ⊓ R ⊔ H.tensor.left T')
    (H.tensor.left T' ⊔ H.tensor.left (y ⊓ T) ⊓ H.tensor.right A)
  rw [Tensor.val_subquotientTensor] at diff
  rw [dist_eq_relVal_add_relVal]
  nlinarith [h.holds, h.small, mul_le_mul_of_nonneg_left h.small hσ,
    mul_le_of_le_one_right (mul_nonneg hσ (relVal_nonneg (y ⊓ T) T')) ((val_le_mass A).trans_eq H.dim_eq)]

end Coefficients

end FontaineMazurTheory.Monodromy
