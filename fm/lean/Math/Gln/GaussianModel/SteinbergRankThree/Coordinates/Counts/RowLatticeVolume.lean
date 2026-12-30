import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Nodes
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.SimpleAlgebra
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

noncomputable section

namespace SteinbergRankThree.Coordinates.RowVolume
open MeasureTheory Matrix
open scoped Pointwise

variable [Datum] [MeasurableSpace Row] [BorelSpace Row] (μ : Measure Row) [μ.IsAddHaarMeasure]

theorem eq_card_mul {H C : AddSubgroup Row} (o : IsOpen (H : Set Row)) (l : H ≤ C) {S : Type} [Fintype S] (b : S → Row) (mem : ∀ s, b s ∈ C)
    (inj : ∀ s t, b s - b t ∈ H → s = t) (cover : ∀ x ∈ C, ∃ s, x - b s ∈ H) : μ.real C = Fintype.card S * μ.real H := by
  have e : (C : Set Row) = ⋃ s, (· + -b s) ⁻¹' H := Set.ext fun x => by
    simpa [← sub_eq_add_neg] using Iff.intro (cover x) fun ⟨s, h⟩ => by simpa using add_mem (l h) (mem s)
  rw [Measure.real, e, measure_iUnion _ fun _ => o.measurableSet.preimage (by fun_prop)]
  · simp [Measure.real]
  · exact fun s t n => Set.disjoint_left.2 fun x h k => n (inj s t (by convert H.sub_mem k h using 1; dsimp only; abel))

omit [MeasurableSpace Row] [BorelSpace Row] in
theorem coe_rowLevelSubgroup (m : ℕ) : (levelSubgroup₈ m : Set Row) = Metric.closedBall 0 (ℓ ^ m) := Set.ext fun _ => mem_closedBall_zero_iff.symm

omit [MeasurableSpace Row] [BorelSpace Row] in
theorem isOpen_rowBall (m : ℕ) : IsOpen (levelSubgroup₈ m : Set Row) := coe_rowLevelSubgroup m ▸ IsUltrametricDist.isOpen_closedBall _ (by simp [NeZero.ne])

scoped instance : ContinuousConstSMul (GL (Fin 3) ℚ_[ℓ]) Row := ⟨fun g => (continuous_const (y := g.1)).matrix_mulVec continuous_id⟩

def char : GL (Fin 3) ℚ_[ℓ] →* ℝ := NNReal.toRealHom.toMonoidHom.comp (distribHaarChar Row)

theorem smul_eq_char (g : GL (Fin 3) ℚ_[ℓ]) (s : Set Row) : μ.real (g • s) = char g * μ.real s := by
  simp [Measure.real, ← distribHaarChar_mul, char]

theorem ball_eq_char (c : ℚ_[ℓ]ˣ) : μ.real (Metric.closedBall 0 ‖c.1‖) = char (.scalar _ c) * μ.real (levelSubgroup₈ 0) := by
  rw [← smul_eq_char, coe_rowLevelSubgroup, pow_zero]
  have := smul_closedBall' c.ne_zero (0 : Row) 1
  rw [smul_zero, mul_one] at this
  rw [← this, ← Set.image_smul, ← Set.image_smul]; congr! 2 with x
  simp [Units.smul_def]

omit [BorelSpace Row] in
theorem measureReal_rowBall_pos (m) : 0 < μ.real (levelSubgroup₈ m) :=
  ENNReal.toReal_pos ((isOpen_rowBall m).measure_ne_zero μ ⟨0, zero_mem _⟩) (coe_rowLevelSubgroup m ▸ measure_closedBall_lt_top.ne)

theorem char_scalar (c : ℚ_[ℓ]ˣ) : char (.scalar _ c) = ‖c.1‖ ^ 3 := by
  let μ : Measure Row := .addHaar
  have p := (measureReal_rowBall_pos μ 0).ne'
  let u : ℚ_[ℓ]ˣ := (Units.mk0 ℓ (NeZero.ne _))⁻¹
  have n : ‖u.1‖ = ℓ := by simp [u]
  have k : char (.scalar _ u) = ℓ ^ 3 := mul_right_cancel₀ p <| by
    rw [← ball_eq_char, n, ← pow_one (ℓ : ℝ), ← coe_rowLevelSubgroup, eq_card_mul μ (isOpen_rowBall 0) (rowBall_mono zero_le_one) (fun k : Fin (ℓ ^ 3) => node 1 k)
      (fun _ => node_mem ..)]
    · simp
    · exact fun s t h => Fin.ext (((norm_node_sub_le (m := 1) (s := 1)).1 (by simpa [mem_rowBall_iff_norm_le] using h)).eq_of_lt_of_lt s.2 t.2)
    · exact fun x h => let ⟨k, l, h⟩ := exists_node h 1; ⟨⟨k, l⟩, by simpa [mem_rowBall_iff_norm_le] using h⟩
  have e : ‖c.1‖ = ‖(u ^ (-c.1.valuation)).1‖ := by rw [Units.val_zpow_eq_zpow_val, norm_zpow, n, Padic.norm_eq_zpow_neg_valuation c.ne_zero]
  apply mul_right_cancel₀ p
  rw [← ball_eq_char, e, ball_eq_char, map_zpow, map_zpow, k, Units.val_zpow_eq_zpow_val, norm_zpow, n, ← zpow_natCast, zpow_comm, zpow_natCast]

theorem char_eq (g : GL (Fin 3) ℚ_[ℓ]) : char g = ‖g.1.det‖ := by
  have k (g : GL (Fin 3) ℚ_[ℓ]) (h : g.1.det = 1) : char g = 1 := by
    obtain ⟨s, rfl⟩ : ∃ s, SpecialLinearGroup.toGL s = g := ⟨⟨g, h⟩, Units.ext rfl⟩
    exact congrArg Units.val (SL3.map_eq_one (char.comp SpecialLinearGroup.toGL).toHomUnits s)
  have h := k (g ^ 3 * .scalar _ g.det⁻¹) (by simp [g.det_ne_zero, -map_inv])
  rw [map_mul, map_inv, map_inv, char_scalar, map_pow] at h
  exact (pow_left_inj₀ (NNReal.coe_nonneg _) (norm_nonneg _) three_ne_zero).1 (eq_of_mul_inv_eq_one h)

theorem measureReal_levelSubgroup (m : ℕ) : μ.real (levelSubgroup₈ m) = ℓ ^ (3 * m) * μ.real (levelSubgroup₈ 0) := by
  simpa [char_scalar, coe_rowLevelSubgroup, pow_mul', -map_pow, -map_inv] using ball_eq_char μ ((Units.mk0 (ℓ : ℚ_[ℓ]) (NeZero.ne _))⁻¹ ^ m)

theorem image_vecMul {γ : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]} (d : γ.det ≠ 0) (s : Set Row) : μ.real ((· ᵥ* γ) '' s) = ‖γ.det‖ * μ.real s := by
  have h := smul_eq_char μ (.mkOfDetNeZero γᵀ (by simpa)) s
  rw [char_eq, ← Set.image_smul] at h
  simp only [← mulVec_transpose]
  rwa [← det_transpose γ]

end SteinbergRankThree.Coordinates.RowVolume
