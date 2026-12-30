import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.LatticeReturns
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.RealFiniteParts

noncomputable section
namespace SteinbergRankThree.Gauss.Count.Points
open Filter Topology MeasureTheory Set
open scoped MatrixGroups ENNReal Pointwise

theorem norm_of_lt {p N : ℕ} [P : Fact p.Prime] (n : N ≠ 0) (l : N < p) : ‖(N : ℚ_[p])‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.2 (Nat.coprime_of_lt_prime n l P.out)

variable [Datum]

theorem eventually_sl_mem {U : Set G} (h : U ∈ 𝓝 1) : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {s : Split ℚ_[p]}, s.Integral → ∀ k ∈ integers p, s.sl k ∈ U := by
  obtain ⟨N, n, sub⟩ := G.exists_level_subset h
  filter_upwards [eventually_gt_atTop N] with p l _ s i k m using sub (i.sl_mem_level (mem_integers.1 m) (norm_of_lt n l))

theorem eventually_slAt_mem {C : Set G} (c : IsCompact C) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {s : Split ℚ_[p]}, s.Integral → ∀ g ∈ C, s.slAt g ∈ integers p := by
  obtain ⟨F, -, cover⟩ := Separation.exists_cosets one_ne_zero (c.image (f := (·.1.1)) (by fun_prop))
  choose N n m using Separation.exists_nsmul_mem_multiples one_ne_zero
  filter_upwards [F.eventually_all.2 fun f _ => eventually_gt_atTop (N f)] with p l _ s int g h
  obtain ⟨f, a, b⟩ := cover _ ⟨g, h, rfl⟩
  refine mem_integers.2 fun i j => ?_
  have k := int.norm_mat_le (m f) i j
  rw [map_nsmul, Matrix.smul_apply, nsmul_eq_mul, norm_mul, norm_of_lt (n f) (l f a), one_mul] at k
  simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le k (int.norm_mat_le b i j))

theorem eventually_volume_le {C : Set G} (c : IsCompact C) {η : ℝ} (h : 0 < η) : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {s : Split ℚ_[p]}, s.Integral →
    volume.real (C ∩ {w | ‖(s.slAt w).1 0 0‖ < 1}) ≤ η := by
  obtain ⟨U, cU, n⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨R, large⟩ := exists_lt_nsmul (half_pos h) (volume.real (C * U))
  filter_upwards [eventually_sl_mem n, eventually_slAt_mem c, eventually_ge_atTop R] with p small int l _ s i
  have add {a b : ℚ_[p]} (x : ‖a‖ < 1) (y : ‖b‖ < 1) : ‖a + b‖ < 1 := (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt x y)
  let S (a b : ℕ) := C ∩ ({w | ‖(s.slAt w).1 0 0‖ < 1} ∩ {w | 1 ≤ ‖(s.slAt w).1 0 1 * a + (s.slAt w).1 0 2 * b‖})
  have k (a b) : volume.real (S a b) ≤ η / 2 := by
    have := card_mul_le (S := S a b) (W := C * U) (fun t : Fin R => s.sl (lower ((t * a : ℕ), (t * b : ℕ))))
      (c.measurableSet.inter ((isOpen_lt (by fun_prop) continuous_const).measurableSet.inter (isClosed_le continuous_const (by fun_prop)).measurableSet))
      (fun g m t => mul_mem_mul m.1 (small i _ (lower_mem (IsUltrametricDist.norm_natCast_le_one ..) (IsUltrametricDist.norm_natCast_le_one ..))))
      fun g m t u k => by
        have : ‖((t - u : ℤ) : ℚ_[p])‖ < 1 := (le_mul_of_one_le_right (norm_nonneg _) m.2.2).trans_lt (by
          refine le_of_eq ?_ |>.trans_lt (add k.2.1 ((norm_neg _).trans_lt m.2.1))
          simp only [← norm_mul, map_mul, map_inv, s.slAt_sl, inv_lower, ← lower_add]
          congr 1; simp [val_lower, Matrix.mul_apply, Fin.sum_univ_three]; ring)
        exact Fin.ext ((Nat.modEq_of_dvd (Padic.norm_intCast_lt_one_iff.1 this)).eq_of_lt_of_lt (by omega) (by omega)).symm
    replace : R * volume.real (S a b) ≤ volume.real (C * U) := by simpa [Measure.real] using ENNReal.toReal_mono (c.mul cU).measure_ne_top this
    exact (lt_of_mul_lt_mul_left (this.trans_lt (by simpa using large)) R.cast_nonneg).le
  refine (measureReal_mono (s₂ := S 1 0 ∪ S 0 1) (fun w m => ?_) (measure_ne_top_of_subset (by simp [S]) c.measure_ne_top)).trans
    ((measureReal_union_le ..).trans (by linarith [k 1 0, k 0 1]))
  refine by_contra fun no => ?_
  have mul (j) (h : ‖(s.slAt w).1 0 j‖ < 1) : ‖(s.slAt w).1 0 j * (s.slAt w)⁻¹.1 j 0‖ < 1 :=
    (norm_mul ..).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) (mem_integers.1 (inv_mem (int i w m.1)) j 0)).trans_lt h)
  have : ‖(s.slAt w * (s.slAt w)⁻¹).1 0 0‖ < 1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
    exact add (add (mul 0 m.2) (mul 1 (not_le.1 fun l => no (.inl ⟨m.1, m.2, by simpa using l⟩)))) (mul 2 (not_le.1 fun l => no (.inr ⟨m.1, m.2, by simpa using l⟩)))
  simp at this

theorem exists_weight {f : G → ℝ} (b : Bump f) {B} (lt : B < ∫ g, f g) : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] {s : Split ℚ_[p]}, s.Integral →
    ∃ Θ, Bump Θ ∧ B ≤ ∫ g, Θ g ∧ (∀ w ∈ tsupport Θ, s.slAt w ∈ integers p ∧ 1 ≤ ‖(s.slAt w).1 0 0‖) ∧
      ∀ w, ∀ c ∈ integers p, ∀ d ∈ integers p, Θ w ≤ f (s.sl c * w * s.sl d) := by
  have := b.continuous
  obtain ⟨z, top⟩ := this.exists_forall_ge_of_hasCompactSupport b.compact
  obtain ⟨η, pos, lt⟩ := exists_pos_mul_lt (sub_pos.2 lt) (volume.real (tsupport f) + f z)
  obtain ⟨U, n, u⟩ := b.eventually_le pos
  filter_upwards [eventually_sl_mem n, eventually_slAt_mem b.compact, eventually_volume_le b.compact pos] with p small int vol _ s i
  let S := {w | ‖(s.slAt w).1 0 0‖ < 1}
  have o : IsClopen S := by
    simpa only [preimage, mem_ball_zero_iff] using (IsUltrametricDist.isClopen_ball 0 1).preimage (f := fun w => (s.slAt w).1 0 0) (by fun_prop)
  let Θ := Sᶜ.indicator fun w => max (f w - η) 0
  have sub : tsupport Θ ⊆ tsupport f ∩ Sᶜ := closure_minimal (fun w h =>
    ⟨subset_tsupport f fun e => h (by simp [Θ, e, pos.le]), support_indicator_subset h⟩) ((isClosed_tsupport f).inter o.compl.1)
  have k : Bump Θ := ⟨o.compl.continuous_indicator (by fun_prop), b.compact.of_isClosed_subset (isClosed_tsupport _) fun _ m => (sub m).1,
    indicator_nonneg (by simp)⟩
  refine ⟨Θ, k, ?_, fun w m => ⟨int i w (sub m).1, not_lt.1 (sub m).2⟩, fun w c x d y =>
    indicator_apply_le' (fun _ => max_le (u _ (small i c x) _ (small i d y) w) (b.nonneg _)) fun _ => b.nonneg _⟩
  have const {C : Set G} (c : IsCompact C) (r : ℝ) : Integrable (C.indicator fun _ => r) :=
    (integrable_indicator_iff c.measurableSet).2 (integrableOn_const c.measure_ne_top)
  have bump {f : G → ℝ} (b : Bump f) : Integrable f := b.continuous.integrable_of_hasCompactSupport b.compact
  have c := b.compact.isCompact.inter_right o.1
  have le := integral_mono ((bump b).sub (bump k)) ((const b.compact η).add (const c (f z))) fun w => by
    by_cases m : w ∈ tsupport f
    · by_cases a : w ∈ S <;> simp [Θ, m, a] <;> linarith [top w, le_max_left (f w - η) 0]
    · simp [m, image_eq_zero_of_notMem_tsupport m, k.nonneg]
  rw [integral_sub' (bump b) (bump k), integral_add' (const b.compact _) (const c _), integral_indicator_const _ c.measurableSet,
    integral_indicator_const _ (isClosed_tsupport f).measurableSet, smul_eq_mul, smul_eq_mul] at le
  linarith [mul_le_mul_of_nonneg_right (vol i) (b.nonneg z)]

end SteinbergRankThree.Gauss.Count.Points
