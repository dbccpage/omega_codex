import Gln.GaussianModel.QuaternionForms.Spectral.Lattice.Support

namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped NNReal

theorem Act.exists_rounding : ∃ l : Ultrafilter ℕ, l ≤ (atTop : Filter ℕ) ∧ ∀ s r : ℝ, ∀ᶠ n : ℕ in l, round (n * (s + r)) = round (n * s) + round (n * r) := by
  obtain ⟨l, h, t⟩ := mapClusterPt_iff_ultrafilter.1 (mapClusterPt_zero_atTop_nsmul fun s : ℝ => (s : UnitAddCircle))
  have k (s : ℝ) : ∀ᶠ n : ℕ in l, |n * s - round (n * s)| < 1 / 3 := ((t.apply_nhds s).norm.eventually_lt_const (by simp : _ < (1 / 3 : ℝ))).mono
    fun n h => by rwa [Pi.smul_apply, ← AddCircle.coe_nsmul, UnitAddCircle.norm_eq, nsmul_eq_mul] at h
  refine ⟨l, h, fun s r => ?_⟩
  filter_upwards [k s, k r, k (s + r)] with n a b c
  rw [← sub_eq_zero, ← Int.abs_lt_one_iff]; rify; grind

theorem Act.exists_point_scalars (E : Type) [VField E] : ∃ x : Pt (ScalarPolynomialRing ℝ≥0 (𝒪 E)), x ∈ Pt.above ScalarPolynomialRing.C ∧
    (∀ s : ℝ≥0, Within s s (x (.X s))) ∧ ∀ s r, x.hom (.X (s + r)) = x.hom (.X s * .X r) := by
  obtain ⟨l, h, k⟩ := exists_rounding
  choose m e using fun (n : ℕ) (s : ℝ≥0) => Int.eq_ofNat_of_zero_le (a := round (n * s : ℝ)) (by rw [round_eq]; positivity)
  have (n : ℕ) : ∃ x : Pt (ScalarPolynomialRing ℝ≥0 (𝒪 E)), x ∈ Pt.above ScalarPolynomialRing.C ∧ (∀ s, Within (m n s / (n + 2)) (m n s / (n + 1)) (x (.X s))) ∧
      ∀ s r, m n (s + r) = m n s + m n r → x.hom (.X (s + r)) = x.hom (.X s * .X r) := by
    obtain ⟨t, w⟩ := exists_within E (s := (n + 2)⁻¹) (s' := (n + 1)⁻¹) (by gcongr; simp)
    lift t to 𝒪 E using le_v_of_le (r := 0) w.le (by positivity)
    obtain ⟨ρ, -, o, a, e⟩ := ScalarPolynomialRing.exists_act (NHom.id _).toAct (t ^ m n ·) (by simp) (fun _ _ => .pow_pow_self ..)
      (fun _ i _ p => (p.symm.apply i).symm.comm) apart_unit ((apart_unit (z := t)).of fun g e => funext (by simp [smul_pow', e]))
    have : ρ.Unital := ⟨o⟩
    obtain ⟨x, p⟩ := ρ.ae_mem_support.exists
    exact ⟨x, support_subset_above (z := ρ) (fun c p => by simp [a.apply_hom p NHom.toAct_apart.symm]) p,
      fun s => within_of_support p (by apart) (e s ▸ w.pow _), fun s r h => eq_of_support p (by apart) (by apart) (by simp [e, h, pow_add])⟩
  choose y a w p using this
  obtain ⟨x, t⟩ : ∃ x, Tendsto y l (𝓝 x) := ⟨_, (l.map y).le_nhds_lim⟩
  refine ⟨x, (Pt.isClosed_above _).mem_of_tendsto t (.of_forall a), fun s => ?_,
    fun s r => (Pt.isClosed_hom_eq ..).mem_of_tendsto t ((k s r).mono fun n h => p n s r (by zify; simpa [← e] using h))⟩
  have u (c : ℝ) : Tendsto (fun n => (m n s / (n + c) : ℝ)) l (𝓝 s) := by
    have := ((tendsto_natCast_div_add_atTop c).mul_const (s : ℝ)).sub (tendsto_bdd_div_atTop_nhds_zero
      (.of_forall fun n : ℕ => (abs_le.1 (abs_sub_round (n * s : ℝ))).1) (.of_forall fun n => (abs_le.1 (abs_sub_round _)).2)
      (tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop))
    rw [one_mul, sub_zero] at this
    exact (this.mono_left h).congr fun n => by rw [e]; push_cast; ring
  have q {b c : ℝ} (i : b < s) (j : s < c) : Within b c (x (.X s)) := (Pt.isClosed_within ..).mem_of_tendsto t
    ((((u 2).eventually_const_le i).and ((u 1).eventually_le_const j)).mono fun n h => (w n s).mono h.1 h.2)
  exact ⟨(q (sub_one_lt _) (lt_add_one _)).unit, le_v_of_forall_lt fun _ i => (q i (lt_add_one _)).le,
    le_v_of_forall_lt fun _ j => by simpa using (q (sub_one_lt _) (lt_neg.1 j)).inv⟩

theorem exists_scalars (E : Type) [VField E] : ∃ (E' : Type) (_ : VField E') (_ : VComplete E') (_ : E →ᵥ E') (ϖ : ℝ → E'),
    (∀ s (g : 𝔖), g • ϖ s = ϖ s) ∧ (∀ s, Within s s (ϖ s)) ∧ ∀ s r, ϖ (s + r) = ϖ s * ϖ r := by
  obtain ⟨x, a, w, m⟩ := Act.exists_point_scalars E
  choose y e using fun s => exists_scalar (x := x (.X s)) fun g => by rw [← 𝒪.coe_smul, ← map_smul, ScalarPolynomialRing.smul_X]
  have n (s) : y s ≠ 0 := fun h => (w s).unit.ne_zero (by rw [← e, h, map_zero])
  replace m (s r) : y s * y r = y (s + r) := (algebraMap _ x.Field).injective (by simp [e, m])
  refine ⟨x.Field, _, inferInstance, (Pt.exists_ground a).choose, fun s => algebraMap _ _ (y s.toNNReal / y (-s).toNNReal),
    fun _ _ => smul_scalar .., fun s => ?_, fun s r => ?_⟩
  · convert (w s.toNNReal).mul (w (-s).toNNReal).inverse using 1
    iterate 2 simp [← sub_eq_add_neg]
    rw [Ring.eq_mul_inverse_iff_mul_eq _ _ _ (w _).unit, ← e, ← e, ← map_mul, div_mul_cancel₀ _ (n _)]
  · rw [← map_mul, div_mul_div_comm, m, m]
    refine congrArg _ ((div_eq_div_iff (n _) (n _)).2 ?_)
    rw [m, m]; congr 1; ext; push_cast [Real.coe_toNNReal']; grind

end QuaternionForms
