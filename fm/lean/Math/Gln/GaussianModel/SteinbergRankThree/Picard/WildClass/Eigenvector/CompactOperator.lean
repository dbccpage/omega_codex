import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Eigenvector.ClosedSpan
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Eigenvector.SymmetricWeights
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Spectral.CompactOperators

noncomputable section

namespace SteinbergRankThree.Picard.Wild.Eigen

open Filter Topology MeasureTheory InnerProductSpace BoundedContinuousFunction Automorphic.Vectors.Spectral

variable [Datum] {f : SteinbergForm} {w : G → ℝ} (h : IsEven w) (F : span f)
include h

theorem integrable : Integrable fun u => w u • (⟨_, shift_mem F.2 (G.toGt u)⟩ : span f) :=
  h.integrable.smul_bdd (f := fun u => (⟨_, shift_mem F.2 (G.toGt u)⟩ : span f)) ‖F‖
    (((continuous_shift F.2).comp G.isOpenEmbedding_toGt.continuous).subtype_mk _).aestronglyMeasurable (.of_forall fun _ => norm_shift ..)

variable (f) in
theorem exists_smooth : ∃ S : span f →L[ℂ] span f, ∀ F (A : Fn →L[ℂ] ℂ), A (S F) = ∫ u, w u • A (shift (G.toGt u) F) := by
  refine ⟨LinearMap.mkContinuous ⟨⟨fun F => ∫ u, w u • (⟨_, shift_mem F.2 (G.toGt u)⟩ : span f), fun F F' => ?_⟩, fun c F => ?_⟩ (∫ u, ‖w u‖) fun F => ?_,
    fun F A => ((A ∘L (span f).subtypeL).integral_comp_comm (integrable h F)).symm.trans (by simp)⟩
  · rw [← integral_add (integrable h F) (integrable h F')]; simp only [← smul_add]; rfl
  · exact .trans (by simp only [smul_comm c]; rfl) (integral_smul c _)
  · refine (norm_integral_le_of_norm_le (h.integrable.norm.mul_const ‖F‖) (.of_forall fun u => ?_)).trans_eq (integral_mul_const ..)
    rw [norm_smul]; gcongr; exact norm_shift ..

theorem isCompactOperator {S : span f →L[ℂ] span f} (e : ∀ F x, (S F).1 x = ∫ u, w u • F.1 (x.1 * G.toGt u, x.2)) : IsCompactOperator S := by
  refine (isCompactOperator_of_finset ((span f).subtypeL ∘L S) fun ε p => ?_).codRestrict (V := span f) (fun F => (S F).2) isClosed_closure
  obtain ⟨C, c, k⟩ := exists_compact f
  obtain ⟨t, -, cover⟩ := c.elim_nhds_subcover (fun y => {x | ∀ F, ‖F‖ ≤ 2 → dist ((S F).1 (point x)) ((S F).1 (point y)) < ε}) fun y _ => by
    filter_upwards [continuous_fst.tendsto y (h.eventually_near (E := ℂ) y.1 2 p), Continuous.tendsto' (f := fun x => (point y).2⁻¹ * (point x).2)
      (by fun_prop) y 1 (by simp) (isOpen_iwahoriAt.mem_nhds (one_mem _))] with x near i F l
    have k (g) : F.1 (g, (point x).2) = F.1 (g, (point y).2) := by simpa using (harmonic F.2 g).iwahori (point y).2 _ i
    simp only [e, k]
    exact near (fun g => F.1 (point (g, y.2))) (Continuous.stronglyMeasurable (by fun_prop)) fun _ => (F.1.norm_coe_le_norm _).trans l
  classical
  refine ⟨t.image point, fun F l small => (norm_le (by positivity)).2 fun x => ?_⟩
  obtain ⟨y, m, e⟩ := k x
  obtain ⟨z, m, near⟩ := Set.mem_iUnion₂.1 (cover m)
  have : ‖(S F).1 (point z)‖ ≤ ε := small _ (Finset.mem_image_of_mem _ m)
  exact (congrArg _ (e _ (S F).2)).trans_le (by linarith [norm_le_norm_add_const_of_dist_le (near F l).le])

omit h in
variable (f) in
theorem exists_eigenvector : ∃ V ∈ 𝓝 (1 : G), ∀ w, IsEven w → 0 ≤ w → w.support ⊆ V → 0 < ∫ u, w u →
    ∃ F ∈ span f, F ≠ 0 ∧ ∃ μ : ℝ, μ ≠ 0 ∧ ∀ x, ∫ u, w u • shift (G.toGt u) F x = μ • F x := by
  let φ : span f := ⟨ofForm f, shift_one (ofForm f) ▸ shift_ofForm_mem f 1⟩
  let A := innerSL ℂ (restrict φ) ∘L restrict
  have p : 0 < (A φ).re := (re_inner_self_pos (𝕜 := ℂ)).2 fun z => f.ne_zero congr($(eq_zero_of_restrict φ.2 z) 1)
  have c : Continuous fun u => (A (shift (G.toGt u) φ)).re :=
    (Complex.continuous_re.comp A.continuous).comp ((continuous_shift φ.2).comp G.isOpenEmbedding_toGt.continuous)
  refine ⟨_, (c.tendsto' 1 _ (by simp)).eventually_const_le (half_lt_self p), fun w h n sub pos => ?_⟩
  obtain ⟨S, e⟩ := exists_smooth f h
  have k (F F' : span f) : ⟪restrict F, restrict (S F')⟫_ℂ = ∫ u, w u • ⟪restrict F, restrict (shift (G.toGt u) F')⟫_ℂ := e _ (innerSL ℂ _ ∘L restrict)
  have symm (F F' : span f) : ⟪restrict (S F), restrict F'⟫_ℂ = ⟪restrict F, restrict (S F')⟫_ℂ := by
    rw [← inner_conj_symm, k, k, ← integral_conj, ← integral_inv_eq_self]
    simp only [RCLike.conj_smul, inner_conj_symm, inner_shift F.2 F'.2, inv_inv, h.symm]
  obtain ⟨μ, ne, eigen⟩ := exists_eigenvalue (isCompactOperator h fun F x => e F (evalCLM ℂ x)) (restrict ∘L (span f).subtypeL) symm (x := φ) fun z => by
    have i : Integrable fun u => w u • A (shift (G.toGt u) φ) := by simpa using (A ∘L (span f).subtypeL).integrable_comp (integrable h φ)
    have := integral_mono (h.integrable.mul_const ((A φ).re / 2)) i.re fun u => by
      obtain z | z := eq_or_ne (w u) 0
      exacts [by simp [z], by simpa using mul_le_mul_of_nonneg_left (sub z) (n u)]
    rw [integral_re i, ← e, show A (S φ) = 0 from z, integral_mul_const] at this
    exact this.not_gt (mul_pos pos (half_pos p))
  obtain ⟨F, m, F0⟩ := eigen.exists_hasEigenvector
  replace m : S F = μ • F := Module.End.mem_eigenspace_iff.1 m
  replace F0 : F.1 ≠ 0 := by simpa
  obtain ⟨μ, rfl⟩ : ∃ r : ℝ, μ = r := Complex.conj_eq_iff_real.1 <| mul_right_cancel₀ (inner_self_ne_zero.2 (mt (eq_zero_of_restrict F.2) F0)) <| by
    simpa only [m, SetLike.val_smul, map_smul, inner_smul_left, inner_smul_right] using symm F F
  exact ⟨F, F.2, F0, μ, by simpa using ne, fun x => (e F (evalCLM ℂ x)).symm.trans (by rw [m]; rfl)⟩

end SteinbergRankThree.Picard.Wild.Eigen
