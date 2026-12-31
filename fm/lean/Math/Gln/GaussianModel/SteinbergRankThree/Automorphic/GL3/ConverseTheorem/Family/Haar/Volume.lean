import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Volume.ReductionTheory
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Iwasawa

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory
open scoped ENNReal NNReal Pointwise

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {H : Set (G k n)} {μ : Measure (G k n)} [IsImaginaryQuadratic k]

namespace Volume

theorem dquot_lt_top {P : Subgroup (G k n)} (hP : IsClosedSub (P : Set (G k n))) (h : IsQuot (unipotent k n ∩ P) P μ)
    (cpt : ∃ C, IsCompact C ∧ ∀ u ∈ Uni k n ⊓ P, ∃ γ ∈ global k n ⊓ (Uni k n ⊓ P), γ * u ∈ C) {S Y : Set (G k n)}
    (hS : MeasurableSet S) (hY : MeasurableSet Y) (inv : ∀ u ∈ Uni k n ⊓ P, ∀ g, u * g ∈ Y → g ∈ Y) (fin : μ Y < ∞)
    (cover : ∀ g ∈ S, g ∈ P → ∃ γ ∈ global k n ⊓ P, γ * g ∈ Y) : dquot (global k n ⊓ P) P S < ∞ := by
  have hν := h.small.toIsClosedSub.isQuot_global
  have := h.sfinite
  obtain ⟨C, hC, cpt⟩ := cpt
  have inv' (u) (hu : u ∈ Uni k n ⊓ P) (g) : u * g ∈ Y ↔ g ∈ Y := ⟨inv u hu g, fun h => inv _ (inv_mem hu) _ (by simpa using h)⟩
  have ind (u) (hu : u ∈ Uni k n ⊓ P) (g) : (Y.indicator 1 (u * g) : ℝ≥0∞) = Y.indicator 1 g := by
    by_cases h : g ∈ Y <;> simp [h, inv' u hu]
  have hq := isQuot_dquot (Γ := global k n ⊓ (Uni k n ⊓ P)) inf_le_left hP fun _ h => h.2.2
  obtain ⟨c, -, same⟩ := hq.unique (hν.trans h)
  have ht := isTransversal_cosets P
  rw [inf_assoc, inf_comm P] at ht
  calc _ ≤ ∫⁻ g, ∑' c : Cosets P, Y.indicator 1 (c.out.1 * g) ∂dquot (global k n ⊓ P) P := by
        rw [← lintegral_indicator_one hS]
        refine lintegral_mono_ae ((isQuot_dquot (Γ := global k n ⊓ P) inf_le_left hP fun _ h => h.2).ae_mem.mono fun g hg => ?_)
        refine Set.indicator_apply_le' (fun mem => ?_) fun _ => bot_le
        obtain ⟨γ, hγ, mem⟩ := cover g mem hg
        obtain ⟨i, hi, -⟩ := ht.unique γ hγ
        refine le_trans ?_ (ENNReal.le_tsum i)
        rw [Set.indicator_of_mem (inv _ hi.2 _ (by simpa [mul_assoc] using mem))]; rfl
    _ = dquot (global k n ⊓ (Uni k n ⊓ P)) P Y := by
      rw [ht.lintegral inf_le_left hP (fun _ h => h.2) (measurable_one.indicator hY)
        fun u hu => ind u hu.2, lintegral_indicator_one hY]
    _ < ∞ := by
      rw [same Y hY fun u hu g => propext (inv' u hu.2 g), Measure.smul_apply]
      refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
      rw [← lintegral_indicator_one hY, Measure.lintegral_mconv (measurable_one.indicator hY),
        lintegral_congr_ae (g := fun _ => μ Y) (hν.ae_mem.mono fun u hu => by
          simp only [ind u hu, lintegral_indicator_one hY]), lintegral_const]
      exact ENNReal.mul_lt_top fin (hν.measure_lt_top hC fun u _ hu => cpt u hu)

theorem isFiniteMeasure_Pts {b : Prop} {δ : ℝ} (pos : 0 < δ)
    (hH : (Pts k n b : Set (G k n)) = .univ ∧ δ = 2 ∨ (Pts k n b : Set (G k n)) = real k n ∧ δ = 1) :
    IsFiniteMeasure (autMeasure k n (Pts k n b)) := by
  have hP : IsClosedSub (Pts k n b : Set (G k n)) := .of _ (by
    rcases hH with h | h <;> rw [h.1]
    exacts [isClosed_univ, isClosed_real])
  have hU : Unimodular (unipotent k n ∩ Pts k n b) := by
    rcases hH with h | h <;> rw [h.1]
    exacts [by simpa using unimodular_unipotent k n, unimodular_unipotent_real k n]
  have h := hU.isQuot hP Set.inter_subset_right
  obtain ⟨B, C, hC, cover⟩ := exists_cover k n b
  obtain ⟨A, hA⟩ := h.exists_measure_torus_le hH hC
  simp only [← weight.eq_1] at hA
  have hs : MeasurableSet (absDet ⁻¹' .Ico 1 2 : Set (G k n)) := continuous_absDet.measurable measurableSet_Ico
  obtain ⟨c, -, same⟩ := hP.isQuot_global.unique (isQuot_dquot (Γ := global k n ⊓ Pts k n b) inf_le_left hP fun _ h => h.2)
  constructor
  rw [autMeasure, Measure.restrict_apply_univ,
    same _ hs fun γ hγ g => by simp only [Set.mem_preimage, absDet_mul, absDet_of_mem_global hγ.1, one_mul], Measure.smul_apply]
  refine ENNReal.mul_lt_top ENNReal.coe_lt_top (dquot_lt_top hP h ?_ hs
    (Y := ⋃ m : cone n B, (unipotent k n ∩ Pts k n b) * (torus (fun i => realUnit k (m.1 i) 1) * ·) '' C)
    (.iUnion fun m => (hU.closed.mul_right_of_isCompact (hC.image (by fun_prop))).measurableSet) ?_ ?_ fun g hg mem => ?_)
  · by_cases hb : b
    · obtain ⟨C, -, hC, h⟩ := exists_compact_real_Uni (k := k) (n := n)
      exact ⟨C, hC, fun u hu => (h u ⟨hu.2 hb, hu.1⟩).imp fun γ h => ⟨⟨h.1.1, h.1.2.2, fun _ => h.1.2.1⟩, h.2⟩⟩
    · obtain ⟨C, -, hC, h⟩ := exists_compact_Uni (k := k) (n := n)
      exact ⟨C, hC, fun u hu => (h u hu.1).imp fun γ h => ⟨⟨h.1.1, h.1.2, fun h => (hb h).elim⟩, h.2⟩⟩
  · intro u hu g hg
    obtain ⟨m, u', hu', x, hx, e⟩ := Set.mem_iUnion.1 hg
    exact Set.mem_iUnion.2 ⟨m, _, hU.mul_mem (hU.inv_mem hu) hu', x, hx, (mul_assoc _ _ _).trans (inv_mul_eq_of_eq_mul e)⟩
  · refine lt_of_le_of_lt ?_ ((summable_cone n B pos).mul_left A).tsum_ofReal_lt_top
    refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun m => ?_)
    refine (measure_mono ?_).trans (hA fun i => m.1 i)
    rintro _ ⟨u, hu, _, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨u, hu, c, hc, (mul_assoc _ _ _).symm⟩
  · obtain ⟨γ, hγ, m, hm, u, hu, c, hc, e⟩ := cover g mem (by
      rw [logDet, abs_of_nonneg (Real.log_nonneg hg.1)]
      linarith [Real.log_le_sub_one_of_pos (absDet_pos g), hg.2])
    exact ⟨γ, hγ, Set.mem_iUnion.2 ⟨⟨m, hm⟩, u, hu, _, ⟨c, hc, rfl⟩, (e.trans (mul_assoc _ _ _)).symm⟩⟩

end Volume

instance isFiniteMeasure_autMeasure : IsFiniteMeasure (autMeasure k n .univ) := by
  have e : (Volume.Pts k n False : Set (G k n)) = .univ := Set.eq_univ_of_forall fun _ => False.elim
  exact e ▸ Volume.isFiniteMeasure_Pts two_pos (.inl ⟨e, rfl⟩)

instance isFiniteMeasure_autMeasure_real : IsFiniteMeasure (autMeasure k n (real k n)) := by
  have e : (Volume.Pts k n True : Set (G k n)) = real k n := Set.ext fun _ => true_imp_iff
  exact e ▸ Volume.isFiniteMeasure_Pts one_pos (.inr ⟨e, rfl⟩)

theorem IsQuot.exists_measure_le (h : IsQuot (global k n ∩ H) H μ) (hH : H = .univ ∨ H = real k n) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y → μ {g | Real.exp (-y) ≤ absDet g ∧ absDet g ≤ Real.exp y} ≤ .ofReal (C * y) := by
  suffices ∃ C < ∞, ∀ y : ℝ, 1 ≤ y → μ (.univ ∩ Volume.logDet ⁻¹' .Icc (-y) y) ≤ C * .ofReal y by
    obtain ⟨C, hC, le⟩ := this
    refine ⟨C.toReal + 1, by positivity, fun y hy => ((measure_mono fun g hg => ?_).trans (le y hy)).trans ?_⟩
    · exact ⟨trivial, (Real.le_log_iff_exp_le (absDet_pos g)).2 hg.1, (Real.log_le_iff_le_exp (absDet_pos g)).2 hg.2⟩
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_toReal hC.ne]
      gcongr
      exact le_self_add
  obtain rfl | hn := n.eq_zero_or_pos
  · exact ⟨μ .univ, h.measure_lt_top Set.subsingleton_univ.isCompact fun _ _ _ => ⟨1, h.small.one_mem, trivial⟩,
      fun y hy => (measure_mono (Set.subset_univ _)).trans (le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 hy))⟩
  have : IsFiniteMeasure (autMeasure k n H) := by rcases hH with rfl | rfl <;> infer_instance
  obtain ⟨c, -, same⟩ := h.unique (isQuot_autMeasure hn h.large fun z hz => by
    obtain ⟨x, rfl⟩ := mem_scalars_iff.1 hz
    rcases hH with rfl | rfl
    exacts [trivial, torus_realUnit_mem_real _ _])
  refine ⟨c * autMeasure k n H .univ, by finiteness, fun y hy => ?_⟩
  rw [same _ (.inter .univ (Volume.continuous_logDet.measurable measurableSet_Icc))
    fun γ hγ g => by simp only [Set.univ_inter, Set.mem_preimage, Volume.logDet_global hγ.1], Measure.coe_nnreal_smul_apply,
    mul_assoc, mul_comm _ (ENNReal.ofReal y)]
  gcongr
  refine (Volume.scalar_mconv_inter_logDet_Icc hn _ .univ (by simp) _ _).trans_le ?_
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  gcongr
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end AutomorphicGLn.Family
