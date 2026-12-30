import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.General

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory
open scoped ENNReal NNReal

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {H S : Set (G k n)} {a : G k n}

namespace Volume

theorem coe_realUnit (x : ℝ) : (realUnit k x 1).1 = ((Real.exp x : ℂ), 1) :=
  Prod.ext rfl (show algebraMap k _ ((1 : ℚ) : k) = 1 by simp)

theorem realUnit_add (x y : ℝ) : realUnit k (x + y) 1 = realUnit k x 1 * realUnit k y 1 :=
  Units.ext (by simp [coe_realUnit, Real.exp_add])

theorem realUnit_zero : realUnit k 0 1 = 1 := Units.ext (by simp [coe_realUnit])

theorem realUnit_neg (x : ℝ) : realUnit k (-x) 1 = (realUnit k x 1)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← realUnit_add, neg_add_cancel, realUnit_zero])

theorem continuous_realUnit : Continuous fun x => realUnit k x 1 := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩ <;> simp only [Function.comp_def, ← realUnit_neg, coe_realUnit] <;> fun_prop

variable (k n) in
def scalar (x : ℝ) : G k n := torus fun _ => realUnit k x 1

theorem continuous_scalar : Continuous (scalar k n) := continuous_torus.comp (continuous_pi fun _ => continuous_realUnit)

theorem scalar_mem (x : ℝ) : scalar k n x ∈ scalars k n := mem_scalars_iff.2 ⟨x, rfl⟩

theorem scalar_comm (x : ℝ) (g : G k n) : scalar k n x * g = g * scalar k n x := commute_torus_const _ g

theorem scalar_neg (x : ℝ) : scalar k n (-x) = (scalar k n x)⁻¹ := by
  simp only [scalar, realUnit_neg, ← map_inv]; rfl

def logDet (g : G k n) : ℝ := Real.log (absDet g)

theorem continuous_logDet : Continuous (logDet : G k n → ℝ) := continuous_absDet.log fun g => (absDet_pos g).ne'

theorem logDet_mul (a b : G k n) : logDet (a * b) = logDet a + logDet b := by
  simp only [logDet, absDet_mul, Real.log_mul (absDet_pos a).ne' (absDet_pos b).ne']

theorem lintegral_scalar_mconv (μ : Measure (G k n)) [SFinite μ] {F : G k n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, F g ∂(volume.map (scalar k n) ∗ₘ μ) = ∫⁻ g, (∫⁻ x, F (scalar k n x * g)) ∂μ := by
  rw [Measure.lintegral_mconv hF, lintegral_lintegral_swap (by exact (hF.comp measurable_mul).aemeasurable)]
  exact lintegral_congr fun g => lintegral_map (hF.comp (measurable_mul_const g)) continuous_scalar.measurable

theorem scalar_mconv_apply (μ : Measure (G k n)) [SFinite μ] (hS : MeasurableSet S) :
    (volume.map (scalar k n) ∗ₘ μ) S = ∫⁻ g, volume {x | scalar k n x * g ∈ S} ∂μ := by
  rw [← lintegral_indicator_one hS, lintegral_scalar_mconv μ (measurable_one.indicator hS)]
  exact lintegral_congr fun g => lintegral_indicator_one (hS.preimage (continuous_scalar.measurable.mul_const g))

variable [IsImaginaryQuadratic k]

theorem logDet_scalar (x : ℝ) : logDet (scalar k n x) = 2 * n * x := by
  rw [logDet, scalar, absDet_realUnit (fun _ => x) (fun _ => 1)]
  simp; ring

theorem scalar_mconv_inter_logDet_Icc (hn : 0 < n) (μ : Measure (G k n)) [SFinite μ] (hS : MeasurableSet S)
    (inv : ∀ x g, scalar k n x * g ∈ S ↔ g ∈ S) (s t : ℝ) :
    (volume.map (scalar k n) ∗ₘ μ) (S ∩ logDet ⁻¹' .Icc s t) = .ofReal ((t - s) / (2 * n)) * μ S := by
  have pos : (0 : ℝ) < 2 * n := by positivity
  rw [scalar_mconv_apply μ (hS.inter (continuous_logDet.measurable measurableSet_Icc)), ← lintegral_indicator_const hS]
  refine lintegral_congr fun g => ?_
  by_cases h : g ∈ S
  · have : {x | scalar k n x * g ∈ S ∩ logDet ⁻¹' .Icc s t} = .Icc ((s - logDet g) / (2 * n)) ((t - logDet g) / (2 * n)) := by
      ext x
      simp [inv, h, logDet_mul, logDet_scalar, div_le_iff₀' pos, le_div_iff₀' pos, le_sub_iff_add_le]
    rw [this, Real.volume_Icc, Set.indicator_of_mem h]
    congr 1; ring
  · simp [inv, h]

theorem volume_absDet_scalar_mul_mem_Ico (hn : 0 < n) (g : G k n) :
    volume {x | absDet (scalar k n (-x) * g) ∈ Set.Ico 1 2} = .ofReal (Real.log 2 / (2 * n)) := by
  have pos : (0 : ℝ) < 2 * n := by positivity
  have : {x | absDet (scalar k n (-x) * g) ∈ Set.Ico 1 2} = .Ioc ((logDet g - Real.log 2) / (2 * n)) (logDet g / (2 * n)) := by
    ext x
    change 1 ≤ absDet _ ∧ absDet _ < 2 ↔ _
    rw [← Real.log_nonneg_iff (absDet_pos _), ← Real.log_lt_log_iff (absDet_pos _) two_pos, ← logDet, logDet_mul,
      logDet_scalar, Set.mem_Ioc, div_lt_iff₀ pos, le_div_iff₀ pos]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  rw [this, Real.volume_Ioc]
  congr 1; ring

theorem lintegral_absDet_Ico_scalar_mul (hn : 0 < n) {m : Measure (G k n)} (hm : IsHaar H m) (sub : scalars k n ⊆ H) {F : G k n → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ g in absDet ⁻¹' .Ico 1 2, (∫⁻ x, F (scalar k n x * g)) ∂m = .ofReal (Real.log 2 / (2 * n)) * ∫⁻ g, F g ∂m := by
  have := isHaar_sigmaFinite hm
  have hs : MeasurableSet (absDet ⁻¹' .Ico 1 2 : Set (G k n)) := continuous_absDet.measurable measurableSet_Ico
  have hz := (continuous_scalar (k := k) (n := n)).measurable
  set T : Set (ℝ × G k n) := {p | absDet (scalar k n (-p.1) * p.2) ∈ Set.Ico 1 2}
  have hT : MeasurableSet T := hs.preimage ((hz.comp measurable_fst.neg).mul measurable_snd)
  rw [lintegral_lintegral_swap (by exact (hF.comp ((hz.comp measurable_snd).mul measurable_fst)).aemeasurable)]
  calc _ = ∫⁻ x, ∫⁻ g, T.indicator (fun p => F p.2) (x, g) ∂m := lintegral_congr fun x => by
        rw [← lintegral_indicator hs, ← isHaar_lintegral_mul_left hm (sub (scalar_mem x)) fun g => T.indicator _ (x, g)]
        refine lintegral_congr fun g => ?_
        simp [Set.indicator, T, scalar_neg]
    _ = _ := by
      rw [lintegral_lintegral_swap (by exact ((hF.comp measurable_snd).indicator hT).aemeasurable), ← lintegral_const_mul _ hF]
      refine lintegral_congr fun g => ?_
      rw [← volume_absDet_scalar_mul_mem_Ico hn g, mul_comm]
      exact lintegral_indicator_const (hT.preimage measurable_prodMk_right) (F g)

end Volume
open Volume

variable [IsImaginaryQuadratic k]

theorem isQuot_autMeasure (hn : 0 < n) (hH : IsClosedSub H) (sub : scalars k n ⊆ H) :
    IsQuot (global k n ∩ H) H (volume.map (fun x : ℝ => torus fun _ => realUnit k x 1) ∗ₘ autMeasure k n H) := by
  obtain ⟨small, -, subset, fin, ν, hν, hm⟩ := hH.isQuot_global
  have : SFinite (autMeasure k n H) := by unfold autMeasure; infer_instance
  refine ⟨small, hH, subset, inferInstance, ν, hν, ?_⟩
  have pos : 0 < (Real.log 2 / (2 * n)).toNNReal := Real.toNNReal_pos.2 (by positivity)
  have hs : MeasurableSet (absDet ⁻¹' .Ico 1 2 : Set (G k n)) := continuous_absDet.measurable measurableSet_Ico
  convert isHaar_smul hm pos using 1
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hΦ : Measurable fun g => ∫⁻ x, F (Volume.scalar k n x * g) :=
    (hF.comp ((Volume.continuous_scalar.measurable.comp measurable_snd).mul measurable_fst)).lintegral_prod_right'
  rw [lintegral_smul_measure]
  refine Eq.trans ?_ (lintegral_absDet_Ico_scalar_mul hn hm sub hF)
  rw [← lintegral_indicator hs, Measure.lintegral_mconv hF, Measure.lintegral_mconv (hΦ.indicator hs)]
  refine lintegral_congr_ae ((isHaar_ae_mem hν).mono fun γ hγ => ?_)
  refine (lintegral_scalar_mconv _ (hF.comp (measurable_const_mul γ))).trans ?_
  rw [autMeasure, ← lintegral_indicator hs]
  refine lintegral_congr fun g => ?_
  simp only [Set.indicator, Set.mem_preimage, absDet_mul, absDet_of_mem_global hγ.1, one_mul, Function.comp,
    Volume.scalar_comm, mul_assoc]

theorem sameOn_autMeasure_mul_right (hn : 0 < n) (hH : Unimodular H) (sub : scalars k n ⊆ H) (ha : a ∈ H) :
    SameOn (global k n ∩ H ∪ scalars k n) ((autMeasure k n H).map (· * a)) (autMeasure k n H) := by
  intro S hS inv
  have := hH.toIsClosedSub.isQuot_global.sfinite
  have : SFinite (autMeasure k n H) := by unfold autMeasure; infer_instance
  have hT := hS.inter (Volume.continuous_logDet.measurable (measurableSet_Icc (a := 0) (b := 1)))
  have hz (x g) : Volume.scalar k n x * g ∈ S ↔ g ∈ S := (inv _ (.inr (Volume.scalar_mem x)) g).to_iff
  have key := (isQuot_autMeasure hn hH.toIsClosedSub sub).sameOn_mul_right hH ha _ hT fun γ hγ g => by
    have : γ * g ∈ S ↔ g ∈ S := (inv γ (.inl hγ) g).to_iff
    simp only [Set.mem_inter_iff, this, Set.mem_preimage, Volume.logDet, absDet_mul, absDet_of_mem_global hγ.1, one_mul]
  have e : (· * a) ⁻¹' (S ∩ Volume.logDet ⁻¹' .Icc 0 1) =
      (· * a) ⁻¹' S ∩ Volume.logDet ⁻¹' .Icc (0 - Volume.logDet a) (1 - Volume.logDet a) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_inter_iff, Volume.logDet_mul, Set.add_mem_Icc_iff_left]
  rw [Measure.map_apply (measurable_mul_const a) hT, e] at key
  have h := (scalar_mconv_inter_logDet_Icc hn (autMeasure k n H) (measurable_mul_const a hS)
    (fun x g => by simp only [Set.mem_preimage, mul_assoc, hz]) _ _).symm.trans (key.trans (scalar_mconv_inter_logDet_Icc hn _ hS hz 0 1))
  rw [sub_sub_sub_cancel_right, sub_zero] at h
  rw [Measure.map_apply (measurable_mul_const a) hS]
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).1 h

theorem integral_autMeasure_mul_right (hn : 0 < n) (hH : Unimodular H) (sub : scalars k n ⊆ H) (ha : a ∈ H) {F : G k n → ℂ}
    (hF : Measurable F) (inv : LeftInv (global k n ∩ H) F) (central : Fixed (scalars k n) F) :
    ∫ g, F (g * a) ∂autMeasure k n H = ∫ g, F g ∂autMeasure k n H := by
  rw [← integral_map (measurable_mul_const a).aemeasurable hF.aestronglyMeasurable]
  refine (sameOn_autMeasure_mul_right hn hH sub ha).integral hF ?_
  rintro z (h | h) g
  · exact inv z h g
  · obtain ⟨x, rfl⟩ := mem_scalars_iff.1 h
    rw [(commute_torus_const _ g).eq, central _ h]

theorem eq_zero_of_ae_autMeasure (hn : 0 < n) {F : G k n → ℂ} (hF : Continuous F) (inv : LeftInv (global k n) F)
    (central : Fixed (scalars k n) F) (h : F =ᵐ[autMeasure k n .univ] 0) : F = 0 := by
  have hH : IsClosedSub (.univ : Set (G k n)) := .of ⊤ isClosed_univ
  have := hH.isQuot_global.sfinite
  have : SFinite (autMeasure k n .univ) := by unfold autMeasure; infer_instance
  ext g
  by_contra ne
  refine ((isQuot_autMeasure hn hH (Set.subset_univ _)).measure_pos hF.isOpen_support
    (fun γ hγ g => by simp only [Function.mem_support, inv γ hγ.1 g]) ⟨g, ne, trivial⟩).ne' ?_
  refine (scalar_mconv_apply _ hF.isOpen_support.measurableSet).trans (lintegral_eq_zero_of_ae_eq_zero (h.mono fun g hg => ?_))
  simp [Volume.scalar_comm, central _ (Volume.scalar_mem _), hg]

end AutomorphicGLn.Family
