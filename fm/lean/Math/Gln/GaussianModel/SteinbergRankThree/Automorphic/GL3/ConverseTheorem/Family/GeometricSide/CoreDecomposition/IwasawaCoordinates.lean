import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.Volume
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.CoreDecomposition.Jacobian
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.CoreDecomposition.Stabiliser

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂.Cut
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module
open scoped ENNReal NNReal

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}

def IsCompactInvariant₂ {E : Sort*} (F : G k n → E) : Prop := ∀ κ ∈ real k n ⊓ Kmax k n, ∀ g, F (g * κ) = F g

instance (Γ : Subgroup (G k n)) (H) : SFinite (dquot Γ H) := by unfold dquot; infer_instance

instance : SFinite (volume : Measure (RealAdelicMatrix k s r)) := inferInstance

variable (k r m) in
def outer : Measure (G k r × RealAdelicMatrix k (m + 1) r) :=
  (dquot (global k r ⊓ real k r) (real k r)).prod (volume.restrict (strip k r m))

instance : SFinite (outer k r m) := by unfold outer; infer_instance

def point (e : r + s = n) (p : (G k r × RealAdelicMatrix k s r) × G k s) : G k n := block e p.1.1 (toMat p.1.2 * p.1.1.1) p.2

def weight (p : (G k r × RealAdelicMatrix k s r) × G k s) : ℝ := √(absDet p.1.1) ^ s * absDet p.2 ^ (-(r / 2) : ℝ)

@[fun_prop] theorem continuous_point (e : r + s = n) : Continuous (point e : _ → G k n) :=
  continuous_block e (by fun_prop) (.matrix_mul (by fun_prop) (by fun_prop)) (by fun_prop)

theorem continuous_absDet_rpow (t : ℝ) : Continuous fun g : G k n => absDet g ^ t :=
  continuous_absDet.rpow_const fun g => .inl (absDet_pos g).ne'

theorem continuous_weight : Continuous (weight : (G k r × RealAdelicMatrix k s r) × G k s → ℝ) :=
  Continuous.mul (f := fun p : (G k r × RealAdelicMatrix k s r) × G k s => √(absDet p.1.1) ^ s) (by fun_prop)
    ((continuous_absDet_rpow _).comp continuous_snd)

def coordMeasure (e : r + (m + 1) = n) (μ : Measure (G k (m + 1))) : Measure (G k n) :=
  (((outer k r m).prod μ).withDensity fun p => .ofReal (weight p)).map (point e)

variable [IsImaginaryQuadratic k]

theorem closedReal : IsClosedSub (real k n : Set (G k n)) := .of _ isClosed_real

theorem ae_dquot_real (Γ : Subgroup (G k n)) : ∀ᵐ g ∂dquot Γ (real k n), g ∈ real k n :=
  ae_restrict_of_ae (isHaar_ae_mem closedReal.isHaar)

variable (k n) in
theorem exists_sameOn : ∃ c : ℝ≥0, 0 < c ∧ SameOn (RationalMirabolic k n) (dquot (RationalMirabolic k n) (real k n)) (c • mirabolicQuotMeasure k n) :=
  (isQuot_dquot rationalMirabolic_le closedReal rationalMirabolic_subset).unique ((unimodular_of_le_global rationalMirabolic_le).isQuot closedReal rationalMirabolic_subset)

theorem lintegral_dquot_of_unfold {Γ : Subgroup (G k n)} (hΓ : Γ ≤ global k n) {μ : Measure (G k n)} {c : ℝ≥0∞}
    (H : ∀ F : G k n → ℝ≥0∞, Measurable F → IsCompactInvariant₂ F → ∫⁻ g, F g ∂haarOn (real k n) = c * ∫⁻ g, ∑' γ : Γ, F (γ.1 * g) ∂μ)
    {Ψ : G k n → ℝ≥0∞} (hΨ : Measurable Ψ) (left : LeftInv Γ Ψ) (right : IsCompactInvariant₂ Ψ) :
    ∫⁻ g, Ψ g ∂dquot Γ (real k n) = c * ∫⁻ g, Ψ g ∂μ := by
  have cpt : IsCompact ((real k n ⊓ Kmax k n : Subgroup _) : Set (G k n)) := isCompact_maximalCompact₃.inter_left isClosed_real
  have cl := IsClosedSub.of _ cpt.isClosed
  obtain ⟨ν, hν⟩ : ∃ ν, IsHaar _ ν := ⟨_, cl.isHaar⟩
  have := isHaar_sigmaFinite hν
  have top : ν .univ ≠ ⊤ := by
    rw [← measure_add_measure_compl cpt.measurableSet, hν.compl, add_zero]
    exact (hν.finite.1 cpt).ne
  let χ := (domain Γ).indicator Ψ
  have hχ : Measurable χ := hΨ.indicator (measurableSet_domain hΓ)
  have m2 : Measurable fun p : G k n × G k n => χ (p.1 * p.2) := hχ.comp continuous_mul.measurable
  have sum (g) : ∑' γ : Γ, χ (γ.1 * g) = Ψ g := by
    obtain ⟨γ, h, u⟩ := existsUnique_domain hΓ g
    rw [tsum_eq_single γ fun b hb => Set.indicator_of_notMem (mt (u b) hb) _]
    exact (Set.indicator_of_mem h _).trans (left _ γ.2 g)
  have : Countable Γ := (Subgroup.inclusion_injective hΓ).countable
  have key := H (fun g => ∫⁻ κ, χ (g * κ) ∂ν) m2.lintegral_prod_right' fun κ hκ g => by
    simpa only [mul_assoc] using isHaar_lintegral_mul_left hν hκ fun x => χ (g * x)
  have h1 : ∫⁻ g, ∫⁻ κ, χ (g * κ) ∂ν ∂haarOn (real k n) = (∫⁻ g, Ψ g ∂dquot Γ (real k n)) * ν .univ := by
    rw [lintegral_lintegral_swap m2.aemeasurable, ← lintegral_const]
    refine lintegral_congr_ae ((isHaar_ae_mem hν).mono fun κ hκ => ?_)
    exact ((unimodular_real k n).lintegral_mul_right closedReal.isHaar hκ.1 χ).trans (lintegral_indicator (measurableSet_domain hΓ) _)
  have h2 (g) : ∑' γ : Γ, ∫⁻ κ, χ (γ.1 * g * κ) ∂ν = Ψ g * ν .univ := by
    rw [← lintegral_tsum fun γ => by exact (hχ.comp (continuous_const_mul _).measurable).aemeasurable, ← lintegral_const]
    refine lintegral_congr_ae ((isHaar_ae_mem hν).mono fun κ hκ => ?_)
    simp only [mul_assoc, sum, right κ hκ]
  simp only [h1, h2, lintegral_mul_const' _ _ top, ← mul_assoc] at key
  exact (ENNReal.mul_left_inj (Measure.measure_univ_ne_zero.2 hν.ne_zero) top).1 key

variable (e : r + (m + 1) = n)

theorem lintegral_coordMeasure_tsum {μ : Measure (G k (m + 1))} [SFinite μ]
    (hμ : SameOn (RationalMirabolic k (m + 1)) (dquot (RationalMirabolic k (m + 1)) (real k (m + 1))) μ) {F : G k n → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, ∑' γ : Stab k e, F (γ.1 * g) ∂coordMeasure e μ = ∫⁻ h, ∫⁻ g, .ofReal (absDet g ^ (-(r / 2) : ℝ)) *
      (∫⁻ x, F (block e h (toMat x) g)) ∂haarOn (real k (m + 1)) ∂haarOn (real k r) := by
  have : Countable (Stab k e) := (Subgroup.inclusion_injective (stab_le e)).countable
  have : Countable (RationalMirabolic k (m + 1)) := (Subgroup.inclusion_injective rationalMirabolic_le).countable
  have : Countable ↥(global k r ⊓ real k r) := (Subgroup.inclusion_injective inf_le_left).countable
  let I (h : G k r) (g : G k (m + 1)) : ℝ≥0∞ := .ofReal (absDet g ^ (-(r / 2) : ℝ)) * ∫⁻ x, F (block e h (toMat x) g)
  have mF (h) : Measurable fun p : G k (m + 1) × RealAdelicMatrix k (m + 1) r => F (block e h (toMat p.2) p.1) :=
    hF.comp (Continuous.measurable (by fun_prop))
  have mI (h) : Measurable (I h) := (continuous_absDet_rpow _).measurable.ennreal_ofReal.mul (mF h).lintegral_prod_right'
  have mS : Measurable fun g => ∑' γ : Stab k e, F (γ.1 * g) := .tsum fun γ => hF.comp (continuous_const_mul _).measurable
  let J (p : (G k r × RealAdelicMatrix k (m + 1) r) × G k (m + 1)) := .ofReal (weight p) * ∑' γ : Stab k e, F (γ.1 * point e p)
  have mJ : Measurable J := continuous_weight.measurable.ennreal_ofReal.mul (mS.comp (continuous_point e).measurable)
  have inner {h} (hh : h ∈ real k r) (g) : ∫⁻ x in strip k r m, J ((h, x), g) =
      ∑' (a : ↥(global k r ⊓ real k r)) (b : RationalMirabolic k (m + 1)), I (a.1 * h) (b.1 * g) := by
    let F' (a : G k r) (b : G k (m + 1)) (x : RealAdelicMatrix k (m + 1) r) := F (block e (a * h) (b.1 * toMat x * h.1) (b * g))
    have m1 (a b) : Measurable (F' a b) := hF.comp (continuous_block e continuous_const
      ((continuous_const.matrix_mul continuous_toMat).matrix_mul continuous_const) continuous_const).measurable
    have m2 (a b) : Measurable fun x => ∑' y, F' a b (x + pad k y) := .tsum fun y => (m1 a b).comp (measurable_add_const _)
    have (x : RealAdelicMatrix k (m + 1) r) : ∑' γ : Stab k e, F (γ.1 * point e ((h, x), g)) =
        ∑' (a : ↥(global k r ⊓ real k r)) (b : RationalMirabolic k (m + 1)) (y), F' a b (x + pad k y) := by
      rw [tsum_stab e fun γ => F (γ * point e ((h, x), g))]
      refine tsum_congr fun a => tsum_congr fun b => tsum_congr fun y => congrArg F ?_
      have : toMat (x + pad k y) = padMat k y + toMat x :=
        Matrix.ext (Fin.lastCases (by simp [toMat, pad, padMat]) (by simp [toMat, pad, padMat, ofRat, add_comm]))
      simp only [point, block_mul, this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    simp only [J, weight, this]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_tsum fun a => by exact (Measurable.tsum fun b : RationalMirabolic k (m + 1) => m2 a b).aemeasurable, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => ?_
    rw [lintegral_tsum fun b : RationalMirabolic k (m + 1) => (m2 a b).aemeasurable, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun b => ?_
    have one := absDet_of_mem_global (rationalMirabolic_le b.2)
    simp only [I]
    rw [lintegral_strip (m1 a b), absDet_mul, one, one_mul, ENNReal.ofReal_mul (by positivity),
      ← lintegral_mul_mul hh (rationalMirabolic_subset b.2) one (F := fun x => F (block e (a.1 * h) x (b.1 * g)))
        (hF.comp (Continuous.measurable (by fun_prop)))]
    ring
  rw [coordMeasure, lintegral_map mS (continuous_point e).measurable,
    lintegral_withDensity_eq_lintegral_mul _ continuous_weight.measurable.ennreal_ofReal (by exact mS.comp (continuous_point e).measurable)]
  change ∫⁻ p, J p ∂_ = ∫⁻ h, ∫⁻ g, I h g ∂_ ∂_
  have mI' : Measurable fun p : G k r × G k (m + 1) => I p.1 p.2 :=
    ((continuous_absDet_rpow _).comp continuous_snd).measurable.ennreal_ofReal.mul
      (Measurable.lintegral_prod_right' (f := fun p : (G k r × G k (m + 1)) × RealAdelicMatrix k (m + 1) r => F (block e p.1.1 (toMat p.2) p.1.2))
        (hF.comp (Continuous.measurable (by fun_prop))))
  rw [lintegral_prod _ mJ.aemeasurable, outer, lintegral_prod _ mJ.lintegral_prod_right'.aemeasurable,
    ← lintegral_dquot_tsum (Γ := global k r ⊓ real k r) inf_le_left closedReal (fun _ h => h.2) mI'.lintegral_prod_right']
  refine lintegral_congr_ae ((ae_dquot_real _).mono fun h hh => ?_)
  dsimp only
  rw [lintegral_lintegral_swap (by exact (mJ.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable)]
  simp only [inner hh]
  rw [lintegral_tsum fun a => by exact (Measurable.tsum fun b : RationalMirabolic k (m + 1) => (mI _).comp (continuous_const_mul _).measurable).aemeasurable]
  refine tsum_congr fun a => (hμ.lintegral (by exact .tsum fun b => (mI _).comp (continuous_const_mul _).measurable)
    fun b hb g => ?_).symm.trans (lintegral_dquot_tsum rationalMirabolic_le closedReal rationalMirabolic_subset (mI _))
  simpa [mul_assoc] using (Equiv.mulRight (⟨b, hb⟩ : RationalMirabolic k (m + 1))).tsum_eq fun b => I (a.1 * h) (b.1 * g)

variable (k) in
theorem exists_integral_stab : ∃ c : ℝ≥0, ∀ Φ : G k n → ℂ, Measurable Φ → LeftInv (Stab k e) Φ → IsCompactInvariant₂ Φ →
    ∫ g, Φ g ∂dquot (Stab k e) (real k n) =
      c • ∫ p, weight p • Φ (point e p) ∂(outer k r m).prod (mirabolicQuotMeasure k (m + 1)) := by
  obtain ⟨c, -, H, -⟩ := exists_lintegral_block k e
  obtain ⟨c', -, same⟩ := exists_sameOn k (m + 1)
  refine ⟨c * c', fun Φ hΦ left right => ?_⟩
  have : (dquot (Stab k e) (real k n)).map Φ = (c • coordMeasure e (c' • mirabolicQuotMeasure k (m + 1))).map Φ := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf hΦ, lintegral_map hf hΦ, lintegral_smul_measure]
    exact lintegral_dquot_of_unfold (stab_le e) (fun F hF inv => by rw [H F hF inv, lintegral_coordMeasure_tsum e same hF]; rfl)
      (hf.comp hΦ) (fun a ha g => congrArg f (left a ha g)) fun a ha g => congrArg f (right a ha g)
  have h := congrArg (fun μ => ∫ z : ℂ, z ∂μ) this
  simp only [integral_map hΦ.aemeasurable (f := fun z : ℂ => z) aestronglyMeasurable_id] at h
  rw [h, integral_smul_nnreal_measure, coordMeasure, integral_map (continuous_point e).aemeasurable hΦ.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul continuous_weight.measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [Measure.prod_smul_right, integral_smul_nnreal_measure, mul_smul]
  congr 3 with p
  rw [ENNReal.toReal_ofReal (by have := absDet_pos p.2; unfold weight; positivity)]

end AutomorphicGLn.Family.GeometricSide₂.Cut
