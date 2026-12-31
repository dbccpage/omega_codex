import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Matrix
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n r m p₀ : ℕ} {ψ : AddChar (Adele k) Circle}
  {F W W' : G k n → ℂ} {y : ℝ}

namespace Sharp

variable (k) in
abbrev Mat (m r : ℕ) := Fin m → Fin r → Adele k

instance : (volume : Measure (Fin r → Adele k)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
instance : (volume : Measure (Mat k m r)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _

def ofRat : (Fin m → Fin r → k) →+ Mat k m r := ((principal k).toAddMonoidHom.compLeft _).compLeft _

@[simp] theorem ofRat_apply (η : Fin m → Fin r → k) (i j) : ofRat η i j = principal k (η i j) := rfl

theorem ofRat_injective : Function.Injective (ofRat : _ → Mat k m r) := fun _ _ h =>
  funext fun i => funext fun j => (principal k).injective (congrFun₂ h i j)

variable (k) in
theorem adeleCell_spec : MeasurableSet (adeleCell k) ∧ IsCompact (closure (adeleCell k)) ∧
    ∀ x, ∃! a : k, principal k a + x ∈ adeleCell k := by
  refine Classical.epsilon_spec (p := fun s : Set (Adele k) => MeasurableSet s ∧ IsCompact (closure s) ∧
    ∀ x, ∃! a : k, principal k a + x ∈ s) ?_
  let I : Set (realAdeles k) := {x | IsInt x.1 ∧ x.1.1.re ∈ Set.Ico 0 1}
  have hI : MeasurableSet I := measurable_subtype_coe (isClopen_isInt.1.measurableSet.inter
    ((Complex.measurable_re.comp measurable_fst) measurableSet_Ico))
  have hJ : IsCompact ((↑) ⁻¹' {x : Adele k | IsInt x ∧ ‖x.1‖ ≤ 1} : Set (realAdeles k)) :=
    isClosed_realAdeles.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_box 1)
  have sub : I ⊆ (↑) ⁻¹' {x : Adele k | IsInt x ∧ ‖x.1‖ ≤ 1} := fun x hx => ⟨hx.1, by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simpa [(mem_realAdeles_iff.1 x.2).1, abs_of_nonneg hx.2.1] using hx.2.2.le⟩
  let ι (a : ℚ) : realAdeles k := ⟨_, ratCast_mem_realAdeles a⟩
  have one (x : realAdeles k) : ∃! a : ℚ, ι a + x ∈ I := by
    refine ((Equiv.neg ℚ).existsUnique_congr fun a => ?_).2 (existsUnique_rat x.2)
    simp [I, ι, add_comm]
  have two (a b : ℚ) : coords k (principal k (a + b * (intGen k : k))) = (ι a, ι b) := by
    rw [← ContinuousLinearEquiv.eq_symm_apply, coords_symm_apply, map_add, map_mul]
  refine ⟨coords k ⁻¹' I ×ˢ I, ((continuous_fst.comp (coords k).continuous).measurable hI).inter
    ((continuous_snd.comp (coords k).continuous).measurable hI),
    ((coords k).toHomeomorph.isCompact_preimage.2 (hJ.prod hJ)).closure_of_subset fun x hx => ⟨sub hx.1, sub hx.2⟩, fun x => ?_⟩
  obtain ⟨a, ha, ua⟩ := one (coords k x).1
  obtain ⟨b, hb, ub⟩ := one (coords k x).2
  refine ⟨a + b * (intGen k : k), ?_, fun c hc => ?_⟩
  · show coords k _ ∈ I ×ˢ I
    rw [map_add (coords k), two]
    exact ⟨ha, hb⟩
  · obtain ⟨a', b', rfl⟩ := exists_rat_coords c
    change coords k _ ∈ I ×ˢ I at hc
    rw [map_add (coords k), two] at hc
    rw [ua a' hc.1, ub b' hc.2]

variable (k) in
def cell (m r : ℕ) : Set (Mat k m r) := {y | ∀ i j, y i j ∈ adeleCell k}

theorem measurableSet_cell : MeasurableSet (cell k m r) := by
  convert MeasurableSet.univ_pi fun _ : Fin m => MeasurableSet.univ_pi fun _ : Fin r => (adeleCell_spec k).1
  ext; simp [cell]

theorem isCompact_closure_cell : IsCompact (closure (cell k m r)) :=
  (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => (adeleCell_spec k).2.1).closure_of_subset
    fun _ h i _ j _ => subset_closure (h i j)

instance : Countable (ofRat : _ →+ Mat k m r).range :=
  have := countable_field k
  (AddMonoidHom.rangeRestrict_surjective _).countable

theorem isFundamental_cell : IsAddFundamentalDomain (ofRat : _ →+ Mat k m r).range (cell k m r) := by
  refine .mk' measurableSet_cell.nullMeasurableSet fun x => ?_
  choose a ha ua using fun i j => (adeleCell_spec k).2.2 (x i j)
  refine ⟨⟨ofRat a, a, rfl⟩, ha, ?_⟩
  rintro ⟨_, b, rfl⟩ h
  exact Subtype.ext (congrArg ofRat (funext₂ fun i j => ua i j _ (h i j)))

theorem volume_cell_ne_zero : volume (cell k m r) ≠ 0 := isFundamental_cell.measure_ne_zero
  (Measure.measure_univ_ne_zero.1 (isOpen_univ.measure_ne_zero _ ⟨0, trivial⟩))

theorem volume_cell_ne_top : volume (cell k m r) ≠ ⊤ :=
  ((measure_mono subset_closure).trans_lt isCompact_closure_cell.measure_lt_top).ne

theorem integral_cellMeasure (φ : Mat k m r → ℂ) :
    ∫ y, φ y ∂cellMeasure k m r = (volume (cell k m r))⁻¹.toReal * ∫ y in cell k m r, φ y := by
  rw [cellMeasure, ProbabilityTheory.cond, integral_smul_measure, Complex.real_smul]
  rfl

theorem integral_cell_add {φ : Mat k m r → ℂ} (h : ∀ η x, φ (ofRat η + x) = φ x) (a : Mat k m r) :
    ∫ y, φ (a + y) ∂cellMeasure k m r = ∫ y, φ y ∂cellMeasure k m r := by
  rw [integral_cellMeasure, integral_cellMeasure, isFundamental_cell.setIntegral_eq (f := φ)
    (isFundamental_cell.vadd_of_comm a) (by rintro ⟨_, η, rfl⟩ x; exact h η x)]
  congr 1
  exact ((measurePreserving_add_left volume a).setIntegral_image_emb (measurableEmbedding_addLeft a) φ _).symm

theorem integral_eq_tsum_cell {φ : Mat k m r → ℂ} (h : Integrable φ) :
    ∫ y, φ y = ∑' η, ∫ y in cell k m r, φ (ofRat η + y) := by
  rw [isFundamental_cell.integral_eq_tsum'' φ h, ← (AddMonoidHom.ofInjective ofRat_injective).toEquiv.tsum_eq]
  rfl

theorem lintegral_eq_tsum_cell (φ : Mat k m r → ENNReal) : ∫⁻ y, φ y = ∑' η, ∫⁻ y in cell k m r, φ (ofRat η + y) := by
  rw [isFundamental_cell.lintegral_eq_tsum'' φ, ← (AddMonoidHom.ofInjective ofRat_injective).toEquiv.tsum_eq]
  rfl

def mulRight (a : G k r) : Mat k m r ≃ₜ Mat k m r where
  toFun y i := y i ᵥ* a.1
  invFun y i := y i ᵥ* (a⁻¹).1
  left_inv y := by simp only [vecMul_vecMul, Units.mul_inv, vecMul_one]
  right_inv y := by simp only [vecMul_vecMul, Units.inv_mul, vecMul_one]
  continuous_toFun := continuous_pi fun i => (continuous_apply i).matrix_vecMul continuous_const
  continuous_invFun := continuous_pi fun i => (continuous_apply i).matrix_vecMul continuous_const

theorem integral_mul_right {a : G k r} (ha : absDet a = 1) (φ : Mat k m r → ℂ) :
    ∫ y : Mat k m r, φ (fun i => y i ᵥ* a.1) = ∫ y, φ y := by
  have : MeasurePreserving (fun x : Fin r → Adele k => x ᵥ* a.1) :=
    ⟨(continuous_id.matrix_vecMul continuous_const).measurable, by
      rw [map_vecMul_volume, show ideleNorm a.1.det = 1 from ha]; simp⟩
  exact MeasurePreserving.integral_comp (f := mulRight a) (volume_preserving_pi fun _ : Fin m => this)
    (mulRight a).measurableEmbedding φ

theorem integral_swap : ∃ c : NNReal, ∀ φ : Mat k m r → ℂ, ∫ y, φ y = c • ∫ y : Mat k r m, φ (fun i j => y j i) := by
  let E : Mat k r m ≃ₜ+ Mat k m r :=
    { toFun y i j := y j i, invFun y i j := y j i, map_add' _ _ := rfl,
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  refine ⟨Measure.addHaarScalarFactor volume (volume.map E), fun φ => ?_⟩
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul volume (volume.map E)]
  rw [integral_smul_nnreal_measure]
  congr 1
  exact E.toHomeomorph.measurableEmbedding.integral_map φ

theorem integral_mul_left {a : Matrix (Fin m) (Fin m) (Adele k)} (unit : IsUnit a.det) (ha : ideleNorm a.det = 1)
    (φ : Mat k m r → ℂ) : ∫ y : Mat k m r, φ (fun i j => ∑ l, a i l * y l j) = ∫ y, φ y := by
  obtain ⟨c, hc⟩ := integral_swap (k := k) (m := m) (r := r)
  rw [hc, hc φ, ← integral_mul_right (a := GeneralLinearGroup.mk'' aᵀ (by rwa [det_transpose]))
    (by rw [← det_transpose] at ha; exact ha) fun y : Mat k r m => φ fun i j => y j i]
  congr 2 with y
  congr 1
  funext i j
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end Sharp
open Sharp

instance : IsProbabilityMeasure (cellMeasure k m r) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite volume_cell_ne_zero volume_cell_ne_top

variable (k m r) in
theorem exists_compact_cellMeasure : ∃ C, IsCompact C ∧ ∀ᵐ y ∂cellMeasure k m r, y ∈ C :=
  ⟨_, isCompact_closure_cell, (ProbabilityTheory.ae_cond_mem measurableSet_cell).mono fun _ h => subset_closure h⟩

theorem integrable_cellMeasure {φ : (Fin m → Fin r → Adele k) → ℂ} (hφ : Continuous φ) : Integrable φ (cellMeasure k m r) :=
  Integrable.smul_measure ((hφ.continuousOn.integrableOn_compact isCompact_closure_cell).mono_set subset_closure)
    (ENNReal.inv_ne_top.2 volume_cell_ne_zero)

end AutomorphicGLn.Family
