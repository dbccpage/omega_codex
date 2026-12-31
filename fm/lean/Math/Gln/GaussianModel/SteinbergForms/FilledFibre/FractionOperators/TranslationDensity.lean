import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.Defs
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.LinearAlgebra.Matrix.Permutation

noncomputable section
namespace SteinbergForms.Leaf.Setting
open GaussianFoundations Maass RankTwoForms MeasureTheory Matrix SteinbergForms.Leaf.Labelled
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups Pointwise NNReal
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] (L : Setting K n Γ G)

theorem char_eq_one (χ : GL (Fin n) ℚ_[ℓ] →* ℝ≥0) (b : SL(n, ℚ_[ℓ])) : χ b.toGL = 1 := by
  have h (b : SL(n, ℚ_[ℓ])) (d : LabelExponent n) (i : d * d = 1) (e : d * b.1 * d * b.1 = 1) : χ b.toGL = 1 := by
    have a := congrArg χ (show ⟨d, d, i, i⟩ * b.toGL * ⟨d, d, i, i⟩ * b.toGL = 1 from Units.ext e)
    have c := congrArg χ (show (⟨d, d, i, i⟩ * ⟨d, d, i, i⟩ : GL (Fin n) ℚ_[ℓ]) = 1 from Units.ext i)
    simp only [_root_.map_mul, _root_.map_one] at a c
    rwa [mul_right_comm _ (χ b.toGL), c, one_mul, ← sq, pow_eq_one_iff_of_nonneg zero_le two_ne_zero] at a
  cases subsingleton_or_nontrivial (Fin n); · simp [Subsingleton.elim b 1]
  refine SpecialLinearGroup.diagonal_transvection_induction' (χ ·.toGL = 1) b (fun i j n c z => h _ ((Equiv.swap i j).permMatrix _) (by simp [← permMatrix_mul]) ?_)
    (fun i j n c => h _ (diagonal fun k => if k = i then -1 else 1) (by simp +contextual [apply_ite]) ?_) (by simp +contextual)
  · simp only [SpecialLinearGroup.diag2n, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext a b; simp only [mul_diagonal, submatrix_apply, diagonal_apply, one_apply, Equiv.symm_swap, id]; grind
  · refine (congrArg (· * _) ?_).trans ((transvection_mul_transvection_same i j n (-c) c).trans (by simp))
    ext a b; simp only [mul_diagonal, diagonal_mul, SpecialLinearGroup.transvection, Matrix.transvection, Matrix.add_apply, one_apply, single_apply]; grind

theorem measure_relIndex {A : Type} [AddCommGroup A] [MeasurableSpace A] [MeasurableAdd A] (μ : Measure A) [μ.IsAddLeftInvariant] {H B : AddSubgroup A} (l : H ≤ B)
    (z : H.relIndex B ≠ 0) (h : MeasurableSet (H : Set A)) (b : MeasurableSet (B : Set A)) : H.relIndex B * μ H = μ B := by
  have e : MeasurableEmbedding B.subtype := .subtype_coe b
  have : (H.addSubgroupOf B).FiniteIndex := ⟨z⟩
  have : MeasurableAdd B := ⟨fun c => (measurable_subtype_coe.const_add c.1).subtype_mk, fun c => (measurable_subtype_coe.add_const c.1).subtype_mk⟩
  have := Measure.IsAddLeftInvariant.comap μ e
  have := (H.addSubgroupOf B).index_mul_measure (e.measurable h) (μ.comap B.subtype)
  rw [e.comap_apply, e.comap_apply, ← AddSubgroup.coe_map, AddSubgroup.map_addSubgroupOf_eq_of_le l] at this
  simpa [AddSubgroup.relIndex] using this

theorem unit_translate (p g b) : (L.translate p g b).unit = L.unit := by
  let _ := _root_.borel (LabelExponent n)
  have : BorelSpace (LabelExponent n) := ⟨rfl⟩
  have : LocallyCompactSpace (LabelExponent n) := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℚ_[ℓ]))
  let μ : Measure (LabelExponent n) := .addHaar
  have h (L : Setting K n Γ G) : L.unit = (μ.real (box n 0))⁻¹ * μ.real L.base / volume.real L.window := by
    have r := relIndex_box (n := n) (j := 0) (k := L.level); rw [zero_add] at r
    have a := congr($((measure_relIndex μ (B := box n L.level) L.base_le relIndex_ne_zero L.isOpen_base.measurableSet isOpen_box.measurableSet).trans
      (measure_relIndex μ (box_mono L.level.zero_le) (by simp [r, NeZero.ne]) isOpen_box.measurableSet isOpen_box.measurableSet).symm).toReal)
    have z := ENNReal.toReal_ne_zero.2 ⟨(isOpen_box (k := 0)).measure_ne_zero μ ⟨0, zero_mem _⟩, isCompact_box.measure_ne_top⟩
    rw [unit, ← div_div, inv_mul_eq_div, Measure.real.eq_1 μ (box n 0)]; congr 1
    rw [div_eq_div_iff (mod_cast relIndex_ne_zero) z]; simpa [r, mul_comm, Measure.real] using a.symm
  obtain ⟨_, _, _⟩ : _ ∧ _ ∧ _ := ⟨L.borel, L.topGroup, L.rightInvariant⟩
  have e : ((L.translate p g b).base : Set (LabelExponent n)) = b.toGL • (L.base : Set (LabelExponent n)) := Set.ext fun _ => by rw [Set.mem_smul_set_iff_inv_smul_mem, ← map_inv]; rfl
  rw [h, h L, Measure.real.eq_1 μ (L.translate p g b).base, e, ← distribHaarChar_mul, char_eq_one, ENNReal.coe_one, one_mul]
  exact congrArg (_ / ENNReal.toReal ·) (measure_preimage_mul_right _ g _)

end SteinbergForms.Leaf.Setting
