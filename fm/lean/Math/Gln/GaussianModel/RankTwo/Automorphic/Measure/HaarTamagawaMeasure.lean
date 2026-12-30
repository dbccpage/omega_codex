import Gln.GaussianModel.RankTwo.Automorphic.Measure.AdelicPlane

noncomputable section
namespace Automorphic
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open scoped Matrix ENNReal
variable {F : Type} [Field F] [NumberField F] {g h : GA F}

def unipotentPart (g : GA F) : Adele F := (g * (ofRow (g.1 1))⁻¹).1 0 1

@[fun_prop] theorem measurable_unipotentPart : Measurable (unipotentPart (F := F)) :=
  (Units.continuous_val.matrix_elem 0 1).measurable.comp (measurable_id.mul (measurable_ofRow.comp (continuous_row_adelicGL 1).measurable).inv)

@[fun_prop] theorem measurable_upperGL : Measurable fun x : Adele F => upperRightHom x := Continuous.measurable (by fun_prop)

theorem upper_unipotentPart (d : g.det = 1) : upperRightHom (unipotentPart g) * ofRow (g.1 1) = g :=
  (eq_upper_mul (d.trans (det_ofRow _).symm) (row_ofRow g).symm).symm

theorem unipotentPart_upper_mul (d : g.det = 1) (x) : unipotentPart (upperRightHom x * g) = x + unipotentPart g := by
  rw [unipotentPart, row_upper_mul, mul_assoc, mul_inv_eq_of_eq_mul (upper_unipotentPart d).symm, ← AddChar.map_add_eq_mul]; rfl

variable (F) in
irreducible_def slHaar : Measure (GA F) := (volume.prod volume).map fun z : (Fin 2 → Adele F) × Adele F => upperRightHom z.2 * ofRow z.1

theorem preserving_ofRow :
    MeasurePreserving (fun z : (Fin 2 → Adele F) × Adele F => upperRightHom z.2 * ofRow z.1) (volume.prod volume) (slHaar F) :=
  ⟨by fun_prop, (slHaar_def F).symm⟩

theorem preserving_row : MeasurePreserving (fun g : GA F => (g.1 1, unipotentPart g)) (slHaar F) (volume.prod volume) := by
  have m := (continuous_row_adelicGL (F := F) 1).measurable.prodMk measurable_unipotentPart
  refine ⟨m, ?_⟩
  rw [slHaar_def, Measure.map_map m preserving_ofRow.1]
  refine (Measure.map_congr ((Measure.quasiMeasurePreserving_fst.ae ae_row_ofRow).mono fun z e => ?_)).trans Measure.map_id
  simp only [Function.comp, unipotentPart, row_upper_mul, e, mul_inv_cancel_right]; rfl

instance : SigmaFinite (slHaar F) := preserving_row.sigmaFinite

theorem isClosed_det_eq_one : IsClosed {g : GA F | g.det = 1} := isClosed_eq (by fun_prop) continuous_const

theorem ae_det_slHaar : ∀ᵐ g ∂slHaar F, g.det = 1 := by
  rw [slHaar_def, ae_map_iff preserving_ofRow.aemeasurable isClosed_det_eq_one.measurableSet]
  simp only [map_mul, det_upper]; simp

theorem preserving_twist (h : GA F) : MeasurePreserving (diagonalGL h.det⁻¹ 1 * · * h) (slHaar F) (slHaar F) := by
  have := (preserving_vecMul h).skew_product (g := fun y x => h.det⁻¹.1 * x + unipotentPart (diagonalGL h.det⁻¹ 1 * ofRow y * h)) (by fun_prop)
    (.of_forall fun _ => ((measurePreserving_add_right _ _).comp (preserving_idele_mul h.det⁻¹)).map_eq)
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (inv_pos.2 (inorm_pos _)).le, ← mul_inv, ← map_mul,
    mul_inv_cancel, map_one, inv_one, ENNReal.ofReal_one, one_smul] at this
  refine (preserving_ofRow.comp (this.comp preserving_row)).congr (by fun_prop) (ae_det_slHaar.mono fun g d => ?_)
  have e := upper_unipotentPart (g := diagonalGL h.det⁻¹ 1 * ofRow (g.1 1) * h) (by simp)
  rw [row_mul, row_diagonal_mul, row_ofRow, Units.val_one, one_smul] at e
  simp only [Function.comp, AddChar.map_add_eq_mul]
  conv_rhs => rw [← upper_unipotentPart d, ← mul_assoc, diagonalGL_mul_upper]
  rw [mul_assoc, e]; simp only [mul_assoc, inv_one, mul_one]

theorem preserving_right (d : h.det = 1) : MeasurePreserving (· * h) (slHaar F) (slHaar F) := by simpa [d] using preserving_twist h

theorem exists_eq_smul_slHaar (ν : Measure (GA F)) [SigmaFinite ν] (d : ∀ᵐ g ∂ν, g.det = 1) (i : ∀ h : GA F, h.det = 1 → MeasurePreserving (· * h) ν ν) :
    ∃ c : ℝ≥0∞, ν = c • slHaar F := by
  let S : Subgroup (GA F) := Matrix.GeneralLinearGroup.det.ker
  have : SecondCountableTopology S := IsInducing.subtypeVal.secondCountableTopology
  let r (g : GA F) : S := ⟨(diagonalGL g.det⁻¹ 1 * g)⁻¹, by simp [S]⟩
  have m : Measurable r := Continuous.measurable (by fun_prop)
  have key (ν : Measure (GA F)) (d : ∀ᵐ g ∂ν, g.det = 1) (i : ∀ h : GA F, h.det = 1 → MeasurePreserving (· * h) ν ν) :
      MeasurePreserving (·.1⁻¹) (ν.map r) ν ∧ (ν.map r).IsMulLeftInvariant := by
    refine ⟨⟨by fun_prop, ?_⟩, ⟨fun h => ?_⟩⟩ <;> rw [Measure.map_map (by fun_prop) m]
    · exact (Measure.map_congr (d.mono fun g e => by simp [r, e])).trans Measure.map_id
    · conv_rhs => rw [← (i _ h⁻¹.2).map_eq, Measure.map_map m (by fun_prop)]
      congr 1; ext g : 2; simp [r, show h.1.det = 1 from h.2, mul_assoc]
  obtain ⟨p, _⟩ := key ν d i
  obtain ⟨q, _⟩ := key _ ae_det_slHaar fun _ => preserving_right
  have := p.sigmaFinite
  have := q.sigmaFinite
  obtain ⟨s, -, -, a, b⟩ := Measure.exists_subset_measure_lt_top (μ := (slHaar F).map r) .univ
    ((NeZero.pos _).trans_eq ((preserving_row.comp q).measure_preimage nullMeasurableSet_univ).symm)
  have := congrArg (Measure.map (·.1⁻¹)) (measure_eq_div_smul (ν.map r) _ a.ne' b.ne)
  exact ⟨_, p.map_eq.symm.trans (this.trans (q.smul_measure _).map_eq)⟩

theorem preserving_left (d : h.det = 1) : MeasurePreserving (h * ·) (slHaar F) (slHaar F) := by
  have u (t : Adele F) : MeasurePreserving (upperRightHom t * ·) (slHaar F) (slHaar F) :=
    (preserving_ofRow.comp (((MeasurePreserving.id _).prod (measurePreserving_add_left _ t)).comp preserving_row)).congr (by fun_prop)
      (ae_det_slHaar.mono fun g d => by simp only [Function.comp, Prod.map, id, AddChar.map_add_eq_mul, mul_assoc, upper_unipotentPart d])
  let w := MeasurableEquiv.mulLeft (weylGL : GA F)
  have p := w.measurable.measurePreserving (slHaar F)
  have := p.symm.sigmaFinite
  obtain ⟨c, e⟩ := exists_eq_smul_slHaar ((slHaar F).map w) (w.measurableEmbedding.ae_map_iff.2 (by simpa [w] using ae_det_slHaar))
    fun h d => by convert p.comp ((preserving_right d).comp p.symm); simp [w, mul_assoc]
  have l (t : Adele F) : MeasurePreserving (lowerGL t * ·) (slHaar F) (slHaar F) := by
    rw [e] at p
    convert p.symm.comp (((u (-t)).smul_measure c).comp p)
    change _ = weylGL⁻¹ * (_ * (weylGL * _))
    simp only [← mul_assoc, mul_left_inj]; ext : 1; simp [weylGL]
  obtain ⟨a, b, c, x, rfl⟩ := exists_elementary d
  simpa only [Function.comp_def, mul_assoc] using (u a).comp ((l b).comp ((u c).comp (l x)))

theorem preserving_both (d : (g * h).det = 1) : MeasurePreserving (g * · * h) (slHaar F) (slHaar F) := by
  simpa [Function.comp_def, mul_assoc] using (preserving_left (h := g * (diagonalGL h.det⁻¹ 1)⁻¹) (by simpa using d)).comp (preserving_twist h)

end Automorphic
