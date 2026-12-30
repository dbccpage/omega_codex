import Gln.GaussianModel.Ramanujan.Automorphic.AdelicGroups

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Cusp
open NumberField GaussianFoundations.Ideles Matrix Module
open scoped MatrixGroups
variable {n : ℕ} (E : Type) [Field E] [NumberField E]

def dilate (t : ℝ) : Idele E := realIdele E (-(finrank ℚ E * t))

variable {E}

@[simp] theorem arch_dilate (t : ℝ) : arch (dilate E t).1 = algebraMap ℝ _ t.exp := by
  simp [dilate, (finrank_pos (R := ℚ) (M := E)).ne']

@[simp] theorem ev_dilate (v) (t : ℝ) : ev v (dilate E t).1 = 1 := ev_realIdele ..
@[simp] theorem dilate_zero : dilate E 0 = 1 := by simp [dilate]
theorem dilate_add (s t : ℝ) : dilate E (s + t) = dilate E s * dilate E t := by simp only [dilate, mul_add, neg_add, realIdele_add]
theorem dilate_neg (t : ℝ) : dilate E (-t) = (dilate E t)⁻¹ := by simp [dilate, realIdele_neg]
@[simp] theorem inorm_dilate (t : ℝ) : inorm (dilate E t) = Real.exp (finrank ℚ E * t) := by simp [dilate]
@[fun_prop] theorem continuous_dilate : Continuous (dilate E) := by unfold dilate; fun_prop

theorem dilate_sum {ι : Type} (s : Finset ι) (t : ι → ℝ) : dilate E (∑ i ∈ s, t i) = ∏ i ∈ s, dilate E (t i) := by
  induction s using Finset.cons_induction <;> simp [dilate_add, *]

variable (E) in
def torus (t : Fin n → ℝ) : GA n E :=
  ⟨diagonal fun i => dilate E (t i), diagonal fun i => dilate E (-t i), by simp [dilate_neg], by simp [dilate_neg]⟩

theorem coe_torus (t : Fin n → ℝ) : (torus E t).1 = diagonal fun i => (dilate E (t i)).1 := rfl
@[simp] theorem torus_zero : torus E (0 : Fin n → ℝ) = 1 := Units.ext (by simp [coe_torus])
theorem torus_add (s t : Fin n → ℝ) : torus E (s + t) = torus E s * torus E t := Units.ext (by simp [coe_torus, dilate_add])
theorem torus_neg (t : Fin n → ℝ) : torus E (-t) = (torus E t)⁻¹ := Units.ext rfl
theorem det_torus (t : Fin n → ℝ) : GeneralLinearGroup.det (torus E t) = dilate E (∑ i, t i) := Units.ext (by simp [coe_torus, dilate_sum])

@[fun_prop] theorem continuous_torus : Continuous (torus (n := n) E) :=
  have : Continuous fun t : Fin n → ℝ => (torus E t).1 :=
    .matrix_diagonal (continuous_pi fun i => Units.continuous_val.comp (continuous_dilate.comp (continuous_apply i)))
  Units.continuous_iff.2 ⟨this, this.comp continuous_neg⟩

theorem conj_torus (t : Fin n → ℝ) (g : GA n E) (i j) : ((torus E t)⁻¹ * g * torus E t) i j = dilate E (t j - t i) * g i j := by
  simp only [← torus_neg, Units.val_mul, coe_torus, mul_diagonal, diagonal_mul, sub_eq_add_neg, dilate_add, Pi.neg_apply]; ring

variable (E) in
def torusSL (t : Fin n → ℝ) (h : ∑ i, t i = 0) : AdelicSpecialLinear n E := ⟨torus E t, by simpa [h] using congr($(det_torus (E := E) t).1)⟩

@[simp] theorem toGL_torusSL (t : Fin n → ℝ) (h) : (torusSL E t h).toGL = torus E t := Units.ext rfl

end RamanujanBound.Cusp
