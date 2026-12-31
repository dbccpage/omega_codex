import Gln.GaussianModel.RationalPoints.Construction.Reading.LabelledDegrees

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Galois Topology
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap pi ker
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] {ι κ σ τ E U X : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] [Variety k X]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]

namespace FlatSheafReading
open ComplexConjugate
open scoped ComplexOrder
variable {W : FlatSheaf k (Fin 2 → E) K} (y : FlatSheafReading σ W) {u : E} {g : Label K (Matrix σ σ ℂ)}

def rows (A : Matrix τ σ GaussianInt) : FlatSheafReading τ W where
  toDivisible := y.map fun p j => M.row (A j.2) fun l => p (j.1, l)
  fin_line H j x := by rw [Divisible.map_div, LPoint.map_apply _ _ (Subbundle.line.comp _)]; exact (y.fin H x).mem _
  axis H i j x h := by
    rw [Divisible.map_div, LPoint.map_apply _ _ (Subbundle.line.comp _), ← LPoint.point_line _]; exact y.neutral_point h
  diag H j x h := by
    have : ((y.div H).map fun p j => p (0, j) - p (1, j)).In (W.Neutral x) := ⟨by simp, fun j => by rw [LPoint.map_lines]; exact y.diag H j h⟩
    convert this.mem fun p => line (M.row (A j) p) using 1
    rw [Divisible.map_div, LPoint.map_apply _ _ (Subbundle.line.comp _), LPoint.map_apply _ _ (Subbundle.line.comp _)]; simp [M.row, smul_sub]

theorem rows_point (A : Matrix τ σ GaussianInt) (H i a) : (y.rows A).point H i a = y.point H i (A.vecMul a) := by
  rw [point, point, rows, Divisible.map_div, LPoint.point_map _ _]; simp only [← M.row_rows]; rfl

variable {y} [Uncountable k] (h : y.Labelled u g)
include h

theorem Labelled.inv (H) : (y.div H).In g.Inv := ⟨by simp, fun j => g.inv_iff.2 fun B m => (eq_of_le_of_rk_le (by simp) <| by
  rw [eq_sub_of_add_eq (rk_sup_add_inf ..), ((g.isCompl_pow m).1.mono inf_le_right inf_le_right).eq_bot, ((h.1 _).2 H).rk_eq, ((h.1 _).2 H).rk_eq, ← mul_add,
    g.rk_eq m, g.rk_eq m.compl, measureReal_add_measureReal_compl m]; simp [LPoint.lines]).ge⟩

protected theorem Labelled.rows (A : Matrix τ σ GaussianInt) :
    ∃ c, (y.rows A).Labelled u (g.map (fun m => .of fun a b => ∑ j, ∑ l, conj (A a j : ℂ) * (A b l : ℂ) * m j l) c) := by
  have c : Measurable fun m : Matrix σ σ ℂ => Matrix.of fun a b => ∑ j, ∑ l, conj (A a j : ℂ) * (A b l : ℂ) * m j l :=
    measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun _ => measurable_form _
  have e (v : τ → GaussianInt) (m : Matrix σ σ ℂ) : ∑ a, ∑ b, conj (v a : ℂ) * (v b : ℂ) * ∑ j, ∑ l, conj (A a j : ℂ) * (A b l : ℂ) * m j l =
      ∑ j, ∑ l, conj ((A.vecMul v j : GaussianInt) : ℂ) * ((A.vecMul v l : GaussianInt) : ℂ) * m j l := by
    simp only [Matrix.vecMul, dotProduct, map_sum, Finset.sum_mul_sum]
    simp only [Finset.sum_mul, Finset.mul_sum, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1), fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => by simp; ring
  refine ⟨c, fun B => ⟨(h.invariant_map B).1, fun H => ((h.invariant_map B).2 H).map (by fun_prop)⟩, ?_, fun H i a s => ?_⟩
  · refine (ae_all_iff.2 fun a => (ae_map_iff c.aemeasurable (measurableSet_le measurable_const (measurable_form _))).2
      (h.2.mono fun m p => le_of_le_of_eq ?_ (e a m).symm)).mono fun _ => posSemidef_of_rows
    refine (p.dotProduct_mulVec_nonneg fun j => (A.vecMul a j : GaussianInt)).trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; congr! 2; simp; ring
  · rw [rows_point, g.map_apply (measurableSet_le (measurable_rowHeight a) measurable_const)]
    convert h.step H i (A.vecMul a) s; ext m; exact iff_of_eq (congr($(e a m).re ≤ _))

end FlatSheafReading
end GaussianFoundations.Points.Construction
