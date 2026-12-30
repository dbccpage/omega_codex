import Gln.GaussianModel.RationalPoints.Construction.Restriction.SheafHypotheses
import Gln.GaussianModel.RationalPoints.Construction.Peeling.OneFibreInequality

namespace GaussianFoundations.Points.Construction
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι U : Type} [Finite ι] {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {V : Vars c} {Y Y' : L.Sub ι}
  [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] {p : ShiftEquivariantMap U (Axis c → c.spectrum.N)}

theorem Vars.Roch.exists_probed {χ} (r : V.Roch Y Y' χ) (s : ∀ x, V.IsFiniteDegreeSubquotient (p x) Y Y') {q : Form U} (low : ∀ x v, -(q x * q v) ≤ χ (p x) (p v)) :
    ∃ A : Cut.Probed U (Flat.degreeData s) fun x v => χ (p x) (p v), A.dir = id ∧ ∀ a b x, A.law a b x = V.slopes (p x) a.1 b.1 :=
  ⟨(r.setting s).probed (law := fun a b x => V.slopes (p x) a.1 b.1) (fun _ _ _ _ _ _ => .of_forall fun _ => rfl)
    fun v => ⟨-q v • q, fun x => (low x v).trans_eq' (by simp [mul_comm])⟩, rfl, fun _ _ _ => rfl⟩

end GaussianFoundations.Points.Construction
