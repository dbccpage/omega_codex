import Gln.GaussianModel.RationalPoints.Construction.Peeling.RiemannRoch
import Gln.GaussianModel.RationalPoints.Construction.Peeling.ProbeInequality
import Gln.GaussianModel.RationalPoints.Construction.Peeling.MixtureSpan
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.FibreSubsheaves

noncomputable section
namespace GaussianFoundations.Points.Construction.Vars
open Lin.Sub Rules Filter Topology Peel Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {σ : Type*} [Fintype σ]
  {V : Vars c} {F : Axis c} {x v : Axis c → c.spectrum.N} {D : Axis c → Z → ℝ} {P : Peel.Mixture c σ} {A S Y Y' : L.Sub ι} {a w δ : ℝ}
  {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] {p : ShiftEquivariantMap U (Axis c → c.spectrum.N)}
  {χ : (Axis c → c.spectrum.N) → (Axis c → c.spectrum.N) → ℝ} (r : V.Roch Y Y' χ) (s : ∀ x, V.IsFiniteDegreeSubquotient (p x) Y Y')
open GaussianFoundations.Flag

def Roch.setting : Setting (.single ι c) V p (Flat.degreeData s) fun x v => χ (p x) (p v) :=
  have bot : (⊥ : Between Y Y').1 = Y := inf_eq_left.2 r.le
  have base (v φ) : (Direction.probe (.single ι c) V.axes v φ).D V = V.single ι v := (Direction.probe_D_eq_of_axes_subset le_rfl).trans (Fibres.singleFibre_probe_eq v)
  have fin {P : Construction.Mixture U} {X} (pos : P.Positive (SlopeInstability.firstSideDirections U).forms) (h : (Fibres.single ι c).IsAmbientSubsheaf V X)
      (k : ∀ v ∈ P.support, ((Direction.probe (.single ι c) V.axes (p v) 0).D V).C X) (u) : V.Fin (p u) X :=
    (quadratic p (Fibres.one h).1 (Fibres.one h).2 (Mixture.Positive.span_eq (by simpa using pos)) (fun v m => (base (p v) 0 ▸ k v m).1) u).1
  have low := form_apply (fun x => (s x).left) (r.le.trans (s 0).le_ambient_pow)
  { j a := a.1
    map_inf := Between.val_inf
    rk_eq a := (add_sub_cancel ..).symm
    onto {X} l h := ⟨⟨X, l, h⟩, rfl⟩
    inl := id
    form := .id
    ev_inl _ _ := rfl
    mixed_inl _ _ _ _ := rfl
    R v φ := .probe _ _ (p v) φ
    R_inl _ _ := rfl
    other v := .inl ⟨v, rfl⟩
    mem {a} v h := by rw [base]; exact ⟨h v, a.le.trans (s v).le_ambient_pow⟩
    d_eq {a} v h := by simp only [base, bot, single_d]; simp [Flat.degreeData, low, form_apply h (a.le.trans (s v).le_ambient_pow)]
    base := V.form p Y
    base_eq u := by rw [bot, low, Fibres.single_deg]
    fin := fin
    finite_along_probe pos h k u := h.mono fun _ l => ⟨fin pos h k u, l.2⟩
    bot v := by rw [base, bot]; exact r.left _
    top v := by rw [base]; exact r.right _
    roch {x D} d v δ z := by
      let P : Peel.Mixture c Unit := ⟨1, fun _ => p v, by simp⟩
      obtain ⟨K, m, m'⟩ := ((Moderate.of_bounded (P := P) (bounded_mix r.left) (s x).left).and (Moderate.of_bounded (P := P) (bounded_mix r.right) (s x).right)).exists
      filter_upwards [r.out d (p v) z, eventually_gt_atTop 0] with a h l
      rw [base, bot]; exact h.trans (congrArg₂ _ (m'.q_probe_single_eq d () 0 l) (m.q_probe_single_eq d () 0 l)).ge }

theorem Roch.cools (r : V.Roch Y Y' χ) : (Flat.degreeData s).Cools fun x v => χ (p x) (p v) :=
  ⟨(r.setting s).boundedSlopes, fun pos x => (r.setting s).le_flagDeg pos x⟩

end GaussianFoundations.Points.Construction.Vars
