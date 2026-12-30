import Gln.Results.AllFields.MackeyObstruction.Steps
import Gln.Results.AllFields.MackeyObstruction.SchurDegrees

set_option autoImplicit false

open groupCohomology Matrix

theorem SectionsAndComplements.Close.Gu.st_schur : SectionsAndComplements.Close.Gu.St_schur := fun G _ x => by
  refine ⟨⟨?_, ?_⟩, fun m P ⟨c, _, h⟩ i => Schur.degree i.1 P c h fun W s => i.2 W fun u => s u u.2⟩
  · rintro ⟨P, c, ⟨z, e, rfl⟩, h⟩
    refine (H2π_eq_zero_iff z).2 ⟨fun g => Additive.ofMul (GeneralLinearGroup.det (P g)), funext fun ⟨g, g'⟩ => .trans ?_ (e g g').symm⟩
    have : GeneralLinearGroup.det (P g * P g') = c g g' * GeneralLinearGroup.det (P (g * g')) := Units.ext ((congrArg det (h g g')).trans (by simp))
    show Additive.ofMul (GeneralLinearGroup.det (P g') / GeneralLinearGroup.det (P (g * g')) * GeneralLinearGroup.det (P g)) = _
    rw [div_mul_eq_mul_div, mul_comm, ← map_mul, this, mul_div_cancel_right]
  · rintro rfl
    exact ⟨1, 1, ⟨0, fun _ _ => rfl, map_zero _⟩, fun _ _ => by simp⟩
