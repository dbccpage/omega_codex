import Gln.GaussianModel.RankTwo.Points.Separation.Defs
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.Rescale

namespace RankTwoForms.Points.Separate
open GaussianFoundations Maass Lattices Planes Filter
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Y : Rules W} {t : ℝ} {s w u : Leg}

theorem Follows.rescale {B P} (h : Follows W B (s / u) (w / u) P) : Follows W B s w fun q a => (P q a).scale u u := fun ε e => by
  have o := inv_pos.2 u.pos
  refine (h (ε / (1 + (u : ℝ)⁻¹)) (by positivity)).imp fun θ h => ⟨h.1, h.2.mono fun q h a => ?_⟩
  convert (h a).rescale u (c := 1 + (u : ℝ)⁻¹) (by linarith) (by field_simp; linarith [u.pos]) using 1
  · field_simp
  · simp

theorem leg_div_le (h : (w : ℝ) ≤ s) : ((w / u : Leg) : ℝ) ≤ (s / u : Leg) := by rw [Leg.coe_div, Leg.coe_div]; gcongr 1

theorem Tells.rescale [Sheaves L] [Places L] {X B B'} : Tells Y X B B' → ∀ p : 0 < t, Tells (Y.rescale p) X B B'
  | ⟨s, w, lo, hi, b, c, h⟩, p => ⟨s / .real t, w / .real t, lo, hi, leg_div_le b, c, fun _ _ x y => by
    simpa only [Often, overlap, Rules.rescale_val] using h _ _ x.rescale y.rescale⟩

theorem _root_.RankTwoForms.Planes.Rules.Faithful.rescale (h : Y.Faithful) (p : 0 < t) : (Y.rescale p).Faithful where
  moves := h.moves.rescale p
  differs k n := (h.differs k n).imp fun _ h => ⟨h.1, fun ε e => let ⟨B, s, w, b, h⟩ := h.2 ε e; ⟨B, s / .real t, w / .real t, leg_div_le b, by simpa⟩⟩
  apart := h.apart.imp fun _ h => ⟨fun g m => let ⟨X, B, h⟩ := h.1 g m; ⟨X, B, h.rescale p⟩, h.2⟩

end RankTwoForms.Points.Separate
