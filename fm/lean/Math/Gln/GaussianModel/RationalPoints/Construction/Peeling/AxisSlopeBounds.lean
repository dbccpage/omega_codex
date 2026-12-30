import Gln.GaussianModel.RationalPoints.Construction.Peeling.SectionDegrees

noncomputable section
namespace GaussianFoundations.Points.Construction.Vars
open Lin.Sub Rules Filter Topology Peel Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {σ : Type*} [Fintype σ]
  {V : Vars c} {F : Axis c} {x v : Axis c → c.spectrum.N} {D : Axis c → Z → ℝ} {P : Peel.Mixture c σ} {A S Y Y' : L.Sub ι} {a w δ : ℝ}

theorem New.q_eq (n : V.New F w) (h : V.Mov A) (o : On F.sitesᶜ A) (b : Bdl A) (l : A ≤ V.amb.pow ι) {φ}
    (k : n.vars.Fin (Function.update v F φ) (F.Γ A ⊓ (F.T w).pow ι)) : n.q A v φ = V.q A w v φ := by
  have e : ∃ F, V.New F w ∧ On F.sitesᶜ A := ⟨F, n, o⟩
  rw [Vars.q, dite_eq_left e]; exact (n.deg_axis h o b e.choose_spec.1 e.choose_spec.2 l k).2.symm

theorem price_slopeTailBound_single (h : V.Fin v Y) (l : Y ≤ V.amb.pow ι) {K : ℝ} (z : 0 ≤ K) (s : a ≤ K) (t : -w ≤ K) :
    (V.single ι v).ApproxSlopeBoundPrice Y (V.h1 v ⊥ Y a + V.h0 v Y (V.amb.pow ι) w) K := ⟨⟨h, l⟩, z, fun {X} x => by
  have i := le_h0 ⟨Class.bot _, h, bot_le, l⟩ (Class.inf _ h x.1) bot_le inf_le_left a
  have j := le_h0 ⟨h, Class.pow _ finite_ambient, l, le_rfl⟩ (Class.sup _ h x.1) le_sup_left (sup_le l x.2) w
  have e := add_le_add (mul_le_mul_of_nonneg_right s (exc_nonneg Y X)) (mul_le_mul_of_nonneg_right t (exc_nonneg X Y))
  simp only [single_d, dist_eq_excess_add_excess]; rw [excess_eq_rank_sub_rank_inf₂ Y, exc, sup_comm] at e ⊢
  linarith [deg_super h x.1, h0_sub_h1 (x := v) (Class.bot _) (sh_of_fin h) a]⟩

theorem bounded_single (h : V.Fin v Y) (l : Y ≤ V.amb.pow ι) (s : V.h1 v ⊥ Y a = 0) (t : V.h0 v Y (V.amb.pow ι) w = 0) : (V.single ι v).Bounded Y :=
  ⟨_, by simpa [s, t] using price_slopeTailBound_single (a := a) (w := w) (K := |a| + |w|) h l (by positivity) (by grind) (by grind)⟩

end GaussianFoundations.Points.Construction.Vars
