import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Isotropy
import Gln.GaussianModel.SteinbergForms.Frames.Shadows.Plateau
import Gln.GaussianModel.SteinbergForms.Model.Restriction.OpenSubgroupCells02

namespace SteinbergForms.OpenHom
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function

variable {H G : DimGroup} (f : OpenHom H G) {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P}
  (n : S.nhd ⊆ f.range) {v : S.Var} {U : Set G}

theorem tendsto_push_axisFilter (i a) : Tendsto f.push (H.rod i a) (G.rod i a) := fun _ h =>
  eventually_bind.2 ((eventually_bind.1 h).mono fun _ => (f.tendsto_plateau _).eventually)

theorem isotropic (h : v.Isotropic U) (sub : U ⊆ f.range) : (f.var n v).Isotropic := fun {i s t T} p a b c => by
  have pos {w : Width} {r : ℝ} (p : w.Pos) (q : 0 < r) : Width.Pos (update w i r) := (forall_update_iff w fun _ x => 0 < x).2 ⟨q, fun j _ => p j⟩
  refine (h p a b c).imp fun c => .imp_right fun h R Y A Y' A' ρ y x y' x' o₁ o₂ o₃ o₄ r fails ε e 𝒱 le => ?_
  rw [var_field] at y x y' x'
  have cell : ∀ᶠ E in H.rod i s, (f.variety S n).IsCell E :=
    eventually_bind.2 (eventually_mem_nhdsWithin.mono fun _ q => Variety.plateau_isCell _ (pos (fun _ => q) a))
  obtain ⟨_, mem, h⟩ := h y x y' x' o₁ o₂ o₃ o₄ r
    ((f.tendsto_push_axisFilter i s).frequently (fails.mp (cell.mono fun _ c l => l.trans_eq (f.var_acts n v c x _)))) ε e
    (𝒱.map f.profile) (f.tendsto_profile.mono_left le)
  obtain ⟨u, rfl⟩ := sub mem
  refine ⟨u, trivial, ?_⟩
  filter_upwards [eventually_map.1 h, le <| eventually_plateau.1 ((f.variety S n).plateau_isCell p),
    le <| eventually_plateau.1 ((f.variety S n).plateau_isCell (pos p (a.trans b)))] with φ h c c'
  simpa only [Variety.Var.deep, Variety.Var.leaves, f.var_act n v u x, f.var_act n v u y, f.var_acts n v c x', f.var_acts n v c' x',
    f.var_acts n v c (Class.sup _ (v.act.mem (f u) x) x'), push_scale, push_cube, f.m_eq] using h

end SteinbergForms.OpenHom
