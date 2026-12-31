import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Tame
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.RadiusAdditivity
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.BrunnMinkowski.Main

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology Hodge

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) [v.Pointed]

theorem tendsto_thin_pads {T} (m : T ∈ v.frames) : Tendsto (fun α : Profile G => (v.pad T α, 1 / α.area)) (thin G) (v.variety.pads T.width) :=
  tendsto_iff_eventually.2 fun _ h => by simpa using v.tower.eventually_pads.1 h T m rfl

theorem bogomolov : v.Bogomolov := fun {X} x => ⟨x.over, fun {T r ε} m p e => by
  filter_upwards [(v.tendsto_thin_pads m).eventually (v.tower.isSharp.eventually_rad_le x T.width_pos p (half_pos e)),
    show ∀ᶠ α in thin G, v.tower.Fits T α ∧ v.H ⬝ v.variety.cls (v.pad T α) ≤ T.width + ε / 2 by
      simpa using (v.tower.thin_fits m).and ((((continuous_const (y := v.H)).hodgeDot continuous_id).tendsto _).comp
        (v.tower.tendsto_pad m) |>.eventually_le_const (u := T.width + ε / 2) (by simpa))] with α h ⟨f, l⟩
  have i : _ ≤ v.H ⬝ v.variety.cls _ := v.tower.nef_H.sqrt_mul_le (Variety.nef_cls (v.pad T α * X))
  rw [Stage.H_dot_H, Real.sqrt_one, one_mul] at i
  have sum : v.H ⬝ v.variety.cls (v.pad T α * X) = _ := (congrArg _ (Variety.cls_mul f.finite x)).trans (dot_add ..)
  exact h.trans (by linarith)⟩

theorem radiiAdd : v.RadiiAdd := fun {X Y T T₁ T₂ r₁ r₂ ε} x y m m₁ m₂ p q e => by
  have s := v.tower.isSharp
  obtain ⟨u, mem, h⟩ := eventually_prod_self_iff'.1 (((v.tendsto_thin_pads m₁).prodMap (v.tendsto_thin_pads m₂)).eventually
    (s.eventually_rad_mul (s.radiiAdd v.tower.isTame) v.tower.isTame x y T₁.width_pos T₂.width_pos T.width_pos p q e))
  exact ⟨u, mem, fun α a β b Z z l r c => (v.tendsto_thin_pads m).eventually (h α a β b Z z l r c)⟩

end SteinbergRankThree.Surface.Var
