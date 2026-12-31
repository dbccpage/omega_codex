import Gln.GaussianModel.SteinbergForms.Variety.Similarity.LimitAxioms
import Gln.GaussianModel.SteinbergForms.Variety.Similarity.ExactRankLimits
noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Cell Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P : Type} [MulAction G P] {t : Width}

@[simps] def Frame.rescale (T : Frame Ω G P) (p : t.Pos) : Frame Ω G P :=
  { T with
    K x ψ := T.K x (t • ψ)
    width := T.width / t
    unit := T.unit * G.vol t
    width_pos := T.width_pos.div p
    unit_pos := mul_pos T.unit_pos (G.vol_pos p)
    on_K _ _ := T.on_K ..
    rk_space := by rw [T.rk_space, G.vol_div, mul_assoc, mul_div_cancel₀ _ (G.vol_pos p).ne']
    K_zero := by simp [scale_zero, T.K_zero]
    K_sup := by simp [scale_sup, T.K_sup]
    K_smul := by simp [scale_about, T.K_smul]
    exc_le x _ _ l := (T.exc_le x (scale_mono t l)).trans_eq (by simp only [area_scale p]; ring) }

variable [Complete Ω]

@[simp] theorem Frame.D_rescale (T T' : Frame Ω G P) (p : t.Pos) (ψ) : (T.rescale p).D (T'.rescale p) ψ = T.D T' (t • ψ) := by
  refine le_antisymm (le_D.2 ⟨(T.rescale p).D_le _ ψ, fun x A B i => ?_⟩) (le_D.2 ⟨T.D_le T' _, fun x _ _ i => T.D_le_box T' x (i.scale t)⟩)
  simpa [Frame.box, scale_inv p, inv_scale p] using (T.rescale p).D_le_box (T'.rescale p) x (i.scale t⁻¹)

@[simps] def Frames.rescale (S : Frames Ω G P) (p : t.Pos) : Frames Ω G P := { S with frames := (·.rescale p) '' S.frames }

theorem Frames.rescale_limitOf (S : Variety Ω G P) (p : t.Pos) {all} : (S.toFrames.rescale p).LimitOf S id all :=
  .of_linked (S := S) (R := S.toFrames.rescale p) (.refl ⊤) (.refl ⊤) rfl rfl p (fun _ => Function.surjective_id) id (U := (·.rescale p)) (s := S.frames) le_rfl
    (fun _ m => ⟨m, (p.isUnit.mul_div_cancel _).symm, by simp [Variety.Linked]⟩) (by simp [Variety.Linked])

omit [Complete Ω] in
theorem Frame.rescale_translate (T : Frame Ω G P) (p : t.Pos) (g) : (T.translate g).rescale p = (T.rescale p).translate g :=
  Frame.ext rfl (by simp [funext_iff, scale_translate]) rfl rfl rfl

namespace Variety

variable (S : Variety Ω G P) (p : t.Pos)

def rescale : Variety Ω G P := (Frames.rescale_limitOf (all := True) S p).variety (Frames.rescale_limitOf S p).reflected
  (fun q => have ⟨T, m, w⟩ := S.exists_frame (q.mul p); ⟨_, ⟨T, m, rfl⟩, p.isUnit.div_eq_iff.2 w⟩)
  (by rintro _ ⟨T, m, rfl⟩ g; exact ⟨_, S.translate_mem m g, T.rescale_translate p g⟩) (by rintro _ ⟨T, m, rfl⟩ g; exact ⟨_, S.move_mem m g, rfl⟩)

@[simp] theorem rescale_toFrames : (S.rescale p).toFrames = S.toFrames.rescale p := rfl

theorem rescale_limitOf {all} : (S.rescale p).LimitOf S id all := Frames.rescale_limitOf S p

theorem rescale_like : (S.rescale p).Like S := (S.rescale_limitOf (all := True) p).like

end Variety

end SteinbergForms
