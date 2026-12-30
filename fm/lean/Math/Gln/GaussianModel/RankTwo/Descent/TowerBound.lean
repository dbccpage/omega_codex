import Gln.GaussianModel.RankTwo.Descent.Defs
import Gln.GaussianModel.RankTwo.Descent.DirectImage.ModelSpecialisation
import Gln.GaussianModel.RankTwo.Descent.Classes.Specialisation

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Surf
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {F A B : Coeff S} {u : ℝ} {p : 0 < u} {Z : Sections A} {α : F.surf.SystemClass₂} {e : F.Hom A}

theorem Presented.Meaning.below {Y : Presented A.k S} {M : Y.Meaning A.f} {X} (h : M.IsModel 1 X) (l : A.proj X ≼ e.cl α) : M.sections.Below Y.pos (e.cl α) :=
  ⟨_, Presented.IsModel.map h _ A.id.spec.comm subset_rfl rfl rfl fun _ _ _ _ t => t, e.ground.change.proj_point_le e.ground.change rfl h.rational h.le l⟩

theorem Sections.Below.map (h : Z.Below p (e.cl α)) (e' : F.Hom B) {x : Point A.k B.k} (c : x.comp e.emb.toPoint = e'.emb.toPoint) {Z' : Sections B}
    (m : Z.MapsTo (x ·) Z') : Z'.Below p (e'.cl α) :=
  have ⟨_, h, l⟩ := h
  ⟨_, h.map x (by rw [← e.comm, ← e'.comm]; exact congr(Point.comp $c F.f.toPoint)) m.sites m.source rfl m.takes,
    e.ground.change.proj_point_le e'.ground.change c h.rational h.le l⟩

theorem Sections.Below.basis {α R} {Z' : Sections A} (h : Z.Below p α) (o : On Z'.sites R) (g : GraphIso R ⊥ Z.source ⊥ Z'.source) (m : Z.MapsTo R.relImage Z') :
    Z'.Below p α := by
  obtain ⟨X, h, l⟩ := h
  obtain ⟨X', h', k, -⟩ := h.basis (Y' := Z'.presented p) m.sites o g rfl m.takes
  exact ⟨X', h', (proj_mono (k.cls_le h.rational h'.rational)).trans l⟩

end RankTwoForms.Descent
