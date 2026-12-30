import Gln.GaussianModel.SteinbergForms.Lamination.Main
import Gln.GaussianModel.SteinbergForms.Variety.Limit
import Gln.GaussianModel.SteinbergForms.Model.RationalFrames.TowerProperties.FaithfulGenericPoint
import Gln.GaussianModel.SteinbergForms.Frames.RationalField
import Gln.GaussianModel.SteinbergForms.Model.Restriction.Variety
import Gln.GaussianModel.SteinbergForms.Model.CartanDecomposition

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter

def Model.ratio (i : ℕ) : Width := ![1, i + 1]

theorem Model.one_le_ratio (i) : 1 ≤ ratio i := Fin.forall_fin_two.2 (by simp [ratio])
theorem Model.ratio_pos (i) : (ratio i).Pos := Width.pos_one.mono (one_le_ratio i)

variable [Datum] {K : Lin} [Tensor K] [Complete K] [IsRich K] (X : Variety K 𝔾 Lam.Point)

structure Model.Tower extends Variable 𝔾 where
  L : Variety (FieldUltrapower (hyperfilter ℕ) K) 𝔾 (ℕ → Lam.Point)
  limitOf : L.LimitOf X (fun x _ => x) True
  limits : L.frames = Variety.limits (hyperfilter ℕ) ratio fun _ => X.full
  ext : L.full.Ext S
  faithful : ext.Faithful v
  frames_eq : v.frames = S.frames
  isCopy {H : DimGroup} {Q : Type} [MulAction H Q] {U U' : Frame _ H Q} : (U.map ext.emb).IsCopy (U'.map ext.emb) → U.IsCopy U'

instance (V : Variable 𝔾) : MulAction Gd V.P := V.action

instance : Nonempty (Model.Tower X) :=
  have ⟨L, l, e⟩ := Variety.exists_limit (hyperfilter ℕ) (fun _ => X.full_limitOf) (fun _ => X.isFull_full) Model.ratio_pos
  have ⟨_, _, _, _, _, _, _, j, v, f, a⟩ := L.full.exists_faithful
  ⟨⟨v⟩, L, l, e, j, f, a.1, a.2⟩

def 𝔾c.twisted {α : realFactor.R ≃ₜ* realFactor.R} (h : KeepsCosets realFactor.U α) : OpenHom 𝔾c 𝔾 :=
  𝔾c.incl.twist (realFactor.extend α) ((realFactor.keeps_extend α h).measurePreserving realFactor.isCompact_rotations _)

@[simp] theorem 𝔾c.twisted_apply {α : realFactor.R ≃ₜ* realFactor.R} (h : KeepsCosets realFactor.U α) (g : LeafGroup) :
    𝔾c.twisted h g = LeafGroup.toTranslationGroup (realFactor.extend α g) := rfl

theorem 𝔾c.range_twisted {α : realFactor.R ≃ₜ* realFactor.R} (h : KeepsCosets realFactor.U α) : ((𝔾c.twisted h).range : Set Gd) = .range LeafGroup.toTranslationGroup :=
  (realFactor.extend α).surjective.range_comp LeafGroup.toTranslationGroup

end SteinbergForms
