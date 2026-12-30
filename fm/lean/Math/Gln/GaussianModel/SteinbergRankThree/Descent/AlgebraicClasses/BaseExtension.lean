import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.Classes
import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.GroundFieldComparison

noncomputable section

namespace SteinbergRankThree.Descent.Base.Over
open GaussianFoundations GaussianFoundations.Galois Maass

variable {G : HaarGroup} {A : Base G} {B C : A.Over}

variable (B) in
abbrev trans (C : B.toBase.Over) : A.Over where
  toBase := C.toBase
  base := C.base.comp B.base
  ground := C.ground.comp B.ground B.bound_eq.le (one_mul 1).symm
  ground_const X := (congrArg (C.ground.emb ·) (B.ground_const X)).trans (C.ground_const _)
  frames_eq := C.frames_eq.trans ((congrArg _ B.frames_eq).trans (Set.image_image ..))
  bound_eq := C.bound_eq.trans B.bound_eq
  nhd_eq := C.nhd_eq.trans B.nhd_eq

theorem Hom.exists_ground (f : B.Hom C) : ∃ h : B.v.toGround.Hom C.v.toGround,
    (∀ (ι : Type) [Finite ι] (X : B.k.Sub ι), h.emb (B.const X) = C.const (f.emb X)) ∧ C.v.frames = h.frame '' B.v.frames := by
  obtain ⟨h, e, k⟩ := B.ground.exists_between C.ground B.bound_eq B.nhd_eq B.frames_eq (f.fn.emb.restrict B.v.tower.const_le) f.fn.const fun c => by
    obtain ⟨X, rfl⟩ := A.const.range_apply.1 (A.const_eq.le c)
    rw [B.ground_const, C.ground_const, ← f.comm]; exact f.fn_const _
  exact ⟨h, fun _ _ X => e ▸ f.fn_const X, C.frames_eq.trans ((congrArg _ B.frames_eq).trans ((Set.image_image ..).trans (Set.image_congr k))).symm⟩

abbrev Hom.toOver (f : B.Hom C) : B.toBase.Over :=
  ⟨C.toBase, f.emb, f.exists_ground.choose, f.exists_ground.choose_spec.1 _, f.exists_ground.choose_spec.2, C.bound_eq.trans B.bound_eq.symm,
    C.nhd_eq.trans B.nhd_eq.symm⟩

end SteinbergRankThree.Descent.Base.Over
