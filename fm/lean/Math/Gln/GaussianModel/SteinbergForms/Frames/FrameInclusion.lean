import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Mixtures
import Gln.GaussianModel.SteinbergForms.Variety.Stars.Defs
import Gln.GaussianModel.SteinbergForms.Variety.Jets

namespace SteinbergForms
export SteinbergRankThree (Into into_sys into_of_isSub into_of_le into_congr into_mul into_pow into_one into_of_map into_of_rel into_of_rel_onto into_of_isSub_near
  into_of_dist into_of_dist' into_of_nearIso into_mul_const_left into_mul_const_right Into.refl Into.prod)
end SteinbergForms

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var} {α : Cell G}
  {T : Frame Ω G P} {X Y : Sys Ω} {N A A' : Ω.Sub Unit} {ε δ : ℝ} {w : Width}

structure Has (v : S.Var) (ε : ℝ) (w : Width) (α : Cell G) (X : Sys Ω) : Prop where
  «over» : X.Over v.const v.field
  ne_zero : α ≠ 0
  into : ∀ δ > ε, ∃ T ∈ v.frames, T.width = w ∧ S.Fits T α ∧ Into v.const δ (v.pad T α) X

theorem has_of_into (m : T ∈ v.frames) (f : S.Fits T α) (z : α ≠ 0) (x : X.Over v.const v.field) (h : ∀ δ > ε, Into v.const δ (v.pad T α) X) :
    v.Has ε T.width α X := ⟨x, z, fun δ l => ⟨T, m, rfl, f, h δ l⟩⟩

theorem has_pad (m : T ∈ v.frames) (f : S.Fits T α) (z : α ≠ 0) : v.Has 0 T.width α (v.pad T α) :=
  has_of_into m f z (v.over_pad m f z) fun _ l => (Into.refl ..).mono l.le

namespace Has

theorem nonneg (h : v.Has ε w α X) : 0 ≤ ε := le_of_forall_gt_imp_ge_of_dense fun δ l =>
  let ⟨_, _, _, _, i⟩ := h.into δ l; i.nonneg (i.rank_pos_iff.2 h.over.pos)

theorem mono (h : v.Has ε w α X) (l : ε ≤ δ) : v.Has δ w α X := ⟨h.over, h.ne_zero, fun η p => h.into η (l.trans_lt p)⟩

theorem of_forall (h : ∀ δ > ε, v.Has δ w α X) : v.Has ε w α X :=
  ⟨(h _ (lt_add_one ε)).over, (h _ (lt_add_one ε)).ne_zero, fun η l => let ⟨δ, a, b⟩ := exists_between l; (h δ a).into η b⟩

theorem trans (h : v.Has ε w α X) (i : Into v.const δ X Y) (y : Y.Over v.const v.field) : v.Has (ε + δ) w α Y :=
  ⟨y, h.ne_zero, fun η l => let ⟨T, m, e, f, j⟩ := h.into (η - δ) (by linarith); ⟨T, m, e, f, by simpa using j.trans i⟩⟩

theorem trans_forall (h : v.Has ε w α X) (i : ∀ η > δ, Into v.const η X Y) (y : Y.Over v.const v.field) : v.Has (ε + δ) w α Y :=
  of_forall fun η l => by simpa using h.trans (i (η - ε) (by linarith)) y

theorem move (h : v.Has ε w α (sys N A)) (a : v.field A') (p : 0 < exc N A') (d : dist (N ⊓ A) (N ⊓ A') ≤ δ * exc N A) :
    v.Has (ε + 2 * δ) w α (sys N A') := h.trans (into_of_dist v.rich p d) (Sys.over_sys.2 ⟨(Sys.over_sys.1 h.over).1, a, p⟩)

variable [IsRich Ω]

theorem mul_right (h : v.Has ε w α X) (y : Y.Over v.const v.field) : v.Has ε w α (X * Y) := by
  simpa using h.trans (into_mul v.rich (v.rich.swaps_iff_le_exchangeable.2 v.field_le_overfield_const) X y) (h.over.mul y)

theorem mul_left (h : v.Has ε w α X) (y : Y.Over v.const v.field) : v.Has ε w α (Y * X) := mul_comm X Y ▸ h.mul_right y

end Has
end SteinbergForms.Variety.Var
