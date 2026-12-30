import Gln.GaussianModel.MaassForms.Curve.Hom
import Gln.GaussianModel.MaassForms.Curve.Extension.Descent

noncomputable section

namespace Maass.Slopes

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Curve GenericPoints

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P}

theorem exists_descent (v : C.Var) : ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (_ : IsRich L) (Q : Type) (_ : MulAction G Q) (_ : Points G Q)
    (C₀ : Curve L G Q) (e : C₀.Ext C) (u : C₀.Var), e.var u = v ∧ u.field = ⊤ ∧ C₀.bound = C.bound ∧ e.emb.range = v.field ∧
      {y | v.Rational y} = e.pt '' {y | u.Rational y} ∧ v.frames = e.frame '' u.frames := by
  have le := v.le_enlarge v.field v.const_le v.rich_field
  obtain ⟨Q, _, _, C₀, e, bound, -, emb, pts, -, down⟩ := (v.enlarge v.field v.const_le v.rich_field).exists_curve
  have range : e.emb.range = v.field := emb ▸ SubField.range_incl _
  have image : (v.const.preimage e.emb).image e.emb = v.const := le_antisymm ((SubField.gc _).l_u_le _) fun _ _ X x => by
    obtain ⟨Y, -, rfl⟩ := range.ge (v.const_le x); exact ⟨Y, x, rfl⟩
  have rich : IsRich _ := ⟨.of_image e.emb (show e.emb.range.Rich by rw [range]; exact v.rich_field)⟩
  obtain ⟨b, hb⟩ := pts.ge (le.rational v.rational_base)
  obtain ⟨x, hx⟩ := (Set.ext_iff.1 pts v.pt).2 <| (v.wide 1).elim fun T ⟨m, l, o⟩ =>
    Ground.rational_of_frame (le.frames ⟨m, o⟩) (one_pos.trans_le l) (v.field_K ⟨m, o⟩)
  have down' {T} (m : T ∈ C₀.frames) (y) : T.Over (v.const.preimage e.emb) y ↔ (e.frame T).Over v.const (e.pt y) :=
    forall_congr' fun ψ => by rw [e.K_about m]; rfl
  have frames : v.frames = e.frame '' {T ∈ C₀.frames | T.Over (v.const.preimage e.emb) b} := by
    refine Set.Subset.antisymm (fun T m => ?_) (Set.image_subset_iff.2 fun T m => ⟨e.mem m.1, hb ▸ (down' m.1 b).1 m.2⟩)
    obtain ⟨U, u, h⟩ := down T (le.frames m)
    rw [← e.restrict_frame u] at h
    obtain rfl : T = e.frame U := Frame.ext (K_eq_of_orbit (x := e.pt b) m.1 (e.mem u) fun ψ => by simpa using congr(($h).K (ψ.about b)))
      congr(($h).width) congr(($h).unit) congr(($h).sites)
    exact ⟨U, ⟨u, (down' u b).2 (hb ▸ m.2)⟩, rfl⟩
  let u : C₀.Var := ⟨⟨v.const.preimage e.emb, b, .of_image e.emb (by rw [image]; exact v.rich), fun w => by
      obtain ⟨T, m, l, o⟩ := v.wide w
      obtain ⟨U, u, rfl⟩ := frames.le ⟨m, o⟩
      exact ⟨U, u.1, l.trans (e.width_eq u.1).le, u.2⟩⟩, x, fun ι _ T ψ X m c => by
    have h (y) : Frame.block (fun i => e.frame (T i)) ψ (e.pt y) = e.emb (Frame.block T ψ y) := by
      simp only [Frame.block, e.K_about (m _).1, Lax.map_pi]
    simpa only [← hx, Function.comp_def, h, Emb.excess_hom_eq] using
      (v.generic ι (fun i => e.frame (T i)) ψ (e.emb X) (fun i => frames.ge ⟨_, m i, rfl⟩) c).comp (tendsto_far_of_injective _ e.injective)⟩
  have rational (y) : v.Rational (e.pt y) ↔ u.Rational y := by
    rw [Ground.Rational, frames, Set.forall_mem_image]; exact forall₂_congr fun T m => (down' m.1 y).symm
  refine ⟨_, _, inferInstance, rich, Q, _, ‹_›, C₀, e, u, ?_, top_unique fun ι _ X _ => ?_, bound, range, ?_, frames⟩
  · have ext {v w : C.Var} (a : v.const = w.const) (b : v.base = w.base) (c : v.pt = w.pt) : v = w := by
      obtain ⟨⟨⟩⟩ := v; obtain ⟨⟨⟩⟩ := w; cases a; cases b; cases c; rfl
    exact ext image hb hx
  · have : v.field ≤ u.field.image e.emb := v.field_le.2 ⟨image.ge.trans ((SubField.gc _).monotone_l u.const_le), by
      rw [frames]; rintro _ ⟨T, m, rfl⟩ ψ; exact ⟨_, u.field_K m ψ, by rw [← hx, e.K_about m.1]⟩⟩
    obtain ⟨Y, y, h⟩ := this (range.le (e.emb.range_self X))
    exact e.emb.eq_iff.1 h ▸ y
  · refine Set.Subset.antisymm (fun y r => ?_) (Set.image_subset_iff.2 fun y => (rational y).2)
    obtain ⟨y, rfl⟩ := pts.ge (le.rational r)
    exact ⟨y, (rational y).1 r, rfl⟩

end Maass.Slopes
