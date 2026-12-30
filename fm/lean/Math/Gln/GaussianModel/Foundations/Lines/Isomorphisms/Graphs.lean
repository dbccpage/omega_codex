import Gln.GaussianModel.Foundations.Lines.Isomorphisms.TripodGrading
import Gln.GaussianModel.Foundations.Lines.LatticeModel.Main
import Gln.GaussianModel.Foundations.Lines.Graph.Main
import Gln.GaussianModel.Foundations.Lines.Points.Main

namespace GaussianFoundations.Lines
open Isom Model
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {A A' A'' : Flags Ω} {q : ℝ} {L : ℝ → (A.space.tens A'.space).Sub}

namespace Isom

theorem exists_legs (h : A.IsTripod) (h' : A'.IsTripod) : ∃ (E : Fin 2 → Space Ω) (_ : ∀ i, Nontrivial (E i).Sub) (T : Tripod (Model E) 0)
    (T' : Tripod (Model E) 1), T.Models A ∧ T'.Models A' := by
  have := h.nontrivial; have := h'.nontrivial
  obtain ⟨T, t⟩ := h.exists_models ![A.space, A'.space] 0 rfl
  obtain ⟨T', t'⟩ := h'.exists_models ![A.space, A'.space] 1 rfl
  exact ⟨_, _, T, T', t, t'⟩

theorem remainder (h : A.IsTripod) (h' : A'.IsTripod) (g : A.IsGraph A' L) (δ) : Disjoint (.tens ⊤ (A'.deg δ)) (L δ) ∧
    ∀ s t, (piece A s t).tens (A'.deg δ) ≤ (A.deg δ).tens (piece A' (s - δ) (t + δ)) ⊔ L δ := by
  obtain ⟨E, _, T, T', m, m'⟩ := exists_legs h h'
  have n : (0 : Fin 2) ≠ 1 := by decide
  have d := (m.isGraph_iff m' n).2 g
  refine ⟨?_, fun s t => ?_⟩
  · simpa [disjoint_iff_inf_le, ← (m.pair m' n).le_iff, m'.deg, -le_bot_iff] using (d.symm.isCompl δ).1
  suffices T.deg t ⊓ T.x s ⊓ T'.deg δ ≤ T.deg δ ⊓ (T'.deg (t + δ) ⊓ T'.x (s - δ)) ⊔ m.pair m' n (L δ) by
    simpa [← (m.pair m' n).le_iff, m.deg, m.x, m'.deg, m'.x] using this
  have a := d.rem_total_deg δ (Y := T.deg t ⊓ T.x s ⊓ T'.deg δ) (le_trans (by order) (le_total_of_eq _ _ (rfl (a := t + δ))))
  have b := d.rem_total_x δ (Y := T.deg t ⊓ T.x s ⊓ T'.deg δ) (le_trans (by rw [T'.flag_x.top le_rfl]; order) (le_total_of_eq _ _ (add_zero s)))
  generalize T.deg t ⊓ T.x s ⊓ T'.deg δ = Y at a b ⊢
  refine le_trans (b := proj (T.deg δ) (m.pair m' n (L δ)) Y ⊔ _) ?_ (sup_le_sup_right (le_inf inf_le_right (le_inf ?_ ?_)) _)
  · rw [proj, inf_sup_assoc_of_le _ le_sup_right, (d.isCompl δ).sup_eq_top]; simp
  · exact a.trans ((T.total_deg_le T'.toGraded _).trans inf_le_right)
  · exact (T.terms_x' T'.toGraded n).2 fun p k => by linarith [(T.terms_total_x _ n).1 b p k, (T.terms_deg T'.toGraded n).1 inf_le_right p k]

theorem isGraph_flip (h : A.IsTripod) (h' : A'.IsTripod) (g : A.IsStraightGraph A' L) : (flip A).IsGraph (flip A') L := by
  obtain ⟨E, _, T, T', m, m'⟩ := exists_legs h h'
  have n : (0 : Fin 2) ≠ 1 := by decide
  exact ((m.about (U := T.flip) rfl m.m m.x).isGraph_iff (m'.about (U := T'.flip) rfl m'.m m'.x) n).1
    (((m.isGraph_iff m' n).2 g.1).flip ((m.isStraightGraph_iff m' n).1 g).2)

variable (A A' A'') in
theorem exists_rows [A.IsLine] [A'.IsLine] [A''.IsLine] : ∃ (E : Fin 3 × Fin 8 → Space Ω) (_ : ∀ i, Nontrivial (E i).Sub) (B : Line (Model E) 0)
    (B' : Line (Model E) 1) (B'' : Line (Model E) 2), B.Models A ∧ B'.Models A' ∧ B''.Models A'' :=
  ⟨_, _, _, _, _, models ![A, A', A''] 0, models ![A, A', A''] 1, models ![A, A', A''] 2⟩

theorem exists_equiv [A.IsLine] [A'.IsLine] (g : A.IsGraph A' L) : ∃ e : A.Point ≃ A'.Point, ∀ a b, Flags.Box L a.step b.step ↔ e a = b := by
  obtain ⟨E, _, B, B', -, m, m', -⟩ := exists_rows A A' A
  have d := ((m.tripod 0).isGraph_iff (m'.tripod 1) (by decide)).2 g
  refine ⟨(m.point.trans (Line.HasGraph.equiv (Line.hasGraph_of d))).trans m'.point.symm, fun a b => ?_⟩
  exact (m.box_iff m' (k := 0) (l := 1) (by decide)).symm.trans ((Line.HasGraph.box_iff (Line.hasGraph_of d) d).trans m'.point.symm_apply_eq.symm)

variable (A) in
theorem exists_points [A.IsLine] : ∃ a b : A.Point, a ≠ b ∧ a.step = A.x ∧ b.step = A.m := by
  obtain ⟨E, _, B, -, -, m, -⟩ := exists_rows A A A
  refine ⟨m.point.symm 0, m.point.symm 1, by simp, ?_, ?_⟩
  · simpa [funext_iff, (m.tripod 0).x] using (m.step_point (m.point.symm 0) 0).symm
  · simpa [funext_iff, (m.tripod 0).m] using (m.step_point (m.point.symm 1) 0).symm

end Isom

namespace Flags

theorem IsTripod.rescale (h : A.IsTripod) (p : 0 < q) : (A.rescale q).IsTripod :=
  let ⟨_, _, _, _, m, _⟩ := exists_legs h h; (m.rescale q p).isTripod

theorem IsTripod.unit_rescale (h : A.IsTripod) (p : 0 < q) : (A.rescale q).unit = A.unit / q :=
  let ⟨_, _, _, _, m, _⟩ := exists_legs h h; (m.rescale q p).unit.symm.trans (congrArg (· / q) m.unit)

theorem IsGraph.rescale (g : IsGraph A A' L) (h : A.IsTripod) (h' : A'.IsTripod) (p : 0 < q) :
    IsGraph (A.rescale q) (A'.rescale q) fun c => L (c / q) :=
  let ⟨_, _, _, _, m, m'⟩ := exists_legs h h'
  ((m.rescale q p).isGraph_iff (m'.rescale q p) Fin.zero_ne_one).1 (((m.isGraph_iff m' Fin.zero_ne_one).2 g).rescale p)

variable [A.IsLine] [A'.IsLine] [A''.IsLine]

theorem IsGraph.isStraightGraph (g : IsGraph A A' L) : IsStraightGraph A A' L := by
  obtain ⟨E, _, B, B', -, m, m', -⟩ := exists_rows A A' A
  exact ((m.tripod 0).isStraightGraph_iff (m'.tripod 1) (by decide)).2 ⟨g, Line.straight_of (((m.tripod 0).isGraph_iff (m'.tripod 1) _).2 g)⟩

protected theorem HasGraph.symm (h : HasGraph A A') : HasGraph A' A := by
  obtain ⟨E, _, B, B', -, m, m', -⟩ := exists_rows A A' A
  exact (m'.hasGraph_iff m).1 (Line.HasGraph.symm ((m.hasGraph_iff m').2 h))

protected theorem HasGraph.trans (h : HasGraph A A') (h' : HasGraph A' A'') : HasGraph A A'' := by
  obtain ⟨E, _, B, B', B'', m, m', m''⟩ := exists_rows A A' A''
  exact (m.hasGraph_iff m'').1 (Line.HasGraph.trans ((m.hasGraph_iff m').2 h) ((m'.hasGraph_iff m'').2 h'))

theorem isLine_rescale (A : Flags Ω) [h : A.IsLine] (p : 0 < q) : (A.rescale q).IsLine := by
  obtain ⟨E, _, B, -, -, m, -⟩ := exists_rows A A A
  exact Line.Models.isLine (B := B.rescale q p) ⟨fun k => (m.tripod k).rescale q p⟩

theorem hasGraph_rescale (p : 0 < q) (h : HasGraph A A') : HasGraph (A.rescale q) (A'.rescale q) :=
  ⟨_, h.choose_spec.rescale IsLine.tripod IsLine.tripod p⟩

theorem IsGraph.about_spec {D} (h : IsGraph A A D) {b c : A.Point} (n : b ≠ c) :
    (A.about b.step c.step).IsTripod ∧ IsStraightGraph (A.about b.step c.step) (A.about b.step c.step) D := by
  obtain ⟨E, _, B, -, -, m, -⟩ := exists_rows A A A
  let C := B.about _ _ (m.point.injective.ne n)
  have t k : (C.tripod k).Models (A.about b.step c.step) := (m.tripod k).about rfl (m.step_point b k) (m.step_point c k)
  have ne : (0 : Fin 8) ≠ 1 := by decide
  have g := C.isGraph ne; have s := C.straight ne
  rw [Line.about_diag, m.diag h ne] at g s
  exact ⟨(t 0).isTripod, ((t 0).isStraightGraph_iff (t 1) g.ne).2 ⟨((t 0).isGraph_iff (t 1) g.ne).1 g, s⟩⟩

theorem IsGraph.about {D} (h : IsGraph A A D) {b c : A.Point} (n : b ≠ c) :
    IsStraightGraph (A.about b.step c.step) (A.about b.step c.step) D := (h.about_spec n).2

theorem isLine_about {b c : A.Point} (n : b ≠ c) : (A.about b.step c.step).IsLine :=
  let ⟨_, d⟩ := IsLine.diagonal (A := A); ⟨(d.about_spec n).1, _, d.about n⟩

end Flags
end GaussianFoundations.Lines
