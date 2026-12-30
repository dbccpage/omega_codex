import Gln.GaussianModel.Foundations.Lines.Defs
import Gln.GaussianModel.Foundations.Lines.ConcreteLines.Main
import Gln.GaussianModel.Foundations.Lines.Tangent.Main
import Gln.GaussianModel.Foundations.Lines.PolynomialModel.Main

noncomputable section
namespace GaussianFoundations.Lines
open Galois Flags
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {A A' : Flags Ω} [A.IsLine] [A'.IsLine] {p : ℕ}

theorem Flags.exists_hasGraph_rescale (hp : p.Prime) (c : CharP A.Point p) (c' : CharP A'.Point p) : ∃ q > 0, HasGraph A (A'.rescale q) := by
  obtain ⟨E, d⟩ := exists_descends ![A, A']
  obtain ⟨_, _, B, B', -, h, h', -⟩ := Isom.exists_rows (A.map E.j) (A'.map E.j) (A.map E.j)
  have := h.closed (d 0 0); have := h'.closed (d 1 1)
  have := ((h.exists_ringEquiv.choose.toRingHom.comp (A.incl E.j)).charP_iff_charP p).1 c
  have := ((h'.exists_ringEquiv.choose.toRingHom.comp (A'.incl E.j)).charP_iff_charP p).1 c'
  obtain ⟨q, hq, g⟩ := Line.exists_hasGraph_rescale (A := B) (A' := B') (by decide) (h.saturated h' (d 0 1)) hp
  exact ⟨q, hq, (hasGraph_map E.j IsLine.tripod (IsLine.tripod.rescale hq)).1 ((h.hasGraph_iff (h'.rescaled hq)).1 g)⟩

theorem modelExists : ModelExists := fun k _ => by
  obtain ⟨Ω, _, _, A, _, P, rich, u, x, m, g⟩ := Example.exists_model (AlgebraicClosure k)
  obtain ⟨f, -⟩ := exists_ringHom_of_affine P.injective (A.isCoord_id.zero x) (A.isCoord_id.one m)
    (fun {b c} n z => (affine_iff (P.injective.ne n)).1 ((g b c).imp fun _ h => ⟨h.1.toIsGraph, h.2 z⟩)) fun _ => exists_third_element
  exact ⟨Ω, _, _, A, ‹_›, rich, u, ⟨f.comp (algebraMap ..)⟩⟩

theorem Flags.hasChar_iff : A.HasChar p ↔ p.Prime ∧ CharP A.Point p := and_congr_right fun hp => by
  refine ⟨fun h => ?_, fun c => hasGraph_of_charP hp c (pow_one _).symm⟩
  obtain ⟨p', n, -, c, e⟩ := h.charP (mod_cast hp.one_lt)
  exact (hp.pow_eq_iff.1 (by exact_mod_cast e.symm)).1 ▸ c

instance : Theory where
  out Ω _ _ :=
    { unique := IsGraph.unique
      hasGraph_map := hasGraph_map
      isLine_map := isLine_map
      isLine_rescale A _ _ := A.isLine_rescale
      hasGraph_rescale := hasGraph_rescale
      times A _ _ s := ⟨A.isLine_times s, A.hasGraph_times s⟩
      straight := IsGraph.isStraightGraph
      symm := HasGraph.symm
      trans := HasGraph.trans
      of_isomorphic := Isomorphic.hasGraph
      isomorphic rich h := h.isomorphic rich
      period one h := let ⟨p, n, hp, c, e⟩ := h.charP one; ⟨p, n, hasChar_iff.2 ⟨hp, c⟩, e⟩
      char_unique h h' := CharP.eq _ (hasChar_iff.1 h).2 (hasChar_iff.1 h').2
      same h h' := exists_hasGraph_rescale h.1 (hasChar_iff.1 h).2 (hasChar_iff.1 h').2
      points {A _ p} h := by
        have := (hasChar_iff.1 h).2; have := Fact.mk h.1
        let P : ZMod p →+* A.Point := ZMod.castHom dvd_rfl _
        refine ⟨⟨P, P.injective⟩, by simp [step_zero], by simp [step_one], fun a ha b => ?_⟩
        have n : P b ≠ P (a + b) := P.injective.ne (by simpa)
        have l := isLine_about n
        obtain ⟨L, g, -⟩ := (affine_iff n (z := 0)).2 rfl
        have x (z) : Flags.Box L (P (a * z + b)).step (P z).step := (g.box_affine n).2 (by simp)
        exact ⟨l, L, g.isStraightGraph, x, fun z z' e => g.about_points n (P.injective.ne (by simpa [ha])) (P.injective.ne e) (x z) (x z')⟩ }

end GaussianFoundations.Lines
