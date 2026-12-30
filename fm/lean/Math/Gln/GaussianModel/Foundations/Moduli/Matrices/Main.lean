import Gln.GaussianModel.Foundations.Moduli.Matrices.Line
import Gln.GaussianModel.Foundations.Moduli.Matrices.Flat
import Gln.GaussianModel.Foundations.Moduli.Tripod.Tangent

namespace GaussianFoundations.Moduli
open Matrices

theorem theorem6 [InfinitelyMany] [PlacesAreFlat] [Converges] [Tripod.Theory] {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) :
    NotApproximableByMatrices c := by
  by_contra h
  have o : Ordinary c.C.toClass := ordinary_of_near c.C.ample (by unfold NotApproximableByMatrices at h; push Not at h; simpa only [exists_prop, c.consts_apply] using h)
  have o' : Ordinary (⊤ : Class c.consts.lin) := fun _ _ _ _ X _ => by
    simpa only [← Hom.map_inf, Emb.rk_eq] using o (fun i => c.consts.incl (X i)) fun _ => c.consts.incl_mem _
  obtain ⟨p, ⟨prime, v, n, len⟩, big⟩ := (InfinitelyMany.out c).exists_gt 6
  have := Fact.mk prime
  obtain ⟨E, x, flat, same, -⟩ := PlacesAreFlat.out c v
  have r := same.isRegular (c.isRegular_place v)
  have len : Flow.line.HasLength (c.periods x) (Real.log (p ^ n)) := by rwa [same.periods]
  obtain ⟨Ω, _, _, j, A, t, i⟩ := (Tripod.Moved.of_hasLength r len).exists_tangent
  have := t.isLine
  obtain ⟨_, _, ⟨G⟩⟩ := exists_geometry A (Tripod.hasChar_of_hasLength (r.extend j) t prime ((c.sameType_extend j x).periods ▸ len))
  exact G.not_ordinary (by rwa [ZMod.card]) ((o'.of_imitates (imitates_of_flat flat)).of_imitates i.imitates)

end GaussianFoundations.Moduli
