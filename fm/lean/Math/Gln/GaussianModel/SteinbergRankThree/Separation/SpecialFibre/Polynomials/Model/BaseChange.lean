import Gln.GaussianModel.SteinbergRankThree.Separation.Defs
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Model.FieldIndependence
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Model.Transport
import Gln.GaussianModel.SteinbergRankThree.Frames.BaseChange

namespace SteinbergRankThree.Model
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Separation Surface

variable [Datum] {Z Z' : GaussianFoundations.Flow} {K K' : Lin} [Tensor K] [Complete K] [Tensor K'] [Complete K'] {W : Weil Z} {σ : Action Z K} {σ' : Action Z' K'}
  {f : Z' →ₜ* Z} {onto : Function.Surjective f} {pos : ∀ z, Z.pos (f z) = Z'.pos z} {𝓜 : Model W σ} {𝓜' : Model (W.comap f onto pos) σ'} {j : SitedFieldEmbedding K K'}

theorem Extends.hasCoords (e : 𝓜.Extends 𝓜' j f) (act : ∀ z (X : K.Sub Unit), σ' z (j X) = j (σ (f z) X)) (h : 𝓜.HasCoords) : 𝓜'.HasCoords := by
  obtain ⟨𝒞, alg, law, meas, reads⟩ := h
  have same : 𝓜'.S.generic.comap 𝓜'.cm = 𝓜.S.generic.comap 𝓜.cm := by simp only [← e.comap_generic, comap_comap, Function.comp_def, e.pt_cm]
  refine ⟨𝒞.map j, alg.map j, law.map fun z _ _ _ m => ⟨f z, m, pos z, act z⟩, same ▸ Coords.measures_map.2 meas, fun a => ?_⟩
  obtain ⟨B, Y, v, t⟩ := reads a
  obtain ⟨Y', v', t'⟩ := exists_values_along (fun _ => e.emb_cm) (v' := 𝓜'.v) v e.ground.const
    (fun T m ψ => e.emb_K m ψ ▸ 𝓜'.v.values_K (𝓜'.frames_eq.ge (e.mem m)) ψ) (same ▸ tendsto_comap)
  refine ⟨_, Y', v', same ▸ squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) (add_zero (0 : ℝ) ▸ t'.add t)⟩
  rw [← e.emb.dist_eq (Y _), e.emb_const]; exact dist_triangle_left ..

end SteinbergRankThree.Model
