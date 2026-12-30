import Gln.GaussianModel.FormsAsCovers.SheafTests.CuspForms.TameSmoothing
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Capelli.InfinitesimalCharacter

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Tests.Cusp

open NumberField RamanujanBound.Cusp RamanujanBound.Cusp.Spectrum
open mixedEmbedding (mixedSpace)
open FormsAsCovers.Infinity.Capelli (IsOrbit mat det_mat)
open scoped Matrix.Norms.Operator Classical

variable {E : Type} [Field E] [NumberField E] {k N : ℕ} {φ : Fn k E} {ι : GL (Fin k) ℂ ≃ₜ* GL (Fin k) (mixedSpace E)}

theorem IsTame.of_orbits {w} (e : ∀ g i j, (ι g i j).2 w = g i j) (c : Grand.Cusp.IsCusp φ) (level : HasLevel N φ) (d : Grand.Cusp.Decays φ)
    (s : ∀ x, ∃ f, IsOrbit ι φ x f) : IsTame N φ := by
  refine ⟨c.left, fun h m => DFunLike.congr_fun (level h m), fun g => ?_, d⟩
  obtain ⟨f, s⟩ := s (g⁻¹ * archGL (compArch g))
  let l : Matrix (Fin k) (Fin k) (mixedSpace E) →ₗ[ℝ] Fin k → Fin k → ℂ := ⟨⟨fun a i j => (a i j).2 w, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have o (a : GL (Fin k) (mixedSpace E)) : l ((compArch g).1 * a.1) = mat (ι.symm (compArch g * a)) :=
    funext₂ fun i j => .trans (by rw [ι.apply_symm_apply]; rfl) (e _ i j)
  refine isLip_smooth (F := f ∘ fun a => l ((compArch g).1 * a)) (fun a => .comp _ ?_
    (l.toContinuousLinearMap.contDiff.comp (contDiff_const.mul contDiff_id)).contDiffAt) fun a => ?_
  · rw [o]; exact (f.smooth (det_mat _)).of_le (by simp)
  · rw [Function.comp, o]
    refine .trans (congrArg φ ?_) (s _).symm
    exact GA.ext (by simp) (by simp)

end FormsAsCovers.Tests.Cusp
