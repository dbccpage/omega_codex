import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Growth.Defs
import Gln.GaussianModel.FormsAsCovers.FibrePowers.BaseChange.Main

namespace FormsAsCovers.Rate
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety FormsAsCovers.Powers Filter Set

variable {K K' E : Type} [OpField K] [OpField K'] [AddCommGroup E] [Module ℚ E] {d : ℕ} {X : Variety K E d} {Y : Variety K' E d} {j : K →ₒ K'}

theorem IsUniform.baseChange (u : IsUniform X) (b : BaseChange j X.toPads Y.toPads) : IsUniform Y := by
  have vol := b.vol_eq X.axioms Y.axioms
  refine ⟨fun D p Λ z => ?_, fun n δ p => ?_⟩
  · rw [vol]
    refine (u.even D p Λ z).congr fun i => ?_
    rw [b.pad, b.κ, b.excess _ (X.finite_pad ..) _ (mul_pos (Nat.cast_pos.2 (X.κ_pos i)) z)]
  obtain ⟨e, C, h⟩ := u.growth n δ p
  refine ⟨e, max C 1, fun a z => Eventually.mono (h a z) fun i ⟨μ, one, R, narrow, few⟩ => ?_⟩
  obtain ⟨W, eq⟩ := exists_ray_image (K' := K') R b.hom (by positivity) b.excess
  refine ⟨μ, one, W, Eventually.mono narrow fun i h => ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) ((excess_image_le j.toRingHom b.hom.toRingHom b.const ..).trans h)
    rw [eq, b.pad, b.pad, b.κ, b.H, vol, ← image_tens, ← image_comm (map_oddEmbedding b.hom)]; rfl
  · rw [eq, b.pad, b.H, ← image_tens, b.excess _ (finite_tens (X.finite_pad ..) (Sheaf.Growth.finite_prod R)) _ (by positivity)]
    exact (excess_mono (by gcongr; simp) le_rfl le_rfl).trans few

end FormsAsCovers.Rate
