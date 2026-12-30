import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Scaling.HalvingFixesProjection
import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Scaling.NearClasses

namespace RankTwoForms.Same
open GaussianFoundations GaussianFoundations.Galois Maass Planes Descent Points Surf Cuts
open scoped RealInnerProductSpace

variable {Ω : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] {S : GenericSurface Ω} {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L}
  {Y : Coordinate W} {R : S.Realises Y} {F : Far W} {f : SitedFieldEmbedding S.const.lin F.K} {φ : Lattices.Lat → ℝ} {good : F.IsGood R f} {E : Coeff S}
  {e : E.Hom (huge good 0).coeff}

theorem Halves.hasLines {η v} (h : Halves φ e η) (near : NearAt φ (huge good 0) η) (hv : ∀ X, ⟪X, v⟫ = ⟪e.prim X, η⟫) {a : Fin 2 → ℝ} {w : ℝ}
    (n : Nef ((a, w • v) : E.surf.SystemClass₂)) : HasLines E.surf (a, w • v) := h.hasLines_of hv (fun _ _ _ e g n => Dilation.Acts.near g e n near) n

end RankTwoForms.Same
