import Gln.GaussianModel.Foundations.Statement.Representations
import Gln.GaussianModel.Foundations.Statement.EllipticCurves
import Gln.GaussianModel.Foundations.Motives.EllipticExample.Defs

namespace GaussianFoundations.SlidingFunctions
open NumberField WeierstrassCurve Affine Polynomial Matrix

open Classical in
def TateModules : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (E : WeierstrassCurve k) [E.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime],
  ∃ (e : (Fin 2 → ℤ_[ℓ]) ≃+ Motives.tateModule ℓ (E.toAffine⁄Qbar).Point) (ρ : k.fixingSubgroup →ₜ* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) (S : System k ℓ),
    (∀ σ v n, Point.map (k.fixingSubgroupEquiv σ).toAlgHom ((e v).1 n) = (e (ρ σ *ᵥ v)).1 n) ∧
    S.r = 2 ∧ (∀ σ, (S.ρ σ).charpoly = (ρ σ).charpoly.map PadicInt.Coe.ringHom) ∧
    ∀ 𝔭 σ, EllipticCurves.IsGood E 𝔭 → (ℓ : 𝓞 k) ∉ 𝔭.asIdeal → (InInertiaAt 𝔭 σ → ρ σ = 1 ∧ S.ρ σ = 1) ∧
      (IsFrobAt 𝔭 σ → (ρ σ).charpoly = (X ^ 2 - C (EllipticCurves.trace E 𝔭) * X + C (normOf 𝔭 : ℤ)).map (Int.castRingHom _))

end GaussianFoundations.SlidingFunctions
