import Gln.GaussianModel.RankTwo.SignComparison.Defs
import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Scaling.HalvedSystems

namespace RankTwoForms.Same.Cuts.Dilation
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Descent

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {τ : Scale} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Y : Coordinate W} {R : S.Realises Y}
  {F : Far W} {f : SitedFieldEmbedding S.const.lin F.K} {good : F.IsGood R f}

theorem Acts.near {d : Dilation (half good).coeff (huge good 0).coeff (1 / 2)} {g φ η η'} (h : d.Acts g) (e : d.emb = .id _) (n' : NearAt φ (half good) η')
    (n : NearAt φ (huge good 0) η) : g η' = η := eq_of_sets n' n rfl fun _ _ _ s0 =>
  Acts.isNear (Q := F.sample R f) (w := F.w) (π := F.plane) (σ := .act S (.ofLegs 1 (.exp 0))) (σ' := .act S (.of (1 / 2) (1 / 2))) h e
    (fun _ => mul_eq_left.2 (Member.ext rfl (funext fun i => by fin_cases i <;> simp))) ⟨_, _, _, _, _, rfl⟩ ⟨_, _, _, _, _, rfl⟩ s0

end RankTwoForms.Same.Cuts.Dilation
