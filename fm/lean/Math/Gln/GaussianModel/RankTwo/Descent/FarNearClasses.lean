import Gln.GaussianModel.RankTwo.Descent.FarClassLimit

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Surf
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω}

def Classes.of (H : HasImages S) (P : ∀ B : Shallow S, ∃ z C, Pairs S B.sides z C)
    (h : ∀ (F : Coeff S) v (W : DegreeOneModuleWithFarModel F v), ∃ α, W.Bounds α ∧ 2 * v ≤ dot α α) : Classes S where
  IsNear := Descent.IsNear
  exists_near N _ := Descent.exists_near H N
  map σ _ _ := IsNear.map σ
  unique := IsNear.unique
  norm := IsNear.norm_le
  nef := IsNear.nef
  reduce y _ _ := IsNear.reduce y
  nef_of_near _ := Descent.nef_of_near
  exists_far W := (W.exists_class P fun _ => h ..).imp fun D ⟨l, d⟩ => ⟨l, fun R far B x ψ φ η y a n => by
    obtain ⟨η₀, ν₀, z⟩ := n.exists_empty
    refine inner_eq_of_sums (U := fun q => {Λ | q < φ Λ}) y n.isType (fun q => measurableSet_lt measurable_const n.isType.measurable) fun ε e => ?_
    obtain ⟨t, c, θ, s, k⟩ := n.exists_sum e
    refine ⟨t, c, _, fun q => ?_, k⟩
    obtain ⟨ν, s⟩ := s q
    rw [inner_smul_right, d R far B x ψ _ _ ν η₀ ν₀ y a s z, Real.cosh_eq, show -(B.ξ / 2) = B.ξ / 2 + -B.ξ by ring, Real.exp_add]
    ring⟩

end RankTwoForms.Descent
