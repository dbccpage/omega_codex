import Gln.GaussianModel.MaassForms.Curve.Defs

noncomputable section
namespace Maass.Frame
open GaussianFoundations Finset Filter
variable {k : Lin} [Tensor k] {G G' : HaarGroup} {P P' : Type} [MulAction G P] [LocallyFree G P] [MulAction G' P'] [LocallyFree G' P']
  (T : Frame k G P) (T' : Frame k G' P') (α : Profile G) (α' : Profile G')

structure Interpolates (l : Filter P) (A : P → k.Sub Unit) (a δ : ℝ) (S : k.Sub Unit) : Prop where
  far : l ≤ far G P
  pos : 0 < T.width
  multiple : ∃ n : ℕ, T.width = n * α.mass
  le : S ≤ T.K 0
  le_rk : (a - δ) * (T.unit * T.width) ≤ rk S
  follows : ∀ᶠ x in l, On T.sitesᶜ (A x) ∧ rk (A x) = a ∧ exc S (T.K (α.about x) ⊔ A x) ≤ δ * (T.unit * α.mass)

def pairKernel {I : Type} [Fintype I] (p : I → P × P') : k.Sub Unit :=
  T.K 0 ⊓ T'.K 0 ⊓ univ.inf fun i => T.K (α.about (p i).1) ⊔ T'.K (α'.about (p i).2)

def Semicontinuous (𝒩 : P → Filter P) (𝒩' : P' → Filter P') : Prop :=
  ∀ (I : Type) [Fintype I] (p : I → P × P'), ∀ ε > 0, ∀ᶠ q in Filter.pi fun i => 𝒩 (p i).1 ×ˢ 𝒩' (p i).2,
    rk (T.pairKernel T' α α' q) ≤ rk (T.pairKernel T' α α' p) + ε

end Maass.Frame
