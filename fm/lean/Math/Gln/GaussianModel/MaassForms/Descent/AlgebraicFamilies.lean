import Gln.GaussianModel.MaassForms.Curve.Defs

namespace Maass.Descent
open GaussianFoundations Filter Topology

variable {k : Lin} [Tensor k] {G : HaarGroup} {P : Type} [MulAction G P] [LocallyFree G P]

variable (G) in
abbrev farIn (O : Set P) : Filter P := far G P ⊓ 𝓟 O

variable (G) in
structure Modulus where
  profiles : ℝ → Set (Profile G)
  mem {ε : ℝ} : 0 < ε → profiles ε ∈ thin G

structure HasSections (C : Curve k G P) (O : Set P) (A : P → k.Sub Unit) (r h : ℝ) (m : Modulus G) : Prop where
  rk_eq : ∀ᶠ x in farIn G O, rk (A x) = r
  on : ∃ S : Set Site, S.Countable ∧ ∀ᶠ x in farIn G O, On S (A x)
  sections : ∀ᶠ w : ℝ in atTop, ∀ η > 0, ∃ T ∈ C.frames, T.width = w ∧ (∀ᶠ x in farIn G O, On T.sitesᶜ (A x)) ∧
    ∃ S ≤ T.K 0, T.unit * (w * r - h - η) ≤ rk S ∧
      ∀ ε > 0, ∀ α ∈ m.profiles ε, ∀ᶠ x in farIn G O, exc S (T.K (α.about x) ⊔ A x) ≤ T.unit * ((ε + η) * α.mass)

end Maass.Descent
