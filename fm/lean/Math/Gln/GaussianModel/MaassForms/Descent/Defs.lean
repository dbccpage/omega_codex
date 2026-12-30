import Gln.GaussianModel.MaassForms.Curve.IsomorphicFrames
import Gln.GaussianModel.MaassForms.Curve.Hom
import Gln.GaussianModel.MaassForms.Descent.Coordinates

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Filter Topology HaarGroup

section
variable {Ω Ω' k₀ : Lin} [Tensor Ω] [Tensor Ω'] [Tensor k₀] {G : HaarGroup} {P P' : Type} [MulAction G P] [Points G P] [MulAction G P'] [Points G P']

def TakesFrames (C : Curve Ω G P) (j : SitedFieldEmbedding k₀ Ω) (x : P) (C' : Curve Ω' G P') (j' : SitedFieldEmbedding k₀ Ω') (x' : P') (l : G.Level G) : Prop :=
  ∀ T ∈ C.frames, 0 < T.width → ∀ U : Profile G → k₀.Sub Unit, (∀ ψ, T.K (ψ.about x) = j (U ψ)) →
    ∃ T' ∈ C'.frames, T'.width = l.scale * T.width ∧ T'.unit = T.unit / l.scale ∧ T'.sites = T.sites ∧ ∀ ψ, T'.K ((l.profile ψ).about x') = j' (U ψ)

variable [Complete Ω] [IsRich Ω] [Complete k₀] {C : Curve Ω G P} {I : Type}

structure Descends (v : C.Var) (j : SitedFieldEmbedding k₀ Ω) (φ : Frobenius k₀) (x : P) (A : I → ℤ → Ω.Sub Unit) (b : I → G → k₀.Sub Unit) : Prop where
  generate {F : SubField Ω} {ι : Type} [Finite ι] {B : Ω.Sub ι} : j.range ≤ F → (∀ i n g, F (v.tr g (A i n))) → v.field B →
    (∀ ε > 0, ∃ᶠ g in farAt G x, ∃ X, dist (v.val (g • x) B) (j X) ≤ ε) → F B
  frames {w : ℝ} : C.IsFull → 0 < w → ∃ T ∈ v.frames, T.width = w ∧ T.Over j.range x
  values {ι : Type} [Finite ι] {B : Ω.Sub ι} : C.IsFull → v.field B → (∀ ε > 0, ∃ᶠ g in farAt G x, ∃ X, dist (v.val (g • x) B) (j X) ≤ ε) →
    ∀ g : G, j.range (v.val (g • x) B)
  symmetry {Ω' : Lin} [Tensor Ω'] [Complete Ω'] [IsRich Ω'] {P' : Type} [MulAction G P'] [Points G P'] {C' : Curve Ω' G P'} {v' : C'.Var}
    {j' : SitedFieldEmbedding k₀ Ω'} {x' : P'} {A'} (e : G ≃ₜ* G) : C'.IsFull → farAt G x' = (farAt G x).comap e →
    AreCoordinates v' j' φ x' A' (fun i g => b i (e g)) → ∃ (t : ℝ) (p : 0 < t),
      (∀ i n, v'.ht (A' i n) = (Level.ofEquiv e t p).scale * v.ht (A i n)) ∧ TakesFrames C j x C' j' x' (.ofEquiv e t p)
end

class Theorem : Prop where
  out {Ω k₀ : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor k₀] [Complete k₀] [IsRich k₀] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P]
    {C : Curve Ω G P} {v : C.Var} {j : SitedFieldEmbedding k₀ Ω} {φ x} {I : Type} {A} {b : I → _} : AreCoordinates v j φ x A b → Descends v j φ x A b

section
variable {k k₀ : Lin} [Tensor k] [Complete k] [Tensor k₀] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P]

def IsSpecial (C : Curve k G P) (x : P) : Prop := ∀ ⦃Ω : Lin⦄ [Tensor Ω] [Complete Ω] [IsRich Ω] ⦃P' : Type⦄ [MulAction G P'] [Points G P']
  ⦃C' : Curve Ω G P'⦄ (e : C.Ext C') (v : C'.Var), v.const = e.emb.range → (∀ T ∈ C.frames, e.frame T ∈ v.frames) → (∀ y, v.Rational (e.pt y)) →
    Special v (e.pt x) (.range e.pt)

structure Coordinates (C : Curve k G P) (j : SitedFieldEmbedding k₀ k) (I : Type) where
  φ : Frobenius k₀
  value : I → P → k₀.Sub Unit
  bound : I → ℝ
  algebraic (i) : ∃ (r : ℝ) (m : ℤ → Modulus G), (∀ n ≥ 0, m n = m 0) ∧
    ∀ n, HasSections C .univ (fun y => j (φ.pow n (value i y))) r (bound i * φ.q ^ n) (m n)

namespace Coordinates
variable {C : Curve k G P} {j : SitedFieldEmbedding k₀ k} {I : Type} (B : Coordinates C j I)

structure Good (x : P) : Prop where
  special : IsSpecial C x
  distinguishes : ∀ y ≠ x, (y ∈ MulAction.orbit G x ∨ ∃ f : G, ¬IsOfFinOrder f ∧ f • x = x ∧ f • y = y) →
    ∃ i, ¬Tendsto (fun g => dist (B.value i (g • y)) (B.value i (g • x))) (farAt G y ⊓ farAt G x) (𝓝 0)

structure Symmetry (σ : SitedFieldEmbedding k₀ k₀) (e : G ≃ₜ* G) (x x' : P) (l : ℝ) : Prop where
  comm (n) (X : k₀.Sub Unit) : σ (B.φ.pow n X) = B.φ.pow n (σ X)
  orbit : x' ∈ MulAction.orbit G x
  fix_iff (g) : g • x' = x' ↔ e g • x = x
  permutes : ∃ π : I ≃ I, ∀ i, B.bound (π i) = l * B.bound i ∧ ∃ u : G, ∀ᶠ g in farAt G x', B.value (π i) (u • g • x') = σ (B.value i (e g • x))

end Coordinates
end

class ForFamilies : Prop where
  frames {k k₀ : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor k₀] [Complete k₀] [IsRich k₀] {G : HaarGroup} {P I : Type} [MulAction G P] [Points G P]
    {C : Curve k G P} {j : SitedFieldEmbedding k₀ k} {B : Coordinates C j I} {x : P} {w : ℝ} : C.IsFull → B.Good x → 0 < w →
      ∃ T ∈ C.frames, T.width = w ∧ T.Over j.range x
  orbits {k k₀ : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor k₀] [Complete k₀] [IsRich k₀] {G : HaarGroup} {P I : Type} [MulAction G P] [Points G P]
    {C : Curve k G P} {j : SitedFieldEmbedding k₀ k} {B : Coordinates C j I} {x y : P} {T} : C.IsFull → B.Good x → B.Good y → T ∈ C.frames →
      T.Over j.range x → T.Over j.range y
  symmetry {k k₀ : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor k₀] [Complete k₀] [IsRich k₀] {G : HaarGroup} {P I : Type} [MulAction G P] [Points G P]
    {C : Curve k G P} {j : SitedFieldEmbedding k₀ k} {B : Coordinates C j I} {σ e x x' l} : C.IsFull → B.Good x → B.Symmetry σ e x x' l →
      ∃ (t : ℝ) (p : 0 < t), (Level.ofEquiv e t p).scale = l ∧ TakesFrames C j x C (j.comp σ) x' (.ofEquiv e t p)

end Maass.Descent
