import Gln.GaussianModel.SteinbergForms.Variety.GroundFields
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass

structure Functions (G : DimGroup) (Φ : Type) [Group Φ] [TopologicalSpace Φ] (E Fn : Lin) [Tensor E] [Complete E] [Tensor Fn] where
  const : SitedFieldEmbedding E Fn
  swaps : const.range.Swaps ⊤
  enough : ∃ (I : Type) (𝒰 : Ultrafilter I) (x : SitedFieldEmbedding Fn (FieldUltrapower 𝒰 E)), x.comp const = udiag 𝒰 E
  base : Action Φ E
  act : Action Φ Fn
  act_const {ι : Type} [Finite ι] (φ) (X : E.Sub ι) : act φ (const X) = const (base φ X)
  translate : Action G Fn
  translate_const {ι : Type} [Finite ι] (g) (X : E.Sub ι) : translate g (const X) = const X
  scaling : Φ → Scaling G
  scale_mul (φ φ') : (scaling (φ * φ')).scale = (scaling φ).scale * (scaling φ').scale
  aut_mul (φ φ' g) : (scaling (φ * φ')).aut g = (scaling φ').aut ((scaling φ).aut g)
  continuous_scale : Continuous fun φ => (scaling φ).scale
  continuous_aut : Continuous fun p : Φ × G => (scaling p.1).aut p.2
  act_translate {ι : Type} [Finite ι] (φ g) (X : Fn.Sub ι) : act φ (translate g X) = translate ((scaling φ).aut g) (act φ X)
  exists_translate (g) : ∃ φ, act φ = translate g ∧ (scaling φ).scale = 1 ∧ ∀ u, (scaling φ).aut u = g⁻¹ * u * g
  Fr : Width → Φ
  continuous_Fr : Continuous Fr
  Fr_add (s t) : Fr (s + t) = Fr s * Fr t
  Fr_comm (s φ) : Fr s * φ = φ * Fr s
  scale_Fr (s i) : (scaling (Fr s)).scale i = Real.exp (s i)
  aut_Fr (s g) : (scaling (Fr s)).aut g = g

attribute [simp] Functions.act_const Functions.translate_const Functions.scale_Fr Functions.aut_Fr

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]

structure Functions.Framed (𝓕 : Functions G Φ E Fn) where
  P : Type
  [action : MulAction G P]
  S : Variety Fn G P
  v : S.Var
  const_eq : v.const = 𝓕.const.range
  frames_eq : v.frames = S.frames
  field_eq : v.field = ⊤
  translate_K {T} (g : G) : T ∈ S.frames → ∀ ψ, 𝓕.translate g (T.K v.pt ψ) = T.K (g • v.pt) ψ
  sym (φ) : v.toGround.Hom v.toGround (𝓕.scaling φ)
  sym_emb {ι : Type} [Finite ι] (φ) {X : Fn.Sub ι} : v.const X → (sym φ).emb X = 𝓕.act φ X
  act_K {T} (φ) : T ∈ S.frames → ∀ ψ, 𝓕.act φ (T.K v.pt ψ) = ((sym φ).frame T).K v.pt ((𝓕.scaling φ).app ψ)

attribute [instance] Functions.Framed.action

end SteinbergForms
