import Gln.GaussianModel.SteinbergForms.Frames.Shadows.Defs
import Gln.GaussianModel.SteinbergForms.Model.AbstractVariety
import Gln.GaussianModel.SteinbergForms.Variety.Sections
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.SteinbergForms.Variety.Copies

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]

structure Variable (G : DimGroup) where
  {Ω : Lin}
  [tensor : Tensor Ω]
  [complete : Complete Ω]
  [rich : IsRich Ω]
  {P : Type}
  [action : MulAction G P]
  {S : Variety Ω G P}
  v : S.Var

attribute [instance] Variable.tensor Variable.complete Variable.rich Variable.action

namespace Functions
variable (𝓕 : Functions G Φ E Fn)

def flow (t : Width) : Φ := 𝓕.Fr fun i => Real.log (t i)

theorem scale_flow {t : Width} (p : t.Pos) : (𝓕.scaling (𝓕.flow t)).scale = t := funext fun i => by simp [flow, Real.exp_log (p i)]

@[simp] theorem aut_flow (t g) : (𝓕.scaling (𝓕.flow t)).aut g = g := 𝓕.aut_Fr ..

structure Realisation extends Variable G where
  emb : SitedFieldEmbedding Fn Ω
  aut : G ≃ₜ* G
  preserving : MeasureTheory.MeasurePreserving aut
  const_mem {ι : Type} [Finite ι] (X : E.Sub ι) : v.const (emb (𝓕.const X))
  mem {ι : Type} [Finite ι] (X : Fn.Sub ι) : v.field (emb X)
  emb_translate {ι : Type} [Finite ι] (g) (X : Fn.Sub ι) : emb (𝓕.translate g X) = v.act (aut g) (emb X)
  values {ι : Type} [Finite ι] {X : Fn.Sub ι} {Y} : v.Values (emb X) Y → ∀ ε > 0, ∃ᶠ x in S.generic, ∃ C, dist (Y x) (emb (𝓕.const C)) ≤ ε
  still (X : Fn.Sub Unit) : ∀ ε > 0, ∃ θ > (0 : ℝ), ∀ φ, ∃ V ∈ 𝓝 (1 : G), ∀ ψ : Cell G, ψ.supp ⊆ V → ψ.peak ≤ θ • (𝓕.scaling φ).scale →
    v.acts ψ (emb (𝓕.act φ X)) (emb (𝓕.act φ X)) ≤ ε
  generates {w : Width} {ψ : Cell G} : w.Pos → ψ.supp ⊆ S.nhd → S.bound • ψ.peak ≤ w → ∀ ε > 0, ∃ (ι : Type) (_ : Finite ι) (B : Fn.Sub ι),
    ∀ t : Width, t.Pos → ∃ T ∈ v.frames, T.width = t * w ∧ ∃ X : Ω.Sub (ι ⊕ Unit), v.const X ∧
      NearIso v.const ε T.space (fun _ : Unit => T.K v.pt (t • ψ)) ⊤ fun _ => X.relImage (emb (𝓕.act (𝓕.flow t) B))

variable {𝓕}

def Realisation.Agrees (ρ ρ' : 𝓕.Realisation) (τ : Scaling G) : Prop :=
  ∀ {ψ : Cell G}, (∃ (t : Width) (f : _), t • Cell.cube f = ψ) → ψ ≠ 0 → ψ.supp ⊆ ρ.S.nhd → (τ.app ψ).supp ⊆ ρ'.S.nhd →
  ∀ A : Fn.Sub Unit, ∀ c ∈ Set.Ioo (0 : ℝ) 1, ∃ Y, ρ.emb Y = ρ.v.shade ψ c (ρ.emb A) ∧ ρ'.emb Y = ρ'.v.shade (τ.app ψ) c (ρ'.emb A)

end Functions

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {P P' : Type} [MulAction G P] [MulAction G P'] {S : Variety Ω G P}
  {S' : Variety Ω' G P'}

structure Variety.Var.Enlarges (v : S.Var) (v' : S'.Var) where
  hom : v.toGround.Hom v'.toGround
  emb : PartialFieldEmb v.field Ω'
  bound_eq : S'.bound = S.bound
  nhd_eq : S'.nhd = S.nhd
  frames_eq : v'.frames = hom.frame '' v.frames
  emb_const {ι : Type} [Finite ι] {X : Ω.Sub ι} : v.const X → emb X = hom.emb X
  emb_K {T} : T ∈ v.frames → ∀ ψ, emb (T.K v.pt ψ) = (hom.frame T).K v'.pt ψ

end SteinbergForms
