import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.NearlyRational
import Gln.GaussianModel.SteinbergRankThree.Surface.Sections
import Gln.GaussianModel.SteinbergRankThree.Surface.Variety.Defs

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Real

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {ι : Type} [Finite ι]
  {v : S.Var} {Φ : Type} [Group Φ] [TopologicalSpace Φ]

variable (v Φ) in
structure Symmetries extends v.RationalField Φ where
  translate (g : G) : ∃ φ, scaling φ = .inner g ∧ ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, field X → act φ X = v.act g X
  act_act {ι : Type} [Finite ι] (φ g) {X : Ω.Sub ι} : field X → act φ (v.act g X) = v.act ((scaling φ).aut g) (act φ X)
  Fr : ℝ → Φ
  Fr_add (s t) : Fr (s + t) = Fr s * Fr t
  Fr_comm (s φ) : Fr s * φ = φ * Fr s
  scale_Fr (s) : (scaling (Fr s)).scale = exp s
  aut_Fr (s g) : (scaling (Fr s)).aut g = g

structure Symmetries.Bounded (R : v.Symmetries Φ) (B : Ω.Sub ι) : Prop where
  mem : R.field B
  deficit (φ) : ∃ C, ∀ s, ∀ T ∈ v.frames, On T.sitesᶜ B → v.deficit T (R.act (φ * R.Fr s) B) ≤ C * exp s / T.width

def Symmetries.Generates (R : v.Symmetries Φ) : Prop :=
  ∀ {w : ℝ} {ψ : Profile G}, 0 < w → tsupport ψ ⊆ S.nhd → S.bound * ψ.peak ≤ w → ∀ ε > 0,
    ∃ (ι : Type) (_ : Finite ι) (B : Ω.Sub ι), R.Bounded B ∧ ∀ s, ∃ T ∈ v.frames, T.width = exp s * w ∧ ∃ X : Ω.Sub (ι ⊕ Unit), v.const X ∧
      NearIso v.const ε T.space (fun _ : Unit => T.K v.pt (exp s • ψ)) ⊤ fun _ => X.relImage (R.act (R.Fr s) B)

variable (v Φ) in
structure Setting extends v.Symmetries Φ where
  values {ι : Type} [Finite ι] {A : Ω.Sub ι} {Y} : field A → v.Values A Y → ∀ ε > 0, ∃ᶠ x in S.generic, ∃ C, const C ∧ dist (Y x) C ≤ ε
  still {ι : Type} [Finite ι] {A : Ω.Sub ι} : field A → ∀ ε > 0, ∃ θ > 0, ∀ φ, ∃ V ∈ 𝓝 (1 : G), ∀ E : Profile G, tsupport E ⊆ V →
    E.peak ≤ θ * (scaling φ).scale → v.acts E (act φ A) (act φ A) ≤ ε
  generates : toSymmetries.Generates

end SteinbergRankThree.Surface.Var
