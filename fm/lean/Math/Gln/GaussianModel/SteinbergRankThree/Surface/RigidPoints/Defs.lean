import Gln.GaussianModel.SteinbergRankThree.Surface.Frames
noncomputable section
namespace SteinbergRankThree.Surface
open GaussianFoundations Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] (S : Surface Ω G P)

def Apart (x y : P) : Prop := ∃ T ∈ S.frames, ∀ᶠ α in thin G, T.K x α ⊔ T.K y α = T.space

structure Rigid (γ : G) (x : P) : Prop where
  fixed : γ • x = x
  apart : ∀ V₀ ∈ 𝓝 (1 : G), ∃ V ∈ 𝓝 (1 : G), ∀ g d : G, g * d * g⁻¹ ∈ V → d ∉ V₀ → S.Apart (d • x) (γ • d • x)

variable {S} in
theorem Rigid.mono {S' : Surface Ω G P} {γ x} (r : S.Rigid γ x) (l : S.frames ⊆ S'.frames) : S'.Rigid γ x :=
  ⟨r.fixed, fun V₀ n => (r.apart V₀ n).imp fun _ h => ⟨h.1, fun g d a b => (h.2 g d a b).imp fun _ k => ⟨l k.1, k.2⟩⟩⟩

end SteinbergRankThree.Surface
