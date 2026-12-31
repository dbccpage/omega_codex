import Gln.GaussianModel.SteinbergForms.Frames.RationalField

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {ι : Type} [Finite ι]
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn] {𝓕 : Functions G Φ E Fn}

structure Variety.Var.HasRates (v : S.Var) (A : ℝ → Ω.Sub Unit) : Prop where
  sections : ∃ C : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s > 0, ∃ T ∈ v.frames, (∀ i, T.width i ≤ s / ε ^ C) ∧ On T.sitesᶜ (A s) ∧ ∃ Y ≤ T.space, v.const Y ∧
    (rk (A s) - ε) * rk T.space ≤ rk Y ∧ ∃ᶠ α : Cell G in G.thin, exc Y (T.mark v.pt α (A s)) ≤ ε * (T.unit * α.area)
  holder : ∃ C : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ α in G.plateau fun _ => ε ^ C, v.acts α (A 1) (A 1) ≤ ε

structure Functions.Realisation.HasRates (ρ : 𝓕.Realisation) (𝒯 : Set (Fn.Sub Unit)) : Prop where
  generates : (𝓕.const.range.adjoin fun p : Φ × 𝒯 => 𝓕.act p.1 p.2.1) = ⊤
  rates {X} : X ∈ 𝒯 → ∀ φ, ρ.v.HasRates fun s => ρ.emb (𝓕.act (𝓕.flow fun _ => s) (𝓕.act φ X))

end SteinbergForms
