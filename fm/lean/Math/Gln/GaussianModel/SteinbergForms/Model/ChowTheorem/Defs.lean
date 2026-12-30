import Gln.GaussianModel.SteinbergForms.Variety.FunctionField

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory

variable {Ω : Lin} [Tensor Ω] {G : DimGroup}

structure Sections (K : Cell G → Ω.Sub Unit) (V : Set G) (w θ ε : ℝ) (Y B : Ω.Sub Unit) : Prop where
  share : rk B - ε ≤ rk Y
  jets {f : Profile G} {η : ℝ} : tsupport f ⊆ V → (∀ u, f u ≤ 1) → η ∈ Set.Ioc 0 θ →
    exc Y (K (η • .cube f) ⊔ B) ≤ ε * (volume.real (tsupport f) * (η / w) ^ (2 * G.m))

variable [Complete Ω] {P I : Type} [MulAction G P] {S : Variety Ω G P}

structure Variety.Var.AreCoordinates (v : S.Var) (B : I → Width → Ω.Sub Unit) : Prop where
  mem (i) {t : Width} : t.Pos → v.field (B i t)
  sections : ∃ C : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ∃ V ∈ 𝓝 (1 : G), ∃ w ∈ Set.Icc (ε ^ C) (ε ^ C)⁻¹, ∀ t : Width, t.Pos → ∃ T ∈ v.frames,
    T.width = w • t ∧ T.space = ⊤ ∧ On T.sitesᶜ (B i t) ∧ ∃ Y, v.const Y ∧ Sections (fun ψ => T.K v.pt (t • ψ)) V w (ε ^ C) ε Y (B i t)

end SteinbergForms
