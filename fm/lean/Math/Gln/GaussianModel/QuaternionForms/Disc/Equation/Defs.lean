import Gln.GaussianModel.QuaternionForms.Disc.Defs

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent PowerSeries

variable {F ι κ : Type} [VField F] [Fintype ι] [Fintype κ]

abbrev IsConstBasis (K : RIdeal (𝒪 F)⟦X⟧) (p : κ → Const F) (b : κ → (Const F)⟦X⟧) : Prop :=
  IsBasisMod C K (fun i => 𝒪.ofConst F (p i)) fun i => (𝒪.ofConst F).series (b i)

def jetVector (φ : (Const F)⟦X⟧) (ψ : ι → (Const F)⟦X⟧) (c : ι → 𝒪 F) : (𝒪 F)⟦X⟧ :=
  (𝒪.ofConst F).series φ - ∑ l, (𝒪.ofConst F).series (ψ l) * C (c l)

def jetOp {K : RIdeal (𝒪 F)⟦X⟧} {p : κ → Const F} {b : κ → (Const F)⟦X⟧} (h : IsConstBasis K p b) (φ : (Const F)⟦X⟧) (ψ : ι → (Const F)⟦X⟧)
    (c : ι → 𝒪 F) (i : κ) : Pair F :=
  ConfigurationRing.var F 0 (h.rem ((𝒪.ofConst F).series φ) i) - ∑ l, ConfigurationRing.var F 0 (h.rem ((𝒪.ofConst F).series (ψ l)) i) * ConfigurationRing.var F 1 (c l)

end QuaternionForms
