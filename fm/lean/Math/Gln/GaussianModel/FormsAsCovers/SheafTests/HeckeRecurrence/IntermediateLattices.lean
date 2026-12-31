import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.LatticeAtlas
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.LineBeforeLattice

noncomputable section
namespace FormsAsCovers.Tests.Hecke
open Grand Grand.𝔸 Grand.Chain FormsAsCovers.Tube Global NumberField
variable {n N : ℕ}

def Shifts (u : GL (Fin n) 𝔸) (x y : Frame n) : Prop := ∃ γ, adelic x * ratGL γ = u * adelic y

variable (n) [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

abbrev Subspace (v : Ideal (𝓞 (Fld n))) := Submodule (𝓞 (Fld n) ⧸ v) (Fin (frank n) → 𝓞 (Fld n) ⧸ v)

structure Windows (v : Ideal (𝓞 (Fld n))) (b : (Fld n)ˣ) (p : ℕ) where
  u : Subspace n v → GL (Fin n) 𝔸
  linear (s) : reframe (u s) ∈ linearGL n
  real_eq (s) : realGL (u s) = 1
  isLocal (s x) : IsLocal p (finite ((u s).1.mulVec x - x))
  memWindow {s x} : x ∈ win (u s) ↔
    ∃ t, (fun i => Ideal.Quotient.mk v (t i)) ∈ s ∧ x - Tube.diag ((coords n).vec t) ∈ win (reframe.symm (multGL n b))
  absDet_eq (s) : absDet (u s) = v.absNorm ^ Module.finrank (𝓞 (Fld n) ⧸ v) s / v.absNorm ^ frank n

end FormsAsCovers.Tests.Hecke
