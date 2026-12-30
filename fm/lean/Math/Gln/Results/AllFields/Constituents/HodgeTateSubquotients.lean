import Gln.Results.AllFields.Constituents.Defs
import Gln.Results.AllFields.Constituents.HodgeTateRange
import Gln.Results.AllFields.AbelianVarieties.SubquotientHodgeTateWeights
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace MainClauses.ArithmeticGeometry.FiniteType

theorem hodge : St_Hodge := by
  rintro a ε rec L F _ _ t ℓ r n _ ι ρ τ ψ D m ⟨ρ₀, coh, tw⟩ ⟨W, u, top, sub⟩ - side
  obtain ⟨k, _, ⟨σ⟩⟩ := Field.exists_model F Field.inputs
  obtain ⟨-, -, -, ⟨θ, chart⟩, rest⟩ := Field.st_galois F k σ
  obtain ⟨var, -, -, move, -⟩ := Field.st_geometry Field.st_galois F k σ t.Y t.g t.e
  obtain ⟨A, c⟩ := side.models k σ θ chart
  refine (Field.Galois.comp_surjective σ.symm).forall.2 fun s p mem => ?_
  obtain ⟨e, rfl⟩ := Hodge.exists_embedding ι s
  obtain ⟨h, has, le⟩ := HodgeTate.sharp_range (var t.variety) ((move θ chart ℓ r t.b ρ₀).1 coh) e
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 (AbelGeometry.Local.weights_subset (T := τ.comp θ.toMonoidHom) (R := ρ.comp θ.toMonoidHom) ⟨W, u, top, fun g => sub (θ g)⟩
    (((((rest θ chart).2.2 ℓ r ρ₀).2.2.1 t.m ρ).1 tw).hasWeights has) (c.factors.weights e) p mem)
  have := le q hq
  omega

end MainClauses.ArithmeticGeometry.FiniteType
