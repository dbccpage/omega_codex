import Gln.Results.Clauses.AbelianVarieties.Statements.InfinitePlaces

set_option autoImplicit false

namespace MainClauses.AbelianCuspForms

theorem degree_one (hs : MainClauses.IntegralRep.NumberFieldArithmeticProperties) (hp : MainClauses.IntegralRep.St_places) : St_degree_one := fun N _ _ hfin => by
  obtain ⟨σ, v, hv, hprime, -⟩ := ((hs N).chebotarev _ ((hp N).cofinite (s := {𝔓 : Place N | (ResidueFieldCard₂ 𝔓).Prime}ᶜ) (by rwa [compl_compl]))).nonempty
  exact hv hprime

end MainClauses.AbelianCuspForms
