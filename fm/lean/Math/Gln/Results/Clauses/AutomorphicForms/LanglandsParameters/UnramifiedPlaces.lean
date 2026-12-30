import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.ComparisonSteps
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.FinitePlaceComparison

set_option autoImplicit false

open NumberField RamanujanSelberg

namespace MainClauses.ArithmeticGeometry.Param
open LocalLanglandsTheory
open GeneralLinearForms.MainStatements₂ (WeilDeligne)

theorem s_unramified : St_unramified := fun W _ L D θ I K _ _ ε A _ n ρ P _ dual v a => by
  obtain ⟨e, he⟩ := I.unit
  refine ⟨fun h => ?_, fun h ⟨p, hp⟩ x σ m c w => ?_⟩
  · obtain ⟨⟨p, hp⟩, x, σ₀, w⟩ := (W D).ex K ε v 0
    obtain ⟨x, rfl⟩ := θ.surjective x
    have : Fact p.Prime := ⟨hp⟩
    have pl := (I.place_iff x).1 w.1
    obtain ⟨f, f0, hf⟩ := absNorm_of_place pl
    refine ((A.finite _ p v P pl).unramified a).2 fun g j mem d => ?_
    obtain ⟨g, rfl⟩ := inv_surjective g
    have mem' : L.fin p (g.1, 1) ∈ L.sub (translatedEmbedding L x ε) := (fin_mem g).1 (inv_mem_iff.1 (map_inv (L.fin p) g ▸ mem))
    have eq : L.gal (L.fin p (g.1, 1)) = L.gal x * ((L.gal x)⁻¹ * L.gal (L.fin p (g.1, 1)) * L.gal x) * (L.gal x)⁻¹ := by group
    exact (I.trace_loc dual (A.bijection ε) x (he g.2) mem' eq).symm.trans
      (h _ _ _ j _ ((I.weil_iff x f0 hf _ _).2 ⟨pl, g.1, (hasDegree_inv hf g j).1 d, mem', eq⟩))
  · obtain ⟨x, rfl⟩ := θ.surjective x
    obtain ⟨y, rfl⟩ := e.surjective c
    have : Fact p.Prime := ⟨hp⟩
    have pl := (I.place_iff x).1 w.1
    obtain ⟨f, f0, hf⟩ := absNorm_of_place pl
    obtain ⟨-, u, d, mem, eq⟩ := (I.weil_iff x f0 hf _ _).1 w
    refine (I.trace_loc dual (A.bijection ε) x (g := (u, y)) (he y) mem eq).trans
      (((A.finite _ p v P pl).unramified a).1 h _ m ?_ ((hasDegree_inv hf (u, y) m).2 d))
    rw [map_inv]
    exact inv_mem ((fin_mem (u, y)).2 mem)

end MainClauses.ArithmeticGeometry.Param
