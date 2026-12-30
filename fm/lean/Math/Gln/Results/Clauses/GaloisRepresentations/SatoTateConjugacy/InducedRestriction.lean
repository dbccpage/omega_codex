import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.MonomialRepresentation
import Gln.Reciprocity.LocalLanglands.WeilGroups.LocalMaps
import Mathlib.FieldTheory.Galois.Profinite

set_option autoImplicit false

noncomputable section

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param
open CharactersWithLocalConditions (Gal)

open Induce in
theorem s_induce : St_induce := by
  intro D k _ N ξ _ op
  have : Finite (GQ ⧸ N) := N.quotient_finite_of_isOpen op
  have : (N.comap D.gal).FiniteIndex := ⟨by rw [N.index_comap_of_surjective D.onto]; exact N.index_ne_zero_of_finite⟩
  obtain ⟨m, τ, s, hs, diag⟩ := exists_induced ξ (op.preimage (WeilAux.gal_cont D))
  let ρ : Rep D k m := τ.comp ⟨((Gal k).comap D.gal).subtype, continuous_subtype_val⟩
  refine ⟨m, ρ, s, hs, fun z => diag z, fun h w type even => ?_⟩
  have mem (V : Subgroup GQ) (x t) : x⁻¹ * D.ι t * x ∈ V.comap D.gal := by
    rw [Subgroup.mem_comap, map_mul, map_mul, D.ι_gal, mul_one, ← map_mul, inv_mul_cancel, map_one]
    exact V.one_mem
  have val (x t) : mat ρ (x⁻¹ * D.ι t * x) = Matrix.diagonal fun i => ((t : ℂ) / ‖(t : ℂ)‖) ^ h (D.gal (x * (s i)⁻¹)) := by
    refine (dite_eq_left (mem _ x t)).trans ((diag _ (fun i => ⟨_, mem N (x * (s i)⁻¹) t⟩) fun i => ?_).trans (congrArg _ (funext fun i => type _ t _ rfl)))
    show _ * _ * _ = s i * (x⁻¹ * D.ι t * x) * (s i)⁻¹
    group
  have neg (x) : mat ρ (x⁻¹ * D.ι (-1) * x) = Matrix.diagonal fun _ => (-1) ^ w := (val x _).trans (congrArg _ (funext fun i => neg_one_pow_eq (even _)))
  refine fun x => ⟨fun t e => ?_, (neg x).trans ?_⟩
  · rw [val, ← e, div_self t.ne_zero]
    simp only [one_zpow, Matrix.diagonal_one]
  · rw [← neg 1, inv_one, one_mul, mul_one]

end MainClauses.ArithmeticGeometry.Name
