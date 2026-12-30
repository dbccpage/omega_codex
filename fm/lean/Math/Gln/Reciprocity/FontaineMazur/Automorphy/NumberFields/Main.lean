import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Geometric
import Gln.Reciprocity.FontaineMazur.Automorphy.NumberFields.Existence
import Gln.Reciprocity.FontaineMazur.Automorphy.NumberFields.FinitePlaces
import Gln.Reciprocity.FontaineMazur.Automorphy.NumberFields.Signs
import Gln.Reciprocity.FontaineMazur.Automorphy.NumberFields.Weights

open NumberField

namespace FontaineMazurTheory

open Automorphy Automorphy.CMFields Automorphy.Parameters Character.Euler

theorem everyPlaceFromTransfers [Borrowed] [Inputs.EllipticCurves] [Correspondence] [Modularity] : EveryPlaceFromTransfers := by
  refine ⟨LocalCoefficients.recs Correspondence.supercuspidal, fun transfers F _ modular i ℓ prime σ r ρ cont pos irr ramified deRham => ?_⟩
  obtain ⟨m, w, bad, ρ', twist, cont, deRham, arithmetic, irr⟩ := exists_isArithmetic_twist i cont pos irr ramified deRham
  obtain ⟨π, h⟩ := EveryField.exists_isAttached σ transfers modular arithmetic irr
  have hF := transfers.exact F
  have above (v : Automorphy.Place F) := (Completion.natCast_mem_iff v ℓ).trans (Nat.prime_dvd_prime_iff_eq v.residueChar_prime prime.out)
  refine ⟨m, w, ρ', π, twist, ?_, fun v => (LocalCoefficients.locF_holds _ _ π.1.2 v).1, fun v => (((LocalCoefficients.locInf _ _ π.1.2).1 v).1 _).2 rfl,
    fun v => (((LocalCoefficients.locInf _ _ π.1.2).2 v).1 _).2 rfl, hF.tempered h, fun v k => hF.matchesAway h cont (mt (above v).2 k),
    fun v k => hF.matchesAbove h cont deRham ((above v).1 k), hF.isAlgebraicAtInfinity h, EveryField.matchesWeights transfers h cont deRham⟩
  obtain ⟨Z, hZ, sat⟩ := h
  obtain ⟨v, ⟨rank, -⟩, α, -, e⟩ := (hZ.eventually_unitary.and sat).exists
  rw [extendedTrace_one, map_natCast, Nat.cast_inj, ← e] at rank
  simp [rank, AutomorphicRepresentationsGL.ms]

end FontaineMazurTheory
