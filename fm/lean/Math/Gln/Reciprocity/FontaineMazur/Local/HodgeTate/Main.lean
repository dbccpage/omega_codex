import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.ParameterExponents
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.Polygon
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Archimedean.Main
import Gln.Reciprocity.FontaineMazur.Local.Parameters.StatementWeights
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Conductor

open FontaineMazurTheory.Local.Parameters

namespace FontaineMazurTheory.Local.Hodge

section

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ r w : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ →+* ℂ}
  {𝔔 : ∀ p, PrimeAbove Ω p} {𝒮 : Set (Parameter 𝔔)} {P : Parameter 𝔔} {ρ : Gal(Ω/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)}



variable [Inputs.EllipticCurves] (sys : ∀ σ : PadicAlgCl ℓ →+* ℂ, IsComplete σ 𝒮) (hρ : IsIrreducibleArithmetic ρ w) (mem : P ∈ 𝒮)
  (same : P.MatchesAlmostEverywhere σ ρ w)

include sys hρ mem same

theorem exists_angles_eq : ∃ e, IsPolygon (fun g => (ρ g).val.trace) e ∧ P.angles = e.map fun a : ℕ => (2 * a - w : ℤ) := by
  have alg := (sys σ).isAlgebraic (fun _ _ M => (sys σ).logConductor M) hρ mem same
  have eq : P.angles = (P.angles.map fun k : ℤ => ((k + w) / 2).toNat).map fun a : ℕ => (2 * a - w : ℤ) := by
    rw [Multiset.map_map]
    refine (Multiset.map_id' _).symm.trans (Multiset.map_congr rfl fun k m => ?_)
    obtain ⟨a, b, _, _⟩ := alg.angles k m
    simp only [Function.comp_apply]; omega
  refine ⟨_, isPolygon_of_belongs sys (fun σ _ _ _ _ _ _ _ M => (sys σ).logConductor M) hρ.isArithmetic
    ⟨AddSubmonoid.subset_closure mem, same⟩ ?_, eq⟩
  rw [← eq, Parameter.angles, Multiset.map_bind]
  exact Multiset.bind_congr fun a m => by simp [alg.shift_eq a m]

theorem matchesWeights (deRham : ∀ e, Submodule.span (DeRhamPeriods ℓ) (invariants ρ e) = ⊤) : P.MatchesWeights ρ w := fun e =>
  have ⟨_, a, eq⟩ := exists_angles_eq sys hρ mem same
  have ⟨h, b, weights⟩ := exists_isPolygon hρ.continuous hρ.irreducible hρ.isArithmetic.choose_spec (deRham e)
  ⟨h, weights, a.unique b ▸ eq⟩

end

theorem matchOfWeights [Inputs.EllipticCurves] : MatchOfWeights := fun _ _ _ _ sys all _ _ _ _ hρ deRham _ mem same =>
  have : @IsGalois ℚ _ (AlgebraicClosure ℚ) _ DivisionRing.toRatAlgebra :=
    (fun (F : Type) [Field F] [CharZero F] => (inferInstance : IsGalois F (AlgebraicClosure F))) ℚ
  matchesWeights (fun σ => sys.isComplete (all σ)) hρ mem same deRham

end FontaineMazurTheory.Local.Hodge
