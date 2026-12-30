import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Polynomial

theorem lField : LField := fun f ⟨P, monic, root⟩ => by
  classical
  let ι := Polynomial.coeToPowerSeries.ringHom (R := Qbar)
  have fin : {u | IsRoot (P.map ι) u}.Finite := finite_setOfPred_isRoot (monic.map ι).ne_zero
  have sep (u : PowerSeries Qbar) : ∃ n, u.coeff n = f.coeff n → u = f := by
    by_cases h : u = f
    · exact ⟨0, fun _ => h⟩
    · obtain ⟨n, hn⟩ := not_forall.1 (mt PowerSeries.ext h)
      exact ⟨n, fun e => absurd e hn⟩
  choose n hn using sep
  let S : Set Qbar := (⋃ Q ∈ P.coeffs, Q.coeffs) ∪ (fun u => f.coeff (n u)) '' {u | IsRoot (P.map ι) u}
  have : Finite S := ((P.coeffs.finite_toSet.biUnion fun Q _ => Q.coeffs.finite_toSet).union (fin.image _)).to_subtype
  refine ⟨.adjoin ℚ S, IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun m => ?_⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin ℚ S), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have fix (x) (hx : x ∈ S) : σ x = x := hσ ⟨x, IntermediateField.subset_adjoin _ _ hx⟩
  let τ := PowerSeries.map (σ : Qbar →+* Qbar)
  have h1 : (P.map ι).map τ = P.map ι := by
    ext i k
    simp only [coeff_map, ι, τ, PowerSeries.coeff_map, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
      RingHom.coe_coe]
    by_cases h : (P.coeff i).coeff k = 0
    · rw [h, map_zero]
    · refine fix _ (Or.inl (Set.mem_biUnion (x := P.coeff i) ?_ ?_))
      · exact coeff_mem_coeffs fun e => h (by rw [e, coeff_zero])
      · exact coeff_mem_coeffs h
  have h2 : IsRoot (P.map ι) (τ f) := by
    rw [← h1, IsRoot, eval_map, eval₂_at_apply, eval_map, root, map_zero]
  have h3 : τ f = f := hn _ (fix _ (Or.inr ⟨_, h2, rfl⟩))
  exact congrArg (PowerSeries.coeff m) h3

end AbelianMotives.ClassicalResults₂.Curves
