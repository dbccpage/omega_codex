import Gln.Results.Clauses.LFunctions.Poles.EulerProduct
import Gln.Results.Clauses.LFunctions.Poles.CharacterMultiplicity
import Gln.Results.Clauses.LFunctions.Poles.TateCharacter
import Gln.GaussianModel.RankTwo.CombinedTheorems

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry

theorem LFunctionPoles.products : PolesOfProducts := fun k _ A B uA uB => by
  refine ⟨?_, fun Y uY h τ => LFunctionPoles.count_product LocalLanglandsTheory.compatibilityPrerequisites_holds uA uB uY h τ⟩
  obtain ⟨D, hD, -⟩ := Collection.Top.langlandsGroup.2.1
  have L := LocalLanglandsTheory.lawsTranslation_holds LocalLanglandsTheory.compatibilityPrerequisites_holds D (LocalLanglandsTheory.s_weil D) k (hD k _)
  obtain ⟨ρ, a⟩ := L.par A uA
  obtain ⟨ρ', b⟩ := L.par B uB
  obtain ⟨r, hr, e⟩ := (LocalLanglandsTheory.s_reps D k (LocalLanglandsTheory.inc k)).mul _ _ _ _ ⟨ρ, a.2.1, fun _ _ => rfl⟩ ⟨ρ', b.2.1, fun _ _ => rfl⟩
  obtain ⟨Y, y⟩ := L.aut _ r hr
  exact ⟨Y, y.1, (L.ten _ _ _ ρ ρ' r A B Y a b hr e y.1).1 y⟩

theorem LFunctionPoles.galois (H : GrandRiemannWithPoles) : PolesOfGaloisRepresentations := fun F _ ℓ _ σ r ρ A cont alg h => by
  have t := LFunctionPoles.s_tate LFunctionPoles.s_count LocalLanglandsTheory.compatibilityPrerequisites_holds Collection.Top.reciprocity.1 F ℓ σ r ρ A cont alg h
  refine ⟨t, fun w => ?_⟩
  obtain ⟨a, b⟩ := LFunctionPoles.poles_twist alg w
  have c : ∀ j : ℤ, w = 2 * j → Occurs ρ (tateCharacter F ℓ j) _ := fun j e => by
    have := t j
    rwa [show (-j : ℂ) = -((w : ℂ) / 2) by rw [e]; push_cast; ring] at this
  exact ⟨_, a, b, c, fun n e => ⟨fun o => b (e ▸ o.natCast), fun j m W hj => c j (by rw [e, hj]; push_cast; rfl) m W⟩,
    fun u => a ▸ (H F _ u).1⟩

theorem poles_main : Poles :=
  have H := LFunctionPoles.withPoles LocalLanglandsTheory.compatibilityPrerequisites_holds Collection.Top.langlandsGroup.2.2.grandRiemann
  ⟨LFunctionPoles.normPowers, H, LFunctionPoles.cuspForms H, LFunctionPoles.products, LFunctionPoles.galois H⟩

end MainClauses.ArithmeticGeometry
