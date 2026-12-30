import Gln.Reciprocity.LocalLanglands.Conjugates.Propositions
import Gln.Reciprocity.LocalLanglands.Conjugates.LocalPurity
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Main
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.IsobaricSum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace LocalLanglandsTheory.ConjugatesUnderAutComplex
open MainClauses.ArithmeticGeometry

theorem pure : St_pure := fun F _ r P pos alg => by
  have : IsAlgClosure F CharactersWithLocalConditions.Qb := ⟨inferInstance, .tower_top (K := ℚ) F⟩
  have i := IsAlgClosure.equiv F CharactersWithLocalConditions.Qb (AlgebraicClosure F)
  obtain ⟨σ, -⟩ := FontaineMazurTheory.Automorphy.Completion.exists_equiv_comp (ℓ := 2) (algebraMap ℚ _) (algebraMap ℚ ℂ)
  have rank : AutomorphicTensorProduct.rank {AutomorphicTensorProduct.cf P pos} = r := (congrArg Multiset.sum (Multiset.map_singleton _ _)).trans (Multiset.sum_singleton _)
  have mem := Multiset.mem_singleton_self (AutomorphicTensorProduct.cf P pos)
  obtain ⟨ρ, g, s, m⟩ : ∃ ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl 2), IsGeometric ρ ∧ IsSemisimple ρ ∧ MainClauses.ArithmeticGeometry.Matches σ ρ {AutomorphicTensorProduct.cf P pos} := by
    have := (isobaricReciprocity.2 F i 2 σ).galois {AutomorphicTensorProduct.cf P pos} fun π hπ => Multiset.mem_singleton.1 hπ ▸ alg
    rwa [rank] at this
  obtain ⟨-, -, wt, ex⟩ := (isobaricReciprocity.2 F i 2 σ).compatible r ρ _ g s m
  have back : (ρ.comp i.autCongr.toMonoidHom).comp i.autCongr.symm.toMonoidHom = ρ := MonoidHom.ext fun a => congrArg ρ (i.autCongr.apply_symm_apply a)
  rw [← back] at g
  have weight := DualFunctionalEquation.isPure_of_exact i LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal g ex fun a ha => congrArg wt (Multiset.mem_singleton.1 ha)
  refine ⟨wt (AutomorphicTensorProduct.cf P pos), fun e => ?_, fun v => ⟨PureGeometricRepresentations.exponent_eq LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal ex mem v, fun V hV Φ deg => ?_⟩⟩
  · obtain ⟨e', eq⟩ := ReciprocityAllWeights.GaloisConjugates.exists_lift (σ.symm.toRingHom.comp e)
    have : (σ.toRingHom.comp e').comp (algebraMap F CharactersWithLocalConditions.Qb) = e :=
      RingHom.ext fun a => (congrArg σ (RingHom.congr_fun eq a)).trans (σ.apply_symm_apply _)
    exact this ▸ System.snd_eq ex mem (σ.toRingHom.comp e')
  · obtain ⟨⟨U, hU⟩, all⟩ := pureWeilDeligne F i 2 σ r _ _ g weight v
    exact isPure_of_par (x := WeilDeligneTheory.ptV F v) (V' := U.map σ.toRingHom)
      (hV.trans (((ex.finite v).2 U hU).trans (Multiset.singleton_bind _ _)).symm) deg (isPure_map σ (all U hU Φ deg))

end LocalLanglandsTheory.ConjugatesUnderAutComplex
