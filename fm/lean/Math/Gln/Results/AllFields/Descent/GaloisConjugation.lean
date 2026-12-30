import Gln.Results.Clauses.NumberFields.ReciprocityModels.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.AllPlaces

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.DescentOverNumberFields
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentation (Fam)
open AutomorphicTensorProduct (Isob)
open Model (Has)

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K] {n : ℕ}
include L

theorem forms (σ : k ≃+* K) : Model.Forms rec σ := ((models.2.2.2.2 a ε rec L).1 k K σ).1

theorem has_conjugate (s σ : k ≃+* K) (ψ : Fam K n) (B : Isob k) : Has σ ψ B ↔ Has s ψ (BaseChangeAndInduction.cjI (s.trans σ.symm) B) := by
  obtain ⟨r, b, rfl⟩ := Model.exists_sum B
  choose ρ c using fun i => (((forms L s).bijection _).1 (b i).2 ((b i).f.cj (s.trans σ.symm))).exists
  have e : BaseChangeAndInduction.cjI (s.trans σ.symm) (∑ i, {b i}) = ∑ i, {AutomorphicTensorProduct.cf ((b i).f.cj (s.trans σ.symm)) (b i).2} := map_sum (Multiset.mapAddMonoidHom _) _ _
  rw [e]
  exact ((forms L σ).sums r _ (fun i => (b i).2) (fun i => (b i).f) ρ n ψ fun i => ((forms L s).embedding k σ _ _ _ _ (b i).2 (c i)).2
    ((transfers_holds.2.2.2.2.2.2.2.2.1 k k le_rfl).1 (b i) _)).symm.trans ((forms L s).sums r _ (fun i => (b i).2) _ ρ n ψ c)

theorem moved_iff (σ : k ≃+* K) (g : K ≃+* K) {ψ χ : Fam K n} {B B' : Isob k} (b : Has σ ψ B) (b' : Has σ χ B') :
    @AutomorphicRepresentation.Fam.Res K _ _ n K _ _ g.toRingHom.toAlgebra ψ χ ↔ B' = BaseChangeAndInduction.cjI ((σ.trans g.symm).trans σ.symm) B := by
  have T := transfers_holds.2.2.1 k k le_rfl (BaseChangeAndInduction.cjI ((σ.trans g.symm).trans σ.symm) B)
  have r := (T.2 _).1.2 (AutomorphicTensorProduct.isWeakBaseChange_refl _)
  have E := models.2.2.2.1.2
  exact ((@E k k _ _ K K _ _ _ _ g.toRingHom.toAlgebra le_rfl (σ.trans g.symm) σ (fun x => (g.apply_symm_apply (σ x)).symm) _ B' n χ b').1 ψ
    ((has_conjugate L _ σ ψ B).1 b)).trans ⟨fun x => T.1.unique x r, fun x => x ▸ r⟩

end MainClauses.ArithmeticGeometry.DescentOverNumberFields
