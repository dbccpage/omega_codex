import Gln.Reciprocity.LocalLanglands.GodementJacquet.Propositions
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaMultiplicativity
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem

open NumberField Filter Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

theorem twist_eq_self_of_eq_one {H : Type} [Group H] (ρ : Rp H) {c : H →* ℂˣ} (h : ∀ g, c g = 1) : twC ρ c = ρ := by
  obtain ⟨Y, π⟩ := ρ
  unfold twC
  congr 1
  ext g y
  simp [h]

theorem generic_triv (model : J_model) {x : Pt} {ψ} (psi : GoodPsi x ψ) : Generic (triv (GLv (Fin 1) x.v)) ψ := by
  have inv : GoodPsi x ψ⁻¹ := ⟨psi.1.comp continuous_neg, fun h => psi.2 (inv_eq_one.1 h)⟩
  have := (model x 1 (triv _) ψ⁻¹ one_pos AutomorphicRepresentationsGL.Lc.good_triv inv).2.1 (fun _ => 1)
  rw [inv_inv] at this
  exact ⟨_, this.2 ⟨1, rfl⟩, fun h => one_ne_zero (congrFun h 1)⟩

theorem rec_of (model : J_model) (gj : GodementJacquet) (recs : IsRecs rec') : GodementJacquetRec := fun x n ρ ψ pos good psi generic => by
  have R := recs.1 x
  have e : tenP (rec' x _ ρ) (rec' x _ (triv (GLv (Fin 1) x.v))) = rec' x _ ρ := by
    have a := R.gl1 1 continuous_const
    have b := R.tw _ ρ 1 good continuous_const
    rw [twist_eq_self_of_eq_one _ fun _ => rfl] at a b
    rw [a, ← b]
  obtain ⟨P, Pd, ε, h⟩ := LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds x n 1 ρ (triv _) ψ pos one_pos good AutomorphicRepresentationsGL.Lc.good_triv psi generic (generic_triv model psi)
  refine ⟨⟨P, Pd, ε, (gj x n ρ ψ pos good psi generic P Pd ε).2 h⟩, fun P Pd ε k s => ?_⟩
  have := R.pair n 1 ρ (triv _) ψ P Pd ε pos one_pos good AutomorphicRepresentationsGL.Lc.good_triv psi generic (generic_triv model psi)
    ((gj x n ρ ψ pos good psi generic P Pd ε).1 k) s
  rwa [e] at this

theorem recF_factors (x : Pt) (A : Isob x.k) (ψ) (s : ℂ) : ParameterLFactorInv (finiteParameter x A) s = (A.map fun σ => ParameterLFactorInv (σ.f.par x) s).prod ∧
    ParameterLFactorInv (dualP (finiteParameter x A)) s = (A.map fun σ => ParameterLFactorInv (dualP (σ.f.par x)) s).prod ∧ epsPsi x ψ (finiteParameter x A) s = (A.map fun σ => epsPsi x ψ (σ.f.par x) s).prod := by
  unfold finiteParameter ParameterLFactorInv dualP epsPsi
  simp only [Multiset.map_bind, Multiset.prod_bind, and_self]

theorem pairs_of (recs : IsRecs rec') (gj : GodementJacquetRec) (product : J_product) : PairFactors := fun k _ π π' u u' => by
  obtain ⟨Y, unit, rank, h⟩ := product k π π' u u'
  refine ⟨Y, unit, rank, fun v => ⟨h v, fun ψ psi P Pd ε hY => ?_⟩⟩
  have sha (σ : CF k) := _root_.RankinSelbergTheory.Main.sha k σ.rk σ.f v ψ σ.2 psi.1 psi.2
  obtain ⟨Q, Qd, η, le⟩ := LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds (ptV k v) _ _ (π.f.loc v) (π'.f.loc v) ψ π.2 π'.2 (sha π).1 (sha π').1 psi (sha π).2 (sha π').2
  have pair (s : ℂ) : Q.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (finiteParameter (ptV k v) Y) s ∧ Qd.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (dualP (finiteParameter (ptV k v) Y)) s ∧
      η s = epsPsi (ptV k v) ψ (finiteParameter (ptV k v) Y) s := by
    rw [h v]
    exact (recs.1 (ptV k v)).pair _ _ _ _ ψ Q Qd η π.2 π'.2 (sha π).1 (sha π').1 psi (sha π).2 (sha π').2 le s
  have one (σ) (m : σ ∈ Y) (s : ℂ) := (gj (ptV k v) _ (σ.f.loc v) ψ σ.2 (sha σ).1 psi (sha σ).2).2 _ _ _ (hY σ m) s
  have a : (Y.map P).prod = Q := LocalHarmonicAnalysis.WhittakerTypeLFactors.poly_ext (v := v) fun s => by
    refine Eq.trans ?_ ((pair s).1.trans (recF_factors (ptV k v) Y ψ s).1).symm
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun σ m => (one σ m s).1)
  have b : (Y.map Pd).prod = Qd := LocalHarmonicAnalysis.WhittakerTypeLFactors.poly_ext (v := v) fun s => by
    refine Eq.trans ?_ ((pair s).2.1.trans (recF_factors (ptV k v) Y ψ s).2.1).symm
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun σ m => (one σ m s).2.1)
  have c : (Y.map ε).prod = η := funext fun s => by
    refine Eq.trans ?_ ((pair s).2.2.trans (recF_factors (ptV k v) Y ψ s).2.2).symm
    rw [Pi.multiset_prod_apply, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun σ m => (one σ m s).2.2)
  rw [a, b, c]
  exact le

end LocalLanglandsTheory
