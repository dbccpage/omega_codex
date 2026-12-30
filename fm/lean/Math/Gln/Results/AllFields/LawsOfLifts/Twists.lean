import Gln.Results.AllFields.LawsOfLifts.Steps
import Gln.Results.AllFields.LawsOfLifts.TwistSatake

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.LawsOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob dualI twI satI)
open Tw

theorem twists (D : St_degrees) : Twists := fun n m r alg => ⟨D.1 n m r alg, fun c p a d sum deg k _ A X rk x => by
  have L := exactLifts.2.2.2.2.2.1
  obtain ⟨G, g⟩ := Formal.exists_has rk
  have key (η : Hecke k) : IsLift r (twI η A) (∑ j, twI (η.pow (d j)) (X j)) := by
    have g' : Formal.Has (twI η A) fun v => scalarUnit n (value η v) * G v := (g.and (BaseChangeAndInduction.ae_tw compatibilityPrerequisites_holds.inn.glob A η)).mono fun v e => by
      rw [Units.val_mul, scalar_val, smul_one_mul, roots_smul, e.1, e.2]
    refine (Formal.lift_iff g' st_alg L alg ((rank_tw ..).trans rk) _).2 ?_
    filter_upwards [sat_sum (fun j => η.pow (d j)) X, eventually_all.2 fun j => (Formal.lift_iff g st_alg L (deg j).1 rk _).1 (x j)] with v e y
    rw [roots_sum sum fun j => (deg j).2 _ _ (Units.ne_zero _) (scalar_val ..), e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [y, value, value, Hecke.loc_eq, Hecke.loc_eq, ← Units.val_zpow_eq_zpow_val]
    rfl
  refine ⟨key, fun z => ?_⟩
  have e (j) : (Hecke.abs k z).pow (d j) = Hecke.abs k (d j * z) := Hecke.ext' fun x => (Units.val_zpow_eq_zpow_val ((Hecke.abs k z).χ x) _).trans (cpow_int_mul ..).symm
  have := key (Hecke.abs k z)
  simp only [e] at this
  exact this⟩

theorem twistsL (D : St_degrees) (AA : AlmostAll) : LiftsRespectTwists := fun k _ s E _ h => by
  have bc (i) := transfers_holds.2.2.1 k (E i) (h i)
  refine ⟨fun ξ i => ?_, fun ξ d => ?_, fun n m r alg => ⟨D.2 k s E h n m r alg, fun c p a d sum deg A X rk x => ?_⟩⟩
  · obtain ⟨B, b, -⟩ := (bc i (isobaricOfHecke ξ)).1
    obtain ⟨η, rfl⟩ := exists_hecke ((((bc i _).2 B).2 b).1.trans (CliffordTheory.rank_one _))
    exact ⟨η, b⟩
  · exact Finset.prod_induction _ (fun χ => ∃ ζ : Hecke k, ζ.χ = χ) (fun _ _ ⟨a, p⟩ ⟨b, q⟩ => ⟨a.mul b, p ▸ q ▸ rfl⟩) ⟨.one k, rfl⟩ fun i _ => ⟨(ξ i).pow (d i), rfl⟩
  have key (ξ : Fin s → Hecke k) (η : ∀ i, Hecke (E i)) (ζ : Fin c → Hecke k) (b : ∀ i, AutomorphicTensorProduct.WBC (h i) (isobaricOfHecke (ξ i)) (isobaricOfHecke (η i))) (e : ∀ j, (ζ j).χ = ∏ i, (ξ i).χ ^ d j i) :
      IsLiftAlongRepresentation r (fun i => twI (η i) (A i)) (∑ j, twI (ζ j) (X j)) := by
    obtain ⟨ex, lift⟩ := (AA k s E h).2 A n rk
    refine ((((AA k s E h).2 _ n fun i => (rank_tw ..).trans (rk i)).2 m r alg).2 _).2 ?_
    filter_upwards [ex, scale (n := n) h A η, ae_over h b, eventually_all.2 fun i => eventually_satake_heckeCharacter (ξ i), sat_sum ζ X,
      eventually_all.2 fun j => (((lift _ _ (deg j).1).2 _).1 (x j)).2] with v ⟨_, ⟨g, sg⟩, _⟩ sc b o z y
    refine ⟨_, sc g _ (fun i _ => scalarUnit _ (value (ξ i) v)) sg (constant h sg (fun i => value (ξ i) v) fun i w u => by rw [b i w u, u, o, Multiset.map_singleton]) rfl fun i t => ?_, ?_⟩
    · simp only [scalar_val, det_smul, Fintype.card_fin, pow_one, det_one, mul_one]
    · rw [roots_sum sum fun j => (deg j).2 (fun i => value (ξ i) v) (fun i _ => scalarUnit _ (value (ξ i) v)) fun _ _ => scalar_val .., z]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : value (ζ j) v = ∏ i, value (ξ i) v ^ d j i := by
        simp only [value, Hecke.loc_eq, e, MonoidHom.comp_apply]
        exact MonoidHom.finsetProd_apply ..
      simp only [y j g sg, this, Units.coe_prod, Units.val_zpow_eq_zpow_val]
  exact ⟨fun ξ η ζ b => key ξ η ζ fun i => ((bc i _).2 _).1.1 (b i), fun z => key (fun i => .abs k (z i)) (fun i => .abs (E i) (z i)) (fun j => .abs k (∑ i, d j i * z i))
    (fun i => .of_forall fun w => by rw [sat_abs, sat_abs, Multiset.map_singleton, BaseChangeAndInduction.SupportCharacterSeparation.qv_cpow_eq_qv_placeUnder_cpow_pow (h i)]) fun j => abs_sum ..⟩

end SectionsAndComplements.Close.LawsOfLifts
