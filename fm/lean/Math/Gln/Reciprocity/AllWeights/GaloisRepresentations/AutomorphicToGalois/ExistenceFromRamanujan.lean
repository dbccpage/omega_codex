import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.ExistenceFromWeakTransfers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.UnderRamanujan.HalfIntegralExponents

open Filter RamanujanSelberg
namespace GeneralLinearForms.UnderRamanujan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements

theorem weak (h : AdelicTransferComparison.AllThreeTransfers) : (∀ (K : Type) [Field K] [NumberField K] (S : Finset (Pl K)), ProductsExactOff S) ∧ AllWeakTransfers := by
  refine ⟨fun K _ _ S f g a b ha hb => ((h K).1 f g).imp fun _ hY v hv => hY v _ _ (ha v hv) (hb v hv), fun k K _ _ _ _ _ => ⟨fun f S b hb => ?_, fun f _ => ?_⟩⟩
  · refine (((h k).2 K).1 f).imp fun Y hY => ?_
    filter_upwards [hY, (S.finite_toSet.image fun w : Pl K => w.under (NumberField.RingOfIntegers k)).compl_mem_cofinite] with v p hv
    exact p b fun w hw => hb w fun q => hv ⟨w, q, hw⟩
  · exact (((h k).2 K).2 f).imp fun _ => Eventually.of_forall

theorem coreQ_of_transfers (ram : ∀ n, RamanujanBound.Statement.Ramanujan n) (hG : Link.A.Geo) (pot : Descent.Potential) (h : AdelicTransferComparison.AllThreeTransfers) : RationalParameterCorrespondence :=
  have : RamH := ⟨ram⟩
  have ⟨p, w⟩ := weak h
  have hw : WPr ℚ := fun c d hc hd => ((h ℚ).1 c d).imp fun _ hY => (hc.and hd).mono fun v ⟨⟨a, ha⟩, b, hb⟩ => ⟨a, b, ha, hb, hY v a b ha hb⟩
  rationalParameterCorrespondence_of_automorphic (automorphic_rat_of_potential (fun K _ _ => (w ℚ K).1) (fun K _ _ => ((h ℚ).2 K).2) pot) (w ℚ GaussianRationalField).1 (w ℚ GaussianRationalField).2
    (Main.Top.s_GlobalArchimedeanVectors_temperedAtInfinityOfWeakInduction ℚ GaussianRationalField (w ℚ GaussianRationalField).1 (halfIntegral_exponents_rat
      (fun K _ _ => ⟨fun L _ _ _ _ _ => ⟨(w K L).2, fun M _ _ _ _ _ => ⟨(w L M).2, fun N _ _ _ _ _ => (w M N).2⟩⟩, fun _ S _ => p K S⟩) hw w h)) hG

theorem existence_given (ram : ∀ n, RamanujanBound.Statement.Ramanujan n) (hG : Link.A.Geo) (pot : Descent.Potential) (t : AdelicTransferComparison.Transfers)
    (F : Type) [Field F] [NumberField F] : ReciprocityAllWeights.GaloisAwayFromEll.AlgebraicFormsHaveRepresentations F :=
  have h := AdelicTransferComparison.ofTransfers AdelicTransferComparison.cusps t
  existenceAt ram (coreQ_of_transfers ram hG pot h) F ((weak h).2 ℚ F).1 ((weak h).2 ℚ F).2

end GeneralLinearForms.UnderRamanujan
