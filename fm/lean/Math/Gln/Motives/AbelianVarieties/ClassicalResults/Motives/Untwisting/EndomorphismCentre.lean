import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.HomologyAndWeil
import Gln.Results.Clauses.AbelianVarieties.Assembly.GaloisHalf
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.Frobenius

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Hodge
open MainClauses.AbelianCuspForms

theorem frobeniusDense [ShtukaTheory.Chebotarev] : FrobeniusDense := by
  intro K _ _ S hS γ
  by_contra h
  obtain ⟨f, f0, f1, -⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure (isClosed_singleton (x := γ))
    (Set.disjoint_singleton_right.2 h)
  have e : (f : GaloisGroup K → ℝ) = fun _ => 0 :=
    ShtukaTheory.Abelian.TateModuleRepresentations.eq_of_cofiniteFrobeniusFilter₂ f.continuous continuous_const (ShtukaTheory.Abelian.TateModuleRepresentations.eventually_frobs.2
      (hS.eventually_cofinite_notMem.mono fun v hv σ hσ => f0 (subset_closure ⟨v, hv, hσ⟩)))
  have := (f1 rfl).symm.trans (congrFun e γ)
  simp at this

theorem centre_of [ShtukaTheory.Chebotarev] (h : ShtukaTheory.Abelian.NumberFieldAbelianVarietyTheorems) : St_centre :=
  have hP : CitedAbelianVarietyFacts := citedAbelianVarietyFacts_of_cited h
  have hC := AbelianMotives.ClassicalResults₂.homology_and_weil_holds.classical
  have lat : St_lattice := lattice hP hC coordinates induced
  have cf : St_centre_field := centre_field (division hC) lat end_free
  have ind : St_index := index lat (division hC) cf end_free (square tensor_simple)
  have fal : St_faltings := faltings hP coordinates extend_semisimple commutant_extend
  have con : St_constituent :=
    constituent lat (division hC) cf end_free fal (isotypic eigenspaces (matrix_units eigenspaces tensor_simple)) induced
  have uni : St_constituent_unique := constituent_unique induced schur
  have pt : St_power_traces := power_traces AbelianMotives.ClassicalResults₂.homology_and_weil_holds.weil coordinates lat induced cf eigenspaces ind con uni
  have sys : St_system := system (compatible pt (power_sums MainClauses.IntegralRep.trace_pow) ind con uni) pt ind con
    MainClauses.IntegralRep.places MainClauses.IntegralRep.frobenius
  centre (traces frobeniusDense (distinct (hom_tate fal product induced lat) induced fal) ind MainClauses.IntegralRep.split_unique)
    cm sys ind

end AbelianMotives.ClassicalResults₂.Hodge
