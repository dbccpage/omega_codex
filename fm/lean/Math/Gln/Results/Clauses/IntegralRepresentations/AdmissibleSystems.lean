import Gln.GaussianModel.Foundations.MotivesFromCodes
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Calculus
import Gln.Results.Clauses.IntegralRepresentations.AdmissibleSystemsLemmas

set_option autoImplicit false

namespace MainClauses.IntegralRep
namespace AdmissibleSystemComparison
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ r d : ℕ} [Fact ℓ.Prime]

structure Agrees (R : k.fixingSubgroup →ₜ* Mat r ℚ_[ℓ]) (S : GaussianFoundations.SlidingFunctions.System k ℓ) : Prop where
  trace_eq (σ : k.fixingSubgroup) : (S.ρ σ).trace = (R σ).trace
  charpoly_eq (σ : k.fixingSubgroup) : (S.ρ σ).charpoly = (R σ).charpoly
  good (v : Place k) : (ofSub k).Good R v → S.GoodAt v

theorem exists_system (hs : St_sub_facts) (R : k.fixingSubgroup →ₜ* Mat r ℚ_[ℓ]) (hR : (ofSub k).Admissible R) :
    ∃ S : GaussianFoundations.SlidingFunctions.System k ℓ, Agrees R S := by
  obtain ⟨S, _, h⟩ := GaussianFoundations.Fourth.basics.semisimplify k ℓ r R hR.1 hR.2
  refine ⟨S, fun σ => (h σ).1, fun σ => (h σ).2.1, ?_⟩
  rintro v ⟨p, hp, hv, hne, hu, hi⟩
  refine ⟨p, ⟨hp, hne, ?_⟩, hv⟩
  intro σ hσ
  have hm : σ ∈ k.fixingSubgroup := hu σ hσ
  exact ⟨hm, (h ⟨σ, hm⟩).2.2 (eq_one_of_inertQ hs R hp hi ⟨σ, hm⟩ hσ)⟩

theorem exists_motive (hs : St_sub_facts) (hser : St_series) (hflag : St_flag_charpoly) (huniq : St_split_unique)
    (R : k.fixingSubgroup →ₜ* Mat r ℚ_[ℓ]) (ι : ℚ_[ℓ] →+* ℂ) (T : k.fixingSubgroup →* Mat d ℂ) (hR : (ofSub k).Admissible R)
    (hT : (ofSub k).Occurs R ι T) : ∃ S : GaussianFoundations.SlidingFunctions.System k ℓ, Agrees R S ∧ ∃ U : GaussianFoundations.SlidingFunctions.Motive S ι, Iso ⇑T ⇑U.ρ := by
  obtain ⟨S, hS⟩ := exists_system hs R hR
  obtain ⟨hI, e, B, hB⟩ := hT
  obtain ⟨s, h⟩ := GaussianFoundations.Fourth.basics.motives k ℓ S ι
  have hU := exists_iso hser hflag huniq (G := k.fixingSubgroup) (M := GaussianFoundations.SlidingFunctions.Motive S ι) (fun U => U.d) (fun U => U.ρ)
    (fun U => U.irreducible) s T B hI fun σ => (hB σ).symm.trans ((congrArg ι (hS.trace_eq σ)).symm.trans (h σ))
  exact ⟨S, hS, hU⟩

theorem integerTraces_ofSub (hs : St_sub_facts) : (ofSub k).IntegerTraces := by
  intro ℓ r _ R v hR hv
  obtain ⟨S, hS⟩ := exists_system (k := k) hs R hR
  obtain ⟨Q, hQ, hz⟩ := GaussianFoundations.Fourth.integer_traces k ℓ S v (hS.good v hv)
  refine ⟨Q, fun σ hσ => (hS.charpoly_eq σ).symm.trans (hQ σ hσ), fun β hβ => ?_⟩
  have h := small_of_trace (k := k) R S.ρ hS.trace_eq hβ
  exact hz β h

theorem pure_ofSub (hs : St_sub_facts) (hser : St_series) (hflag : St_flag_charpoly) (huniq : St_split_unique) (hiso : St_iso_charpoly) :
    (ofSub k).FrobeniusEigenvaluesWeilNumbers := by
  intro ℓ r d _ R ι T hR hT
  obtain ⟨S, hS, U, hU⟩ := exists_motive (k := k) hs hser hflag huniq R ι T hR hT
  obtain ⟨w, hw, hc⟩ := GaussianFoundations.Fourth.purity k ℓ S ι U
  refine ⟨w, fun v σ hv hσ z hz => ?_⟩
  have h := mem_roots_of_iso hiso hU (g := σ) (z := z) hz
  exact ⟨hw v σ (hS.good v hv) hσ z h, hc v σ (hS.good v hv) hσ z h⟩

theorem traceFields_ofSub (hs : St_sub_facts) (hser : St_series) (hflag : St_flag_charpoly) (huniq : St_split_unique)
    (hiso : St_iso_charpoly) (hsub : St_sub) : (ofSub k).TraceFields := by
  intro ℓ r d _ R ι T hR hT
  obtain ⟨S, hS, U, hU⟩ := exists_motive (k := k) hs hser hflag huniq R ι T hR hT
  obtain ⟨E, hE, hm, hτ⟩ := GaussianFoundations.Fourth.trace_fields k ℓ S ι U
  refine ⟨E, hE, fun v σ hv hσ => ?_, fun τ => ?_⟩
  · exact (congrArg (fun z : ℂ => z ∈ E) (charpoly_of_iso hiso hU σ).2).mpr (hm v σ (hS.good v hv) hσ)
  · obtain ⟨U', hU'⟩ := hτ τ
    obtain ⟨A, h0, hA⟩ := U'.piece
    have ho := occurs_of_map (k := k) hsub R S.ρ hS.trace_eq ι U'.ρ U'.irreducible A h0 hA
    exact ⟨U'.d, U'.ρ, ho, fun v σ hv hσ t ht => hU' v σ (hS.good v hv) hσ t (Eq.trans ht (charpoly_of_iso hiso hU σ).2)⟩

theorem riemannUnitary_ofSub (hpl : St_places) (hs : St_sub_facts) (hfin : St_finite_change) (hser : St_series) (hflag : St_flag_charpoly)
    (huniq : St_split_unique) (hiso : St_iso_charpoly) : (ofSub k).RiemannUnitary := by
  intro ℓ r d _ R ι T B hR hT hB hg
  obtain ⟨S, hS, U, hU⟩ := exists_motive (k := k) hs hser hflag huniq R ι T hR hT
  obtain ⟨F, hF⟩ := GaussianFoundations.Fourth.riemann.1 k ℓ S ι U
  have hc := (GaussianFoundations.Fourth.consequences.choices.good k ℓ S).2
  have hL := isPartialLWithoutPole_compl_weight_zero (unitaryFactor (k := k) U.ρ (GaussianFoundations.SlidingFunctions.Consequences.frobAt (k := k))) {v : Place k | S.GoodAt v} F
    hF.hasProd hF.holomorphic hF.riemann hF.count
  have h := unitary_of_iso (k := k) hpl hfin hiso ι T U.ρ hU B {v : Place k | S.GoodAt v} hB (fun v hv => hS.good v (hg v hv))
    (GaussianFoundations.SlidingFunctions.Consequences.frobAt (k := k)) (fun v hv σ hσ => (hc v σ (hS.good v (hg v hv)) hσ).2 ι U) U.IsPower Iff.rfl F hL
  exact h

theorem chebotarev_ofSub (hpl : St_places) : (ofSub k).Chebotarev := by
  intro s hs
  have h := (GaussianFoundations.SlidingFunctions.Systems.Densities.densityOne_iff (k := k) (s := s)).1 hs
  have hd := GaussianFoundations.SlidingFunctions.Systems.Densities.chebotarev h
  exact dense_frob (k := k) hpl s hd fun _ hσ => hσ

theorem admissible_comp (hpl : St_places) (hs : St_sub_facts) {k' : IntermediateField ℚ Qbar} [NumberField k'] (h : k ≤ k')
    (R : k.fixingSubgroup →ₜ* Mat r ℚ_[ℓ]) (hR : (ofSub k).Admissible R) : (ofSub k').Admissible (R.comp (incl h)) := by
  obtain ⟨S, hS⟩ := exists_system hs R hR
  obtain ⟨S', e, he⟩ := GaussianFoundations.SlidingFunctions.Systems.Links.exists_restrict (S := S) (k' := k') (IntermediateField.fixingSubgroup_le h)
  obtain ⟨β, hβ⟩ := S'.small
  have ht (σ : k'.fixingSubgroup) : (S'.ρ σ).trace = (R (incl h σ)).trace := (trace_of_reindex e (he σ)).trans (hS.trace_eq (incl h σ))
  exact ⟨unramified_comp hpl hs h R hR, β, small_of_trace (k := k') S'.ρ (R.comp (incl h)) (fun σ => (ht σ).symm) (β := β) hβ⟩

end AdmissibleSystemComparison

theorem raw (h₁ : St_places) (h₂ : St_sub_facts) (h₃ : St_finite_change) (h₄ : St_series) (h₅ : St_flag_charpoly) (h₆ : St_split_unique)
    (h₇ : St_iso_charpoly) (h₈ : St_sub) : IntegerTracesPurityOverSubfields := by
  intro k _
  refine ⟨AdmissibleSystemComparison.integerTraces_ofSub h₂, AdmissibleSystemComparison.pure_ofSub h₂ h₄ h₅ h₆ h₇, AdmissibleSystemComparison.traceFields_ofSub h₂ h₄ h₅ h₆ h₇ h₈,
    AdmissibleSystemComparison.riemannUnitary_ofSub h₁ h₂ h₃ h₄ h₅ h₆ h₇, AdmissibleSystemComparison.chebotarev_ofSub h₁, ?_⟩
  intro k' _ h ℓ r _ R hR
  exact AdmissibleSystemComparison.admissible_comp h₁ h₂ h R hR

end MainClauses.IntegralRep
