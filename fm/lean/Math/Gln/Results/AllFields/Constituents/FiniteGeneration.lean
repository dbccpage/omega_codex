import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Main
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Admissibility

set_option autoImplicit false

open NumberField Filter
open scoped Classical

namespace SectionsAndComplements.Close.Gs.Con
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Pl)
open AutomorphicComparison (GLv)
open AutomorphicRepComparison (Fin' IsAdelicLieCompactSubmodule HasDeterminantExponent)
open InducedModule InducedModule.TypeSpaceFiniteDim

theorem ind_fg (sch : SupercuspidalCorrespondenceExists) {K : Type} [Field K] [NumberField K] {r : ℕ} {m : Fin r → ℕ} (h : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i)))
    (x : Fin r → ℝ) (hx : ∀ i, HasDeterminantExponent (π i) (x i)) (ha : Antitone x) :
    ∃ U ≤ globalInducedModule π, FiniteDimensional ℂ U ∧ ∀ V, IsAdelicLieCompactSubmodule V → V ≤ globalInducedModule π → U ≤ V → V = globalInducedModule π := by
  have hF := finC
  have hP := placeStructure_holds
  have hloc (v) : IsSpannedByFinitePlaceImages π h v ∧ ∃ S : Set _, S.Finite ∧ GenBy (localInducedModule π h v) S :=
    ⟨finSp K r m h π v, (fgFin K v _ (blks h) (locR π h v) (InducedIrreducibleQuotient.good_localComponent h π v)).1⟩
  have hgood : ∀ᶠ v in cofinite, GenBy (localInducedModule π h v) {F | F ∈ localInducedModule π h v ∧ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v _, rt k F = F} := by
    filter_upwards [InducedIrreducibleQuotient.sph_ev π] with v hv
    exact (fgFin K v _ _ _ (InducedIrreducibleQuotient.good_localComponent h π v)).2 fun τ hτ hq => (((locQ sch K r m h π v).2 x hx ha).1 τ hτ hq).1 hv
  have hinf := (infA K r m h π).1
  have hI : ∀ φ ∈ globalInducedModule π, Fin' φ ∧ ∀ k ∈ StandardMaximalCompactAdelic K _, rt k φ ∈ globalInducedModule π := fun φ hφ =>
    ⟨(((ind0 K r m h π).1 φ).1 hφ).1, fun k hk => ((ind0 K r m h π).2.1 φ hφ k hk).1⟩
  have hMrt : ∀ φ ∈ globalInducedModule π, ∀ g, rt ((1, g) : GK K _) φ ∈ globalInducedModule π := (ind0 K r m h π).2.2.2.2.1
  have hAdm : ∀ T : Submodule ℂ (StandardMaximalCompactAdelic K (∑ i, m i) → ℂ), FiniteDimensional ℂ T → ∃ U : Submodule ℂ (GK K _ → ℂ),
      FiniteDimensional ℂ U ∧ ∀ f ∈ globalInducedModule π, (∀ a, (fun κ : StandardMaximalCompactAdelic K _ => f (a * κ.1)) ∈ T) → f ∈ U := fun T hT =>
    let ⟨U, hU, hfU⟩ := IsobaricSumTheory.inducedModule_admissible K r m π h T hT
    ⟨U, hU, fun f hf ha => hfU f (((ind0 K r m h π).1 f).1 hf) ha⟩
  have hM : IsAdelicLieCompactSubmodule (globalInducedModule π) := indSt K r m h π
  set S : Finset (Pl K) := (Filter.eventually_cofinite.1 hgood).toFinset with hSdef
  have hSg : ∀ v, v ∉ S → GenBy (localInducedModule π h v) {F | F ∈ localInducedModule π h v ∧ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v _, rt k F = F} :=
    fun v hv => by simpa [hSdef] using hv
  choose hspF Sv hSvf hSvg using hloc
  choose! FlF hFlF cF hcF using fun v => fin_data v (Sv v) (hSvf v) fun y hy => AutomorphicComparison.smooth_of_mem_parabolicInducedSpace y ((hSvg v).1 hy)
  obtain ⟨hR, hC⟩ := hinf
  choose PR hPR using hR
  choose PC hPC using hC
  choose! UR hURP hUR hURk FlR hFlR cR hcR using fun w => inf_data (PR w) (hPR w).2.1
  choose! UC hUCP hUC hUCk FlC hFlC cC hcC using fun w => inf_data (PC w) (hPC w).2.1
  set 𝔞 := placeRelations S FlR cR FlC cC FlF cF with h𝔞
  have eb : ∀ v ∈ S, 𝔞 (.inr v) = aRel (SymplecticTransfer.IntegralGLSubgroup v (Fin _)) (finitePlaceEmbeddingGL v) (FlF v) (cF v) := fun v hv => ite_eq_left hv
  have eg : ∀ v ∉ S, 𝔞 (.inr v) = aRel (SymplecticTransfer.IntegralGLSubgroup v (Fin _)) (finitePlaceEmbeddingGL v) {1} fun _ _ => 1 := fun v hv => ite_eq_right hv
  have h1 : ∀ v : Pl K, ∀ p ∈ ({1} : Finset (GLv (Fin (∑ i, m i)) v)), p ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin _) := fun v p hp => by
    rw [Finset.mem_singleton.1 hp]; exact Subgroup.one_mem _
  have hfa : Facts (globalInducedModule π) 𝔞 S := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ((w | w) | v)
      · exact aRel_supp (hFlR w)
      · exact aRel_supp (hFlC w)
      · by_cases hv : v ∈ S
        · rw [eb v hv]; exact aRel_supp (hFlF v)
        · rw [eg v hv]; exact aRel_supp (h1 v)
    · rintro ((w | w) | v) V hV hVM e heM hcomm hTy
      · exact facts_inf ((hP K).1.1 w) (fun φ hφ X g => ((((hF K _).2.2.1 φ hφ).2.2.2.2.2).1 w X).2 g)
          (fun V hV X φ hφ => (hV φ hφ).1.1 w X) (fun a => rfl) hI hM (hPR w).1 (hURP w) (hUR w) (hURk w)
          (hFlR w) (hcR w) (hPR w).2.2 V hV e heM hcomm hTy
      · exact facts_inf ((hP K).1.2 w) (fun φ hφ X g => (((((hF K _).2.2.1 φ hφ).2.2.2.2.2).2 w).1 X).2 g)
          (fun V hV X φ hφ => ((hV φ hφ).1.2 w).1 X) (fun a => rfl) hI hM (hPC w).1 (hUCP w) (hUC w) (hUCk w)
          (hFlC w) (hcC w) (hPC w).2.2 V hV e heM hcomm hTy
      · by_cases hv : v ∈ S
        · rw [eb v hv] at hTy
          exact gen_fin hP v hMrt (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) (hSvg v) (subset_span_compact_translates _ _)
            (Submodule.span_le.2 (by rintro _ ⟨k, hk, y, hy, rfl⟩; exact AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _ k y ((hSvg v).1 hy)))
            (rt_mem_trS _ _) (hFlF v) (hcF v) (hspF v) V hV e hcomm hTy
        · rw [eg v hv] at hTy
          exact gen_fin hP v hMrt (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) (hSg v hv) subset_rfl (fun y hy => hy.1)
            (fun k hk y hy => by rw [hy.2 k hk]; exact hy) (h1 v)
            (fun k hk y hy => by
              rw [Finset.sum_singleton, one_smul, hy.2 k hk]; funext g; simp [SymplecticTransfer.rt])
            (hspF v) V hV e hcomm hTy
    · rintro ((w | w) | v) hu
      · exact ⟨(FlR w).image (jR w), fun p hp => let ⟨q, hq, e⟩ := Finset.mem_image.1 hp; ⟨q, hFlR w q hq, e⟩,
          fun k p => cR w (pRe w k) (pRe w p),
          fun f hf => relation_of_mem_localTypeFunctions _ (jR w) (pRe w) (fun g => ((hP K).1.1 w).sec _ g) _ _ hf⟩
      · exact ⟨(FlC w).image (jC w), fun p hp => let ⟨q, hq, e⟩ := Finset.mem_image.1 hp; ⟨q, hFlC w q hq, e⟩,
          fun k p => cC w (complexPlaceProjection w k) (complexPlaceProjection w p),
          fun f hf => relation_of_mem_localTypeFunctions _ (jC w) (complexPlaceProjection w) (fun g => ((hP K).1.2 w).sec _ g) _ _ hf⟩
      · have hv : v ∈ S := by
          rcases hu with hu | ⟨v', hv', e⟩
          · exact absurd hu (by simp)
          · rwa [Sum.inr.inj e]
        refine ⟨(FlF v).image (finitePlaceEmbeddingGL v), fun p hp => let ⟨q, hq, e⟩ := Finset.mem_image.1 hp; ⟨q, hFlF v q hq, e⟩,
          fun k p => cF v (finitePlaceProjection v k) (finitePlaceProjection v p), fun f hf => ?_⟩
        rw [eb v hv] at hf
        exact relation_of_mem_localTypeFunctions _ (finitePlaceEmbeddingGL v) (finitePlaceProjection v) (fun g => ((hP K).2 v).sec _ g) _ _ hf
    · intro v hv f hf
      rw [eg v hv] at hf
      exact invariant_of_mem_localTypeFunctions _ (finitePlaceEmbeddingGL v) _ (fun _ => rfl) hf
    · intro v hv f hinv
      rw [eg v hv]
      exact mem_localTypeFunctions_of_invariant _ (finitePlaceEmbeddingGL v) _ (fun _ => rfl) hinv
  refine ⟨_, inf_le_left, w_fd hP hfa (fun φ h => (hI φ h).1) hAdm, fun V hV hVM hWV => le_antisymm hVM fun f hf => ?_⟩
  exact gen_of_step (globalInducedModule π : Set (GK K _ → ℂ)) (V : Set _) (fun u => LocalTypeFunctions (𝔞 u) (PlaceCompactSubgroup u))
    (fin_of hfa fun φ h => (hI φ h).1) (fun f hf hall => hWV ⟨hf, (Submodule.mem_iInf _).2 hall⟩)
    (step_of grp hF hP proj hfa hI hV hVM) f hf

end SectionsAndComplements.Close.Gs.Con
