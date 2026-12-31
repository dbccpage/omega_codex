import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.DeepLevelOperators
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.UnipotentStrongApproximation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.NormValuationInequality
import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.TaylorWilesParahoric
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CoefficientAnnihilator
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.SiegelCosetCounts
section
open scoped NumberField Matrix
open NumberField Matrix MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa prodGL localComponentGL localToAdelicGL dbl)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ParahoricSphericalGenerators
open ResidueCardinalityCongruence SphericalDoubleCosetCongruence UnitarySatakeSum IwahoriLevelDuality
theorem notMem_of_notMem_addTaylorWilesPlaces {F : Fld} [NumberField F] [IsCMField F] {S₀ : Finset (Pl F)} {q : ℕ} {w : Fin q → Pl F} {u : Pl F}
    (h : u ∉ addTaylorWilesPlaces S₀ w) : u ∉ S₀ ∧ u ∉ Set.range w ∧ ∀ i, u ≠ cP (w i) := by
  simp only [addTaylorWilesPlaces, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists] at h
  exact ⟨h.1.1, fun ⟨i, hi⟩ => h.1.2 i hi, fun i hi => h.2 i hi.symm⟩
theorem notMem_addTaylorWilesPlaces {F : Fld} [NumberField F] [IsCMField F] {S₀ : Finset (Pl F)} {q : ℕ} {w : Fin q → Pl F} {u : Pl F}
    (h1 : u ∉ S₀) (h2 : u ∉ Set.range w) (h3 : ∀ i, u ≠ cP (w i)) : u ∉ addTaylorWilesPlaces S₀ w := by
  simp only [addTaylorWilesPlaces, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
  exact ⟨⟨h1, fun i hi => h2 ⟨i, hi⟩⟩, fun i hi => h3 i hi.symm⟩
theorem satake_parahoric_spherical_generator [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S₀ : Finset (Pl F)) (q M : ℕ)
    (w : Fin q → Pl F) (ϖ u : ∀ i, (Fv F (w i))ˣ) (J : AutomorphicCohomology.LocalLevelFamily F)
    (A : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).Act (HeckeRingUnitaryTaylorWiles p (2 * Rank.r) q Rank.r (addTaylorWilesPlaces S₀ w)))
    (B : (levelTaylorWiles p Rank.r q M S₀ w).Act (HeckeRingGLTaylorWiles p Rank.r q (addTaylorWilesPlaces S₀ w))) (pr : IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r)
    (hU : UnitaryLift.Unr F) (hS : ∀ v ∈ S₀, cP v ≠ v ∧ cP v ∈ S₀) (hovP : UnitaryTraceFormula.ovP F p ⊆ S₀)
    (hJ2 : ∀ v, v ∉ S₀ → v ∉ Set.range w → J v = SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)))
    (hA : IsHeckeActionUnitaryTaylorWiles p w ϖ u A) (hB : IsHeckeActionGLTaylorWiles ϖ u B) (hpr : IsSiegelProjection pr)
    (x : UnitaryTraceFormula.Ix (2 * Rank.r) (addTaylorWilesPlaces S₀ w)) : ∃ y : MonoidAlgebra (Ol p) (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)),
      A.op (X (Sum.inl x)) - MonoidAlgebra.mapDomain (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype y ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).ideal ∧
      B.op (satakeTaylorWiles p Rank.r q (addTaylorWilesPlaces S₀ w) w 0 (X (Sum.inl x))) - MonoidAlgebra.mapDomain pr y ∈
        (levelTaylorWiles p Rank.r q M S₀ w).ideal := by
  obtain ⟨⟨x0, hx0S', hx0c⟩, ⟨k, hk⟩⟩ := x
  obtain ⟨hx0S, hx0w, hyp513⟩ := notMem_of_notMem_addTaylorWilesPlaces hx0S'
  have hcS : cP x0 ∉ S₀ := fun h => hx0S (by have := (hS _ h).2; rwa [show cP (cP x0) = x0 from AutomorphyLiftingStatement.cPl_cPl x0] at this)
  have hcw : cP x0 ∉ Set.range w := fun ⟨i, hi⟩ => hyp513 i (by rw [hi]; exact (AutomorphyLiftingStatement.cPl_cPl x0).symm)
  have hccw : ∀ i, cP x0 ≠ cP (w i) := fun i h => hx0w ⟨i, by
    have e := congrArg cP h
    rwa [show cP (cP x0) = x0 from AutomorphyLiftingStatement.cPl_cPl x0, show cP (cP (w i)) = w i from AutomorphyLiftingStatement.cPl_cPl (w i), eq_comm] at e⟩
  have hcS' : cP x0 ∉ addTaylorWilesPlaces S₀ w := notMem_addTaylorWilesPlaces hcS hcw hccw
  obtain ⟨-, j, hj, hAx⟩ := hA.1 (⟨x0, hx0S', hx0c⟩, ⟨k, hk⟩)
  dsimp only at hAx
  obtain ⟨pB, hpB⟩ := exists_isSiegelLeviProjection (Fv F x0)
  obtain ⟨τ, hτK, hτd, -, hjK, hjP⟩ := ParahoricLocalEmbedding.locEmbQ F x0 j pr pB hU hx0c hj hpr hpB
  obtain ⟨o, h1, h2⟩ := locSat2 F x0 (Ol p) k pB hpB (by omega)
  let ιP : AutomorphicCohomology.parJ (Fv F x0) (2 * Rank.r) Rank.r →* IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
    { toFun := fun g => ⟨j g.1, (hjP g).fst⟩
      map_one' := Subtype.ext (map_one j)
      map_mul' := fun a b => Subtype.ext (map_mul j _ _) }
  have hjL : ∀ g ∈ SymplecticTransfer.IntegralGLSubgroup x0 (Fin (2 * Rank.r)), j g ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).K :=
    fun g hg => GluedUnitaryLevel.jK (Λ := Ol p) x0 j hj hjK (fun h => hJ2 _ h hcw) (le_of_eq (hJ2 x0 hx0S hx0w)) hx0c g
      (by rw [hJ2 x0 hx0S hx0w]; exact hg)
  refine ⟨MonoidAlgebra.mapDomain ιP o, ?_, ?_⟩
  · have e1 : MonoidAlgebra.mapDomain (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype (MonoidAlgebra.mapDomain ιP o) =
        MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) j
          (MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F x0) (2 * Rank.r) Rank.r).subtype o) := by
      show _ = MonoidAlgebra.mapDomain _ _
      rw [← mapDomain_comp_monoidHom_eq, ← mapDomain_comp_monoidHom_eq]; rfl
    have hm := mapDomain_mem_triv_ideal (R := Ol p) j _ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).K hjL h1
    rw [e1, ← sub_add_sub_cancel _ (MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) j
      (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x0 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk x0 (2 * Rank.r) k)))]
    refine add_mem hAx ?_
    rw [← map_sub]
    exact hm
  · have hx0p : x0 ∉ UnitaryTraceFormula.ovP F p := fun h => hx0S (hovP h)
    let B' := actionCompAlgHom B (rename Sum.inl : HeckeRingGLAwayS p Rank.r (addTaylorWilesPlaces S₀ w) →ₐ[Ol p] HeckeRingGLTaylorWiles p Rank.r q (addTaylorWilesPlaces S₀ w))
    have hB' : ∀ x : IxG Rank.r (addTaylorWilesPlaces S₀ w), B'.op (X x) - dbl (Ol p) (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin Rank.r))
        (if x.2.2 then UnitaryTraceFormula.tk x.1.1 Rank.r x.2.1 else (UnitaryTraceFormula.tk x.1.1 Rank.r x.2.1)⁻¹) ∈ (levelTaylorWiles p Rank.r q M S₀ w).ideal := by
      intro x
      show B.op (rename Sum.inl (X x)) - _ ∈ _
      rw [rename_X]
      exact hB.1 x
    have hKs : ∀ u, u ∉ addTaylorWilesPlaces S₀ w → ∀ z ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin Rank.r), localToAdelicGL u z ∈ (levelTaylorWiles p Rank.r q M S₀ w).K := by
      intro u hu z hz
      obtain ⟨h1, h2, h3⟩ := notMem_of_notMem_addTaylorWilesPlaces hu
      exact GluedUnitaryLevel.localEmbedding_mem_levelTaylorWiles u (by rw [GluedUnitaryLevel.taylorWilesLocalLevel_of_notMem u h1 h2]; exact hz)
    have hs := satSumG B' hB' hKs x0 hx0p hx0S' hx0c hcS' k hk
    have eS : satakeTaylorWiles p Rank.r q (addTaylorWilesPlaces S₀ w) w 0 (X (Sum.inl ((⟨x0, hx0S', hx0c⟩, ⟨k, hk⟩) : UnitaryTraceFormula.Ix (2 * Rank.r) (addTaylorWilesPlaces S₀ w)))) =
        rename Sum.inl (siegelSatake p Rank.r (addTaylorWilesPlaces S₀ w) 0 (X ((⟨x0, hx0S', hx0c⟩, ⟨k, hk⟩) : UnitaryTraceFormula.Ix (2 * Rank.r) (addTaylorWilesPlaces S₀ w)))) := by
      rw [satakeTaylorWiles, aeval_X, Sum.elim_inl]
    rw [eS]
    show B'.op _ - _ ∈ _
    have hcomm : ∀ a b, Commute (localToAdelicGL x0 a) (((localToAdelicGL (cP x0)).comp τ) b) := fun a b => loc_comm (Ne.symm hx0c) a _
    let Φ : GL (Fin Rank.r) (Fv F x0) × GL (Fin Rank.r) (Fv F x0) →* GLa F Rank.r :=
      MonoidHom.noncommCoprod (localToAdelicGL x0) ((localToAdelicGL (cP x0)).comp τ) hcomm
    have e3 : MonoidAlgebra.mapDomain pr (MonoidAlgebra.mapDomain ιP o) =
        MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) Φ (MonoidAlgebra.mapDomain pB o) := by
      show _ = MonoidAlgebra.mapDomain _ _
      rw [← mapDomain_comp_monoidHom_eq, ← mapDomain_comp_monoidHom_eq]
      exact congrArg (fun f => MonoidAlgebra.mapDomain (R := Ol p) f o) (congrArg DFunLike.coe (MonoidHom.ext fun g => (hjP g).snd))
    have hKw : ∀ z ∈ SymplecticTransfer.IntegralGLSubgroup x0 (Fin Rank.r), localToAdelicGL x0 z ∈ (levelTaylorWiles p Rank.r q M S₀ w).K := hKs x0 hx0S'
    have hKc : ∀ z ∈ SymplecticTransfer.IntegralGLSubgroup (cP x0) (Fin Rank.r), localToAdelicGL (cP x0) z ∈ (levelTaylorWiles p Rank.r q M S₀ w).K := hKs (cP x0) hcS'
    have hΦK : ∀ z ∈ (SymplecticTransfer.IntegralGLSubgroup x0 (Fin Rank.r)).prod (SymplecticTransfer.IntegralGLSubgroup x0 (Fin Rank.r)), Φ z ∈ (levelTaylorWiles p Rank.r q M S₀ w).K := fun z hz =>
      mul_mem (hKw _ (Subgroup.mem_prod.1 hz).1) (hKc _ (hτK _ (Subgroup.mem_prod.1 hz).2))
    have hm2 := mapDomain_mem_triv_ideal (R := Ol p) Φ _ (levelTaylorWiles p Rank.r q M S₀ w).K hΦK h2
    replace hm2 : MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) Φ _ ∈ (levelTaylorWiles p Rank.r q M S₀ w).ideal := hm2
    have cl : ∀ δ, MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) Φ (MonoidAlgebra.mapDomain (MonoidHom.inl _ _)
        (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x0 (Fin Rank.r)) δ)) = dbl (Ol p) (localToAdelicGL x0) (SymplecticTransfer.IntegralGLSubgroup x0 (Fin Rank.r)) δ := by
      intro δ
      show MonoidAlgebra.mapDomain _ _ = _
      rw [map_dbl, map_dbl]
      congr 1
      exact MonoidHom.ext fun x => by simp [Φ]
    have cr : ∀ δ, MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) Φ (MonoidAlgebra.mapDomain (MonoidHom.inr _ _)
        (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x0 (Fin Rank.r)) δ)) = MonoidAlgebra.mapDomain (localToAdelicGL (cP x0))
          (MonoidAlgebra.mapDomain τ (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x0 (Fin Rank.r)) δ)) := by
      intro δ
      show MonoidAlgebra.mapDomain _ _ = _
      rw [← mapDomain_comp_monoidHom_eq, ← mapDomain_comp_monoidHom_eq]
      exact congrArg (fun f => MonoidAlgebra.mapDomain (R := Ol p) f _)
        (congrArg DFunLike.coe (MonoidHom.ext fun x => by simp [Φ]))
    rw [map_sub, map_sum] at hm2
    simp only [heckeDoubleCosetTensor, map_smul, map_mul, cl, cr] at hm2
    have hd : ∀ i, i ≤ Rank.r → MonoidAlgebra.mapDomain (localToAdelicGL (cP x0)) (MonoidAlgebra.mapDomain τ
        (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x0 (Fin Rank.r)) (UnitaryTraceFormula.tk x0 Rank.r i))) -
        dbl (Ol p) (localToAdelicGL (cP x0)) (SymplecticTransfer.IntegralGLSubgroup (cP x0) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP x0) Rank.r i)⁻¹ ∈ (levelTaylorWiles p Rank.r q M S₀ w).ideal := by
      intro i hi
      have h3 := mapDomain_mem_triv_ideal (R := Ol p) (localToAdelicGL (cP x0)) _ (levelTaylorWiles p Rank.r q M S₀ w).K hKc (hτd (Ol p) i hi)
      replace h3 : MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) (localToAdelicGL (cP x0)) _ ∈ (levelTaylorWiles p Rank.r q M S₀ w).ideal := h3
      have e : dbl (Ol p) (localToAdelicGL (cP x0)) (SymplecticTransfer.IntegralGLSubgroup (cP x0) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP x0) Rank.r i)⁻¹ =
          MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) (localToAdelicGL (cP x0))
            (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (cP x0) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP x0) Rank.r i)⁻¹) := by
        show _ = MonoidAlgebra.mapDomain _ _
        rw [map_dbl, MonoidHom.comp_id]
      rw [map_sub] at h3
      rw [e]
      exact h3
    have hsd := UnitaryGeneratorCongruence.sum_cong (levelTaylorWiles p Rank.r q M S₀ w).ideal ((Finset.range (Rank.r + 1) ×ˢ Finset.range (Rank.r + 1)).filter
      (fun q => q.1 + q.2 = k)) (fun q => (Ideal.absNorm x0.asIdeal : Ol p) ^ (q.1 * (Rank.r - q.2)))
      (fun q => dbl (Ol p) (localToAdelicGL x0) (SymplecticTransfer.IntegralGLSubgroup x0 (Fin Rank.r)) (UnitaryTraceFormula.tk x0 Rank.r q.1))
      (fun q => MonoidAlgebra.mapDomain (localToAdelicGL (cP x0)) (MonoidAlgebra.mapDomain τ
        (dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x0 (Fin Rank.r)) (UnitaryTraceFormula.tk x0 Rank.r q.2))))
      (fun q => dbl (Ol p) (localToAdelicGL (cP x0)) (SymplecticTransfer.IntegralGLSubgroup (cP x0) (Fin Rank.r)) (UnitaryTraceFormula.tk (cP x0) Rank.r q.2)⁻¹)
      (fun q hq => hd q.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).2)))
    rw [e3]
    have := sub_mem (sub_mem hs hm2) hsd
    convert this using 1
    all_goals first | rfl | abel
end ParahoricSphericalGenerators
end WeightedShifting
end
end
section
open NumberField Matrix MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa localToAdelicGL dbl)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ParahoricOperatorGenerators
theorem monoidAlgebra_mapDomain_smul₂ {R M N : Type} [CommRing R] [Monoid M] [Monoid N] (f : M →* N) (c : R) (x : MonoidAlgebra R M) :
    MonoidAlgebra.mapDomain f (c • x) = c • MonoidAlgebra.mapDomain f x :=
  map_smul (MonoidAlgebra.mapDomainAlgHom R R f) c x
theorem normUnit_zpow_eq_absNorm_pow {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (w : Pl F) (hw : w ∉ UnitaryTraceFormula.ovP F p) (n : ℕ) (x : ℤ) :
    (((qu p w ^ ((n : ℤ) + 0 * x) : (Ol p)ˣ)) : Ol p) = ((Ideal.absNorm w.asIdeal : ℕ) : Ol p) ^ n := by
  rw [zero_mul, add_zero, zpow_natCast, Units.val_pow_eq_pow_val, ResidueCardinalityCongruence.residueCardUnit_coe_eq_absNorm w hw]
section gen
variable [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S₀ : Finset (Pl F)) (q M : ℕ)
  (w : Fin q → Pl F) (ϖ u : ∀ i, (Fv F (w i))ˣ) (Pq : Fin q → Ideal Zb) (φ τ₀ : Fin q → G) (J : AutomorphicCohomology.LocalLevelFamily F)
  (A : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).Act (HeckeRingUnitaryTaylorWiles p (2 * Rank.r) q Rank.r (addTaylorWilesPlaces S₀ w)))
  (B : (levelTaylorWiles p Rank.r q M S₀ w).Act (HeckeRingGLTaylorWiles p Rank.r q (addTaylorWilesPlaces S₀ w))) (pr : IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r)
theorem satakeTaylorWiles_diamond_sub_mem_ideal (hU : UnitaryLift.Unr F) (hS : ∀ v ∈ S₀, cP v ≠ v ∧ cP v ∈ S₀) (hT : IsTaylorWilesData S₀ M w ϖ u Pq φ τ₀) (hJ : IsParahoricTaylorWilesLevel S₀ M w J)
    (hA : IsHeckeActionUnitaryTaylorWiles p w ϖ u A) (hB : IsHeckeActionGLTaylorWiles ϖ u B) (hpr : IsSiegelProjection pr) (z : Fin q × Fin Rank.r) :
    ∃ y : MonoidAlgebra (Ol p) (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)),
      A.op (X (Sum.inr (Sum.inl z))) - MonoidAlgebra.mapDomain (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype y ∈
        (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).ideal ∧
      B.op (satakeTaylorWiles p Rank.r q (addTaylorWilesPlaces S₀ w) w 0 (X (Sum.inr (Sum.inl z)))) - MonoidAlgebra.mapDomain pr y ∈
        (levelTaylorWiles p Rank.r q M S₀ w).ideal := by
  obtain ⟨-, j, hj, hAx⟩ := hA.2.1 z
  obtain ⟨pB, τ, hpB, -, hgl⟩ := ParahoricSiegelLift.pre p S₀ q M w ϖ u Pq φ τ₀ J pr hU hS hT hJ hpr z.1 j hj
  obtain ⟨-, hd⟩ := locSatQ_holds F (w z.1) (Ol p) Rank.r M 0 (ReindexTransfer.kp (J (w z.1))) (pB.comp (ReindexTransfer.rho _)) (ϖ z.1)
    (ReindexTransfer.mem_transportedLevel_iff_parahoric _ (hJ.1 z.1)) (ReindexTransfer.leviProjection_comp_of_isSiegelLeviProjection pB hpB) (hT.auxiliaryLocalDatum₂ z.1).unif (Nat.zero_le _)
  obtain ⟨h, hh1, hh2⟩ := hd (u z.1) z.2 (hT.auxiliaryLocalDatum₂ z.1).unit
  refine hgl _ _ (MonoidAlgebra.single (ReindexTransfer.rho _ h) 1) (MonoidAlgebra.single (TameTaylorWilesSystems.diagonalPowerOnSet (u z.1) {z.2}, 1) 1) _ hAx ?_ ?_ ?_
  · rw [MonoidAlgebra.mapDomain_single]
    have e : ((AutomorphicCohomology.parJ (Fv F (w z.1)) (2 * Rank.r) Rank.r).subtype (ReindexTransfer.rho _ h)) =
        reFin.symm (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (TameTaylorWilesSystems.diagonalPowerOnSet (u z.1) {z.2}, 1)) := by
      rw [← hh1]; rfl
    rw [e, sub_self]; exact zero_mem _
  · rw [MonoidAlgebra.mapDomain_single]
    have e : pB (ReindexTransfer.rho _ h) = (TameTaylorWilesSystems.diagonalPowerOnSet (u z.1) {z.2}, 1) := hh2
    rw [e, sub_self]; exact zero_mem _
  · rw [MonoidAlgebra.mapDomain_single, ParahoricSiegelLift.splitLeviMap_apply]
    simp only [map_one, mul_one]
    rw [satakeTaylorWiles, aeval_X]
    simp only [Sum.elim_inr, Sum.elim_inl]
    exact hB.2.1 z
theorem satakeTaylorWiles_heckeU_sub_mem_ideal (hU : UnitaryLift.Unr F) (hS : ∀ v ∈ S₀, cP v ≠ v ∧ cP v ∈ S₀) (hovP : UnitaryTraceFormula.ovP F p ⊆ S₀)
    (hT : IsTaylorWilesData S₀ M w ϖ u Pq φ τ₀) (hJ : IsParahoricTaylorWilesLevel S₀ M w J)
    (hA : IsHeckeActionUnitaryTaylorWiles p w ϖ u A) (hB : IsHeckeActionGLTaylorWiles ϖ u B) (hpr : IsSiegelProjection pr) (z : Fin q × Fin Rank.r) :
    ∃ y : MonoidAlgebra (Ol p) (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)),
      A.op (X (Sum.inr (Sum.inr (Sum.inl z)))) - MonoidAlgebra.mapDomain (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype y ∈
        (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).ideal ∧
      B.op (satakeTaylorWiles p Rank.r q (addTaylorWilesPlaces S₀ w) w 0 (X (Sum.inr (Sum.inr (Sum.inl z))))) - MonoidAlgebra.mapDomain pr y ∈
        (levelTaylorWiles p Rank.r q M S₀ w).ideal := by
  obtain ⟨-, j, hj, hAx⟩ := hA.2.2.1 z
  obtain ⟨pB, τ, hpB, -, hgl⟩ := ParahoricSiegelLift.pre p S₀ q M w ϖ u Pq φ τ₀ J pr hU hS hT hJ hpr z.1 j hj
  have hwp : w z.1 ∉ UnitaryTraceFormula.ovP F p := fun h => (hT.off z.1).1 (hovP h)
  obtain ⟨⟨o₀, h1, h2⟩, -⟩ := locSatQ_holds F (w z.1) (Ol p) Rank.r M ((z.2 : ℕ) + 1) (ReindexTransfer.kp (J (w z.1)))
    (pB.comp (ReindexTransfer.rho _)) (ϖ z.1) (ReindexTransfer.mem_transportedLevel_iff_parahoric _ (hJ.1 z.1)) (ReindexTransfer.leviProjection_comp_of_isSiegelLeviProjection pB hpB) (hT.auxiliaryLocalDatum₂ z.1).unif
    (by have := z.2.2; omega)
  refine hgl _ _ (MonoidAlgebra.mapDomain (ReindexTransfer.rho _) o₀) _ _ hAx (ReindexTransfer.transfer _ _ _ _ h1)
    (by rw [← ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq]; exact h2) ?_
  rw [satakeTaylorWiles, aeval_X]
  simp only [Sum.elim_inr, Sum.elim_inl]
  rw [normUnit_zpow_eq_absNorm_pow _ hwp, ← MvPolynomial.algebraMap_eq, monoidAlgebra_mapDomain_smul₂, ParahoricSiegelLift.mapDomain_splitLeviMap_inl, ResidueCardinalityCongruence.map_dbl, MonoidHom.comp_id]
  exact ResidueCardinalityCongruence.act_smul B _ (hB.2.2.1 z)
theorem satakeTaylorWiles_heckeT_sub_mem_ideal (hU : UnitaryLift.Unr F) (hS : ∀ v ∈ S₀, cP v ≠ v ∧ cP v ∈ S₀) (hovP : UnitaryTraceFormula.ovP F p ⊆ S₀)
    (hT : IsTaylorWilesData S₀ M w ϖ u Pq φ τ₀) (hJ : IsParahoricTaylorWilesLevel S₀ M w J) (hQ2 : LocSatQ2)
    (hA : IsHeckeActionUnitaryTaylorWiles p w ϖ u A) (hB : IsHeckeActionGLTaylorWiles ϖ u B) (hpr : IsSiegelProjection pr) (z : Fin q × Fin (Rank.r + 1)) :
    ∃ y : MonoidAlgebra (Ol p) (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)),
      A.op (X (Sum.inr (Sum.inr (Sum.inr z)))) - MonoidAlgebra.mapDomain (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype y ∈
        (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).ideal ∧
      B.op (satakeTaylorWiles p Rank.r q (addTaylorWilesPlaces S₀ w) w 0 (X (Sum.inr (Sum.inr (Sum.inr z))))) - MonoidAlgebra.mapDomain pr y ∈
        (levelTaylorWiles p Rank.r q M S₀ w).ideal := by
  obtain ⟨-, j, hj, hAx⟩ := hA.2.2.2 z
  obtain ⟨pB, τ, hpB, hτi, hgl⟩ := ParahoricSiegelLift.pre p S₀ q M w ϖ u Pq φ τ₀ J pr hU hS hT hJ hpr z.1 j hj
  obtain ⟨hwS, hne, hcw⟩ := hT.off z.1
  have hcS : cP (w z.1) ∉ S₀ := fun h => hwS (by
    have := (hS _ h).2; rwa [show cP (cP (w z.1)) = w z.1 from AutomorphyLiftingStatement.cPl_cPl (w z.1)] at this)
  have hwp : w z.1 ∉ UnitaryTraceFormula.ovP F p := fun h => hwS (hovP h)
  have hk : (z.2 : ℕ) ≤ Rank.r := Nat.lt_succ_iff.1 z.2.2
  obtain ⟨o₀, h1, h2⟩ := hQ2 F (w z.1) (Ol p) Rank.r M z.2 (ReindexTransfer.kp (J (w z.1)))
    (pB.comp (ReindexTransfer.rho _)) (ReindexTransfer.mem_transportedLevel_iff_parahoric _ (hJ.1 z.1)) (ReindexTransfer.leviProjection_comp_of_isSiegelLeviProjection pB hpB) hk
  refine hgl _ _ (MonoidAlgebra.mapDomain (ReindexTransfer.rho _) o₀) _ _ hAx (ReindexTransfer.transfer _ _ _ _ h1)
    (by rw [← ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq]; exact h2) ?_
  rw [satakeTaylorWiles, aeval_X]
  simp only [Sum.elim_inr, Sum.elim_inl]
  rw [normUnit_zpow_eq_absNorm_pow _ hwp, ← MvPolynomial.algebraMap_eq, monoidAlgebra_mapDomain_smul₂, ParahoricSiegelLift.mapDomain_splitLeviMap_inr]
  have hKc : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup (cP (w z.1)) (Fin Rank.r), localToAdelicGL (cP (w z.1)) k ∈ (levelTaylorWiles p Rank.r q M S₀ w).K := fun k hk =>
    GluedUnitaryLevel.localEmbedding_mem_levelTaylorWiles _ (by rw [GluedUnitaryLevel.taylorWilesLocalLevel_of_notMem _ hcS hcw]; exact hk)
  have h3 := ResidueCardinalityCongruence.mapDomain_mem_triv_ideal (R := Ol p) (localToAdelicGL (cP (w z.1))) _ (levelTaylorWiles p Rank.r q M S₀ w).K hKc (hτi (Ol p) z.2 hk)
  replace h3 : MonoidAlgebra.mapDomainAlgHom (Ol p) (Ol p) (localToAdelicGL (cP (w z.1))) _ ∈ (levelTaylorWiles p Rank.r q M S₀ w).ideal := h3
  rw [map_sub] at h3
  have h4 := ResidueCardinalityCongruence.act_smul B ((Ideal.absNorm (w z.1).asIdeal : Ol p) ^ ((z.2 : ℕ) * Rank.r)) (hB.2.2.2 z)
  have h5 := Ideal.mul_mem_left _ (algebraMap (Ol p) (MonoidAlgebra (Ol p) (GLa F Rank.r))
    ((Ideal.absNorm (w z.1).asIdeal : Ol p) ^ ((z.2 : ℕ) * Rank.r))) h3
  have := sub_mem h4 h5
  convert this using 1
  show _ = _ - _ - _ * (MonoidAlgebra.mapDomain _ _ - MonoidAlgebra.mapDomain _ _)
  rw [ResidueCardinalityCongruence.map_dbl (localToAdelicGL (cP (w z.1))) (MonoidHom.id _), MonoidHom.comp_id]
  simp only [Algebra.smul_def]
  rw [mul_sub]
  abel
end gen
end ParahoricOperatorGenerators
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ParahoricSatakeSiegel
theorem satakeSiegelParahoric_of (hQ2 : LocSatQ2) : SatakeSiegelParahoric := by
  intro _ F _ _ p _ S₀ q M w ϖ u Pq φ τ J A B pr hU hS hovP hT hJ hA hB hpr
  refine ⟨KOneLeviProjection.map_siegel_level_eq_levelTaylorWiles p S₀ q M w ϖ u Pq φ τ J pr hS hT hJ hpr,
    CongruenceExtension.extend _ _ _ _ A B (satakeTaylorWiles p IwahoriModel.Rank.r q (addTaylorWilesPlaces S₀ w) w 0) ?_⟩
  rintro (x | z | z | z)
  · exact ParahoricSphericalGenerators.satake_parahoric_spherical_generator F p S₀ q M w ϖ u J A B pr hU hS hovP hJ.2 hA hB hpr x
  · exact ParahoricOperatorGenerators.satakeTaylorWiles_diamond_sub_mem_ideal F p S₀ q M w ϖ u Pq φ τ J A B pr hU hS hT hJ hA hB hpr z
  · exact ParahoricOperatorGenerators.satakeTaylorWiles_heckeU_sub_mem_ideal F p S₀ q M w ϖ u Pq φ τ J A B pr hU hS hovP hT hJ hA hB hpr z
  · exact ParahoricOperatorGenerators.satakeTaylorWiles_heckeT_sub_mem_ideal F p S₀ q M w ϖ u Pq φ τ J A B pr hU hS hovP hT hJ hQ2 hA hB hpr z
end ParahoricSatakeSiegel
theorem satakeSiegelParahoric_holds : SatakeSiegelParahoric := ParahoricSatakeSiegel.satakeSiegelParahoric_of locSatQ2_holds
end WeightedShifting
end
end
