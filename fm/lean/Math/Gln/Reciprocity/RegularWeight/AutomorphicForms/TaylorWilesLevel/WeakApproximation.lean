import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.RingComparison
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.AlgebraicLatticeFiltration
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.VanishingDegree
import Gln.Functoriality.SmallRank.PadicGroups.CharacterTraces.IwahoriTestFunctions
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.LocalOperators
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.DimensionShiftingFiltration
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.OperatorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.OrbitDecomposition
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.ParametricShiftingStatements
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL localToAdelicGL)
open NormFunctor (LvJ levelArithmeticSubgroup)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TaylorWilesWeakApproximation
open TaylorWilesPlaceProjection
theorem s_sub {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {S : Finset (Pl L)} {w : Fin q → Pl L} {v : Pl L}
    (hv : v ∈ S) : v ∈ addTaylorWilesPlaces S w := by
  simp only [addTaylorWilesPlaces, Finset.mem_union]
  tauto
theorem weakApproximationDense_holds : WeakApproximationDense := by
  intro L _ _ m l _ J iw q M S w m₀ e he hov hJov hJS g
  obtain ⟨e₂, h21, -, -, h24⟩ := UnitaryCusps.UnitarySymmetricSpace₂.partGL L m (addTaylorWilesPlaces S w)
  obtain ⟨e₃, h31, -, -, -⟩ := UnitaryCusps.UnitarySymmetricSpace₂.partGL L m (plQ w \ S)
  let Jx : ∀ v : Pl L, Subgroup (GL (Fin m) (Fv L v)) := fun v =>
    if v ∈ S ∧ v ∉ UnitaryTraceFormula.ovP L l then UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v) else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m 1
  have hJx : ∀ v ∈ S, Jx v ≤ J v := by
    intro v hv
    by_cases ho : v ∈ UnitaryTraceFormula.ovP L l
    · have e1 : Jx v = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m 1 := by simp only [Jx, ho, not_true_eq_false, and_false, if_false]
      rw [e1, hJov v ho]
      unfold iwahoriOrHyperspecialLevel₂
      split_ifs
      · exact UnitaryTraceFormula.IndicatorTracePositivity.Km_one_le_iwahori UnitaryTraceFormula.os0
      · exact UnitaryTraceFormula.LocalOperatorTraces.principalCongruenceSubgroup_le_maximalCompact₃ UnitaryTraceFormula.os0 v m 1
    · have e1 : Jx v = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v) := by simp only [Jx, hv, ho, not_false_eq_true, and_self, if_true]
      rw [e1, hJS v hv ho]
  have hL := GeneralLinearProductLevel.isLevel_prodGL_localLevel (n := m) (addTaylorWilesPlaces S w) (J := Jx) (fun v _ =>
    ⟨by simp only [Jx]; split_ifs <;> exact UnitaryTraceFormula.LocalOperatorTraces.isOpen_principalCongruenceSubgroup₄ UnitaryTraceFormula.os0 v m _,
     by simp only [Jx]; split_ifs <;> exact UnitaryTraceFormula.LocalOperatorTraces.principalCongruenceSubgroup_le_maximalCompact₃ UnitaryTraceFormula.os0 v m _⟩)
  obtain ⟨γ, hγ⟩ := h24 _ hL (e₃ g)
  have hc : ∀ v ∈ addTaylorWilesPlaces S w, localComponentGL v (rationalToAdelicGL₅ L m γ) * localComponentGL v (e₃ g) ∈ Jx v := by
    intro v hv
    have := (LocalComponentSupport.mem_prod.1 hγ) v
    rw [h21, if_pos hv, map_mul] at this
    simpa [GeneralLinearProductLevel.levelHyperspecialOutside, hv] using this
  have hγS : γ ∈ arithmeticGroupOfLevel m S J := by
    simp only [arithmeticGroupOfLevel, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.coe_comp, Function.comp_apply]
    intro v hv
    have h1 := hc v (s_sub hv)
    rw [h31, if_neg (fun h => (Finset.mem_sdiff.1 h).2 hv), mul_one] at h1
    exact hJx v hv h1
  refine ⟨⟨γ, hγS⟩, ?_⟩
  show e (rationalToAdelicGL₅ L m γ * g) ∈ ArithmeticGroupCohomology.prodGL _
  rw [LocalComponentSupport.mem_prod]
  intro v
  rw [he]
  by_cases hq : v ∈ plQ w
  · rw [if_pos hq]
    by_cases hs : v ∈ S
    · rw [if_pos hs]
      exact Subgroup.mem_top _
    · rw [if_neg hs]
      have h1 := hc v (LocalComponentSupport.mem_addTaylorWilesPlaces_of_mem hq)
      rw [h31, if_pos (Finset.mem_sdiff.2 ⟨hq, hs⟩)] at h1
      have h1' : localComponentGL v (rationalToAdelicGL₅ L m γ * g) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m 1 := by
        rw [map_mul]
        simpa [Jx, hs] using h1
      split_ifs
      · exact IntegralDuality.TaylorWilesLevelVanishing.mem_iwahoriPowerSubgroup_of_mem_Km_one M h1'
      · exact UnitaryTraceFormula.LocalOperatorTraces.principalCongruenceSubgroup_le_maximalCompact₃ UnitaryTraceFormula.os0 v m 1 h1'
  · rw [if_neg hq]
    exact one_mem _
end TaylorWilesWeakApproximation
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL localToAdelicGL)
open NormFunctor (LvJ levelArithmeticSubgroup)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace CongruenceStabiliserMembership
open TaylorWilesPlaceProjection
variable {L : Fld} [NumberField L] [IsCMField L] {m : ℕ}
theorem mem_congG {P : Finset (Pl L)} {Jf : ∀ v : Pl L, Subgroup (GL (Fin m) (Fv L v))} {n : GLq L m} :
    n ∈ arithmeticGroupOfLevel m P Jf ↔ ∀ v ∈ P, localComponentGL v (rationalToAdelicGL₅ L m n) ∈ Jf v := by
  simp [arithmeticGroupOfLevel, Subgroup.mem_iInf]
theorem mem_stab {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {e : 𝒢 →* 𝒢} {K : Subgroup 𝒢} {γ : Γ} :
    γ ∈ componentConjugateStabiliser ι e K 1 ↔ e (ι γ) ∈ K := by
  simp [componentConjugateStabiliser]
theorem kone_integralGL (v : Pl L) (M : ℕ) : NormFunctor.IwahoriPowerSubgroup (v := v) m M ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin m) := fun g hg =>
  TameTaylorWilesSystems.S1.maximalCompact_le_integralGL (NormFunctor.FixedSubmoduleDiagonalResidue.iwahori_le_maximalCompact₂ (NormFunctor.FixedSubmoduleDiagonalResidue.iwahoriPowerSubgroup_le_iwahori hg))
theorem mem_plQ_of_mem_addQ {q : ℕ} {S : Finset (Pl L)} {w : Fin q → Pl L} {v : Pl L} (hv : v ∈ addTaylorWilesPlaces S w) (hs : v ∉ S) :
    v ∈ plQ w := by
  simp only [TaylorWilesPlaceProjection.plQ, addTaylorWilesPlaces, Finset.mem_union] at hv ⊢
  tauto
theorem component_mem_integralGL {l : ℕ} [Fact l.Prime] {q M : ℕ} {S : Finset (Pl L)} {w : Fin q → Pl L} {e : GLa L m →* GLa L m}
    (he : IsPr (plQ w) e) {g : GLa L m} (hg : e g ∈ (levelTaylorWiles l m q M S w).K) {v : Pl L} (hq : v ∈ plQ w) (hs : v ∉ S) :
    localComponentGL v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin m) := by
  have := (LocalComponentSupport.mem_prod.1 hg) v
  rw [he, if_pos hq, if_neg hs] at this
  split_ifs at this
  · exact kone_integralGL v M this
  · exact this
end CongruenceStabiliserMembership
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL localToAdelicGL)
open NormFunctor (LvJ levelArithmeticSubgroup)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace StabiliserSubgroupEquiv
open TaylorWilesPlaceProjection CongruenceStabiliserMembership
theorem wRep_eq {S Γa Γb : Type} [CommRing S] [Group Γa] [Group Γb] {p k d : ℕ} {W₁ : Γa →* Matrix (Fin d) (Fin d) S}
    {W₂ : Γb →* Matrix (Fin d) (Fin d) S} {x : Γa} {y : Γb} (hxy : W₁ x = W₂ y) : wRep p k d W₁ x = wRep p k d W₂ y := by
  simp only [wRep, MonoidHom.coe_mk, OneHom.coe_mk, hxy]
def subEquiv {G : Type} [Group G] {A B : Subgroup G} (C : Subgroup A) (hB : ∀ y ∈ B, y ∈ A)
    (hC : ∀ y (hy : y ∈ B), (⟨y, hB y hy⟩ : A) ∈ C) : (B.subgroupOf A).subgroupOf C ≃* B where
  toFun x := ⟨x.1.1.1, x.2⟩
  invFun y := ⟨⟨⟨y.1, hB y.1 y.2⟩, hC y.1 y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
theorem subEquiv_val {G : Type} [Group G] {A B : Subgroup G} (C : Subgroup A) (hB : ∀ y ∈ B, y ∈ A)
    (hC : ∀ y (hy : y ∈ B), (⟨y, hB y hy⟩ : A) ∈ C) (x : (B.subgroupOf A).subgroupOf C) :
    ((subEquiv C hB hC x : B) : G) = ((x : C) : A) := rfl
theorem basePointStabiliser_holds : BasePointStabiliser := by
  intro L _ _ m l _ E J iw d b q M j W W₀ S w m₀ e A' h h' I he hov hJov hJS hm₀ hW hk
  have hJS' : ∀ v ∈ S, (if v ∈ UnitaryTraceFormula.ovP L l then iwahoriOrHyperspecialLevel₂ iw m v else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v)) = J v := by
    intro v hv
    by_cases ho : v ∈ UnitaryTraceFormula.ovP L l
    · rw [if_pos ho, hJov v ho]
    · rw [if_neg ho, hJS v hv ho]
  have hJQ : ∀ v ∉ S, (if v ∈ UnitaryTraceFormula.ovP L l then iwahoriOrHyperspecialLevel₂ iw m v else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v)) = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m 1 := by
    intro v hv
    rw [if_neg (fun ho => hv (hov ho)), hm₀ v hv]
  have hN0Γ : ∀ n ∈ arithmeticGroupOfLevel m (addTaylorWilesPlaces S w) (fun v => if v ∈ UnitaryTraceFormula.ovP L l then iwahoriOrHyperspecialLevel₂ iw m v else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v)),
      n ∈ arithmeticGroupOfLevel m S J := fun n hn => mem_congG.2 fun v hv => by
    rw [← hJS' v hv]
    exact mem_congG.1 hn v (TaylorWilesWeakApproximation.s_sub hv)
  have baseSubgroup_le : ∀ n ∈ arithmeticGroupOfLevel m (addTaylorWilesPlaces S w) (fun v => if v ∈ UnitaryTraceFormula.ovP L l then iwahoriOrHyperspecialLevel₂ iw m v else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v)),
      e (rationalToAdelicGL₅ L m n) ∈ (levelTaylorWiles l m q M S w).K := by
    intro n hn
    show _ ∈ ArithmeticGroupCohomology.prodGL _
    rw [LocalComponentSupport.mem_prod]
    intro v
    rw [he]
    by_cases hq : v ∈ plQ w
    · rw [if_pos hq]
      by_cases hs : v ∈ S
      · rw [if_pos hs]
        exact Subgroup.mem_top _
      · rw [if_neg hs]
        have h1 : localComponentGL v (rationalToAdelicGL₅ L m n) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m 1 := by
          rw [← hJQ v hs]
          exact mem_congG.1 hn v (LocalComponentSupport.mem_addTaylorWilesPlaces_of_mem hq)
        split_ifs
        · exact IntegralDuality.TaylorWilesLevelVanishing.mem_iwahoriPowerSubgroup_of_mem_Km_one M h1
        · exact UnitaryTraceFormula.LocalOperatorTraces.principalCongruenceSubgroup_le_maximalCompact₃ UnitaryTraceFormula.os0 v m 1 h1
    · rw [if_neg hq]
      exact one_mem _
  let ι := (rationalToAdelicGL₅ L m).comp (arithmeticGroupOfLevel m S J).subtype
  let Γ₁ := componentConjugateStabiliser ι e (levelTaylorWiles l m q M S w).K 1
  let N₀ := arithmeticGroupOfLevel m (addTaylorWilesPlaces S w) (fun v => if v ∈ UnitaryTraceFormula.ovP L l then iwahoriOrHyperspecialLevel₂ iw m v else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v))
  let N₁ : Subgroup Γ₁ := (N₀.subgroupOf (arithmeticGroupOfLevel m S J)).subgroupOf Γ₁
  have hNn : N₁.Normal := ⟨fun n hn g => by
    have hn' : ((n : arithmeticGroupOfLevel m S J) : GLq L m) ∈ N₀ := hn
    have hg : e (rationalToAdelicGL₅ L m ((g : arithmeticGroupOfLevel m S J) : GLq L m)) ∈ (levelTaylorWiles l m q M S w).K := mem_stab.1 g.2
    show (((g * n * g⁻¹ : Γ₁) : arithmeticGroupOfLevel m S J) : GLq L m) ∈ N₀
    refine mem_congG.2 fun v hv => ?_
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
    have hnv := mem_congG.1 hn' v hv
    by_cases hs : v ∈ S
    · have hgv : localComponentGL v (rationalToAdelicGL₅ L m ((g : arithmeticGroupOfLevel m S J) : GLq L m)) ∈ J v := mem_congG.1 (g : arithmeticGroupOfLevel m S J).2 v hs
      show _ ∈ (if v ∈ UnitaryTraceFormula.ovP L l then iwahoriOrHyperspecialLevel₂ iw m v else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v))
      change _ ∈ (if v ∈ UnitaryTraceFormula.ovP L l then iwahoriOrHyperspecialLevel₂ iw m v else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v)) at hnv
      rw [hJS' v hs] at hnv ⊢
      exact mul_mem (mul_mem hgv hnv) (inv_mem hgv)
    · show _ ∈ (if v ∈ UnitaryTraceFormula.ovP L l then iwahoriOrHyperspecialLevel₂ iw m v else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v))
      change _ ∈ (if v ∈ UnitaryTraceFormula.ovP L l then iwahoriOrHyperspecialLevel₂ iw m v else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v m (m₀ v)) at hnv
      rw [hJQ v hs] at hnv ⊢
      exact UnitaryTraceFormula.LocalRepresentationTraces.conj_mem_principalCongruenceSubgroup₂ UnitaryTraceFormula.os0 1 (component_mem_integralGL he hg (mem_plQ_of_mem_addQ hv hs) hs) hnv⟩
  have hC : ∀ y (hy : y ∈ N₀), (⟨y, hN0Γ y hy⟩ : arithmeticGroupOfLevel m S J) ∈ Γ₁ := fun y hy => mem_stab.2 (baseSubgroup_le y hy)
  let eN : N₁ ≃* N₀ := subEquiv Γ₁ hN0Γ hC
  have hρ : ∀ g : N₁, wRep l b d (W₀.comp (Subgroup.inclusion h')) (eN g) =
      wRep l b d ((latticeRepOverIntegers W).comp (Subgroup.inclusion h)) ((g : Γ₁) : arithmeticGroupOfLevel m S J) := by
    intro g
    refine wRep_eq ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
    exact hW _ _ _
  exact KillingIdealPowerDescent.kills_pow_succ_of_kills_subgroup A' _ _ _ _ N₁ hNn eN (fun g => rfl) (fun g => (hρ g).trans rfl) I j hk
end StabiliserSubgroupEquiv
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL localToAdelicGL)
open NormFunctor (LvJ levelArithmeticSubgroup)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace OrbitStabiliserAssembly
open TaylorWilesPlaceProjection SupportCongruenceAdditivity LocalComponentSupport
theorem dnS_of (hOrb : PlaceProjectionOrbitDecomposition) (hAp : WeakApproximationDense) (hSt : BasePointStabiliser) : DnS := by
  intro L _ _ m l _ E J iw d b q M j W W₀ S w ϖ u Pq φ τ m₀ a A' h h' I hov hcP hJov hJS hm₀ htw hW hsq hsg hk
  obtain ⟨e, he, hee, hcomm, -⟩ := UnitaryCusps.UnitarySymmetricSpace₂.partGL L m (plQ w)
  have key : ∀ t₀ ∈ I ^ (j + 1), ∀ y : TaylorWilesCongruenceCohomology a W h b j, (rename Sum.inl t₀ : HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S w)) • y = 0 := by
    intro t₀ ht₀ y
    obtain ⟨z, hz, h1, h2⟩ := zOf (Λ := Ol l) (K := (levelTaylorWiles l m q M S w).K) (K' := (hyperspecialAwayLevel l m (addTaylorWilesPlaces S w)).K) e a A'
      Sum.inl _ (fun x => supportedInKer_doubleCoset (Ol l) he (fun hx => x.1.2.1 (mem_addTaylorWilesPlaces_of_mem hx)) _ _) (fun x => hsq.1 x) (fun x => hsg x) t₀
    refine hOrb (Ol l) _ _ (arithmeticGroupOfLevel m S J) (GLa L m) _ ((rationalToAdelicGL₅ L m).comp (arithmeticGroupOfLevel m S J).subtype)
      (levelTaylorWiles l m q M S w).K (hyperspecialAwayLevel l m (addTaylorWilesPlaces S w)).K e a A' _ {1} (rename Sum.inl t₀) t₀ z j hee hcomm ?_ ?_ hz h1 h2
      ?_ ?_ ?_ y
    · intro k hk
      have hk' := LocalComponentSupport.mem_prod.1 hk
      show _ ∈ ArithmeticGroupCohomology.prodGL _
      rw [LocalComponentSupport.mem_prod]
      intro v
      rw [he]
      by_cases hv : v ∈ plQ w
      · rw [if_pos hv]
        exact hk' v
      · rw [if_neg hv]
        exact one_mem _
    · intro g
      rw [show g ∈ (hyperspecialAwayLevel l m (addTaylorWilesPlaces S w)).K ↔ _ from LocalComponentSupport.mem_prod,
        show (e g)⁻¹ * g ∈ (levelTaylorWiles l m q M S w).K ↔ _ from LocalComponentSupport.mem_prod]
      refine forall_congr' fun v => ?_
      rw [map_mul, map_inv, he]
      by_cases hq : v ∈ plQ w
      · rw [if_pos hq, inv_mul_cancel, if_pos (mem_addTaylorWilesPlaces_of_mem hq)]
        exact ⟨fun _ => one_mem _, fun _ => Subgroup.mem_top _⟩
      · rw [if_neg hq, inv_one, one_mul]
        by_cases hs : v ∈ S
        · rw [if_pos (TaylorWilesWeakApproximation.s_sub hs), if_pos hs]
        · have hna : v ∉ addTaylorWilesPlaces S w := fun h => hq (CongruenceStabiliserMembership.mem_plQ_of_mem_addQ h hs)
          have hnw : ¬ ∃ i, w i = v := fun ⟨i, hi⟩ =>
            hq (Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩))
          rw [if_neg hna, if_neg hs, if_neg hnw]
    · intro x hx
      rw [Set.mem_singleton_iff.1 hx, map_one]
    · intro g
      obtain ⟨γ, hγ⟩ := hAp L m l J iw q M S w m₀ e he hov hJov hJS g
      exact ⟨γ, 1, rfl, by simpa using hγ⟩
    · intro x hx
      obtain rfl : x = 1 := hx
      have hs := hSt L m l E J iw d b q M j W W₀ S w m₀ e A' h h' I he hov hJov hJS hm₀ hW hk t₀ ht₀
      exact hs
  intro t ht y
  rw [← Ideal.map_pow] at ht
  have hle : (I ^ (j + 1)).map (rename Sum.inl : HeckeRingGLAwayS l m (addTaylorWilesPlaces S w) →ₐ[Ol l] HeckeRingGLTaylorWiles l m q (addTaylorWilesPlaces S w)) ≤
      Module.annihilator _ (TaylorWilesCongruenceCohomology a W h b j) :=
    Ideal.map_le_iff_le_comap.2 fun t₀ ht₀ => Module.mem_annihilator.2 (key t₀ ht₀)
  exact Module.mem_annihilator.1 (hle ht) y
end OrbitStabiliserAssembly
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
theorem dnS_holds (hO : PlaceProjectionOrbitDecomposition) : DnS :=
  OrbitStabiliserAssembly.dnS_of hO TaylorWilesWeakApproximation.weakApproximationDense_holds StabiliserSubgroupEquiv.basePointStabiliser_holds
end WeightedShifting
end
end
