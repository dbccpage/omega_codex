import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.TaylorWilesParahoric
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.DeepLevelOperators
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.LowAndHighDegrees
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.ConjugateIwahori
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.CosetSums.GroupRingQuotient
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.CosetSums.TranslatesAndDiamonds
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.SiegelCosetCounts
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace WeightedShifting.ParahoricOpen
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
def reindexedParahoric (v : Pl F) (M : ℕ) : Subgroup (GL (Fin (2 * Rank.r)) (Fv F v)) :=
  (ParahoricSubgroupBlocks.taylorWilesParahoric v Rank.r M).comap reFin.toMonoidHom
theorem mem_reindexedParahoric {v : Pl F} {M : ℕ} {g : GL (Fin (2 * Rank.r)) (Fv F v)} :
    g ∈ reindexedParahoric v M ↔ InParQ v Rank.r M (reFin g) := Iff.rfl
theorem reFin_val {A : Type} [CommRing A] (g : GL (Fin (2 * Rank.r)) A) (i j : Fin (Rank.r + Rank.r)) :
    (reFin g).val i j = g.val ((finCongr (two_mul Rank.r)).symm i) ((finCongr (two_mul Rank.r)).symm j) := by
  simp [reFin, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply]
theorem small_inParQ {v : Pl F} (M : ℕ) {g : GL (Fin (Rank.r + Rank.r)) (Fv F v)}
    (hg : ∀ i j, Valued.v ((g.val - 1) i j) < 1) : InParQ v Rank.r M g := by
  obtain ⟨U, hU, hUv⟩ := OnePlusSmallMatrixUnit.one_add_mem_iwahoriPowerSubgroup M (g.val - 1) hg
  have e : U = g := Units.ext (by rw [hUv]; abel)
  refine ⟨e ▸ ParahoricBlockLemmas.iwahoriPowerSubgroup_le₃ M hU, fun i j => ?_, ?_⟩
  · have h := hg (Fin.natAdd Rank.r i) (Fin.castAdd Rank.r j)
    rwa [Matrix.sub_apply, Matrix.one_apply_ne (ParahoricSubgroupBlocks.natAdd_ne_castAdd₄ i j), sub_zero] at h
  · obtain ⟨A, hA, hAv⟩ := OnePlusSmallMatrixUnit.one_add_mem_iwahoriPowerSubgroup M ((g.val - 1).submatrix (Fin.castAdd Rank.r) (Fin.castAdd Rank.r))
      fun i j => hg _ _
    refine ⟨A, hA, fun i j => ?_⟩
    rw [hAv]
    by_cases h : i = j
    · subst h; simp
    · have h' : Fin.castAdd Rank.r i ≠ Fin.castAdd Rank.r j := fun e => h (Fin.castAdd_inj.1 e)
      simp [Matrix.one_apply_ne h, Matrix.one_apply_ne h']
theorem isOpen_reindexedParahoric (v : Pl F) (M : ℕ) : IsOpen (reindexedParahoric v M : Set (GL (Fin (2 * Rank.r)) (Fv F v))) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (IwahoriPowerSubgroupOpenCompact.smallOpen.mem_nhds ?_) fun g hg => ?_)
  · intro i j; simp
  · show InParQ v Rank.r M (reFin g)
    refine small_inParQ M fun i j => ?_
    have h := (Valued.toNormedField.norm_lt_one_iff).1 (hg ((finCongr (two_mul Rank.r)).symm i) ((finCongr (two_mul Rank.r)).symm j))
    rw [Matrix.sub_apply, reFin_val]
    convert h using 2
    simp [Matrix.one_apply]
theorem reindexedParahoric_le_integralGL (v : Pl F) (M : ℕ) : reindexedParahoric v M ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)) := by
  intro g hg
  have hK := (mem_reindexedParahoric.1 hg).1
  obtain ⟨h1, h2⟩ := ParahoricBlockLemmas.valuation_entries_le_one_of_mem_integralGL hK
  refine ParahoricBlockLemmas.mem_integralGL_of_valuation_le_one (fun i j => ?_) fun i j => ?_
  · have := h1 (finCongr (two_mul Rank.r) i) (finCongr (two_mul Rank.r) j)
    rw [reFin_val] at this
    simpa using this
  · have := h2 (finCongr (two_mul Rank.r) i) (finCongr (two_mul Rank.r) j)
    rw [← map_inv, reFin_val] at this
    simpa using this
end WeightedShifting.ParahoricOpen
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open IwahoriModel (Rank)
open WeightedShifting.ParahoricOpen (reindexedParahoric)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace WeightedShifting.ParahoricLevelPlaces
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
def jU (M : ℕ) {q : ℕ} (w : Fin q → Pl F) (v : Pl F) : Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) v) :=
  if ∃ i, w i = v then reindexedParahoric v M else SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r))
def levelAwayFromPlace₂ (S : Finset (Pl F)) (M : ℕ) {q : ℕ} (w : Fin q → Pl F) (m : Pl F → ℕ) : AutomorphicCohomology.LocalLevelFamily F := fun v =>
  if v ∈ S then UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) (m v) else jU M w v
def levelUpdatedAtPlace (S : Finset (Pl F)) (M : ℕ) {q : ℕ} (w : Fin q → Pl F) (m : Pl F → ℕ) (w₀ : Pl F)
    (J₀ : Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀)) : AutomorphicCohomology.LocalLevelFamily F :=
  Function.update (fun v => if v = cP w₀ then SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)) else levelAwayFromPlace₂ S M w m v) w₀ J₀
variable {S : Finset (Pl F)} {M q : ℕ} {w : Fin q → Pl F} {m : Pl F → ℕ} {w₀ : Pl F}
  {J₀ : Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀)}
theorem levelUpdatedAtPlace_self : levelUpdatedAtPlace S M w m w₀ J₀ w₀ = J₀ := by simp [levelUpdatedAtPlace]
theorem levelUpdatedAtPlace_of_ne {v : Pl F} (h : v ≠ w₀) :
    levelUpdatedAtPlace S M w m w₀ J₀ v = if v = cP w₀ then SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)) else levelAwayFromPlace₂ S M w m v := by
  simp [levelUpdatedAtPlace, h]
theorem levelUpdatedAtPlace_conj (hc : cP w₀ ≠ w₀) : levelUpdatedAtPlace S M w m w₀ J₀ (cP w₀) = SymplecticTransfer.IntegralGLSubgroup (cP w₀) (Fin (2 * Rank.r)) := by
  rw [levelUpdatedAtPlace_of_ne hc, if_pos rfl]
theorem levelUpdatedAtPlace_of_ne_of_ne_conj {v : Pl F} (h : v ≠ w₀) (h' : v ≠ cP w₀) : levelUpdatedAtPlace S M w m w₀ J₀ v = levelAwayFromPlace₂ S M w m v := by
  rw [levelUpdatedAtPlace_of_ne h, if_neg h']
theorem levelUpdatedAtPlace_of_notMem (hw₀S : w₀ ∈ S) (hcS : cP w₀ ∈ S) {v : Pl F} (hv : v ∉ S) : levelUpdatedAtPlace S M w m w₀ J₀ v = jU M w v := by
  have h : v ≠ w₀ := fun e => hv (e ▸ hw₀S)
  have h' : v ≠ cP w₀ := fun e => hv (e ▸ hcS)
  rw [levelUpdatedAtPlace_of_ne_of_ne_conj h h']
  simp [levelAwayFromPlace₂, hv]
theorem jU_eq_integralGL_of_not_mem {v : Pl F} (hv : v ∉ addTaylorWilesPlaces S w) : jU M w v = SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)) := by
  have h1 : ¬ ∃ i, w i = v := fun ⟨i, hi⟩ => hv (by simp [addTaylorWilesPlaces, ← hi])
  simp [jU, h1]
theorem levelUpdatedAtPlace_of_notMem_addTaylorWilesPlaces (hw₀S : w₀ ∈ S) (hcS : cP w₀ ∈ S) {v : Pl F} (hv : v ∉ addTaylorWilesPlaces S w) :
    levelUpdatedAtPlace S M w m w₀ J₀ v = SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)) := by
  have hvS : v ∉ S := fun h => hv (by simp [addTaylorWilesPlaces, h])
  rw [levelUpdatedAtPlace_of_notMem hw₀S hcS hvS, jU_eq_integralGL_of_not_mem hv]
theorem unitaryLocalLevel_isOpen_and_le (v : Pl F) :
    IsOpen (jU M w v : Set (AutomorphicComparison.GLv (Fin (2 * Rank.r)) v)) ∧ jU M w v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)) := by
  unfold jU
  split_ifs
  · exact ⟨ParahoricOpen.isOpen_reindexedParahoric v M, ParahoricOpen.reindexedParahoric_le_integralGL v M⟩
  · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
theorem levelUpdatedAtPlace_isOpen_and_le (hJ₀o : IsOpen (J₀ : Set (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀)))
    (hJ₀ : J₀ ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * Rank.r) (m w₀)) (v : Pl F) :
    IsOpen (levelUpdatedAtPlace S M w m w₀ J₀ v : Set (AutomorphicComparison.GLv (Fin (2 * Rank.r)) v)) ∧
      levelUpdatedAtPlace S M w m w₀ J₀ v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)) := by
  by_cases h : v = w₀
  · subst h
    rw [levelUpdatedAtPlace_self]
    exact ⟨hJ₀o, hJ₀.trans (UnitaryTraceFormula.LocalRepresentationTraces.principalCongruenceSubgroup_le_maximalCompact₂ UnitaryTraceFormula.os0 _)⟩
  · rw [levelUpdatedAtPlace_of_ne h]
    split_ifs with h'
    · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
    · unfold levelAwayFromPlace₂
      split_ifs with h''
      · exact ⟨UnitaryTraceFormula.LocalRepresentationTraces.isOpen_principalCongruenceSubgroup₃ UnitaryTraceFormula.os0 _, UnitaryTraceFormula.LocalRepresentationTraces.principalCongruenceSubgroup_le_maximalCompact₂ UnitaryTraceFormula.os0 _⟩
      · exact unitaryLocalLevel_isOpen_and_le v
theorem conj_ne_and_mem_addTaylorWilesPlaces (hsp : ∀ v ∈ S, cP v ≠ v ∧ cP v ∈ S) (hw : ∀ i, cP (w i) ≠ w i) :
    ∀ v ∈ addTaylorWilesPlaces S w, cP v ≠ v ∧ cP v ∈ addTaylorWilesPlaces S w := by
  intro v hv
  simp only [addTaylorWilesPlaces, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv ⊢
  rcases hv with (hv | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact ⟨(hsp v hv).1, Or.inl (Or.inl (hsp v hv).2)⟩
  · exact ⟨hw i, Or.inr ⟨i, rfl⟩⟩
  · rw [InteriorLevelShape.cc]
    exact ⟨fun e => hw i e.symm, Or.inl (Or.inr ⟨i, rfl⟩)⟩
theorem subset_addTaylorWilesPlaces : S ⊆ addTaylorWilesPlaces S w := fun v hv => by simp [addTaylorWilesPlaces, hv]
end WeightedShifting.ParahoricLevelPlaces
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open IwahoriModel (Rank)
open WeightedShifting.ParahoricLevelPlaces (levelUpdatedAtPlace levelAwayFromPlace₂ jU)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace WeightedShifting.ParahoricLevel
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
variable {S : Finset (Pl F)} {M q : ℕ} {w : Fin q → Pl F} {m : Pl F → ℕ} {w₀ : Pl F}
  {J₀ : Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀)}
theorem isLev (hw₀S : w₀ ∈ S) (hcS : cP w₀ ∈ S) (hJ₀o : IsOpen (J₀ : Set (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀)))
    (hJ₀ : J₀ ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * Rank.r) (m w₀)) : ArithmeticGroupCohomology.IsLev (levelUpdatedAtPlace S M w m w₀ J₀) :=
  ⟨ParahoricLevelPlaces.levelUpdatedAtPlace_isOpen_and_le hJ₀o hJ₀, (addTaylorWilesPlaces S w).finite_toSet.subset fun v hv => by
    by_contra hS
    exact hv (ParahoricLevelPlaces.levelUpdatedAtPlace_of_notMem_addTaylorWilesPlaces hw₀S hcS hS)⟩
theorem shp {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : 0 < k) (hN : NeatInteriorStatements.DeepAtPLevelNeat) (hsp : ∀ v ∈ S, cP v ≠ v ∧ cP v ∈ S)
    (hw : ∀ i, cP (w i) ≠ w i) (hov : UnitaryTraceFormula.ovP F p ⊆ S) (hw₀ : w₀ ∈ UnitaryTraceFormula.ovP F p)
    (hdeep : ∀ v ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m v)
    (hJ₀o : IsOpen (J₀ : Set (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀))) (hJ₀ : J₀ ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * Rank.r) (m w₀)) :
    AutomorphicCohomology.LevelShape p S (addTaylorWilesPlaces S w) (levelUpdatedAtPlace S M w m w₀ J₀) := by
  have hw₀S : w₀ ∈ S := hov hw₀
  have hcS : cP w₀ ∈ S := (hsp w₀ hw₀S).2
  refine ⟨isLev hw₀S hcS hJ₀o hJ₀, fun v hv => ParahoricLevelPlaces.levelUpdatedAtPlace_of_notMem_addTaylorWilesPlaces hw₀S hcS hv, ParahoricLevelPlaces.conj_ne_and_mem_addTaylorWilesPlaces hsp hw,
    ParahoricLevelPlaces.subset_addTaylorWilesPlaces, fun v => ⟨fun h => ?_, fun h => (hsp v h).2⟩, hov, ?_⟩
  · have := (hsp _ h).2
    rwa [InteriorLevelShape.cc] at this
  · refine hN F p k _ m hk (fun v hv => (hsp v (hov hv)).1) hdeep fun v hv => ?_
    have hc : cP w₀ ≠ w₀ := (hsp w₀ hw₀S).1
    by_cases h : v = w₀
    · subst h
      left
      rw [ParahoricLevelPlaces.levelUpdatedAtPlace_self]
      exact hJ₀
    · by_cases h' : v = cP w₀
      · subst h'
        right
        rw [InteriorLevelShape.cc, ParahoricLevelPlaces.levelUpdatedAtPlace_self]
        exact hJ₀
      · left
        rw [ParahoricLevelPlaces.levelUpdatedAtPlace_of_ne_of_ne_conj h h']
        unfold levelAwayFromPlace₂
        rw [if_pos (show v ∈ S from hov hv)]
theorem isParahoricTaylorWilesLevel_levW (hw₀S : w₀ ∈ S) (hcS : cP w₀ ∈ S) (hwS : ∀ i, w i ∉ S) : IsParahoricTaylorWilesLevel S M w (levelUpdatedAtPlace S M w m w₀ J₀) := by
  refine ⟨fun i g => ?_, fun v hv hvw => ?_⟩
  · rw [ParahoricLevelPlaces.levelUpdatedAtPlace_of_notMem hw₀S hcS (hwS i)]
    unfold jU
    rw [if_pos ⟨i, rfl⟩]
    exact ParahoricOpen.mem_reindexedParahoric
  · rw [ParahoricLevelPlaces.levelUpdatedAtPlace_of_notMem hw₀S hcS hv]
    unfold jU
    rw [if_neg fun ⟨i, hi⟩ => hvw ⟨i, hi⟩]
end WeightedShifting.ParahoricLevel
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open IwahoriModel (Rank)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace WeightedShifting.TaylorWilesSatakeAction
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
theorem isGen_genericElementTaylorWiles {p : ℕ} [Fact p.Prime] {S' S₀ : Finset (Pl F)} {J : AutomorphicCohomology.LocalLevelFamily F} {q : ℕ} {w : Fin q → Pl F}
    {ϖ u : ∀ i, (Fv F (w i))ˣ} {a : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).Act (HeckeRingUnitaryTaylorWiles p (2 * Rank.r) q Rank.r S')} (ha : IsHeckeActionUnitaryTaylorWiles p w ϖ u a)
    {l : ℕ} (hl : l.Prime) (hs : MiddleDegreeVanishing.SplitsCompletelyIn F l) (hS : ∀ v ∈ S', (l : 𝓞 F) ∉ v.asIdeal) :
    AutomorphicCohomology.IsGen a l (genericElementTaylorWiles p S' q l) := by
  let g : HeckeRingUnitaryAwayS p (2 * Rank.r) S' →+* HeckeRingUnitaryTaylorWiles p (2 * Rank.r) q Rank.r S' :=
    (rename Sum.inl : HeckeRingUnitaryAwayS p (2 * Rank.r) S' →ₐ[Ol p] HeckeRingUnitaryTaylorWiles p (2 * Rank.r) q Rank.r S').toRingHom
  have hg : Function.Injective g := rename_injective _ Sum.inl_injective
  refine ⟨fun v i => g (tu p (2 * Rank.r) S' v i), ?_, fun v hv => ⟨by simp [g, tu], fun i h1 h2 => ?_⟩⟩
  · show g (gen p _ _ l) = _
    unfold gen
    have e := GenericElementRingMap.map_finprod_mem_inj g.toMonoidHom hg {v : Pl F | (l : 𝓞 F) ∈ v.asIdeal}
      (fun v => heckeResultantGenericElement (2 * Rank.r) l (tu p (2 * Rank.r) S' v))
    refine e.trans ?_
    exact finprod_congr fun v => finprod_congr fun _ => GenericElementRingMap.map_genN₃ g _ _ _
  · have hvS : v ∉ S' := fun h => hS v h hv
    have hc : cP v ≠ v := AutomorphicCohomology.splitC_ne F l hl hs v hv
    have e : tu p (2 * Rank.r) S' v i = X (⟨v, hvS, hc⟩, ⟨i, by omega⟩) := by
      unfold tu
      rw [if_neg (by omega), dif_pos ⟨hvS, hc, h2⟩]
    show AutomorphicCohomology.LocOp a v _ (rename Sum.inl (tu p (2 * Rank.r) S' v i))
    rw [e, rename_X]
    exact ha.1 (⟨v, hvS, hc⟩, ⟨i, by omega⟩)
theorem satakeTaylorWiles_genericElementTaylorWiles (p : ℕ) [Fact p.Prime] (S' : Finset (Pl F)) {q : ℕ} (w : Fin q → Pl F) (l : ℕ) :
    satakeTaylorWiles p Rank.r q S' w 0 (genericElementTaylorWiles p S' q l) = rename Sum.inl (siegelSatake p Rank.r S' 0 (gen p (2 * Rank.r) S' l)) := by
  have h : (satakeTaylorWiles p Rank.r q S' w 0).comp (rename Sum.inl) =
      (rename Sum.inl : HeckeRingGLAwayS p Rank.r S' →ₐ[Ol p] HeckeRingGLTaylorWiles p Rank.r q S').comp (siegelSatake p Rank.r S' 0) :=
    MvPolynomial.algHom_ext fun x => by simp [satakeTaylorWiles]
  exact congrArg (fun f : HeckeRingUnitaryAwayS p (2 * Rank.r) S' →ₐ[Ol p] HeckeRingGLTaylorWiles p Rank.r q S' => f (gen p (2 * Rank.r) S' l)) h
def actionViaSatakeTaylorWiles {p : ℕ} [Fact p.Prime] {n q M : ℕ} {S S' : Finset (Pl F)} {w : Fin q → Pl F}
    (a : (levelTaylorWiles p n q M S w).Act (HeckeRingGLTaylorWiles p n q S')) : (levelTaylorWiles p n q M S w).Act (HeckeRingUnitaryTaylorWiles p (2 * n) q n S') where
  op t := a.op (satakeTaylorWiles p n q S' w 0 t)
  mem t := a.mem _
  add s t := by rw [map_add]; exact a.add _ _
  mul s t := by rw [map_mul]; exact a.mul _ _
  alg s := by rw [AlgHom.commutes]; exact a.alg s
end WeightedShifting.TaylorWilesSatakeAction
end
end
section
open AdelicSymplecticBasics (Pl Fv)
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace LocalParahoricOperators
def opP {F : Type} [Field F] [NumberField F] (w : Pl F) (R : Type) [CommRing R] (m : ℕ)
    (K : Subgroup (GL (Fin (m + m)) (Fv F w))) (ϖ u : (Fv F w)ˣ) :
    Fin m ⊕ Fin m ⊕ Fin (m + 1) → MonoidAlgebra R (GL (Fin (m + m)) (Fv F w)) :=
  Sum.elim (fun s => MonoidAlgebra.single (AutomorphicCohomology.blockDiagonalGL m m (TameTaylorWilesSystems.diagonalPowerOnSet u {s}, 1)) 1)
    (Sum.elim (fun k => ArithmeticGroupCohomology.dbl R (MonoidHom.id _) K (AutomorphicCohomology.blockDiagonalGL m m (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m ((k : ℕ) + 1)), 1)))
      fun k => ArithmeticGroupCohomology.dbl R (MonoidHom.id _) K (AutomorphicCohomology.blockDiagonalGL m m (1, (UnitaryTraceFormula.tk w m k)⁻¹)))
def LocParQ : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (R : Type) [CommRing R] (m M : ℕ)
  (K : Subgroup (GL (Fin (m + m)) (Fv F w))) (ϖ u : (Fv F w)ˣ), (∀ g, g ∈ K ↔ InParQ w m M g) → NormFunctor.TaylorWilesLocalData₂ (v := w) M ϖ u →
  (∀ g : GL (Fin (m + m)) (Fv F w), (MulAction.orbit K (g : GL (Fin (m + m)) (Fv F w) ⧸ K)).Finite) ∧
  ∀ x y, opP w R m K ϖ u x ∈ (ArithmeticGroupCohomology.Level.triv R K).hecke ∧
    opP w R m K ϖ u x * opP w R m K ϖ u y - opP w R m K ϖ u y * opP w R m K ϖ u x ∈ (ArithmeticGroupCohomology.Level.triv R K).ideal
end LocalParahoricOperators
end WeightedShifting
end
end
section
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level dbl)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ParahoricRestriction
open LocalHeckeOperators LocalUnitaryEmbedding UnitaryDistantCommutation
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem unitaryLevel_res_eq_triv (p : ℕ) [Fact p.Prime] (S₀ : Finset (Pl E)) (J : AutomorphicCohomology.LocalLevelFamily E) (v : Pl E) (hv : v ∉ S₀) (hc : UnitaryLift.cP v ∉ S₀)
    (hcK : J (UnitaryLift.cP v) = LocalIntegralGLSubgroup (UnitaryLift.cP v)) (hle : J v ≤ LocalIntegralGLSubgroup v)
    (j : GL (Fin (2 * Rank.r)) (Fv E v) →* IwahoriModel.VH.UUa E) (hj : IwahoriModel.VH.IsLocalUnitaryEmbedding v j) :
    (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).res j = Level.triv (Ol p) (J v) := by
  refine level_eq _ _ (Subgroup.ext fun k => ?_) fun _ => rfl
  show j k ∈ IwahoriModel.VH.unitaryProductLevel₂ (fun u => if u ∈ S₀ then ⊤ else J u) ↔ _
  constructor
  · intro h
    have := mem_prodUnitary_iff.1 h v
    rw [hj.self] at this
    simpa [hv] using this
  · intro hk
    refine mem_prodUnitary_iff.2 fun u => ?_
    by_cases h1 : u = v
    · subst h1; rw [hj.self]; simpa [hv] using hk
    by_cases h2 : u = UnitaryLift.cP v
    · subst h2
      have := int_gen v (UnitaryLift.cP v) (AutomorphyLiftingStatement.cPl_cPl v) j hj k (hle hk)
      simpa [hc, hcK] using this
    · rw [hj.other k u h1 h2]; exact one_mem _
def zW (p : ℕ) [Fact p.Prime] {F : CharactersWithLocalConditions.Fld} [NumberField F] (w : Pl F) (Jw : Subgroup (GL (Fin (2 * Rank.r)) (Fv F w)))
    (ϖ u : (Fv F w)ˣ) : Fin Rank.r ⊕ Fin Rank.r ⊕ Fin (Rank.r + 1) → MonoidAlgebra (Ol p) (GL (Fin (2 * Rank.r)) (Fv F w)) :=
  Sum.elim (fun s => MonoidAlgebra.single (reFin.symm (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (TameTaylorWilesSystems.diagonalPowerOnSet u {s}, 1))) 1)
    (Sum.elim (fun k => dbl (Ol p) (MonoidHom.id _) Jw
        (reFin.symm (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS Rank.r ((k : ℕ) + 1)), 1))))
      fun k => dbl (Ol p) (MonoidHom.id _) Jw (reFin.symm (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (1, (UnitaryTraceFormula.tk w Rank.r k)⁻¹))))
end ParahoricRestriction
end WeightedShifting
end
end
section
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level dbl)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TaylorWilesLocalOperator
open LocalHeckeOperators ParahoricRestriction
variable [Rank]
theorem locW (hL : LocalParahoricOperators.LocParQ) (p : ℕ) [Fact p.Prime] {F : CharactersWithLocalConditions.Fld} [NumberField F] (w : Pl F) (M : ℕ)
    (Jw : Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))) (hJ : ∀ g, g ∈ Jw ↔ InParQ w Rank.r M (reFin g))
    (ϖ u : (Fv F w)ˣ) (htw : NormFunctor.TaylorWilesLocalData₂ (v := w) M ϖ u) (x y : Fin Rank.r ⊕ Fin Rank.r ⊕ Fin (Rank.r + 1)) :
    zW p w Jw ϖ u x ∈ (Level.triv (Ol p) Jw).hecke ∧
    zW p w Jw ϖ u x * zW p w Jw ϖ u y - zW p w Jw ϖ u y * zW p w Jw ϖ u x ∈ (Level.triv (Ol p) Jw).ideal := by
  set K := ParahoricSubgroupBlocks.taylorWilesParahoric w Rank.r M with hKd
  have hK : ∀ g, g ∈ K ↔ InParQ w Rank.r M g := fun g => Iff.rfl
  obtain ⟨fin, ops⟩ := hL F w (Ol p) Rank.r M K ϖ u hK htw
  let e : GL (Fin (Rank.r + Rank.r)) (Fv F w) →* GL (Fin (2 * Rank.r)) (Fv F w) := reFin.symm.toMonoidHom
  have he : ∀ g, e g = reFin.symm g := fun g => rfl
  have hK' : ∀ h, e h ∈ Jw ↔ h ∈ K := fun h => by rw [hJ, he, MulEquiv.apply_symm_apply, hK]
  have hs : ∀ k' ∈ Jw, ∃ k ∈ K, e k = k' := fun k' hk' =>
    ⟨reFin k', (hK' _).1 (by rw [he, MulEquiv.symm_apply_apply]; exact hk'), by rw [he, MulEquiv.symm_apply_apply]⟩
  set Lk := Level.triv (Ol p) Jw with hLk
  have hf : ∀ z ∈ Lk.K, ∃ k, e k ∈ Lk.K ∧ ∀ h, Commute (z * (e k)⁻¹) (e h) := fun z hz =>
    ⟨reFin z, by rw [he, MulEquiv.symm_apply_apply]; exact hz, fun h => by
      rw [he, MulEquiv.symm_apply_apply, mul_inv_cancel]; exact Commute.one_left _⟩
  have hres : Lk.res e = Level.triv (Ol p) K :=
    level_eq _ _ (Subgroup.ext fun k => hK' k) fun _ => rfl
  obtain ⟨g1, g2, -⟩ := ArithmeticGroupCohomology.locGlob (Ol p) _ _ Lk e hf
  rw [hres] at g1 g2
  have cong : ∀ x, zW p w Jw ϖ u x - MonoidAlgebra.mapDomain e (LocalParahoricOperators.opP w (Ol p) Rank.r K ϖ u x) ∈ Lk.ideal := by
    rintro (s | k | k)
    · show MonoidAlgebra.single _ 1 - MonoidAlgebra.mapDomain e (MonoidAlgebra.single _ 1) ∈ _
      rw [MonoidAlgebra.mapDomain_single, he, sub_self]; exact zero_mem _
    · have := neg_mem (DoubleCosetTransport.tr (R := Ol p) e K Jw hK' hs
        (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS Rank.r ((k : ℕ) + 1)), 1)) (fin _))
      rw [neg_sub] at this
      exact this
    · have := neg_mem (DoubleCosetTransport.tr (R := Ol p) e K Jw hK' hs (AutomorphicCohomology.blockDiagonalGL Rank.r Rank.r (1, (UnitaryTraceFormula.tk w Rank.r k)⁻¹)) (fin _))
      rw [neg_sub] at this
      exact this
  have mem : ∀ x, zW p w Jw ϖ u x ∈ Lk.hecke := fun x => by
    have := add_mem (g2 _ (ops x x).1) (ideal_hecke Lk (cong x))
    rwa [add_sub_cancel] at this
  refine ⟨mem x, ?_⟩
  have c := g1 _ (ops x y).2
  have c' : MonoidAlgebra.mapDomain e (LocalParahoricOperators.opP w (Ol p) Rank.r K ϖ u x) *
      MonoidAlgebra.mapDomain e (LocalParahoricOperators.opP w (Ol p) Rank.r K ϖ u y) -
      MonoidAlgebra.mapDomain e (LocalParahoricOperators.opP w (Ol p) Rank.r K ϖ u y) *
      MonoidAlgebra.mapDomain e (LocalParahoricOperators.opP w (Ol p) Rank.r K ϖ u x) ∈ Lk.ideal := by
    have := c
    simp only [← MonoidAlgebra.mapDomainRingHom_apply, map_sub, map_mul] at this ⊢
    exact this
  have m1 : MonoidAlgebra.mapDomain e (LocalParahoricOperators.opP w (Ol p) Rank.r K ϖ u x) ∈ Lk.hecke := g2 _ (ops x x).1
  have m2 : MonoidAlgebra.mapDomain e (LocalParahoricOperators.opP w (Ol p) Rank.r K ϖ u y) ∈ Lk.hecke := g2 _ (ops y y).1
  have e1 := neg_mem (cong x)
  have e2 := neg_mem (cong y)
  rw [neg_sub] at e1 e2
  exact comm_congr Lk m1 m2 c' e1 e2
end TaylorWilesLocalOperator
end WeightedShifting
end
end
section
open scoped Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level dbl)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SphericalParahoricLevel
open LocalHeckeOperators LocalUnitaryEmbedding UnitaryDistantCommutation ParahoricRestriction
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]
theorem sph_far {S₀ : Finset (Pl F)} {q : ℕ} {w : Fin q → Pl F} (hS : ∀ v ∈ S₀, cP v ∈ S₀) (v : Pl F)
    (hv : v ∉ addTaylorWilesPlaces S₀ w) : v ∉ S₀ ∧ cP v ∉ S₀ ∧ (∀ i, w i ≠ v) ∧ (∀ i, cP (w i) ≠ v) ∧ (∀ i, w i ≠ cP v) := by
  simp only [addTaylorWilesPlaces, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists] at hv
  refine ⟨hv.1.1, fun h => hv.1.1 (by simpa [cc] using hS _ h), hv.1.2, hv.2, fun i e => hv.2 i ?_⟩
  rw [e, cc]
theorem sph_lev {S₀ : Finset (Pl F)} {q M : ℕ} {w : Fin q → Pl F} {J : AutomorphicCohomology.LocalLevelFamily F} (hS : ∀ v ∈ S₀, cP v ∈ S₀)
    (hJ : IsParahoricTaylorWilesLevel S₀ M w J) (v : Pl F) (hv : v ∉ addTaylorWilesPlaces S₀ w) : J v = LocalIntegralGLSubgroup v ∧ J (cP v) = LocalIntegralGLSubgroup (cP v) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := sph_far hS v hv
  exact ⟨hJ.2 v h1 fun ⟨i, e⟩ => h3 i e, hJ.2 _ h2 fun ⟨i, e⟩ => h5 i e⟩
theorem w_lev {S₀ : Finset (Pl F)} {q M : ℕ} {w : Fin q → Pl F} {ϖ u : ∀ i, (Fv F (w i))ˣ} {Pq : Fin q → Ideal Zb}
    {φ τ : Fin q → G} {J : AutomorphicCohomology.LocalLevelFamily F} (hS : ∀ v ∈ S₀, cP v ∈ S₀) (ht : IsTaylorWilesData S₀ M w ϖ u Pq φ τ) (hJ : IsParahoricTaylorWilesLevel S₀ M w J)
    (i : Fin q) : cP (w i) ∉ S₀ ∧ J (cP (w i)) = LocalIntegralGLSubgroup (cP (w i)) := by
  have h : cP (w i) ∉ S₀ := fun h => (ht.off i).1 (by simpa [cc] using hS _ h)
  exact ⟨h, hJ.2 _ h (ht.off i).2.2⟩
end SphericalParahoricLevel
end WeightedShifting
end
end
section
open scoped Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level dbl)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UnitaryParahoricAction
open LocalHeckeOperators PlaceHeckeIdeal LocalUnitaryEmbedding UnitaryDistantCommutation LevelRestrictionPair ParahoricRestriction TaylorWilesLocalOperator SphericalParahoricLevel
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]
def idxQ {q : ℕ} : (Fin q × Fin Rank.r) ⊕ (Fin q × Fin Rank.r) ⊕ (Fin q × Fin (Rank.r + 1)) → Fin q :=
  Sum.elim (·.1) (Sum.elim (·.1) (·.1))
def localOperatorIndex {q : ℕ} : (Fin q × Fin Rank.r) ⊕ (Fin q × Fin Rank.r) ⊕ (Fin q × Fin (Rank.r + 1)) →
    Fin Rank.r ⊕ Fin Rank.r ⊕ Fin (Rank.r + 1) :=
  Sum.elim (fun z => Sum.inl z.2) (Sum.elim (fun z => Sum.inr (Sum.inl z.2)) fun z => Sum.inr (Sum.inr z.2))
theorem exists_isHeckeActionUnitaryTaylorWiles (hL : LocalParahoricOperators.LocParQ) (p : ℕ) [Fact p.Prime] (S₀ : Finset (Pl F)) (q M : ℕ) (w : Fin q → Pl F)
    (ϖ u : ∀ i, (Fv F (w i))ˣ) (Pq : Fin q → Ideal Zb) (φ τ : Fin q → G) (J : AutomorphicCohomology.LocalLevelFamily F) (hS : ∀ v ∈ S₀, cP v ∈ S₀)
    (ht : IsTaylorWilesData S₀ M w ϖ u Pq φ τ) (hJ : IsParahoricTaylorWilesLevel S₀ M w J) (hlev : ArithmeticGroupCohomology.IsLev J) :
    ∃ a : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).Act (HeckeRingUnitaryTaylorWiles p (2 * Rank.r) q Rank.r (addTaylorWilesPlaces S₀ w)), IsHeckeActionUnitaryTaylorWiles p w ϖ u a := by
  set L := AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J with hLd
  have ex : ∀ v : {v : Pl F // v ∉ addTaylorWilesPlaces S₀ w ∧ cP v ≠ v}, ∃ j, IwahoriModel.VH.IsLocalUnitaryEmbedding v.1 j := fun v =>
    (IwahoriModel.VC.localUnitaryEmbedding_exists F v.1 v.2.2).exists
  choose jj hjj using ex
  have exw : ∀ i : Fin q, ∃ j, IwahoriModel.VH.IsLocalUnitaryEmbedding (w i) j := fun i => (IwahoriModel.VC.localUnitaryEmbedding_exists F (w i) (ht.off i).2.1).exists
  choose jw hjw using exw
  have fcK : ∀ v, ∀ x ∈ L.K, ∃ k, jj v k ∈ L.K ∧ ∀ h, Commute (x * (jj v k)⁻¹) (jj v h) := fun v =>
    fac_u (fun u => if u ∈ S₀ then ⊤ else J u) v.1 (jj v) (hjj v)
  have fcW : ∀ i, ∀ x ∈ L.K, ∃ k, jw i k ∈ L.K ∧ ∀ h, Commute (x * (jw i k)⁻¹) (jw i h) := fun i =>
    fac_u (fun u => if u ∈ S₀ then ⊤ else J u) (w i) (jw i) (hjw i)
  have rsK : ∀ v : {v : Pl F // v ∉ addTaylorWilesPlaces S₀ w ∧ cP v ≠ v}, L.res (jj v) = Level.triv (Ol p) (LocalIntegralGLSubgroup v.1) := fun v => by
    have hl := sph_lev (M := M) hS hJ v.1 v.2.1
    have := unitaryLevel_res_eq_triv p S₀ J v.1 (sph_far hS v.1 v.2.1).1 (sph_far hS v.1 v.2.1).2.1 hl.2 hl.1.le (jj v) (hjj v)
    rwa [hl.1] at this
  have rsW : ∀ i, L.res (jw i) = Level.triv (Ol p) (J (w i)) := fun i =>
    unitaryLevel_res_eq_triv p S₀ J (w i) (ht.off i).1 (w_lev hS ht hJ i).1 (w_lev hS ht hJ i).2 (hlev.1 (w i)).2 (jw i) (hjw i)
  have gW : ∀ i, (∀ t ∈ (Level.triv (Ol p) (J (w i))).ideal, MonoidAlgebra.mapDomain (jw i) t ∈ L.ideal) ∧
      (∀ t ∈ (Level.triv (Ol p) (J (w i))).hecke, MonoidAlgebra.mapDomain (jw i) t ∈ L.hecke) := fun i => by
    obtain ⟨g1, g2, -⟩ := ArithmeticGroupCohomology.locGlob (Ol p) _ _ L (jw i) (fcW i)
    rw [rsW i] at g1 g2
    exact ⟨g1, g2⟩
  let zz : Fin q → Fin Rank.r ⊕ Fin Rank.r ⊕ Fin (Rank.r + 1) → MonoidAlgebra (Ol p) (IwahoriModel.VH.UUa F) := fun i k =>
    MonoidAlgebra.mapDomain (jw i) (zW p (w i) (J (w i)) (ϖ i) (u i) k)
  have lw : ∀ i a b, zz i a ∈ L.hecke ∧ zz i a * zz i b - zz i b * zz i a ∈ L.ideal := fun i a b => by
    obtain ⟨m1, c1⟩ := locW hL p (w i) M (J (w i)) (hJ.1 i) (ϖ i) (u i) (ht.auxiliaryLocalDatum₂ i) a b
    refine ⟨(gW i).2 _ m1, ?_⟩
    have := (gW i).1 _ c1
    simp only [zz, ← MonoidAlgebra.mapDomainRingHom_apply, map_sub, map_mul] at this ⊢
    exact this
  have lw2 : ∀ i i', i = i' → ∀ a b, zz i a * zz i' b - zz i' b * zz i a ∈ L.ideal := by
    rintro i _ rfl a b; exact (lw i a b).2
  have lw3 : ∀ i i', i ≠ i' → ∀ a b, zz i a * zz i' b = zz i' b * zz i a := fun i i' h a b =>
    mapDomain_mul_mapDomain_comm₂ _ _ (fun x y => comm_far (w i) (w i') (jw i) (jw i') (hjw i) (hjw i') (fun e => h (ht.inj e).symm)
      (fun e => (ht.off i).2.2 ⟨i', e⟩) x y) _ _
  have far := fun v : {v : Pl F // v ∉ addTaylorWilesPlaces S₀ w ∧ cP v ≠ v} => sph_far hS v.1 v.2.1
  have pl : ∀ (v : {v : Pl F // v ∉ addTaylorWilesPlaces S₀ w ∧ cP v ≠ v}) (δ δ' : GL (Fin (2 * Rank.r)) (Fv F v.1)),
      (∀ i j, i ≠ j → δ.val i j = 0) → (∀ i j, i ≠ j → δ'.val i j = 0) → _ := fun v δ δ' hd hd' =>
    PlaceHeckeIdeal.place L v.1 (jj v) (fcK v) (rsK v) δ δ' hd hd'
  let o : UnitaryTraceFormula.Ix (2 * Rank.r) (addTaylorWilesPlaces S₀ w) ⊕ ((Fin q × Fin Rank.r) ⊕ (Fin q × Fin Rank.r) ⊕ (Fin q × Fin (Rank.r + 1))) →
      MonoidAlgebra (Ol p) (IwahoriModel.VH.UUa F) :=
    Sum.elim (fun x => dbl (Ol p) (jj x.1) (LocalIntegralGLSubgroup x.1.1) (UnitaryTraceFormula.tk x.1.1 (2 * Rank.r) x.2)) fun y => zz (idxQ y) (localOperatorIndex y)
  have mem : ∀ x, o x ∈ L.hecke := by
    rintro (x | y)
    · exact (pl x.1 (UnitaryTraceFormula.tk x.1.1 _ x.2) (UnitaryTraceFormula.tk x.1.1 _ x.2) (minusculeDiagonal_apply_of_ne _ _) (minusculeDiagonal_apply_of_ne _ _)).1
    · exact (lw _ (localOperatorIndex y) (localOperatorIndex y)).1
  have key : ∀ x y : UnitaryTraceFormula.Ix (2 * Rank.r) (addTaylorWilesPlaces S₀ w), y.1.1 = cP x.1.1 →
      o (Sum.inl x) * o (Sum.inl y) - o (Sum.inl y) * o (Sum.inl x) ∈ L.ideal := by
    rintro ⟨⟨v, hv⟩, i⟩ ⟨⟨v', hv'⟩, k⟩ h
    simp only at h
    subst h
    exact pairL p L v (jj ⟨v, hv⟩) (jj ⟨cP v, hv'⟩) (hjj ⟨v, hv⟩) (hjj ⟨cP v, hv'⟩) (fcK ⟨v, hv⟩) (rsK ⟨v, hv⟩)
      (UnitaryTraceFormula.tk v (2 * Rank.r) (i : ℕ)) (UnitaryTraceFormula.tk (cP v) (2 * Rank.r) (k : ℕ)) (minusculeDiagonal_apply_of_ne v (i : ℕ))
      (tk_inv_apply_eq_zero_of_ne (cP v) (k : ℕ)) (minusculeDiagonal_apply_of_ne (cP v) (k : ℕ))
  have sw : ∀ (x : UnitaryTraceFormula.Ix (2 * Rank.r) (addTaylorWilesPlaces S₀ w)) (i : Fin q) (b : Fin Rank.r ⊕ Fin Rank.r ⊕ Fin (Rank.r + 1)),
      o (Sum.inl x) * zz i b = zz i b * o (Sum.inl x) := fun x i b => by
    show dbl (Ol p) (jj x.1) _ _ * MonoidAlgebra.mapDomain (jw i) _ = MonoidAlgebra.mapDomain (jw i) _ * dbl (Ol p) (jj x.1) _ _
    rw [dbl_map _ _ _ (orb_fin x.1.1 _ (minusculeDiagonal_apply_of_ne _ _))]
    exact mapDomain_mul_mapDomain_comm₂ _ _ (fun a b => comm_far x.1.1 (w i) (jj x.1) (jw i) (hjj _) (hjw i) ((far x.1).2.2.1 i)
      ((far x.1).2.2.2.2 i) a b) _ _
  have comm : ∀ x y, o x * o y - o y * o x ∈ L.ideal := by
    rintro (x | y) (x' | y')
    · by_cases e : x.1 = x'.1
      · obtain ⟨v, i⟩ := x
        obtain ⟨v', i'⟩ := x'
        simp only at e
        subst e
        exact (pl v (UnitaryTraceFormula.tk v.1 _ i) (UnitaryTraceFormula.tk v.1 _ i') (minusculeDiagonal_apply_of_ne _ _) (minusculeDiagonal_apply_of_ne _ _)).2
      by_cases e2 : x'.1.1 = cP x.1.1
      · exact key x x' e2
      by_cases e3 : x.1.1 = cP x'.1.1
      · have := neg_mem (key x' x e3)
        rwa [neg_sub] at this
      · have e1 : x'.1.1 ≠ x.1.1 := fun h => e (Subtype.ext h.symm)
        show dbl (Ol p) (jj x.1) _ _ * dbl (Ol p) (jj x'.1) _ _ - dbl (Ol p) (jj x'.1) _ _ * dbl (Ol p) (jj x.1) _ _ ∈ _
        rw [dbl_map _ _ _ (orb_fin x.1.1 _ (minusculeDiagonal_apply_of_ne _ _)), dbl_map _ _ _ (orb_fin x'.1.1 _ (minusculeDiagonal_apply_of_ne _ _)),
          PlaceHeckeIdeal.mapDomain_mul_mapDomain_comm₂ _ _ (fun a b => comm_far x.1.1 x'.1.1 (jj x.1) (jj x'.1) (hjj _) (hjj _) e1 e2 a b), sub_self]
        exact zero_mem _
    · show o (Sum.inl x) * zz _ _ - zz _ _ * o (Sum.inl x) ∈ _
      rw [sw, sub_self]; exact zero_mem _
    · show zz _ _ * o (Sum.inl x') - o (Sum.inl x') * zz _ _ ∈ _
      rw [sw, sub_self]; exact zero_mem _
    · by_cases e : idxQ y = idxQ y'
      · exact lw2 _ _ e _ _
      · show zz _ _ * zz _ _ - zz _ _ * zz _ _ ∈ _
        rw [lw3 _ _ e, sub_self]; exact zero_mem _
  obtain ⟨a, -, ha⟩ := (ArithmeticGroupCohomology.actMk (Ol p) (IwahoriModel.VH.UUa F) _ L).1 o mem comm
  refine ⟨a, fun x => ⟨x.1.2.2, jj x.1, hjj x.1, ?_⟩, fun z => ⟨(ht.off z.1).2.1, jw z.1, hjw z.1, ?_⟩,
    fun z => ⟨(ht.off z.1).2.1, jw z.1, hjw z.1, ?_⟩, fun z => ⟨(ht.off z.1).2.1, jw z.1, hjw z.1, ?_⟩⟩
  · rw [ha (Sum.inl x)]
    show dbl (Ol p) (jj x.1) _ _ - _ ∈ _
    rw [dbl_map _ _ _ (orb_fin x.1.1 _ (minusculeDiagonal_apply_of_ne _ _)), sub_self]
    exact zero_mem _
  all_goals (rw [ha]; convert zero_mem L.ideal using 1; exact sub_eq_zero.2 rfl)
end UnitaryParahoricAction
end WeightedShifting
end
end
section
open AdelicSymplecticBasics (Pl Fv)
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace KOneOperators
def opK {F : Type} [Field F] [NumberField F] (w : Pl F) (R : Type) [CommRing R] (m M : ℕ) (ϖ u : (Fv F w)ˣ) :
    Fin m ⊕ Fin m → MonoidAlgebra R (GL (Fin m) (Fv F w)) :=
  Sum.elim (fun s => MonoidAlgebra.single (TameTaylorWilesSystems.diagonalPowerOnSet u {s}) 1)
    fun k => ArithmeticGroupCohomology.dbl R (MonoidHom.id _) (NormFunctor.IwahoriPowerSubgroup (v := w) m M) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m ((k : ℕ) + 1)))
def KOneOperatorsCommute : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (R : Type) [CommRing R] (m M : ℕ) (ϖ u : (Fv F w)ˣ),
  NormFunctor.TaylorWilesLocalData₂ (v := w) M ϖ u → ∀ x y, opK w R m M ϖ u x ∈ (ArithmeticGroupCohomology.Level.triv R (NormFunctor.IwahoriPowerSubgroup (v := w) m M)).hecke ∧
    opK w R m M ϖ u x * opK w R m M ϖ u y - opK w R m M ϖ u y * opK w R m M ϖ u x ∈
      (ArithmeticGroupCohomology.Level.triv R (NormFunctor.IwahoriPowerSubgroup (v := w) m M)).ideal
def ParOf : Prop := KOneOperatorsCommute → LocalParahoricOperators.LocParQ
end KOneOperators
end WeightedShifting
end
end
section
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace DiamondCommutation
open GroupRingQuotientModule QuotientModuleHeckeSum
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m : ℕ}
theorem diagonal_zpow_comm (x y : (Fv F w)ˣ) (a b : Fin m → ℤ) : TameTaylorWilesSystems.uniformiserDiagonal₂ x a * TameTaylorWilesSystems.uniformiserDiagonal₂ y b = TameTaylorWilesSystems.uniformiserDiagonal₂ y b * TameTaylorWilesSystems.uniformiserDiagonal₂ x a :=
  Units.ext (by simp [TameTaylorWilesSystems.uniformiserDiagonal₂, Matrix.diagonal_mul_diagonal, mul_comm])
def ind (m k : ℕ) : Fin m → ℤ := fun j => if j ∈ TameTaylorWilesSystems.firstS m k then 1 else 0
theorem ind_anti (k : ℕ) : Antitone (ind m k) := by
  intro i i' h
  simp only [ind, TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h1 : (i' : ℕ) < k
  · have : (i : ℕ) < k := lt_of_le_of_lt (Fin.le_def.1 h) h1
    simp [h1, this]
  · simp only [h1, if_false]; split_ifs <;> norm_num
end DiamondCommutation
end WeightedShifting
end
end
section
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace KOneHeckeCommutation
open GroupRingQuotientModule QuotientModuleHeckeSum DiamondCommutation
theorem kOneOperatorsCommute_holds : KOneOperators.KOneOperatorsCommute := by
  intro F _ _ w R _ m M ϖ u htw
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro x; rcases x with s | s <;> exact s.elim0
  let w1 : Fin 1 → Pl F := fun _ => w
  let ϖ1 : ∀ i, (Fv F (w1 i))ˣ := fun _ => ϖ
  let u1 : ∀ i, (Fv F (w1 i))ˣ := fun _ => u
  set K : Subgroup (GL (Fin m) (Fv F w)) := NormFunctor.IwahoriPowerSubgroup (v := w) m M with hKd
  let j : NormFunctor.GQ w1 m →* GL (Fin m) (Fv F w) := Pi.evalMonoidHom (fun _ : Fin 1 => GL (Fin m) (Fv F w)) 0
  set KH := NormFunctor.IwahoriPowerSubgroupPi w1 m M with hKH
  have hK : ∀ h, j h ∈ K ↔ h ∈ KH := fun h => by
    rw [hKH, NormFunctor.AntitoneHeckeRelation.pi_mem]
    exact ⟨fun hh i => by obtain rfl := Subsingleton.elim i 0; exact hh, fun hh => hh 0⟩
  have hs : ∀ k ∈ K, ∃ k' ∈ KH, j k' = k := fun k hk => ⟨fun _ => k, (hK _).1 hk, rfl⟩
  obtain ⟨h1, -, h3⟩ := NormFunctor.C.hExactM F 1 w1 m M ϖ1 u1 R (GroupRingLevelQuotient R K) (levelQuotientRep₂ K j) (fun _ => htw) hm
  have km : KH ∈ ({NormFunctor.MaximalCompactAtQ w1 m, NormFunctor.IwQ w1 m, NormFunctor.IwahoriPowerSubgroupPi w1 m M} : Set _) := NormFunctor.AntitoneHeckeRelation.iwahoriPowerSubgroupPi_mem_levels
  have fin : ∀ g, Finite (KH ⧸ TameTaylorWilesSystems.cap KH KH g) := fun g => (h1 _ km _ km g).1
  have fixK : ∀ g, ∀ x ∈ NormFunctor.fixedVectors₂ (levelQuotientRep₂ K j) KH, NormFunctor.hkG (levelQuotientRep₂ K j) KH KH g x ∈ NormFunctor.fixedVectors₂ (levelQuotientRep₂ K j) KH :=
    fun g => (h1 _ km _ km g).2
  have hx0 : (Submodule.Quotient.mk 1 : GroupRingLevelQuotient R K) ∈ NormFunctor.fixedVectors₂ (levelQuotientRep₂ K j) KH := by
    refine (Submodule.mem_iInf _).2 fun k => (Submodule.mem_iInf _).2 fun hk => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, rho_mk, mul_one,
      Submodule.Quotient.eq]
    have := ParahoricLeviProjection.single_sub_single_mem_ideal_of_inv_mul_mem (S := R) K (g := j k) (g' := 1) (by rw [inv_one, one_mul]; exact (hK k).2 hk)
    rw [← MonoidAlgebra.one_def] at this
    exact (Submodule.restrictScalars_mem R _ _).2 this
  let T : NormFunctor.GQ w1 m → MonoidAlgebra R (GL (Fin m) (Fv F w)) := fun g =>
    ∑ᶠ c : KH ⧸ TameTaylorWilesSystems.cap KH KH g, MonoidAlgebra.single (j ((c.out : KH) * g)) (1 : R)
  have hT : ∀ g y, NormFunctor.hkG (levelQuotientRep₂ K j) KH KH g (Submodule.Quotient.mk y) = Submodule.Quotient.mk (T g * y) :=
    fun g y => by haveI := fin g; exact heckeOperator_quotient_mk K KH j g y
  have Th : ∀ g, T g ∈ (Level.triv R K).hecke := fun g =>
    fix_mem K KH j hs (T g) (by have := fixK g _ hx0; rwa [hT, mul_one] at this)
  have Td : ∀ g, T g - dbl R (MonoidHom.id _) K (j g) ∈ (Level.triv R K).ideal := fun g => by
    haveI := fin g; exact finsum_single_sub_doubleCoset_mem_ideal K KH j hK hs g (IwahoriPowerSubgroupOpenCompact.orbFin M (j g))
  let D : Fin m → NormFunctor.GQ w1 m := fun s => NormFunctor.diamondElementPi u1 (0, s)
  have jD : ∀ s, j (D s) = TameTaylorWilesSystems.diagonalPowerOnSet u {s} := fun s => by
    show (Pi.mulSingle (0 : Fin 1) (NormFunctor.diagonalUnitAt (u1 0) s) : NormFunctor.GQ w1 m) 0 = _
    rw [Pi.mulSingle_eq_same]; rfl
  let P : Fin m → NormFunctor.GQ w1 m := fun k i => TameTaylorWilesSystems.uniformiserDiagonal₂ (ϖ1 i) (ind m ((k : ℕ) + 1))
  have jP : ∀ k, j (P k) = TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m ((k : ℕ) + 1)) := fun k => rfl
  have gext : ∀ a b : NormFunctor.GQ w1 m, a 0 = b 0 → a = b := fun a b h => funext fun i => by
    obtain rfl := Subsingleton.elim i 0; exact h
  have cDP : ∀ s k, D s * P k = P k * D s := fun s k => gext _ _ (by
    show j (D s) * j (P k) = j (P k) * j (D s)
    rw [jD, jP]; exact diagonal_zpow_comm _ _ _ _)
  have cDD : ∀ s s', D s * D s' = D s' * D s := fun s s' => gext _ _ (by
    show j (D s) * j (D s') = j (D s') * j (D s)
    rw [jD, jD]; exact diagonal_zpow_comm _ _ _ _)
  have hD : ∀ s y, levelQuotientRep₂ K j (D s) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (MonoidAlgebra.single (TameTaylorWilesSystems.diagonalPowerOnSet u {s}) (1 : R) * y) := fun s y => by rw [rho_mk, jD]
  let E : Fin m ⊕ Fin m → MonoidAlgebra R (GL (Fin m) (Fv F w)) :=
    Sum.elim (fun s => MonoidAlgebra.single (TameTaylorWilesSystems.diagonalPowerOnSet u {s}) 1) fun k => T (P k)
  let Op : Fin m ⊕ Fin m → Module.End R (GroupRingLevelQuotient R K) :=
    Sum.elim (fun s => levelQuotientRep₂ K j (D s)) fun k => NormFunctor.hkG (levelQuotientRep₂ K j) KH KH (P k)
  have hOp : ∀ x y, Op x (Submodule.Quotient.mk y) = Submodule.Quotient.mk (E x * y) := by
    rintro (s | k) y
    · exact hD s y
    · exact hT (P k) y
  have Eh : ∀ x, E x ∈ (Level.triv R K).hecke := by
    rintro (s | k)
    · refine fix_mem K KH j hs _ ?_
      have := fixK (D s) _ hx0
      rw [(h3 _ hx0).2.1 (0, s)] at this
      change levelQuotientRep₂ K j (D s) (Submodule.Quotient.mk 1) ∈ _ at this
      rwa [hD, mul_one] at this
    · exact Th _
  have Ed : ∀ x, E x - KOneOperators.opK w R m M ϖ u x ∈ (Level.triv R K).ideal := by
    rintro (s | k)
    · show MonoidAlgebra.single _ 1 - MonoidAlgebra.single _ 1 ∈ _
      rw [sub_self]; exact zero_mem _
    · exact Td (P k)
  have cOp : ∀ x y, Op x (Op y (Submodule.Quotient.mk 1)) = Op y (Op x (Submodule.Quotient.mk 1)) := by
    have H3 := h3 _ hx0
    rintro (s | k) (s' | k')
    · show levelQuotientRep₂ K j (D s) (levelQuotientRep₂ K j (D s') _) = levelQuotientRep₂ K j (D s') (levelQuotientRep₂ K j (D s) _)
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, cDD]
    · show levelQuotientRep₂ K j (D s) (NormFunctor.hkG (levelQuotientRep₂ K j) KH KH (P k') _) = NormFunctor.hkG (levelQuotientRep₂ K j) KH KH (P k') (levelQuotientRep₂ K j (D s) _)
      rw [(H3.2.2.1 (P k') (0, s)).1, (H3.2.2.1 (P k') (0, s)).2]
      exact congrArg (fun g => NormFunctor.hkG (levelQuotientRep₂ K j) KH KH g _) (cDP s k')
    · show NormFunctor.hkG (levelQuotientRep₂ K j) KH KH (P k) (levelQuotientRep₂ K j (D s') _) = levelQuotientRep₂ K j (D s') (NormFunctor.hkG (levelQuotientRep₂ K j) KH KH (P k) _)
      rw [(H3.2.2.1 (P k) (0, s')).1, (H3.2.2.1 (P k) (0, s')).2]
      exact congrArg (fun g => NormFunctor.hkG (levelQuotientRep₂ K j) KH KH g _) (cDP s' k).symm
    · show NormFunctor.hkG (levelQuotientRep₂ K j) KH KH (P k) (NormFunctor.hkG (levelQuotientRep₂ K j) KH KH (P k') _) =
        NormFunctor.hkG (levelQuotientRep₂ K j) KH KH (P k') (NormFunctor.hkG (levelQuotientRep₂ K j) KH KH (P k) _)
      have e1 := H3.2.2.2 (fun _ => ind m ((k : ℕ) + 1)) (fun _ => ind m ((k' : ℕ) + 1))
        (fun _ => ind_anti _) (fun _ => ind_anti _)
      have e2 := H3.2.2.2 (fun _ => ind m ((k' : ℕ) + 1)) (fun _ => ind m ((k : ℕ) + 1))
        (fun _ => ind_anti _) (fun _ => ind_anti _)
      refine e1.trans (Eq.trans ?_ e2.symm)
      simp only [add_comm]
  have Ec : ∀ x y, E x * E y - E y * E x ∈ (Level.triv R K).ideal := fun x y => by
    have e := cOp x y
    rw [hOp y 1, hOp x 1, mul_one, mul_one, hOp x, hOp y] at e
    have := (Submodule.Quotient.eq _).1 e
    exact (Submodule.restrictScalars_mem R _ _).1 this
  intro x y
  have mx : KOneOperators.opK w R m M ϖ u x ∈ (Level.triv R K).hecke := by
    have := sub_mem (Eh x) (LocalHeckeOperators.ideal_hecke _ (Ed x))
    rwa [sub_sub_cancel] at this
  exact ⟨mx, LocalHeckeOperators.comm_congr _ (Eh x) (Eh y) (Ec x y) (Ed x) (Ed y)⟩
end KOneHeckeCommutation
end WeightedShifting
end
end
section
open AdelicSymplecticBasics (Pl)
noncomputable section
namespace WeightedShifting
theorem unitaryParahoricActionExists_of (hL : LocalParahoricOperators.LocParQ) : UnitaryParahoricActionExists := by
  intro _ F _ _ p _ S₀ q M w ϖ u Pq φ τ J hS ht hJ hlev
  exact UnitaryParahoricAction.exists_isHeckeActionUnitaryTaylorWiles hL p S₀ q M w ϖ u Pq φ τ J hS ht hJ hlev
theorem kOneOperatorsCommute_holds₂ : KOneOperators.KOneOperatorsCommute := KOneHeckeCommutation.kOneOperatorsCommute_holds
end WeightedShifting
end
end
section
open scoped Matrix
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace KOneOrbits
open ParahoricBlockLemmas OnePlusSmallMatrixUnit LowerBlockUnipotentMatrices BlockTriangularMembership UnitaryTraceFormula.ParabolicDescentClasses SiegelParabolicDecomposition
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m M : ℕ}

theorem sub_cc (x y n : Matrix (Fin m) (Fin m) (Fv F w)) : (bm x y n).submatrix (Fin.castAdd m) (Fin.castAdd m) = x := Matrix.ext fun i j => blockTriangular_castAdd_castAdd₃ _ _ _ i j
theorem blockUpper_submatrix_castAdd_natAdd (x y n : Matrix (Fin m) (Fin m) (Fv F w)) : (bm x y n).submatrix (Fin.castAdd m) (Fin.natAdd m) = n := Matrix.ext fun i j => blockTriangular_castAdd_natAdd _ _ _ i j
theorem blockUpper_submatrix_natAdd_castAdd (x y n : Matrix (Fin m) (Fin m) (Fv F w)) : (bm x y n).submatrix (Fin.natAdd m) (Fin.castAdd m) = 0 := Matrix.ext fun i j => blockTriangular_natAdd_castAdd₂ _ _ _ i j
theorem sub_nn (x y n : Matrix (Fin m) (Fin m) (Fv F w)) : (bm x y n).submatrix (Fin.natAdd m) (Fin.natAdd m) = y := Matrix.ext fun i j => blockTriangular_natAdd_natAdd₃ _ _ _ i j

theorem gB_inv_of_zero_block (D : GL (Fin m) (Fv F w)) : (gB D (1 : GL (Fin m) (Fv F w)) 0)⁻¹ = gB D⁻¹ (1 : GL (Fin m) (Fv F w)) 0 := by
  rw [blockTriangularGL_inv]; simp

theorem conj_mem {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g)
    {D : GL (Fin m) (Fv F w)} (hD : D ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m) {k : GL (Fin (m + m)) (Fv F w)} (hk : k ∈ K) :
    gB D (1 : GL (Fin m) (Fv F w)) 0 * k * (gB D (1 : GL (Fin m) (Fv F w)) 0)⁻¹ ∈ K := by
  have hDK : D ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin m) := par_le _ hD
  have hd : gB D (1 : GL (Fin m) (Fv F w)) 0 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (m + m)) := blockTriangular_mem_integralGL hDK (one_mem _) hasIntegralEntries_zero
  obtain ⟨hkG, hkS, A, hA, eA⟩ := (hK _).1 hk
  have hDi := (valuation_entries_le_one_of_mem_integralGL hDK).2
  set x := gB D (1 : GL (Fin m) (Fv F w)) 0 * k * (gB D (1 : GL (Fin m) (Fv F w)) 0)⁻¹ with hx
  have ev : x.val = bm D.val 1 0 * k.val * bm (D⁻¹).val 1 0 := by
    rw [hx, gB_inv_of_zero_block, Units.val_mul, Units.val_mul, val_blockTriangularGL, val_blockTriangularGL]; rfl
  have e21 : b21 x.val = b21 k.val * (D⁻¹).val := by
    rw [ev]
    show (bm D.val 1 0 * k.val * bm (D⁻¹).val 1 0).submatrix _ _ = _
    rw [subMul, subMul, subMul]
    rw [blockUpper_submatrix_natAdd_castAdd, sub_nn, sub_cc, blockUpper_submatrix_natAdd_castAdd]
    simp
  have e11 : b11 x.val = D.val * b11 k.val * (D⁻¹).val := by
    rw [ev]
    show (bm D.val 1 0 * k.val * bm (D⁻¹).val 1 0).submatrix _ _ = _
    rw [subMul, subMul, subMul]
    rw [sub_cc, blockUpper_submatrix_castAdd_natAdd, blockUpper_submatrix_natAdd_castAdd, sub_cc]
    simp
  refine (hK _).2 ⟨mul_mem (mul_mem hd hkG) (inv_mem hd), fun i j => ?_, D * A * D⁻¹, NormFunctor.HeckeFixedSubmoduleBasics.conj_mem_iwahoriPowerSubgroup_of_mem_iwahori hD hA, fun i j => ?_⟩
  · have := congrFun (congrFun e21 i) j
    simp only [b21, Matrix.submatrix_apply] at this
    rw [this]
    exact mulSmall' _ _ (fun a b => hkS a b) hDi i j
  · have := congrFun (congrFun e11 i) j
    simp only [b11, Matrix.submatrix_apply] at this
    have eA' : A.val = k.val.submatrix (Fin.castAdd m) (Fin.castAdd m) := Matrix.ext fun a b => eA a b
    rw [this, Units.val_mul, Units.val_mul, eA']

theorem mem_iff_conj_blockDiag_diagonalPowerOnSet_mem {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g)
    {u : (Fv F w)ˣ} (hu : Valued.v (u : Fv F w) = 1) (s : Fin m) (k : GL (Fin (m + m)) (Fv F w)) :
    k ∈ K ↔ AutomorphicCohomology.blockDiagonalGL m m (TameTaylorWilesSystems.diagonalPowerOnSet u {s}, 1) * k * (AutomorphicCohomology.blockDiagonalGL m m (TameTaylorWilesSystems.diagonalPowerOnSet u {s}, 1))⁻¹ ∈ K := by
  have hD : TameTaylorWilesSystems.diagonalPowerOnSet u {s} ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m := NormFunctor.HeckeCompositionNormalizer.diagonal_unit_zpow_mem_iwahori hu _
  rw [blockDiag_eq_blockUpper_zero]
  refine ⟨conj_mem hK hD, fun h => ?_⟩
  have := conj_mem hK (inv_mem hD) h
  rw [← gB_inv_of_zero_block] at this
  simpa [mul_assoc] using this

theorem diagonalPowerOnSet_comm (x y : (Fv F w)ˣ) (S T : Finset (Fin m)) : TameTaylorWilesSystems.diagonalPowerOnSet x S * TameTaylorWilesSystems.diagonalPowerOnSet y T = TameTaylorWilesSystems.diagonalPowerOnSet y T * TameTaylorWilesSystems.diagonalPowerOnSet x S :=
  DiamondCommutation.diagonal_zpow_comm x y _ _

theorem blk_comm1 (x y : (Fv F w)ˣ) (S T : Finset (Fin m)) :
    AutomorphicCohomology.blockDiagonalGL m m (TameTaylorWilesSystems.diagonalPowerOnSet x S, 1) * AutomorphicCohomology.blockDiagonalGL m m (TameTaylorWilesSystems.diagonalPowerOnSet y T, 1) = AutomorphicCohomology.blockDiagonalGL m m (TameTaylorWilesSystems.diagonalPowerOnSet y T, 1) * AutomorphicCohomology.blockDiagonalGL m m (TameTaylorWilesSystems.diagonalPowerOnSet x S, 1) := by
  rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, diagonalPowerOnSet_comm]

theorem blk_comm2 (x : GL (Fin m) (Fv F w)) (y : GL (Fin m) (Fv F w)) :
    AutomorphicCohomology.blockDiagonalGL m m (x, 1) * AutomorphicCohomology.blockDiagonalGL m m (1, y) = AutomorphicCohomology.blockDiagonalGL m m (1, y) * AutomorphicCohomology.blockDiagonalGL m m (x, 1) := by
  rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, one_mul, mul_one, one_mul]

theorem finite_orbit_integralGL (y : GL (Fin m) (Fv F w)) :
    (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (y : GL (Fin m) (Fv F w) ⧸ SymplecticTransfer.IntegralGLSubgroup w (Fin m))).Finite :=
  (UnitarySimilitudeShimura.B1.finite_doubleCoset_of_isOpen_isCompact _ SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact y).subset (by rintro _ ⟨a, rfl⟩; exact ⟨a.1, a.2, rfl⟩)

theorem minusculeDiagonal_inv_apply_of_ne (k : ℕ) (i j : Fin m) (h : i ≠ j) : ((UnitaryTraceFormula.tk w m k)⁻¹ : GL (Fin m) (Fv F w)).val i j = 0 := by
  show Matrix.diagonal _ i j = 0
  exact Matrix.diagonal_apply_ne _ h

end KOneOrbits
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (Level)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ParahoricGeneratorCommutation
open LeftCosetSum CosetSumHecke CosetSumTruncation ParabolicHeckeCommutation ProductHeckeMembership ParabolicHeckeMonoid
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m M : ℕ}

theorem finite_orbit_parahoric {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g) (y : GL (Fin (m + m)) (Fv F w)) :
    (MulAction.orbit K (y : GL (Fin (m + m)) (Fv F w) ⧸ K)).Finite := by
  have e : K = ParahoricSubgroupBlocks.taylorWilesParahoric w m M := Subgroup.ext fun g => (hK g).trans Iff.rfl
  subst e
  exact ParahoricOrbitFiniteness.orbFin M y

def gen (w : Pl F) (m : ℕ) (ϖ : (Fv F w)ˣ) : Fin m ⊕ Fin (m + 1) → GL (Fin (m + m)) (Fv F w) :=
  Sum.elim (fun k => AutomorphicCohomology.blockDiagonalGL m m (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m ((k : ℕ) + 1)), 1)) fun k => AutomorphicCohomology.blockDiagonalGL m m (1, (UnitaryTraceFormula.tk w m k)⁻¹)

def levi (w : Pl F) (m M : ℕ) (ϖ : (Fv F w)ˣ) :
    Fin m ⊕ Fin (m + 1) → MonoidAlgebra ℤ (GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w)) :=
  Sum.elim (fun k => MonoidAlgebra.mapDomain (MonoidHom.inl _ _)
      (ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id _) (NormFunctor.IwahoriPowerSubgroup (v := w) m M) (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS m ((k : ℕ) + 1)))))
    fun k => MonoidAlgebra.mapDomain (MonoidHom.inr _ _) (ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (UnitaryTraceFormula.tk w m k)⁻¹)

theorem doubleCoset_inv_commutator_mem_ideal (k k' : ℕ) :
    ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (UnitaryTraceFormula.tk w m k)⁻¹ * ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (UnitaryTraceFormula.tk w m k')⁻¹ -
      ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (UnitaryTraceFormula.tk w m k')⁻¹ * ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (UnitaryTraceFormula.tk w m k)⁻¹ ∈
      (Level.triv ℤ (SymplecticTransfer.IntegralGLSubgroup w (Fin m))).ideal := by
  set L : Level ℤ (TameTaylorWilesSystems.Gv w m) := Level.triv ℤ (SymplecticTransfer.IntegralGLSubgroup w (Fin m))
  have hL : ArithmeticGroupCohomology.IsLocLev L (fun _ _ => 1) := Or.inl ⟨ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm, rfl⟩
  have hd : ∀ k : ℕ, ArithmeticGroupCohomology.IsDom L (UnitaryTraceFormula.tk w m k)⁻¹ := fun k => ⟨KOneOrbits.minusculeDiagonal_inv_apply_of_ne k, Or.inl ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm⟩
  obtain ⟨-, -, hc, -, -, hx⟩ := ArithmeticGroupCohomology.locComm F w m ℤ L _ hL _ _ (hd k) (hd k')
  obtain ⟨-, -, -, -, -, hx'⟩ := ArithmeticGroupCohomology.locComm F w m ℤ L _ hL _ _ (hd k') (hd k)
  have e1 := hx ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm rfl
  have e2 := hx' ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄.symm rfl
  have h1 := dbl_hecke (S := ℤ) (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) _ (KOneOrbits.finite_orbit_integralGL (UnitaryTraceFormula.tk w m k)⁻¹)
  have h2 := dbl_hecke (S := ℤ) (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) _ (KOneOrbits.finite_orbit_integralGL (UnitaryTraceFormula.tk w m k')⁻¹)
  set d₁ := ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (UnitaryTraceFormula.tk w m k)⁻¹
  set d₂ := ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin m)) (UnitaryTraceFormula.tk w m k')⁻¹
  set h₁ := L.hk (MonoidHom.id _) L.K (UnitaryTraceFormula.tk w m k)⁻¹
  set h₂ := L.hk (MonoidHom.id _) L.K (UnitaryTraceFormula.tk w m k')⁻¹
  have e : d₁ * d₂ - d₂ * d₁ = -((h₁ - d₁) * d₂) - h₁ * (h₂ - d₂) + ((h₂ - d₂) * d₁) + h₂ * (h₁ - d₁) +
      (h₁ * h₂ - h₂ * h₁) := by
    simp only [sub_mul, mul_sub]; abel
  rw [e]
  exact add_mem (add_mem (add_mem (sub_mem (neg_mem (h2 _ e1)) (Ideal.mul_mem_left _ _ e2)) (h1 _ e2))
    (Ideal.mul_mem_left _ _ e1)) hc

theorem levi_hecke (hKC : KOneOperators.KOneOperatorsCommute) {ϖ u : (Fv F w)ˣ} (hTw : NormFunctor.TaylorWilesLocalData₂ (v := w) M ϖ u) (i : Fin m ⊕ Fin (m + 1)) :
    levi w m M ϖ i ∈ (Level.triv ℤ ((NormFunctor.IwahoriPowerSubgroup (v := w) m M).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin m)))).hecke := by
  rcases i with k | k
  · exact inl_hecke _ _ (hKC F w ℤ m M ϖ u hTw (Sum.inr k) (Sum.inr k)).1
  · exact inr_hecke _ _ (dbl_hecke _ _ (KOneOrbits.finite_orbit_integralGL _))

theorem levi_comm (hKC : KOneOperators.KOneOperatorsCommute) {ϖ u : (Fv F w)ˣ} (hTw : NormFunctor.TaylorWilesLocalData₂ (v := w) M ϖ u) (i j : Fin m ⊕ Fin (m + 1)) :
    levi w m M ϖ i * levi w m M ϖ j - levi w m M ϖ j * levi w m M ϖ i ∈
      (Level.triv ℤ ((NormFunctor.IwahoriPowerSubgroup (v := w) m M).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin m)))).ideal := by
  rcases i with k | k <;> rcases j with k' | k' <;> simp only [levi, Sum.elim_inl, Sum.elim_inr]
  · rw [← monoidAlgebra_mapDomain_mul₂, ← monoidAlgebra_mapDomain_mul₂, ← monoidAlgebra_mapDomain_sub₂]
    exact map_ideal _ _ _ (fun x hx => Subgroup.mem_prod.2 ⟨hx, one_mem _⟩) (hKC F w ℤ m M ϖ u hTw (Sum.inr k) (Sum.inr k')).2
  · rw [inl_inr_comm, sub_self]; exact zero_mem _
  · rw [← inl_inr_comm, sub_self]; exact zero_mem _
  · rw [← monoidAlgebra_mapDomain_mul₂, ← monoidAlgebra_mapDomain_mul₂, ← monoidAlgebra_mapDomain_sub₂]
    exact map_ideal _ _ _ (fun x hx => Subgroup.mem_prod.2 ⟨one_mem _, hx⟩) (doubleCoset_inv_commutator_mem_ideal k k')

theorem sat {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g)
    {p : AutomorphicCohomology.parJ (Fv F w) (m + m) m →* GL (Fin m) (Fv F w) × GL (Fin m) (Fv F w)} (hp : AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection m m p)
    {ϖ u : (Fv F w)ˣ} (hTw : NormFunctor.TaylorWilesLocalData₂ (v := w) M ϖ u) (i : Fin m ⊕ Fin (m + 1)) :
    ∃ (c : ℤ) (o : MonoidAlgebra ℤ (AutomorphicCohomology.parJ (Fv F w) (m + m) m)),
      ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id _) K (gen w m ϖ i) - MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv F w) (m + m) m).subtype o ∈
        (Level.triv ℤ K).ideal ∧
      MonoidAlgebra.mapDomain p o - c • levi w m M ϖ i ∈ (Level.triv ℤ ((NormFunctor.IwahoriPowerSubgroup (v := w) m M).prod (SymplecticTransfer.IntegralGLSubgroup w (Fin m)))).ideal := by
  rcases i with k | k
  · obtain ⟨⟨o, h1, h2⟩, -⟩ := locSatQ_holds F w ℤ m M ((k : ℕ) + 1) K p ϖ hK hp hTw.unif k.isLt
    exact ⟨_, o, h1, h2⟩
  · obtain ⟨o, h1, h2⟩ := locSatQ2_holds F w ℤ m M k K p hK hp (Nat.lt_succ_iff.1 k.isLt)
    exact ⟨_, o, h1, h2⟩

theorem off (hA : DoubleCosetParabolicStatements.UpperDoubleCosetSubsetMonoid) (hB : DoubleCosetParabolicStatements.LowerDoubleCosetSubsetMonoid) {K : Subgroup (GL (Fin (m + m)) (Fv F w))}
    (hK : ∀ g, g ∈ K ↔ InParQ w m M g) {ϖ u : (Fv F w)ˣ} (hTw : NormFunctor.TaylorWilesLocalData₂ (v := w) M ϖ u) (i : Fin m ⊕ Fin (m + 1))
    (g : AutomorphicCohomology.parJ (Fv F w) (m + m) m) (hg : ¬ MemParabolicHeckeMonoid g) : leftCosetCoeffSum K (g : GL (Fin (m + m)) (Fv F w)) (ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id _) K (gen w m ϖ i)) = 0 := by
  rw [csum_doubleCoset K _ (finite_orbit_parahoric hK _), if_neg]
  intro h
  apply hg
  rw [mem_orb] at h
  rcases i with k | k
  · exact hA F w m M ((k : ℕ) + 1) K ϖ hK hTw.unif k.isLt g h
  · exact hB F w m M k K hK (Nat.lt_succ_iff.1 k.isLt) g h

theorem comm_gen (hKC : KOneOperators.KOneOperatorsCommute) (hA : DoubleCosetParabolicStatements.UpperDoubleCosetSubsetMonoid) (hB : DoubleCosetParabolicStatements.LowerDoubleCosetSubsetMonoid) {K : Subgroup (GL (Fin (m + m)) (Fv F w))}
    (hK : ∀ g, g ∈ K ↔ InParQ w m M g) {ϖ u : (Fv F w)ˣ} (hTw : NormFunctor.TaylorWilesLocalData₂ (v := w) M ϖ u) (i j : Fin m ⊕ Fin (m + 1)) :
    ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id _) K (gen w m ϖ i) * ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id _) K (gen w m ϖ j) -
      ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id _) K (gen w m ϖ j) * ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id _) K (gen w m ϖ i) ∈ (Level.triv ℤ K).ideal := by
  obtain ⟨p, hp⟩ := AutomorphicCohomology.RationalParabolicEmbedding.lvProj (Fv F w) m m
  obtain ⟨c₁, o₁, ho₁, hp₁⟩ := sat hK hp hTw i
  obtain ⟨c₂, o₂, ho₂, hp₂⟩ := sat hK hp hTw j
  exact comm_par K (AutomorphicCohomology.parJ (Fv F w) (m + m) m) p _
    (fun k hk => Subgroup.mem_prod.2 ⟨ParahoricLeviProjection.leviProj_fst_mem_kone hK hp hk, SiegelLeviProjection.levi_proj_snd_mem_maximalCompact hK hp hk⟩) (p.ker ⊓ K.comap _) inf_le_right MemParabolicHeckeMonoid
    (fun g g' => memParabolicHeckeMonoid_mul) (memParabolicHeckeMonoid_mul_right_iff hK) (fun g g' hg hg' h => parabolicHeckeMonoid_rel_of_iwahoriPower_coset hK hp g g' hg hg' h) _ _
    (dbl_hecke _ _ (finite_orbit_parahoric hK _)) (dbl_hecke _ _ (finite_orbit_parahoric hK _)) _ _ (levi_hecke hKC hTw i) (levi_hecke hKC hTw j)
    (levi_comm hKC hTw i j) c₁ c₂ (off hA hB hK hTw i) (off hA hB hK hTw j) o₁ o₂ ho₁ ho₂ hp₁ hp₂

end ParahoricGeneratorCommutation
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (Level)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ParahoricOperatorCommutation
open LeftCosetSum CosetSumHecke CosetSumTruncation ParabolicHeckeCommutation ParahoricGeneratorCommutation
variable {F : Type} [Field F] [NumberField F] {w : Pl F} {m M : ℕ}

theorem diam_hecke {S G : Type} [CommRing S] [Group G] (K : Subgroup G) (d : G) (hd : ∀ k, k ∈ K ↔ d * k * d⁻¹ ∈ K) :
    MonoidAlgebra.single d (1 : S) ∈ (Level.triv S K).hecke := by
  refine hecke_of K fun k hk => (sub_mem_iff K _ _).2 fun g => ?_
  rw [MonoidAlgebra.single_mul_single, one_mul, csum_single_eq_ite, csum_single_eq_ite]
  have h1 : d⁻¹ * k * d ∈ K := by rw [hd]; group; exact hk
  have e : g⁻¹ * (k * d) = g⁻¹ * d * (d⁻¹ * k * d) := by group
  rw [e, Subgroup.mul_mem_cancel_right _ h1]

theorem parahoricOperator_inr_eq_doubleCoset (R : Type) [CommRing R] (K : Subgroup (GL (Fin (m + m)) (Fv F w))) (ϖ u : (Fv F w)ˣ)
    (j : Fin m ⊕ Fin (m + 1)) : LocalParahoricOperators.opP w R m K ϖ u (Sum.inr j) = ArithmeticGroupCohomology.dbl R (MonoidHom.id _) K (ParahoricGeneratorCommutation.gen w m ϖ j) := by
  rcases j with k | k <;> rfl

theorem mapRingHom_parahoricOperator (R : Type) [CommRing R] {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g)
    (ϖ u : (Fv F w)ˣ) (x : Fin m ⊕ Fin m ⊕ Fin (m + 1)) :
    MonoidAlgebra.mapRingHom _ (Int.castRingHom R) (LocalParahoricOperators.opP w ℤ m K ϖ u x) = LocalParahoricOperators.opP w R m K ϖ u x := by
  rcases x with s | j
  · show MonoidAlgebra.mapRingHom _ (Int.castRingHom R) (MonoidAlgebra.single _ 1) = MonoidAlgebra.single _ 1
    rw [MonoidAlgebra.mapRingHom_single, map_one]
  · rw [parahoricOperator_inr_eq_doubleCoset, parahoricOperator_inr_eq_doubleCoset, map_int_dbl K _ (finite_orbit_parahoric hK _)]

theorem comm_int (hKC : KOneOperators.KOneOperatorsCommute) {K : Subgroup (GL (Fin (m + m)) (Fv F w))} (hK : ∀ g, g ∈ K ↔ InParQ w m M g)
    {ϖ u : (Fv F w)ˣ} (hTw : NormFunctor.TaylorWilesLocalData₂ (v := w) M ϖ u) (x y : Fin m ⊕ Fin m ⊕ Fin (m + 1)) :
    LocalParahoricOperators.opP w ℤ m K ϖ u x * LocalParahoricOperators.opP w ℤ m K ϖ u y - LocalParahoricOperators.opP w ℤ m K ϖ u y * LocalParahoricOperators.opP w ℤ m K ϖ u x ∈
      (Level.triv ℤ K).ideal := by
  have dc : ∀ (s : Fin m) (j : Fin m ⊕ Fin (m + 1)),
      MonoidAlgebra.single (AutomorphicCohomology.blockDiagonalGL m m (TameTaylorWilesSystems.diagonalPowerOnSet u {s}, 1)) (1 : ℤ) * ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id _) K (ParahoricGeneratorCommutation.gen w m ϖ j) -
        ArithmeticGroupCohomology.dbl ℤ (MonoidHom.id _) K (ParahoricGeneratorCommutation.gen w m ϖ j) * MonoidAlgebra.single (AutomorphicCohomology.blockDiagonalGL m m (TameTaylorWilesSystems.diagonalPowerOnSet u {s}, 1)) 1 ∈
        (Level.triv ℤ K).ideal := by
    intro s j
    refine dbl_diam K _ _ (finite_orbit_parahoric hK _) (KOneOrbits.mem_iff_conj_blockDiag_diagonalPowerOnSet_mem hK hTw.unit s) ?_
    rcases j with k | k
    · exact KOneOrbits.blk_comm1 _ _ _ _
    · exact KOneOrbits.blk_comm2 _ _
  rcases x with s | i <;> rcases y with s' | j
  · show MonoidAlgebra.single _ 1 * MonoidAlgebra.single _ 1 - MonoidAlgebra.single _ 1 * MonoidAlgebra.single _ 1 ∈ _
    rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, KOneOrbits.blk_comm1, sub_self]
    exact zero_mem _
  · rw [parahoricOperator_inr_eq_doubleCoset]; exact dc s j
  · rw [parahoricOperator_inr_eq_doubleCoset, ← neg_sub]; exact neg_mem (dc s' i)
  · rw [parahoricOperator_inr_eq_doubleCoset, parahoricOperator_inr_eq_doubleCoset]; exact comm_gen hKC upperDoubleCosetSubsetMonoid_holds lowerDoubleCosetSubsetMonoid_holds hK hTw i j

end ParahoricOperatorCommutation
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (Level)
noncomputable section
namespace WeightedShifting

theorem parOf_holds : KOneOperators.ParOf := by
  intro hKC F _ _ w R _ m M K ϖ u hK hTw
  refine ⟨ParahoricGeneratorCommutation.finite_orbit_parahoric hK, fun x y => ⟨?_, ?_⟩⟩
  · rcases x with s | j
    · exact ParahoricOperatorCommutation.diam_hecke K _ (KOneOrbits.mem_iff_conj_blockDiag_diagonalPowerOnSet_mem hK hTw.unit s)
    · rw [ParahoricOperatorCommutation.parahoricOperator_inr_eq_doubleCoset]; exact CosetSumHecke.dbl_hecke K _ (ParahoricGeneratorCommutation.finite_orbit_parahoric hK _)
  · have := ParabolicHeckeCommutation.map_int_ideal (S := R) (ParahoricOperatorCommutation.comm_int hKC hK hTw x y)
    rwa [map_sub, map_mul, map_mul, ParahoricOperatorCommutation.mapRingHom_parahoricOperator R hK, ParahoricOperatorCommutation.mapRingHom_parahoricOperator R hK] at this

end WeightedShifting
end
end
