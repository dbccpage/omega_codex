import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.UnipotentFiltration
import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.TaylorWilesParahoric
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.DeepLevelOperators
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.PerfectPairingCharacterModule
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.LowAndHighDegrees
import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.OpenParahoric
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.ConjugateIwahori
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.NeatDeepLevel
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CyclicQuotientRepresentation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.UnitaryOperators.GenericElement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.LowAndHighDegrees
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ prodGL localComponentGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace NeatLevelGeometricDatum
open AutomorphicCohomology.CongruenceLevelIdempotent AutomorphicCohomology.SphericalLevelStatements WeightedShifting.LocalHeckeOperators WeightedShifting.CongruenceLevelNeat WeightedShifting.IntermediateLevelNeat WeightedShifting.IwahoriLevelMembership
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}
def jQ (n M : ℕ) {q : ℕ} (w : Fin q → Pl F) (v : Pl F) : Subgroup (GL (Fin n) (Fv F v)) :=
  if ∃ i, w i = v then NormFunctor.IwahoriPowerSubgroup (v := v) n M else SymplecticTransfer.IntegralGLSubgroup v (Fin n)
theorem jQ_le_integralGL (M : ℕ) {q : ℕ} (w : Fin q → Pl F) (v : Pl F) : jQ n M w v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
  unfold jQ
  split_ifs
  · exact ParahoricBlockLemmas.iwahoriPowerSubgroup_le₃ M
  · exact le_rfl
theorem isLev_jQ (M : ℕ) {q : ℕ} (w : Fin q → Pl F) : IsLev (jQ n M w) := by
  refine ⟨fun v => ⟨?_, jQ_le_integralGL M w v⟩, (Set.finite_range w).subset fun v hv => ?_⟩
  · unfold jQ
    split_ifs
    · exact IwahoriPowerSubgroupOpenCompact.isOpen_kone M
    · exact SymplecticTransfer.integralGLSubgroup_open
  · by_contra h
    apply hv
    show jQ n M w v = _
    unfold jQ
    rw [if_neg fun ⟨i, hi⟩ => h ⟨i, hi⟩]
theorem mem_levelTopAtS_iff (p : ℕ) [Fact p.Prime] {S : Finset (Pl F)} {J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))}
    {g : GLa F n} : g ∈ (AutomorphicCohomology.levelTopAtS p n S J).K ↔ ∀ w, w ∉ S → localComponentGL w g ∈ J w := by
  show g ∈ prodGL _ ↔ _
  rw [mem_prod]
  refine ⟨fun h w hw => by simpa [hw] using h w, fun h w => ?_⟩
  by_cases hw : w ∈ S
  · simp [hw]
  · simpa [hw] using h w hw
def mixedLevel (p : ℕ) [Fact p.Prime] (J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))) (e : GLa F n →* GLa F n)
    (S : Finset (Pl F)) (m M : Pl F → ℕ) (Γ : Subgroup (GLq F n)) (hΓ : ∀ γ ∈ Γ, e (rationalToAdelicGL₅ F n γ) ∈ prodGL (principalLevelAtPlaces n S m)) :
    Subgroup (GLa F n) :=
  levK e S m M Γ hΓ ⊓ (AutomorphicCohomology.levelTopAtS p n S J).K
variable (p : ℕ) [Fact p.Prime] {J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))} {e : GLa F n →* GLa F n}
  {S : Finset (Pl F)} {m M : Pl F → ℕ} {Γ : Subgroup (GLq F n)} {hΓ : ∀ γ ∈ Γ, e (rationalToAdelicGL₅ F n γ) ∈ prodGL (principalLevelAtPlaces n S m)}
theorem projection_mem_levelTopAtS (he : ∀ g w, localComponentGL w (e g) = if w ∈ S then localComponentGL w g else 1) (g : GLa F n) :
    e g ∈ (AutomorphicCohomology.levelTopAtS p n S J).K :=
  (mem_levelTopAtS_iff p).2 fun w hw => by rw [he, if_neg hw]; exact one_mem _
theorem cmp_off (he : ∀ g w, localComponentGL w (e g) = if w ∈ S then localComponentGL w g else 1) (g : GLa F n) (w : Pl F) (hw : w ∉ S) :
    localComponentGL w ((e g)⁻¹ * g) = localComponentGL w g := by
  rw [map_mul, map_inv, he, if_neg hw, inv_one, one_mul]
theorem sPart_mixedLevel (hJ : ∀ w, J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (he : ∀ g w, localComponentGL w (e g) = if w ∈ S then localComponentGL w g else 1)
    (sp : IntegralDuality.SPartProjection (rationalToAdelicGL₅ F n) (levK e S m M Γ hΓ) (sphericalLevelOverRing (Ol p) n S).K Γ e) :
    IntegralDuality.SPartProjection (rationalToAdelicGL₅ F n) (mixedLevel p J e S m M Γ hΓ) (AutomorphicCohomology.levelTopAtS p n S J).K Γ e := by
  refine ⟨sp.idem, sp.comm, fun k hk => ⟨sp.eK k hk.1, projection_mem_levelTopAtS p he k⟩, fun g => ?_, fun γ => ?_⟩
  · constructor
    · intro h
      refine ⟨(sp.memP g).1 ((mem_integralLevel_iff _).2 fun w hw => hJ w ((mem_levelTopAtS_iff p).1 h w hw)),
        (mem_levelTopAtS_iff p).2 fun w hw => ?_⟩
      rw [cmp_off he g w hw]
      exact (mem_levelTopAtS_iff p).1 h w hw
    · intro h
      refine (mem_levelTopAtS_iff p).2 fun w hw => ?_
      rw [← cmp_off he g w hw]
      exact (mem_levelTopAtS_iff p).1 h.2 w hw
  · rw [sp.memG γ]
    exact ⟨fun h => ⟨h, projection_mem_levelTopAtS p he _⟩, fun h => h.1⟩
theorem levelGL_mixedLevel (hJl : IsLev J) (h : m ≤ M) (heM : ∀ k ∈ prodGL (principalLevelAtPlaces n S M), e k ∈ prodGL (principalLevelAtPlaces n S M)) :
    IntegralDuality.IsGeneralLinearLevel (mixedLevel p J e S m M Γ hΓ) := by
  refine ⟨inf_le_left.trans (levGL_levK_of_le (Γ := Γ) (hΓ := hΓ) h heM).1, principalLevelAtPlaces n S M ⊓ J,
    isLev_inf (isLev S M) hJl, fun k hk => ?_⟩
  have hk' : ∀ w, localComponentGL w k ∈ principalLevelAtPlaces n S M w ∧ localComponentGL w k ∈ J w :=
    fun w => Subgroup.mem_inf.1 (mem_prod.1 hk w)
  have h1 : k ∈ prodGL (principalLevelAtPlaces n S M) := mem_prod.2 fun w => (hk' w).1
  exact ⟨⟨prod_congruenceLevel_anti S h h1, 1, one_mem _, by simpa using heM k h1⟩, (mem_levelTopAtS_iff p).2 fun w _ => (hk' w).2⟩
theorem neat_mixedLevel (hN : ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ F n) (prodGL (principalLevelAtPlaces n S m))) : ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ F n) (mixedLevel p J e S m M Γ hΓ) :=
  fun g γ h hf => hN g γ (levK_le h.1) hf
theorem geometricDatumTaylorWiles_proof (n : ℕ) : GeometricDatumTaylorWiles n := by
  intro F _ _ p _ S q M w d k m m' Γ hn hk hd hS hov hm hΓ hΓ'
  obtain ⟨e, he, hidem, hcomm, -⟩ := IntegralDuality.partGL F n S
  have spm := spart (n := n) m (Ol p) he hidem hcomm
  have spM := spart (n := n) (m ⊔ m') (Ol p) he hidem hcomm
  have hΓe : ∀ γ ∈ Γ, e (rationalToAdelicGL₅ F n γ) ∈ prodGL (principalLevelAtPlaces n S m) := fun γ h => (spm.memG γ).1 (hΓ h)
  have hc : WeightedShifting.cong n S (m ⊔ m') ≤ WeightedShifting.cong n S m' := fun γ h => by
    simp only [WeightedShifting.cong, Subgroup.mem_iInf, Subgroup.mem_comap] at h ⊢
    exact fun w hw => principalCongruence_antitone₅ w ((le_sup_right : m' ≤ m ⊔ m') w) (h w hw)
  have hM : ∀ γ, e (rationalToAdelicGL₅ F n γ) ∈ prodGL (principalLevelAtPlaces n S (m ⊔ m')) → γ ∈ Γ := fun γ h => hΓ' (hc ((spM.memG γ).2 h))
  have sp := sPart_mixedLevel p (J := jQ n M w) (jQ_le_integralGL M w) he (sPart_levK_of_prodGL (hΓ := hΓe) (M := m ⊔ m') spm hM)
  have hN := neat_prodGL_congruenceLevel (n := n) IntegralDuality.congruenceTorsionFree_holds₂ (Fact.out : p.Prime) hov (fun w hw => (hS w (hov hw)).1)
    (fun w hw => le_trans (Nat.le_mul_of_pos_left _ hk) (hm w hw))
  have g0 := IntegralDuality.generalLinear_geometricData F n _ hn (levelGL_mixedLevel p (isLev_jQ M w) (hΓ := hΓe) le_sup_left fun k hk => spM.eK k hk) (neat_mixedLevel p hN)
  have g1 := IntegralDuality.pullS (GLq F n) (GLa F n) (IntegralDuality.RepresentationLines (IntegralDuality.stdRep F (Fin n))) (IntegralDuality.RepresentationLines ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype))
    (rationalToAdelicGL₅ F n) _ _ Γ e (IntegralDuality.InvariantSubspaceFamily.prop (IntegralDuality.stdRep F (Fin n))).spanDownwardFamily (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype)).spanDownwardFamily
    _ id sp Function.bijective_id (fun _ _ => rfl) (fun A => by erw [Set.image_id]; exact Iff.rfl) g0
  rw [← hd, mul_comm]
  exact g1
end NeatLevelGeometricDatum
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting.TaylorWilesHighDegreeVanishing
open CategoryTheory
theorem kZeroQ {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] {n q M : ℕ} {S S' : Finset (Pl F)}
    {w : Fin q → Pl F} (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (a : (levelTaylorWiles p n q M S w).Act (HeckeRingGLTaylorWiles p n q S')) (j : ℕ)
    (y : AutomorphicCohomology.coefficientCohomology a (1 : Representation (Ol p) Γ (Ok p 0)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype) j) : y = 0 := by
  have h0 : Subsingleton (Ok p 0) := Ideal.Quotient.subsingleton_iff.mpr (by simp)
  have h1 : Subsingleton (ArithmeticGroupCohomology.Fn a (Ok p 0)) := by
    unfold ArithmeticGroupCohomology.Fn
    infer_instance
  have h2 : Subsingleton ((Fin j → Γ) → ArithmeticGroupCohomology.Fn a (Ok p 0)) := inferInstance
  have hZ : Limits.IsZero ((groupCohomology.inhomogeneousCochains
      (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) Γ (Ok p 0)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype))).X j) :=
    ModuleCat.isZero_of_subsingleton _
  have hH := ShortComplex.isZero_homology_of_isZero_X₂ (HomologicalComplex.sc (groupCohomology.inhomogeneousCochains
      (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) Γ (Ok p 0)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype))) j) hZ
  exact (ModuleCat.subsingleton_of_isZero hH).elim y 0
theorem intHiQ (n : ℕ) (hF : IntegralDuality.FinTop) (hG : GeometricDatumTaylorWiles n) {F : Fld} [NumberField F] [IsCMField F] (p : ℕ)
    [Fact p.Prime] (S S' : Finset (Pl F)) {q M : ℕ} (w : Fin q → Pl F) (d k j : ℕ) (m m' : Pl F → ℕ) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n))
    (a : (levelTaylorWiles p n q M S w).Act (HeckeRingGLTaylorWiles p n q S')) (hn : 0 < n) (hd : Fintype.card (AutomorphicRepresentationsGL.CP F) = d)
    (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (hp : UnitaryTraceFormula.ovP F p ⊆ S) (hk : ∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w)
    (hΓ : Γ ≤ cong n S m) (hΓ' : cong n S m' ≤ Γ) (hj : n ^ 2 * d ≤ j) :
    ∀ y : AutomorphicCohomology.coefficientCohomology a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype) j, y = 0 := by
  intro y
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact kZeroQ p Γ a j y
  have hgeo := hG F p S q M w d k m m' Γ hn hk0 hd hS hp hk hΓ hΓ'
  have hfin : (levelTaylorWiles p n q M S w).χ = 1 := rfl
  have hd1 := InteriorHighDegree.cardPos F
  have hn2 : 0 < n ^ 2 * d := Nat.mul_pos (pow_pos hn 2) (hd ▸ hd1)
  have h := ((hF _ _ _ _ _ _ (levelTaylorWiles p n q M S w) a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype) _
    (n ^ 2 * d - 1) hgeo hfin j).1 (by omega)).1
  exact Subsingleton.elim _ _
end WeightedShifting.TaylorWilesHighDegreeVanishing
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open WeightedShifting.ParahoricLevelPlaces (levelUpdatedAtPlace levelAwayFromPlace₂)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace WeightedShifting.GenericElementIdealInclusion
variable [IwahoriModel.Rank] {F : Fld} [NumberField F] [IsCMField F]
theorem genericElementIdeal_eq_map (p : ℕ) [Fact p.Prime] (S' : Finset (Pl F)) {q : ℕ} (w : Fin q → Pl F) (l : ℕ) :
    genericElementIdeal p IwahoriModel.Rank.r q S' l = (Ideal.span {(p : HeckeRingUnitaryTaylorWiles p (2 * IwahoriModel.Rank.r) q IwahoriModel.Rank.r S') * genericElementTaylorWiles p S' q l}).map
      (satakeTaylorWiles p IwahoriModel.Rank.r q S' w 0) := by
  rw [Ideal.map_span, Set.image_singleton, map_mul, map_natCast, TaylorWilesSatakeAction.satakeTaylorWiles_genericElementTaylorWiles]
  rfl
theorem ideal_le (p : ℕ) [Fact p.Prime] (S' : Finset (Pl F)) {q : ℕ} (w : Fin q → Pl F) (l : ℕ)
    (V : Ideal (HeckeRingUnitaryTaylorWiles p (2 * IwahoriModel.Rank.r) q IwahoriModel.Rank.r S')) (A M : ℕ) (hA : 1 ≤ A) :
    (genericElementIdeal p IwahoriModel.Rank.r q S' l * V.map (satakeTaylorWiles p IwahoriModel.Rank.r q S' w 0)) ^ (A * M + A) ≤
      ((Ideal.span {(p : HeckeRingUnitaryTaylorWiles p (2 * IwahoriModel.Rank.r) q IwahoriModel.Rank.r S') * genericElementTaylorWiles p S' q l} * V ^ M) ^ A).map
        (satakeTaylorWiles p IwahoriModel.Rank.r q S' w 0) := by
  rw [genericElementIdeal_eq_map p S' w l, ← Ideal.map_mul, ← Ideal.map_pow]
  exact Ideal.map_mono (IdealPowerInclusion.powLe _ _ _ _ hA)
end WeightedShifting.GenericElementIdealInclusion
namespace WeightedShifting
theorem geometricDatumTaylorWiles_holds (n : ℕ) : GeometricDatumTaylorWiles n := NeatLevelGeometricDatum.geometricDatumTaylorWiles_proof n
set_option maxHeartbeats 1000000 in
theorem dIntXOf_holds : DIntXOf := by
  intro hG hSat hLift hAct hF hGeo n hn d B q
  letI : IwahoriModel.Rank := ⟨n, hn⟩
  obtain ⟨N₁, hN₁⟩ := hG d
  obtain ⟨N₂, hN₂⟩ := hLift d
  refine ⟨(2 * N₁ + 2) * (1 + q * ((2 * n).factorial - 1)) + (2 * N₁ + 2),
    fun Eg F _ _ p _ ι E₀ S hE hd hB hBs hsp hov m₀ hm₀c e w ϖ u Pq φ τ hTW => ?_⟩
  have hIQ := InteriorLevelAction.hasImagQuadraticSplitAtTwo_of_base₃ hB
  obtain ⟨bad1, hbad1⟩ := hN₁ F p (addTaylorWilesPlaces S w) (levelAwayFromPlace₂ S (p ^ e) w m₀) hd hIQ hBs
  obtain ⟨bad2, hbad2⟩ := hN₂ F p (addTaylorWilesPlaces S w) (levelAwayFromPlace₂ S (p ^ e) w m₀) hd hIQ hBs
  refine ⟨bad1 ∪ bad2 ∪ GenericHeckeElement.primesBelowPlaces₂ (addTaylorWilesPlaces S w), fun ℓ hℓ hℓb hspl k m hm₀ hdeep a ha => ?_⟩
  simp only [Finset.mem_union, not_or] at hℓb
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨cong n S m, m, PEmpty, inferInstance, PEmpty.elim, le_rfl, ?_, le_rfl, fun _ => le_rfl, fun _ _ => rfl,
      fun i => i.elim, fun j _ t _ z _ => ?_⟩
    · rw [Subgroup.subgroupOf_self]
      infer_instance
    · rw [TaylorWilesHighDegreeVanishing.kZeroQ p _ a j z, smul_zero]
  obtain ⟨w₀, hw₀, hmax⟩ := InteriorLevelAction.exists_w0 (Fact.out : p.Prime) hov m
  have hw₀S : w₀ ∈ S := hov hw₀
  have hc : cP w₀ ≠ w₀ := (hsp w₀ hw₀S).1
  have hcS : cP w₀ ∈ S := (hsp w₀ hw₀S).2
  have hwS : ∀ i, w i ∉ S := fun i => (hTW.off i).1
  have hwc : ∀ i, cP (w i) ≠ w i := fun i => (hTW.off i).2.1
  obtain ⟨J₁, lam, X, hFS⟩ := AutomorphicCohomology.fSEx_holds F w₀ n p k (m w₀) Fact.out hw₀ hn
  have hShp := ParahoricLevel.shp (M := p ^ e) (w := w) (J₀ := J₁) k hk deepAtPLevelNeat_holds hsp hwc hov hw₀ hdeep hFS.opn hFS.le
  obtain ⟨lam₁, hFS₁⟩ := InteriorLevelAction.cuspidalType_congr (ParahoricLevelPlaces.levelUpdatedAtPlace_self (S := S) (M := p ^ e) (w := w) (m := m)) ⟨lam, hFS⟩
  have hoff : ∀ v ∉ UnitaryTraceFormula.ovP F p, levelUpdatedAtPlace S (p ^ e) w m w₀ J₁ v = levelAwayFromPlace₂ S (p ^ e) w m₀ v := fun v hv => by
    have h1 : v ≠ w₀ := fun e => hv (e ▸ hw₀)
    have h2 : v ≠ cP w₀ := fun e => hv (e ▸ InteriorLevelAction.conjPlace_mem_placesOver₅ hw₀)
    rw [ParahoricLevelPlaces.levelUpdatedAtPlace_of_ne_of_ne_conj h1 h2]
    simp [levelAwayFromPlace₂, hm₀ v hv]
  obtain ⟨ρ, hρ⟩ := aRepEx_holds (Ol p) (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S (levelUpdatedAtPlace S (p ^ e) w m w₀ J₁)) p k
    (lam₁.comp (InteriorLevelAction.cmpHom hw₀S)) (Fact.out : p.Prime).pos
  have hKc : levelUpdatedAtPlace S (p ^ e) w m w₀ J₁ (cP w₀) = SymplecticTransfer.IntegralGLSubgroup (cP w₀) (Fin (2 * IwahoriModel.Rank.r)) := ParahoricLevelPlaces.levelUpdatedAtPlace_conj hc
  have hrest : ∀ v ∈ S, v ≠ w₀ → v ≠ cP w₀ → levelUpdatedAtPlace S (p ^ e) w m w₀ J₁ v = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * IwahoriModel.Rank.r) (m v) :=
    fun v hv h1 h2 => by rw [ParahoricLevelPlaces.levelUpdatedAtPlace_of_ne_of_ne_conj h1 h2]; simp [levelAwayFromPlace₂, hv]
  have hmc : ∀ v ∉ UnitaryTraceFormula.ovP F p, m (cP v) = m v := fun v hv => by
    have hcv : cP v ∉ UnitaryTraceFormula.ovP F p := fun h => hv (by have := InteriorLevelAction.conjPlace_mem_placesOver₅ h; rwa [InteriorLevelShape.cc] at this)
    rw [hm₀ _ hcv, hm₀ v hv, hm₀c]
  obtain ⟨ΓM, m', h1, h2, h3, h4, h5, hkill⟩ := hbad1 ℓ hℓ hℓb.1.1 hspl S _ hShp hoff k w₀ m lam₁ X
    (lam₁.comp (InteriorLevelAction.cmpHom hw₀S)) ρ hk hw₀ hFS₁ hKc (hmax _ (InteriorLevelAction.conjPlace_mem_placesOver₅ hw₀)) hrest hmc hdeep (fun γ h => rfl) hρ
  have hJQ := ParahoricLevel.isParahoricTaylorWilesLevel_levW (M := p ^ e) (m := m) (J₀ := J₁) hw₀S hcS hwS
  have hLev := ParahoricLevel.isLev (M := p ^ e) (w := w) hw₀S hcS hFS.opn hFS.le
  obtain ⟨aU, haU⟩ := hAct F p S q (p ^ e) w ϖ u Pq φ τ _ (fun v hv => (hsp v hv).2) hTW hJQ hLev
  obtain ⟨pr, hpr⟩ := siegelProjectionExists_holds (AutomorphicRepresentationsGL.FiniteAdeles₄ F)
  obtain ⟨hKeq, o, ho1, ho2⟩ := hSat F p S q (p ^ e) w ϖ u Pq φ τ _ aU a pr hBs.1.1 hsp hov hTW hJQ haU ha hpr
  have hgen := TaylorWilesSatakeAction.isGen_genericElementTaylorWiles haU hℓ hspl (GenericHeckeElement.not_mem_asIdeal_of_not_mem_primesBelowPlaces hℓ hℓb.2)
  obtain ⟨mm, x, hxU, hx⟩ := hbad2 ℓ hℓ hℓb.1.2 hspl S _ hShp hoff q (p ^ e) Eg w ϖ u Pq φ τ rfl hTW hJQ hE ι E₀ k (m w₀)
    w₀ lam₁ X (lam₁.comp (InteriorLevelAction.cmpHom hw₀S)) ρ aU hB hw₀ hFS₁ (fun x hx j hj => by
      rw [hKc]
      apply AutomorphicCohomology.ComponentCommutation.comp_int
      rw [hj.self]
      exact UnitaryTraceFormula.LocalRepresentationTraces.principalCongruenceSubgroup_le_maximalCompact₂ UnitaryTraceFormula.os0 _ (hFS₁.le hx)) (fun γ h => rfl) hρ haU
  refine ⟨ΓM, m', Fin mm, inferInstance, x, h1, h2, h3, h4, h5, hxU, fun j hj t ht z hz => ?_⟩
  by_cases hjd : j < n ^ 2 * d
  · have hlev2 : ArithmeticGroupCohomology.Level.triv (Ol p) (((AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (levelUpdatedAtPlace S (p ^ e) w m w₀ J₁)).K.comap
        (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype).map pr) = levelTaylorWiles p n q (p ^ e) S w := congrArg (ArithmeticGroupCohomology.Level.triv (Ol p)) hKeq
    obtain ⟨aM, ho2', hT⟩ := InteriorLevelAction.exists_act_of_level_eq₂ hlev2 (fun L b => (∀ t, b.op t - MonoidAlgebra.mapDomain pr (o t) ∈ L.ideal) ∧
        ∀ t' : HeckeRingUnitaryTaylorWiles p (2 * n) q n (addTaylorWilesPlaces S w), (∀ z ∈ IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp ΓM.subtype)).spanDownwardFamily
          (AutomorphicCohomology.coefficientModule b (1 : Representation (Ol p) ΓM (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp ΓM.subtype)) j, t' • z = 0) →
          ∀ z ∈ IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp ΓM.subtype)).spanDownwardFamily
            (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) ΓM (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp ΓM.subtype)) j,
            satakeTaylorWiles p n q (addTaylorWilesPlaces S w) w 0 t' • z = 0)
      (TaylorWilesSatakeAction.actionViaSatakeTaylorWiles a) ⟨ho2, fun t' ht z hz => interiorAnnihilationCongruence_holds₂ _ _ _ _ _ _ _ (levelTaylorWiles p n q (p ^ e) S w) a (TaylorWilesSatakeAction.actionViaSatakeTaylorWiles a)
        _ _ _ j _ t' (by show a.op (satakeTaylorWiles p n q (addTaylorWilesPlaces S w) w 0 t') - a.op (satakeTaylorWiles p n q (addTaylorWilesPlaces S w) w 0 t') ∈ _
                         rw [sub_self]; exact zero_mem _) ht z hz⟩
    have hq' : j < AutomorphicCohomology.middleDegree F := by rw [AutomorphicCohomology.middleDegree, hd]; exact hjd
    refine InteriorAnnihilatorPower.killPow (satakeTaylorWiles p n q (addTaylorWilesPlaces S w) w 0) ((p : HeckeRingUnitaryTaylorWiles p (2 * n) q n (addTaylorWilesPlaces S w)) * genericElementTaylorWiles p (addTaylorWilesPlaces S w) q ℓ)
      (2 * genericElementTaylorWiles p (addTaylorWilesPlaces S w) q ℓ ^ (2 * N₁ + 1)) (scaledVanishingIdeal x ^ (1 + q * ((2 * n).factorial - 1))) (2 * N₁ + 2) (by omega)
      (IwahoriGeneratorDivisibility.dvdGenA p _ N₁ (TwoFactorDivisibility.twoDvd p)) _ (fun Q hQ y hy => ?_) t
      (GenericElementIdealInclusion.ideal_le p (addTaylorWilesPlaces S w) w ℓ (scaledVanishingIdeal x) _ _ (by omega) ht) z hz
    have hk2 := hkill (HeckeRingUnitaryTaylorWiles p (2 * n) q n (addTaylorWilesPlaces S w)) aU o pr aM (genericElementTaylorWiles p (addTaylorWilesPlaces S w) q ℓ) (genericElementTaylorWiles p (addTaylorWilesPlaces S w) q ℓ * Q)
      hpr hgen ho1 ho2' (hx Q hQ) j hq'
    rw [show (2 : HeckeRingUnitaryTaylorWiles p (2 * n) q n (addTaylorWilesPlaces S w)) * genericElementTaylorWiles p (addTaylorWilesPlaces S w) q ℓ ^ (2 * N₁ + 1) * Q =
      2 * genericElementTaylorWiles p (addTaylorWilesPlaces S w) q ℓ ^ (2 * N₁) * (genericElementTaylorWiles p (addTaylorWilesPlaces S w) q ℓ * Q) by ring]
    exact hT _ hk2 y hy
  · rw [TaylorWilesHighDegreeVanishing.intHiQ n hF (hGeo n) p S (addTaylorWilesPlaces S w) w d k j m m' ΓM a hn hd hsp hov hdeep h1 h3 (by omega) z, smul_zero]
end WeightedShifting
end
end
