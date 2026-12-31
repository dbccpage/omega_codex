import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.FlagStabiliserStatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.PerfectPairingCharacterModule
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.AlgebraicLatticeFiltration
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.DeepLevelOperators
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.LocalOperators
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.MatrixIntegrality
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.OrbitDecomposition
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.RingComparison
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.DimensionShiftingFiltration
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.Assembly.LocalGlobalCompatibility.GaloisPointsFromVanishing
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace FlagKillingAssembly
open StabiliserLevelStatements
theorem flag_stabiliser_killing_of_orbits (hO : PlaceProjectionOrbitDecomposition) (hZ : OperatorsSupportedOffAuxiliaryPlaces) (hK : LevelPairAndProjection) (hS : CosetStabiliserKilledByPower) : DeepLevelFlagStatements.FlagStabiliserKilledByPower := by
  intro n B
  refine ⟨B + 1, ?_⟩
  intro F _ _ p _ q M k S m m' w ϖ u Pq φ τ a Γ Fl A' I₃ hSc hTW hQ hG hΓ1 hΓ2 hm' hFK hne hpr hch j hj
  obtain ⟨e, he1, he2, he3, -⟩ := IntegralDuality.partGL F n (addTaylorWilesPlaces S w \ S)
  have hP : IsProjQ (addTaylorWilesPlaces S w \ S) e := ⟨he1, he2, he3⟩
  obtain ⟨hK1, hK2⟩ := hK F p n q M S w e hP
  have key : ∀ t' ∈ I₃ ^ (B + 1), ∀ y : groupCohomology (Rep.res (flagStabiliserIn Γ Fl).subtype
      (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype))) j,
      (rename Sum.inl t' : HeckeRingGLTaylorWiles p n q (addTaylorWilesPlaces S w)) • y = 0 := by
    intro t' ht' y
    obtain ⟨z, hz, hza, hzA⟩ := hZ F p n q M S w ϖ u a A' e hP hQ hG t'
    exact hO (Ol p) (HeckeRingGLTaylorWiles p n q (addTaylorWilesPlaces S w)) (HeckeRingGLAwayS p n (addTaylorWilesPlaces S w)) (flagStabiliserIn Γ Fl) (ArithmeticGroupCohomology.GLa F n) (Ok p k) (flagStabiliserToAdelic Γ Fl)
      (levelTaylorWiles p n q M S w).K (hyperspecialAwayLevel p n (addTaylorWilesPlaces S w)).K e a A' 1 {x | e x = x} _ t' z j he2 he3 hK1 hK2 hz hza hzA
      (fun x hx => hx) (fun g => ⟨1, e g, he2 g, by simp⟩)
      (fun x hx => hS F p n q M k B S m m' w ϖ u Pq φ τ Γ Fl A' I₃ e x hSc hTW hG hΓ1 hΓ2 hm' hFK hne hpr hch hP hx j hj t' ht') y
  intro t ht y
  rw [← Ideal.map_pow] at ht
  have hle : (I₃ ^ (B + 1)).map (rename Sum.inl : HeckeRingGLAwayS p n (addTaylorWilesPlaces S w) →ₐ[Ol p] HeckeRingGLTaylorWiles p n q (addTaylorWilesPlaces S w)) ≤
      Module.annihilator (HeckeRingGLTaylorWiles p n q (addTaylorWilesPlaces S w)) (groupCohomology (Rep.res (flagStabiliserIn Γ Fl).subtype
        (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype))) j) := by
    rw [Ideal.map_le_iff_le_comap]
    intro t' ht'
    exact Module.mem_annihilator.2 (key t' ht')
  exact Module.mem_annihilator.1 (hle ht) y
end FlagKillingAssembly
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace WeakApproximationFixedComponents
open StabiliserLevelStatements GeometricKillingProduct
variable {F : Fld} [NumberField F] [IsCMField F]
theorem kmQ (hKK : PrincipalCongruenceLeKOne) {q : ℕ} (S : Finset (Pl F)) (w : Fin q → Pl F) (n M : ℕ) (v : Pl F) :
    UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v n 1 ≤ (if v ∈ S then ⊤ else if ∃ i, w i = v then NormFunctor.IwahoriPowerSubgroup (v := v) n M else SymplecticTransfer.IntegralGLSubgroup v (Fin n)) := by
  split_ifs
  · exact le_top
  · exact hKK F v n M
  · exact UnitaryTraceFormula.LocalOperatorTraces.principalCongruenceSubgroup_le_maximalCompact₃ UnitaryTraceFormula.os0 v n 1
theorem cmpFix {n : ℕ} {Q : Finset (Pl F)} {e : ArithmeticGroupCohomology.GLa F n →* ArithmeticGroupCohomology.GLa F n} (hP : IsProjQ Q e) {x : ArithmeticGroupCohomology.GLa F n}
    (hx : e x = x) {v : Pl F} (hv : v ∉ Q) : ArithmeticGroupCohomology.localComponentGL v x = 1 := by
  rw [← hx, hP.1, if_neg hv]
theorem weakAp (hKK : PrincipalCongruenceLeKOne) (p : ℕ) [Fact p.Prime] (n q M : ℕ) (S : Finset (Pl F)) (m' : Pl F → ℕ) (w : Fin q → Pl F)
    (e : ArithmeticGroupCohomology.GLa F n →* ArithmeticGroupCohomology.GLa F n) (hP : IsProjQ (addTaylorWilesPlaces S w \ S) e) (x : ArithmeticGroupCohomology.GLa F n) (hx : e x = x) :
    ∃ g : ArithmeticGroupCohomology.GLq F n, g ∈ cong n S m' ∧ x⁻¹ * e (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n g) ∈ (levelTaylorWiles p n q M S w).K := by
  obtain ⟨e₂, h21, -, -, h24⟩ := IntegralDuality.partGL F n (addTaylorWilesPlaces S w)
  let J : ∀ v : Pl F, Subgroup (GL (Fin n) (Fv F v)) := fun v => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v n (if v ∈ S then m' v else 1)
  have hL := GeneralLinearProductLevel.isLevel_prodGL_localLevel (n := n) (addTaylorWilesPlaces S w) (J := J)
    (fun v _ => ⟨UnitaryTraceFormula.LocalOperatorTraces.isOpen_principalCongruenceSubgroup₄ UnitaryTraceFormula.os0 v n _, UnitaryTraceFormula.LocalOperatorTraces.principalCongruenceSubgroup_le_maximalCompact₃ UnitaryTraceFormula.os0 v n _⟩)
  obtain ⟨γ, hγ⟩ := h24 _ hL x
  have hc : ∀ v ∈ addTaylorWilesPlaces S w, ArithmeticGroupCohomology.localComponentGL v (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n γ) * ArithmeticGroupCohomology.localComponentGL v x ∈ J v := by
    intro v hv
    have := (memProd _ _).1 hγ v
    rw [h21, if_pos hv, map_mul] at this
    simpa [GeneralLinearProductLevel.levelHyperspecialOutside, hv] using this
  refine ⟨γ⁻¹, ?_, ?_⟩
  · simp only [cong, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.coe_comp, Function.comp_apply]
    intro v hv
    have h := hc v (by simp [addTaylorWilesPlaces, hv])
    rw [cmpFix hP hx (fun h => (Finset.mem_sdiff.1 h).2 hv), mul_one] at h
    simp only [J, if_pos hv] at h
    rw [map_inv, map_inv]
    exact inv_mem h
  · simp only [levelTaylorWiles, ArithmeticGroupCohomology.Level.triv, memProd]
    intro v
    rw [map_mul, map_inv, hP.1, map_inv]
    by_cases hv : v ∈ addTaylorWilesPlaces S w \ S
    · rw [if_pos hv]
      have h := hc v (Finset.mem_sdiff.1 hv).1
      simp only [J, if_neg (Finset.mem_sdiff.1 hv).2] at h
      rw [map_inv, ← mul_inv_rev]
      exact inv_mem (kmQ hKK S w n M v h)
    · rw [if_neg hv, cmpFix hP hx hv, inv_one, one_mul]
      exact Subgroup.one_mem _
end WeakApproximationFixedComponents
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace CongruenceSubgroupMembership
open StabiliserLevelStatements GeometricKillingProduct WeakApproximationFixedComponents
variable {F : Fld} [NumberField F] [IsCMField F]
theorem memCong (n : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ) (γ : ArithmeticGroupCohomology.GLq F n) :
    γ ∈ cong n S m ↔ ∀ v ∈ S, ArithmeticGroupCohomology.localComponentGL v (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n γ) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v n (m v) := by
  simp [cong, Subgroup.mem_iInf]
theorem exists_eq_or_eq_conj_of_mem_addQ_sdiff {q : ℕ} {S : Finset (Pl F)} {w : Fin q → Pl F} {v : Pl F} (h : v ∈ addTaylorWilesPlaces S w \ S) :
    ∃ i, v = w i ∨ v = cP (w i) := by
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 h
  simp only [addTaylorWilesPlaces, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h1
  rcases h1 with (h | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact absurd h h2
  · exact ⟨i, Or.inl rfl⟩
  · exact ⟨i, Or.inr rfl⟩
theorem gam1 (hKK : PrincipalCongruenceLeKOne) (p : ℕ) [Fact p.Prime] (n q M : ℕ) (S : Finset (Pl F)) (m m' : Pl F → ℕ)
    (w : Fin q → Pl F) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (e : ArithmeticGroupCohomology.GLa F n →* ArithmeticGroupCohomology.GLa F n) (hP : IsProjQ (addTaylorWilesPlaces S w \ S) e)
    (hΓ1 : cong n S m' ≤ Γ) (hΓ2 : Γ ≤ cong n S m) (hm' : ∀ i, m' (w i) = 1 ∧ m' (cP (w i)) = 1) :
    cong n (addTaylorWilesPlaces S w) m' ≤ Γ ⊓ (levelTaylorWiles p n q M S w).K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n)) ∧
      Γ ⊓ (levelTaylorWiles p n q M S w).K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n)) ≤ cong n (addTaylorWilesPlaces S w) (fun _ => 0) := by
  constructor
  · intro δ hδ
    rw [memCong] at hδ
    refine ⟨hΓ1 ((memCong _ _ _ _).2 fun v hv => hδ v (by simp [addTaylorWilesPlaces, hv])), ?_⟩
    show e (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n δ) ∈ (levelTaylorWiles p n q M S w).K
    simp only [levelTaylorWiles, ArithmeticGroupCohomology.Level.triv, memProd]
    intro v
    rw [hP.1]
    by_cases hv : v ∈ addTaylorWilesPlaces S w \ S
    · rw [if_pos hv]
      have h := hδ v (Finset.mem_sdiff.1 hv).1
      obtain ⟨i, hi | hi⟩ := exists_eq_or_eq_conj_of_mem_addQ_sdiff hv
      · rw [hi, (hm' i).1] at h; rw [hi]; exact kmQ hKK S w n M _ h
      · rw [hi, (hm' i).2] at h; rw [hi]; exact kmQ hKK S w n M _ h
    · rw [if_neg hv]; exact Subgroup.one_mem _
  · rintro δ ⟨h1, h2⟩
    rw [memCong]
    intro v hv
    by_cases hS : v ∈ S
    · exact UnitaryTraceFormula.LocalOperatorTraces.antitone_Km UnitaryTraceFormula.os0 v n (Nat.zero_le _) (((memCong _ _ _ _).1 (hΓ2 h1)) v hS)
    · have hQ : v ∈ addTaylorWilesPlaces S w \ S := Finset.mem_sdiff.2 ⟨hv, hS⟩
      have h2' : e (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n δ) ∈ (levelTaylorWiles p n q M S w).K := h2
      simp only [levelTaylorWiles, ArithmeticGroupCohomology.Level.triv, memProd] at h2'
      have h := h2' v
      rw [hP.1, if_pos hQ, if_neg hS] at h
      rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, SymplecticTransfer.principalCongruenceSubgroupGL_zero]
      split_ifs at h
      · exact KOneLeviProjection.kone_integralGL v n M h
      · exact h
end CongruenceSubgroupMembership
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace StabiliserKilling
open StabiliserLevelStatements
theorem cosetStabiliserKilledByPower_of_congruence_le (hKK : PrincipalCongruenceLeKOne) : CosetStabiliserKilledByPower := by
  intro F _ _ p _ n q M k B S m m' w ϖ u Pq φ τ Γ Fl A' I₃ e x hSc hTW hG hΓ1 hΓ2 hm' hFK hne hpr hch hP hx j hj t ht
  have hW := WeakApproximationFixedComponents.weakAp hKK p n q M S m' w e hP x hx
  cases hW with
  | intro g hg0 =>
  have hgc := hg0.1
  have hgx := hg0.2
  have hg : g ∈ Γ := hΓ1 hgc
  have hb := CongruenceSubgroupMembership.gam1 hKK p n q M S m m' w Γ e hP hΓ1 hΓ2 hm'
  have hf := TranslatedFlagStabiliser.flT_nonempty_proper_chain g hne hpr hch
  have hFS := WeightedShifting.flagStd_holds F p n (addTaylorWilesPlaces S w) m' (Γ ⊓ (levelTaylorWiles p n q M S w).K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))) A' k j (TranslatedFlagStabiliser.flT g Fl)
    hG hb.1 hb.2 hf.1 hf.2.1 hf.2.2
  have hσ1 := hFS.choose_spec.1
  have hσ2 := hFS.choose_spec.2.1
  have hσ := hFS.choose_spec.2.2
  have hK3 := hσ I₃ (fun j' hj' => hFK hFS.choose hσ1 hσ2 j' (hj'.trans hj))
  have ht' : t ∈ I₃ ^ (j + 1) := Ideal.pow_le_pow_right (by omega) ht
  have k1 : ∀ y : AutomorphicCohomology.coefficientCohomology A' ((1 : Representation (Ol p) ↥(Γ ⊓ (levelTaylorWiles p n q M S w).K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))) (Ok p k)).comp (IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp (Γ ⊓ (levelTaylorWiles p n q M S w).K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))).subtype) ↑(TranslatedFlagStabiliser.flT g Fl)).subtype)
      (((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp (Γ ⊓ (levelTaylorWiles p n q M S w).K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))).subtype).comp (IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp (Γ ⊓ (levelTaylorWiles p n q M S w).K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))).subtype) ↑(TranslatedFlagStabiliser.flT g Fl)).subtype) j, t • y = 0 := fun y => hK3 t ht' y
  have k2 : ∀ y : HeckeCohomologyGL p A' ((IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp (Γ ⊓ (levelTaylorWiles p n q M S w).K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))).subtype) ↑(TranslatedFlagStabiliser.flT g Fl)).map (Γ ⊓ (levelTaylorWiles p n q M S w).K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))).subtype) k j, t • y = 0 := by
    refine KillingTransfer.killTr A' _ _ _ _ (Subgroup.equivMapOfInjective (IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp (Γ ⊓ (levelTaylorWiles p n q M S w).K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))).subtype) ↑(TranslatedFlagStabiliser.flT g Fl)) (Γ ⊓ (levelTaylorWiles p n q M S w).K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))).subtype (Γ ⊓ (levelTaylorWiles p n q M S w).K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))).subtype_injective).symm
      (fun c => ?_) (fun c => rfl) j t k1
    conv_rhs => rw [← MulEquiv.apply_symm_apply (Subgroup.equivMapOfInjective (IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp (Γ ⊓ (levelTaylorWiles p n q M S w).K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))).subtype) ↑(TranslatedFlagStabiliser.flT g Fl)) (Γ ⊓ (levelTaylorWiles p n q M S w).K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))).subtype (Γ ⊓ (levelTaylorWiles p n q M S w).K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))).subtype_injective) c]
    rfl
  have k3 : ∀ y : HeckeCohomologyGL p A' (((IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp (Γ ⊓ (levelTaylorWiles p n q M S w).K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))).subtype) ↑(TranslatedFlagStabiliser.flT g Fl)).map (Γ ⊓ (levelTaylorWiles p n q M S w).K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))).subtype).map (MulAut.conj g).toMonoidHom) k j, t • y = 0 := by
    intro y
    let E := (WeightedShifting.conjugationCohomologyEquiv_holds F p n (addTaylorWilesPlaces S w) A' ((IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp (Γ ⊓ (levelTaylorWiles p n q M S w).K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))).subtype) ↑(TranslatedFlagStabiliser.flT g Fl)).map (Γ ⊓ (levelTaylorWiles p n q M S w).K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))).subtype) g k j).some
    have h1 := k2 (E y)
    have h2 := congrArg E.symm h1
    rwa [map_smul, LinearEquiv.symm_apply_apply, map_zero] at h2
  rw [← TranslatedFlagStabiliser.stabEq Γ Fl (levelTaylorWiles p n q M S w).K e x g hg hgx] at k3
  exact KillingTransfer.killTr A' _ _ _ _ ((Subgroup.equivMapOfInjective (componentConjugateStabiliser (flagStabiliserToAdelic Γ Fl) e (levelTaylorWiles p n q M S w).K x) (flagStabiliserIn Γ Fl).subtype
      (flagStabiliserIn Γ Fl).subtype_injective).trans (Subgroup.equivMapOfInjective ((componentConjugateStabiliser (flagStabiliserToAdelic Γ Fl) e (levelTaylorWiles p n q M S w).K x).map (flagStabiliserIn Γ Fl).subtype) Γ.subtype
      Γ.subtype_injective)) (fun s => rfl) (fun s => rfl) j t k3
end StabiliserKilling
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
theorem flagStabiliserKilledByPower_holds (hO : PlaceProjectionOrbitDecomposition) : DeepLevelFlagStatements.FlagStabiliserKilledByPower :=
  FlagKillingAssembly.flag_stabiliser_killing_of_orbits hO OffSupportVanishing.offZ GeometricKillingProduct.levelPairAndProjection_holds (StabiliserKilling.cosetStabiliserKilledByPower_of_congruence_le PrincipalCongruenceInclusion.kmKone)
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem flagStabiliserKilledByPower_main : DeepLevelFlagStatements.FlagStabiliserKilledByPower := flagStabiliserKilledByPower_holds placeProjectionOrbitDecomposition_holds
theorem deepX_of (hI : ∀ n, 0 < n → DeepLevelInteriorClasses n) : ∀ n, 0 < n → DeepLevelAllClasses n :=
  deepXOf_holds flagStabiliserKilledByPower_main hI IntegralDuality.bdK nilI_holds IntegralDuality.shP IntegralDuality.partGL flagStd_holds
theorem deepG_of (hI : ∀ n, 0 < n → DeepLevelInteriorClasses n) : ∀ n, 0 < n → DeepLevelClassesAllTwists n :=
  fun n hn => deepGOf_holds twK_main n hn (deepX_of hI n hn)
end WeightedShifting
end
