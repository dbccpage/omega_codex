import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.LowAndHighDegrees
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LeviProjection
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.PerfectPairingCharacterModule
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitaryU22.SphericalOperators
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GeneralLinearFaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriFaces.CellFiltration
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.TensorLatticeStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.SplitComponents
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.UnitaryOperators.GenericElement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.ConjugateIwahori
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.SupercuspidalTypeLevel
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.PlacesUnderEmbeddings
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel.VH (UUq UUa rationalToAdelicUnitary₂ unitaryLocalComponent ix4)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace DeepLevelNeat

theorem ent [IwahoriModel.Rank] {F : Fld} [NumberField F] [IsCMField F] (w : Pl F) (y : UUa F) (p q) :
    AutomorphicRepresentationsGL.ev w (y.1.val p q) = (unitaryLocalComponent w y).val (ix4 p) (ix4 q) := by
  show AutomorphicRepresentationsGL.ev w (y.1.val p q) = (y.1.val.map (AutomorphicRepresentationsGL.ev w)) (ix4.symm (ix4 p)) (ix4.symm (ix4 q))
  simp

theorem eq_one [IwahoriModel.Rank] {F : Fld} [NumberField F] [IsCMField F] (w : Pl F) (γ : UUq F)
    (h : unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ) = 1) : γ = 1 := by
  refine Subtype.ext (Units.ext (Matrix.ext fun p q => (algebraMap F (Fv F w)).injective ?_))
  have := congrArg (fun x : GL (Fin (2 * IwahoriModel.Rank.r)) (Fv F w) => x.val (ix4 p) (ix4 q)) h
  rw [← ent] at this
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · simp [Matrix.one_apply]

theorem deepLevelNeat_holds : NeatInteriorStatements.DeepAtPLevelNeat := by
  intro _ F _ _ p _ k J m hk hc hm hJ g γ h hf
  have hp : p.Prime := Fact.out
  have key : ∀ u ∈ UnitaryTraceFormula.ovP F p, J u ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u (2 * IwahoriModel.Rank.r) (m u) → γ = 1 := by
    intro u hu hJu
    have h1 : unitaryLocalComponent u (g⁻¹ * rationalToAdelicUnitary₂ F γ * g) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u (2 * IwahoriModel.Rank.r) (m u) :=
      hJu (Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 h u))
    have h2 := ((((UnitaryTraceFormula.os0 F u (2 * IwahoriModel.Rank.r)).2.2.2.2.2.1 _).2.2.1 _).1 h1).2
    have q1 : 1 ≤ SymplecticTransfer.qv u := by unfold SymplecticTransfer.qv; exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm u).le
    have hmu : Module.finrank ℚ F ≤ m u := le_trans (Nat.le_mul_of_pos_left _ hk) (hm u hu)
    have h3 := IntegralDuality.congruenceTorsionFree_holds₂ F (Fin (2 * IwahoriModel.Rank.r)) u p _ hp hu (fun i j => Valued.toNormedField.norm_le_iff.1 ((h2 i j).trans (by
      rw [norm_pow]
      exact le_trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ q1) hmu)
        (ConjugatePlacePrimeNorm.norm_p2 u hp hu (hc u hu)))))
      ((unitaryLocalComponent u).isOfFinOrder (by
        have := (MulAut.conj g⁻¹).toMonoidHom.isOfFinOrder ((rationalToAdelicUnitary₂ F).isOfFinOrder hf)
        simpa using this))
    have h4 : unitaryLocalComponent u (rationalToAdelicUnitary₂ F γ) = 1 := by
      rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one] at h3
      exact mul_eq_right.1 h3.symm
    exact eq_one u γ h4
  obtain ⟨w, hw⟩ := AutomorphicCohomology.CongruenceLevelIdempotent.exists_place_over_prime₂ (F := F) hp
  rcases hJ w hw with h' | h'
  · exact key w hw h'
  · exact key (cP w) (DerivedPatching.HeckePolynomialMap.conjPlace_mem_placesOver₈ hw) h'

end DeepLevelNeat
end WeightedShifting
end
end
section
namespace WeightedShifting

theorem interiorAnnihilationCongruence_holds₂ : NeatInteriorStatements.InteriorAnnihilationCongruence := InteriorAnnihilationCongruenceProof.interiorAnnihilationCongruence_holds

theorem deepAtPLevelNeat_holds : NeatInteriorStatements.DeepAtPLevelNeat := DeepLevelNeat.deepLevelNeat_holds

theorem padA_holds : SiegelDatumStatements.CoefficientPadicContinuity := FacePadding.pad_a

end WeightedShifting
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open IwahoriModel (Rank)
open IwahoriModel.VH (unitaryLocalComponent rationalToAdelicUnitary₂)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace WeightedShifting.NeatLevelShape
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
def levelUpdatedAtConjugatePair (iw : Prop) (a : Pl F) (S : Finset (Pl F)) (m : Pl F → ℕ) (w₀ : Pl F)
    (J₀ : Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀)) : AutomorphicCohomology.LocalLevelFamily F :=
  Function.update (Function.update (WeightedLevelShape.lev S m w₀ J₀) a (unitaryLocalLevel iw a)) (cP a) (SymplecticTransfer.IntegralGLSubgroup (cP a) (Fin (2 * Rank.r)))
variable {iw : Prop} {a : Pl F} {S : Finset (Pl F)} {m : Pl F → ℕ} {w₀ : Pl F} {J₀ : Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀)}
theorem levelUpdatedAtConjugatePair_conj : levelUpdatedAtConjugatePair iw a S m w₀ J₀ (cP a) = SymplecticTransfer.IntegralGLSubgroup (cP a) (Fin (2 * Rank.r)) := by simp [levelUpdatedAtConjugatePair]
theorem levelUpdatedAtConjugatePair_self (hc : cP a ≠ a) : levelUpdatedAtConjugatePair iw a S m w₀ J₀ a = unitaryLocalLevel iw a := by
  simp [levelUpdatedAtConjugatePair, hc.symm]
theorem levelUpdatedAtConjugatePair_of_ne {w : Pl F} (h : w ≠ a) (h' : w ≠ cP a) : levelUpdatedAtConjugatePair iw a S m w₀ J₀ w = WeightedLevelShape.lev S m w₀ J₀ w := by
  simp [levelUpdatedAtConjugatePair, h, h']
theorem unitaryLocalLevel_loc (w : Pl F) : IsOpen (unitaryLocalLevel iw w : Set (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w)) ∧
    unitaryLocalLevel iw w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  unfold unitaryLocalLevel
  split_ifs
  · exact ⟨UnitaryCusps.IwahoriOpenLevel.isOpen_iwahori₅ w _, UnitaryCusps.IwahoriOpenLevel.iwahori_le_integralGL₁₁ w _⟩
  · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
theorem levelUpdatedAtConjugatePair_isOpen_and_le (hw₀S : w₀ ∈ S) (ha : w₀ ≠ a) (hca : w₀ ≠ cP a) (hJ₀o : IsOpen (J₀ : Set (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀)))
    (hJ₀ : J₀ ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * Rank.r) (m w₀)) (w : Pl F) :
    IsOpen (levelUpdatedAtConjugatePair iw a S m w₀ J₀ w : Set (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w)) ∧ levelUpdatedAtConjugatePair iw a S m w₀ J₀ w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  by_cases h1 : w = cP a
  · subst h1; rw [levelUpdatedAtConjugatePair_conj]; exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
  by_cases h2 : w = a
  · subst h2; rw [levelUpdatedAtConjugatePair_self (fun e => h1 e.symm)]; exact unitaryLocalLevel_loc w
  rw [levelUpdatedAtConjugatePair_of_ne h2 h1]
  exact WeightedLevelShape.lev_loc hw₀S hJ₀o hJ₀ w
theorem levelUpdatedAtConjugatePair_of_not_mem (hw₀S : w₀ ∈ S) (haS : a ∈ S) (hcaS : cP a ∈ S) {w : Pl F} (hw : w ∉ S) :
    levelUpdatedAtConjugatePair iw a S m w₀ J₀ w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  have h1 : w ≠ a := fun e => hw (e ▸ haS)
  have h2 : w ≠ cP a := fun e => hw (e ▸ hcaS)
  rw [levelUpdatedAtConjugatePair_of_ne h1 h2, WeightedLevelShape.lev_off hw₀S hw]
theorem neat_prodUU_of_le_Km {p : ℕ} [Fact p.Prime] {k : ℕ} {J : AutomorphicCohomology.LocalLevelFamily F} (hk : 0 < k) (hw₀ : w₀ ∈ UnitaryTraceFormula.ovP F p) (hc : cP w₀ ≠ w₀)
    (hm : k * Module.finrank ℚ F ≤ m w₀) (hJ : J w₀ ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * IwahoriModel.Rank.r) (m w₀)) :
    ArithmeticGroupCohomology.IsTorsionFreeLevel (IwahoriModel.VH.rationalToAdelicUnitary₂ F) (IwahoriModel.VH.unitaryProductLevel₂ J) := by
  intro g γ h hf
  have hp : p.Prime := Fact.out
  have h1 : unitaryLocalComponent w₀ (g⁻¹ * rationalToAdelicUnitary₂ F γ * g) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * IwahoriModel.Rank.r) (m w₀) :=
    hJ (Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 h w₀))
  have h2 := ((((UnitaryTraceFormula.os0 F w₀ (2 * IwahoriModel.Rank.r)).2.2.2.2.2.1 _).2.2.1 _).1 h1).2
  have q1 : 1 ≤ SymplecticTransfer.qv w₀ := by unfold SymplecticTransfer.qv; exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w₀).le
  have hmu : Module.finrank ℚ F ≤ m w₀ := le_trans (Nat.le_mul_of_pos_left _ hk) hm
  have h3 := IntegralDuality.congruenceTorsionFree_holds₂ F (Fin (2 * IwahoriModel.Rank.r)) w₀ p _ hp hw₀ (fun i j => Valued.toNormedField.norm_le_iff.1 ((h2 i j).trans (by
    rw [norm_pow]
    exact le_trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ q1) hmu)
      (ConjugatePlacePrimeNorm.norm_p2 w₀ hp hw₀ hc))))
    ((unitaryLocalComponent w₀).isOfFinOrder (by
      have := (MulAut.conj g⁻¹).toMonoidHom.isOfFinOrder ((rationalToAdelicUnitary₂ F).isOfFinOrder hf)
      simpa using this))
  have h4 : unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ F γ) = 1 := by
    rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one] at h3
    exact mul_eq_right.1 h3.symm
  exact DeepLevelNeat.eq_one w₀ γ h4
theorem shape_deepLevel {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : 0 < k) (hsp : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S)
    (hov : UnitaryTraceFormula.ovP F p ⊆ S) (hw₀ : w₀ ∈ UnitaryTraceFormula.ovP F p) (ha : a ∈ UnitaryTraceFormula.ovP F p) (h0a : w₀ ≠ a) (h0ca : w₀ ≠ cP a)
    (hdeep : k * Module.finrank ℚ F ≤ m w₀)
    (hJ₀o : IsOpen (J₀ : Set (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀))) (hJ₀ : J₀ ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * Rank.r) (m w₀)) :
    AutomorphicCohomology.LevelShape p S S (levelUpdatedAtConjugatePair iw a S m w₀ J₀) := by
  have hw₀S : w₀ ∈ S := hov hw₀
  have haS : a ∈ S := hov ha
  have hcaS : cP a ∈ S := (hsp a haS).2
  refine ⟨⟨levelUpdatedAtConjugatePair_isOpen_and_le hw₀S h0a h0ca hJ₀o hJ₀, S.finite_toSet.subset fun w hw => ?_⟩, fun w hw => levelUpdatedAtConjugatePair_of_not_mem hw₀S haS hcaS hw, hsp,
    subset_rfl, fun w => ⟨fun h => ?_, fun h => (hsp w h).2⟩, hov, ?_⟩
  · by_contra hS
    exact hw (levelUpdatedAtConjugatePair_of_not_mem hw₀S haS hcaS hS)
  · have := (hsp _ h).2
    rwa [WeightedLevelShape.cc] at this
  · refine neat_prodUU_of_le_Km (p := p) hk hw₀ (hsp w₀ hw₀S).1 hdeep ?_
    rw [levelUpdatedAtConjugatePair_of_ne h0a h0ca, WeightedLevelShape.lev_w0]
    exact hJ₀
end WeightedShifting.NeatLevelShape
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (unitaryLocalComponent rationalToAdelicUnitary₂ UUa IsLocalUnitaryEmbedding unitaryProductLevel₂)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace WeightedShifting.IsotypicFixedVectors
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
theorem fix_at {iw : Prop} {a w₀ : Pl F} {J : AutomorphicCohomology.LocalLevelFamily F} {L : ArithmeticGroupCohomology.Level ℂ (UUa F)} {σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (2 * Rank.r)) a)}
    (hca : cP a ≠ a) (hK : L.K = unitaryProductLevel₂ J) (hχ : ∀ x : L.K, unitaryLocalComponent w₀ x.1 = 1 → L.χ x = 1)
    (hJa : J a = unitaryLocalLevel iw a) (hJc : J (cP a) = SymplecticTransfer.IntegralGLSubgroup (cP a) (Fin (2 * Rank.r))) (h0a : w₀ ≠ a) (h0ca : w₀ ≠ cP a)
    (hiso : ∀ e, IsLocalUnitaryEmbedding a e → ∃ y, y ≠ 0 ∧ AutomorphicCohomology.IsoAt L e σ y) : AutomorphicRepresentationsGL.Fixes σ (iwahoriOrHyperspecialLevel₂ iw (2 * Rank.r) a) := by
  obtain ⟨y, hy, hI⟩ := hiso _ (AutomorphicCohomology.PlacesOverPrimeDoubleCosets.isLocUU_jw hca)
  refine ⟨y, hy, fun z hz => ?_⟩
  have hz' : z ∈ unitaryLocalLevel iw a := hz
  have hm : AutomorphicCohomology.UnitaryHeckeGenerators.jw a z ∈ L.K := by
    rw [hK]
    refine Subgroup.mem_iInf.2 fun u => ?_
    show unitaryLocalComponent u _ ∈ J u
    by_cases h1 : u = a
    · subst h1; rw [(AutomorphicCohomology.PlacesOverPrimeDoubleCosets.isLocUU_jw hca).self, hJa]; exact hz'
    by_cases h2 : u = cP a
    · subst h2; rw [hJc]
      exact AutomorphicCohomology.SplitPairComponents.component_conjPlace_mem_integralGL (by rw [(AutomorphicCohomology.PlacesOverPrimeDoubleCosets.isLocUU_jw hca).self]; exact (NeatLevelShape.unitaryLocalLevel_loc a).2 hz')
    · rw [(AutomorphicCohomology.PlacesOverPrimeDoubleCosets.isLocUU_jw hca).other z u h1 h2]; exact one_mem _
  have h1 : L.χ ⟨_, hm⟩ = 1 := hχ _ ((AutomorphicCohomology.PlacesOverPrimeDoubleCosets.isLocUU_jw hca).other z w₀ h0a h0ca)
  rw [hI z hm, h1, Units.val_one, one_smul]
theorem fixes_iwahoriOrHyperspecialLevel_conj {iw : Prop} {a w₀ : Pl F} {J : AutomorphicCohomology.LocalLevelFamily F} {L : ArithmeticGroupCohomology.Level ℂ (UUa F)} {σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (2 * Rank.r)) (cP a))}
    (hca : cP a ≠ a) (hK : L.K = unitaryProductLevel₂ J) (hχ : ∀ x : L.K, unitaryLocalComponent w₀ x.1 = 1 → L.χ x = 1)
    (hJa : J a = unitaryLocalLevel iw a) (hJc : J (cP a) = SymplecticTransfer.IntegralGLSubgroup (cP a) (Fin (2 * Rank.r))) (h0a : w₀ ≠ a) (h0ca : w₀ ≠ cP a)
    (hiso : ∀ e, IsLocalUnitaryEmbedding (cP a) e → ∃ y, y ≠ 0 ∧ AutomorphicCohomology.IsoAt L e σ y) : AutomorphicRepresentationsGL.Fixes σ (iwahoriOrHyperspecialLevel₂ iw (2 * Rank.r) (cP a)) := by
  have hcc : cP (cP a) = a := WeightedLevelShape.cc a
  have hc2 : cP (cP a) ≠ cP a := by rw [hcc]; exact hca.symm
  have hj := AutomorphicCohomology.PlacesOverPrimeDoubleCosets.isLocUU_jw hc2
  obtain ⟨y, hy, hI⟩ := hiso _ hj
  refine ⟨y, hy, fun z hz => ?_⟩
  have hz' : z ∈ unitaryLocalLevel iw (cP a) := hz
  have hzK : z ∈ SymplecticTransfer.IntegralGLSubgroup (cP a) (Fin (2 * Rank.r)) := (NeatLevelShape.unitaryLocalLevel_loc (cP a)).2 hz'
  have hm : AutomorphicCohomology.UnitaryHeckeGenerators.jw (cP a) z ∈ L.K := by
    rw [hK]
    refine Subgroup.mem_iInf.2 fun u => ?_
    show unitaryLocalComponent u _ ∈ J u
    by_cases h2 : u = cP a
    · subst h2; rw [hj.self, hJc]; exact hzK
    by_cases h1 : u = a
    · subst h1
      rw [hJa]
      unfold unitaryLocalLevel at hz' ⊢
      split_ifs with hiw
      · rw [if_pos hiw] at hz'
        exact ConjugatePlaceIwahori.cmpUU_mem_iwahori (cP u) u rfl _ hj z hz'
      · have key : ∀ t, cP (cP u) = t → unitaryLocalComponent t (AutomorphicCohomology.UnitaryHeckeGenerators.jw (cP u) z) ∈ SymplecticTransfer.IntegralGLSubgroup t (Fin (2 * Rank.r)) := by
          intro t ht
          subst ht
          exact AutomorphicCohomology.SplitPairComponents.component_conjPlace_mem_integralGL (by rw [hj.self]; exact hzK)
        exact key u hcc
    · exact (hj.other z u h2 (by rw [hcc]; exact h1)).symm ▸ one_mem _
  have h1 : L.χ ⟨_, hm⟩ = 1 := hχ _ (hj.other z w₀ h0ca (by rw [hcc]; exact h0a))
  rw [hI z hm, h1, Units.val_one, one_smul]
theorem exists_isCuspFormPointOfBoundedWeight (hGal : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {S : Finset (Pl F)} {iw : Prop} {B' : ℕ}
    {a w₀ : Pl F} {J : AutomorphicCohomology.LocalLevelFamily F} {L : ArithmeticGroupCohomology.Level ℂ (UUa F)} (x : GPt p ι E₀ (2 * Rank.r) S) (Pi : AutomorphicRepresentationsGL.Cusp F (Fin (2 * Rank.r)))
    (wt : (F →+* ℂ) → Fin (2 * Rank.r) → ℤ) (hov : UnitaryTraceFormula.ovP F p ⊆ S) (hca : cP a ≠ a)
    (hcoh : UnitaryTraceFormula.Coh wt Pi) (hsph : UnitaryTraceFormula.SphIn Pi) (hS : ∀ w ∉ S, (Pi.loc w).Sph) (hlam : ∀ w, x.lam w = AutomorphicTensorProduct.sat (Pi.loc w))
    (hiso : ∀ w e, cP w ≠ w → IsLocalUnitaryEmbedding w e → ∃ y, y ≠ 0 ∧ AutomorphicCohomology.IsoAt L e (Pi.loc w) y)
    (hK : L.K = unitaryProductLevel₂ J) (hχ : ∀ x : L.K, unitaryLocalComponent w₀ x.1 = 1 → L.χ x = 1)
    (hJa : J a = unitaryLocalLevel iw a) (hJc : J (cP a) = SymplecticTransfer.IntegralGLSubgroup (cP a) (Fin (2 * Rank.r))) (h0a : w₀ ≠ a) (h0ca : w₀ ≠ cP a)
    (hwt : ∀ τ j, |wt τ j| ≤ B') : ∃ x' : GPt p ι E₀ (2 * Rank.r) S, x'.b = x.b ∧ IsCuspFormPointOfBoundedWeight ι iw B' a x' := by
  have hRA : Pi.IsRegularAlgebraicConjSelfDual := ⟨⟨wt, hcoh.2.2⟩, hcoh.2.1⟩
  obtain ⟨r, hrep, hss, -, hFr⟩ := hGal F p ι (2 * Rank.r) Pi (Nat.mul_pos two_pos Rank.pos) hRA
  have hcc : cP (cP a) ≠ cP a := by rw [WeightedLevelShape.cc]; exact hca.symm
  refine ⟨⟨x.b, x.lam, r, x.ev, hrep, hss, fun w v hw _ => ?_⟩, rfl, Pi, wt, hRA, hcoh, hsph, hS, hlam,
    fix_at hca hK hχ hJa hJc h0a h0ca (fun e he => hiso a e hca he),
    fixes_iwahoriOrHyperspecialLevel_conj hca hK hχ hJa hJc h0a h0ca (fun e he => hiso (cP a) e hcc he), hwt, fun w hw v => ?_⟩
  · rw [hlam w]
    exact hFr w v (fun h => hw (hov h)) (hS w hw)
  · exact hFr w v (fun h => hw (hov h)) (hS w hw)
end WeightedShifting.IsotypicFixedVectors
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (unitaryLocalComponent rationalToAdelicUnitary₂)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace WeightedShifting
set_option maxHeartbeats 1000000 in
theorem tensorLatticeShiftingUntwisted_of (hG : GenericWeightedShifting) (hT : TensEx) (hD : DecTensZ) (hLift : ∀ [Rank], AutomorphicCohomology.LiftCW) (hAct : ActExU) (hSat : GlobalSatakeSiegel)
    (hPr : SiegelProjectionExists) (hGal : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) : TensorLatticeShiftingUntwisted := by
  have hK0 : WeightedExponentZero.KZeroW := WeightedExponentZeroProof.kZeroW_holds
  intro _ B
  obtain ⟨B', hB'⟩ := hD B
  refine ⟨B', fun d => ?_⟩
  obtain ⟨N₁, C, hN₁⟩ := hG d B
  obtain ⟨N₂, hN₂⟩ := hLift d
  refine ⟨2 * N₁ + 1 + C, fun iw F _ _ p _ ι E₀ a r τ hd hBase hBs ha hτ hr S m₀ hsp hov hm₀c => ?_⟩
  have hIQ := WeightedLevelActions.hasImagQuadraticSplitAtTwo_of_base₂ hBase
  obtain ⟨bad1, hbad1⟩ := hN₁ iw F p ι S (WeightedLevelShape.principalCongruenceLevel₂ S m₀) hd hIQ hBs
  obtain ⟨bad2, hbad2⟩ := hN₂ F p S (WeightedLevelShape.principalCongruenceLevel₂ S m₀) hd hIQ hBs
  refine ⟨bad1 ∪ bad2 ∪ LocalOperatorGenerators.primesBelowPlaces S, fun ℓ hℓ hℓb hspl k m hm₀ hdeep => ?_⟩
  simp only [Finset.mem_union, not_or] at hℓb
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨arithmeticGroupOfLevel Rank.r S (IwahoriLevelDatumStatements.mixedCongruenceLevel iw Rank.r a m), m, le_rfl, ?_, le_rfl, fun _ => le_rfl, hm₀,
      fun A ea eb _ _ => ⟨PEmpty, inferInstance, PEmpty.elim, fun i => i.elim,
        fun sg dM eqM WM _ q _ t _ y hy => by rw [hK0 F p S _ A dM WM q y hy]; exact smul_zero _⟩⟩
    rw [Subgroup.subgroupOf_self]
    infer_instance
  have hp : p.Prime := Fact.out
  have hca : cP a ≠ a := (hsp a (hov ha)).1
  obtain ⟨w₀, hw₀, h0a, h0ca⟩ := OtherPlaceAboveP.ex_other ι a hd (by rw [SymmetrizedDepth.card_embeddings_over_place hτ]; exact hr)
  have hw₀S : w₀ ∈ S := hov hw₀
  have haS : a ∈ S := hov ha
  have hcaS : cP a ∈ S := (hsp a haS).2
  have hc : cP w₀ ≠ w₀ := (hsp w₀ hw₀S).1
  have hcw₀ : cP w₀ ∈ UnitaryTraceFormula.ovP F p := WeightedLevelActions.conjugatePlace_mem_placesAbove hw₀
  have hc0a : cP w₀ ≠ a := fun e => h0ca (by rw [← e, WeightedLevelShape.cc])
  have hconjPlaceNe : cP w₀ ≠ cP a := fun e => h0a (by rw [← WeightedLevelShape.cc w₀, e, WeightedLevelShape.cc])
  obtain ⟨ms, hms⟩ : ∃ ms, ms = SymmetrizedDepth.symmetrizedDepth₂ m := ⟨_, rfl⟩
  have hmle : m ≤ ms := fun u => by rw [hms]; exact le_max_left _ _
  have hd0 : k * Module.finrank ℚ F ≤ ms w₀ := (hdeep w₀ hw₀ h0a h0ca).trans (hmle w₀)
  obtain ⟨J₁, lam, X, hFS⟩ := AutomorphicCohomology.fSEx_holds F w₀ Rank.r p k (ms w₀) hp hw₀ Rank.pos
  obtain ⟨J, hJ⟩ : ∃ J, J = NeatLevelShape.levelUpdatedAtConjugatePair iw a S ms w₀ J₁ := ⟨_, rfl⟩
  have hShp : AutomorphicCohomology.LevelShape p S S J := hJ ▸ NeatLevelShape.shape_deepLevel k hk hsp hov hw₀ ha h0a h0ca hd0 hFS.opn hFS.le
  have hJw₀ : J w₀ = J₁ := by rw [hJ, NeatLevelShape.levelUpdatedAtConjugatePair_of_ne h0a h0ca, WeightedLevelShape.lev_w0]
  obtain ⟨lam₁, hFS₁⟩ := WeightedLevelActions.cuspidalType_congr hJw₀ ⟨lam, hFS⟩
  have hKc : J (cP w₀) = SymplecticTransfer.IntegralGLSubgroup (cP w₀) (Fin (2 * Rank.r)) := by
    rw [hJ, NeatLevelShape.levelUpdatedAtConjugatePair_of_ne hc0a hconjPlaceNe, WeightedLevelShape.lev_c hc]
  have hJa : J a = unitaryLocalLevel iw a := hJ ▸ NeatLevelShape.levelUpdatedAtConjugatePair_self hca
  have hJca : J (cP a) = SymplecticTransfer.IntegralGLSubgroup (cP a) (Fin (2 * Rank.r)) := hJ ▸ NeatLevelShape.levelUpdatedAtConjugatePair_conj
  have hrest : ∀ u ∈ S, u ≠ w₀ → u ≠ cP w₀ → u ≠ a → u ≠ cP a → J u = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u (2 * Rank.r) (ms u) := fun u hu h1 h2 h3 h4 => by
    rw [hJ, NeatLevelShape.levelUpdatedAtConjugatePair_of_ne h3 h4, WeightedLevelShape.lev_other h1 h2]
    simp [WeightedLevelShape.principalCongruenceLevel₂, hu]
  have hsym : ∀ u, ms (cP u) = ms u ∨ u = w₀ ∨ cP u = w₀ := fun u => Or.inl (by
    simp only [hms, SymmetrizedDepth.symmetrizedDepth₂, WeightedLevelShape.cc]; exact max_comm _ _)
  have hdeep' : ∀ u ∈ UnitaryTraceFormula.ovP F p, u ≠ a → u ≠ cP a → k * Module.finrank ℚ F ≤ ms u :=
    fun u hu h1 h2 => (hdeep u hu h1 h2).trans (hmle u)
  have hmsoff : ∀ u ∉ UnitaryTraceFormula.ovP F p, ms u = m₀ u := fun u hu => by
    have hcu : cP u ∉ UnitaryTraceFormula.ovP F p := fun h => hu (by have := WeightedLevelActions.conjugatePlace_mem_placesAbove h; rwa [WeightedLevelShape.cc] at this)
    simp only [hms, SymmetrizedDepth.symmetrizedDepth₂, hm₀ u hu, hm₀ _ hcu, hm₀c, max_self]
  have hoff : ∀ u ∉ UnitaryTraceFormula.ovP F p, J u = WeightedLevelShape.principalCongruenceLevel₂ S m₀ u := fun u hu => by
    have h1 : u ≠ w₀ := fun e => hu (e ▸ hw₀)
    have h2 : u ≠ cP w₀ := fun e => hu (e ▸ hcw₀)
    have h3 : u ≠ a := fun e => hu (e ▸ ha)
    have h4 : u ≠ cP a := fun e => hu (e ▸ WeightedLevelActions.conjugatePlace_mem_placesAbove ha)
    rw [hJ, NeatLevelShape.levelUpdatedAtConjugatePair_of_ne h3 h4, WeightedLevelShape.lev_other h1 h2]
    simp [WeightedLevelShape.principalCongruenceLevel₂, hmsoff u hu]
  obtain ⟨ΓM, m', h1, h2, h3, h4, h5, hnorm, hkill⟩ := hbad1 ℓ hℓ hℓb.1.1 hspl J hShp hoff k a w₀ ms lam₁ X
    (lam₁.comp (WeightedLevelActions.cmpHom hw₀S)) hk ha hw₀ h0a h0ca hFS₁ hKc (le_of_eq (by
      simp only [hms, SymmetrizedDepth.symmetrizedDepth₂, WeightedLevelShape.cc]; exact max_comm _ _)) hJa hJca
    (fun u hu e1 e2 e3 e4 => hrest u hu e1 e2 e3 e4) hsym hdeep' (fun γ h => rfl)
  have hone : ∀ u ∈ UnitaryTraceFormula.ovP F p, u ≠ a → u ≠ cP a → 1 ≤ m u := fun u hu e1 e2 =>
    le_trans (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hk.ne' (Module.finrank_pos (R := ℚ) (M := F)).ne')) (hdeep u hu e1 e2)
  refine ⟨ΓM, m', h1.trans (SymmetrizedDepth.arithmeticGroupOfLevel_levW_anti iw Rank.r a S hmle),
    SymmetrizedDepth.normal_of (hnorm m (hone w₀ hw₀ h0a h0ca) (hone _ hcw₀ hc0a hconjPlaceNe)), h3, fun u => (hmle u).trans (h4 u),
    fun u hu => (h5 u hu).trans (hmsoff u hu), fun A ea eb hsphA hab => ?_⟩
  obtain ⟨aU, haU⟩ := hAct F p S (fun w hw => (hsp w hw).2)
  obtain ⟨pr, hpr⟩ := hPr (AutomorphicRepresentationsGL.FiniteAdeles₄ F)
  obtain ⟨hKeq, o, ho1, ho2⟩ := hSat F p S aU A pr hBs.1.1 hsp hov haU hsphA hpr
  have hlev := WeightedLevelActions.unitaryLevel_eq_of_integral_off (p := p) hShp.off
  have hgen := LocalOperatorGenerators.isGen_gen haU hℓ hspl (LocalOperatorGenerators.natCast_not_mem_of_not_mem_primesBelowPlaces hℓ hℓb.2)
  obtain ⟨aU', hgen', ho1', hloc'⟩ := WeightedLevelActions.exists_act_of_level_eq hlev (fun L b => AutomorphicCohomology.IsGen b ℓ (gen p (2 * Rank.r) S ℓ) ∧
      (∀ t, b.op t - MonoidAlgebra.mapDomain (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype (o t) ∈ L.ideal) ∧
      ∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S, AutomorphicCohomology.LocOp b x.1.1
        (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk x.1.1 (2 * Rank.r) x.2)) (MvPolynomial.X x))
    aU ⟨hgen, ho1, fun x => LocalOperatorGenerators.locOp_X haU x⟩
  obtain ⟨e, Wu, ρA, hex, hWu, hVA, hPA⟩ := hT F p ι S J k r (Fintype.card (TensorPowerIndex r ea eb)) a τ ea eb (Fintype.equivFin _)
    (lam₁.comp (WeightedLevelActions.cmpHom hw₀S)) ha haS (by rw [hJa]; exact (NeatLevelShape.unitaryLocalLevel_loc a).2) hτ (by
      obtain ⟨r₁, hr₁⟩ := hFS₁.deep
      exact ⟨r₁, fun γ hγ => by obtain ⟨_, e1⟩ := hr₁ _ (hγ w₀ hw₀); exact e1⟩)
  obtain ⟨I, _, l, L, u, hDec, hlB, hχ⟩ := hB' F p ι k (ms w₀) S S J a w₀ r τ e ea eb lam₁ X
    (TensorRepresentationMatrix.reindexedMatrixHom (Fintype.equivFin _) Wu) (TensorRepresentationMatrix.reindexedRep (Fintype.equivFin _) ρA) hShp hτ.1 hτ.2 hex hab haS hcaS hw₀S
    h0a h0ca hFS₁ hKc (fun γ => TensorRepresentationMatrix.reindexedMatrixHom_map _ Wu _ γ _ (hWu γ))
    (fun γ h x => TensorRepresentationMatrix.reindexedRep_eq_root_pow_mul_sum _ Wu _ ρA hVA γ x)
  have := CoefficientRingFreeFinite.geometricSumRing_free p k
  have := CoefficientRingFreeFinite.geometricSumRing_finite p k
  obtain ⟨mm, x, i, Pi, hmem, hvan, -, -⟩ := hbad2 ℓ hℓ hℓb.1.2 hspl S J hShp hoff ι E₀
    (Fin (Fintype.card (TensorPowerIndex r ea eb)) → ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) aU' ρA I l L _ hPA inferInstance inferInstance
    (TensorRepresentationMatrix.decN_of_reindexedRep _ ρA hDec) hloc'
  have hmem' : ∀ j, ∃ x' : GPt p ι E₀ (2 * Rank.r) S, x'.b = (x j).b ∧ IsCuspFormPointOfBoundedWeight ι iw B' a x' := fun j =>
    IsotypicFixedVectors.exists_isCuspFormPointOfBoundedWeight hGal (x j) (Pi j) (l (i j)).a hov hca (hmem j).1 (hmem j).2.1 (hmem j).2.2.1 (hmem j).2.2.2.1
      (hmem j).2.2.2.2 (hDec.K (i j)) (hχ (i j)) hJa hJca h0a h0ca (hlB (i j))
  choose x' hxb hxm using hmem'
  have hvI : galoisPointVanishingIdeal p ι x' = galoisPointVanishingIdeal p ι x := by simp only [galoisPointVanishingIdeal, hxb]
  refine ⟨Fin mm, inferInstance, x', hxm, fun sg dM eqM WM hPin q hq t ht y hy => ?_⟩
  have hK' : ((AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S J).K.comap (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype).map pr = (hyperspecialAwayLevel p Rank.r S).K :=
    (congrArg (fun L : ArithmeticGroupCohomology.Level (Ol p) (IwahoriModel.VH.UUa F) => (L.K.comap (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype).map pr) hlev).trans hKeq
  have hlev2 : ArithmeticGroupCohomology.Level.triv (Ol p) (((AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S J).K.comap (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype).map pr) =
      hyperspecialAwayLevel p Rank.r S := congrArg (ArithmeticGroupCohomology.Level.triv (Ol p)) hK'
  obtain ⟨aM, ho2', hTr⟩ := WeightedLevelActions.exists_act_of_level_eq hlev2 (fun L b => (∀ t, b.op t - MonoidAlgebra.mapDomain pr (o t) ∈ L.ideal) ∧
      ∀ t' : HeckeRingUnitaryAwayS p (2 * Rank.r) S, (∀ z ∈ IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin Rank.r)).comp ΓM.subtype)).spanDownwardFamily
        (AutomorphicCohomology.coefficientModule b (wRep p k dM WM) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F Rank.r).comp ΓM.subtype)) q, t' • z = 0) →
        ∀ z ∈ intW A k WM q, siegelSatake p Rank.r S 0 t' • z = 0)
    (WeightedLevelActions.satakePullbackAction A) ⟨ho2, fun t' ht z hz => interiorAnnihilationCongruence_holds₂ _ _ _ _ _ _ _ (hyperspecialAwayLevel p Rank.r S) A (WeightedLevelActions.satakePullbackAction A) _ _ _ q _ t'
      (by show A.op (siegelSatake p Rank.r S 0 t') - A.op (siegelSatake p Rank.r S 0 t') ∈ _; rw [sub_self]; exact zero_mem _) ht z hz⟩
  have hq' : IsDegreeReachedBySign sg (Rank.r ^ 2 * r) (AutomorphicCohomology.middleDegree F) q := by rw [AutomorphicCohomology.middleDegree, hd]; exact hq
  have hkillQ : ∀ Q₁ ∈ galoisPointVanishingIdeal p ι x', ∀ z ∈ intW A k WM q, siegelSatake p Rank.r S 0 (gen p (2 * Rank.r) S ℓ ^ (2 * N₁) *
      (gen p (2 * Rank.r) S ℓ * Q₁) * (p : HeckeRingUnitaryAwayS p (2 * Rank.r) S) ^ C) • z = 0 := by
    intro Q₁ hQ₁ z hz
    rw [hvI] at hQ₁
    exact hTr _ (hkill r (Fintype.card (TensorPowerIndex r ea eb)) dM τ e ea eb (Fintype.equivFin _) eqM Wu ρA sg WM hτ hex hab hWu hVA hPA
      hPin (HeckeRingUnitaryAwayS p (2 * Rank.r) S) aU' o pr aM (gen p (2 * Rank.r) S ℓ) (gen p (2 * Rank.r) S ℓ * Q₁) hpr hgen' ho1' ho2'
      (hvan Q₁ hQ₁) q hq') z hz
  exact SymmetrizedDepth.kill_pow (siegelSatake p Rank.r S 0) (intW A k WM q) _ _ _ N₁ C hkillQ t ht y hy
end WeightedShifting
end
end
