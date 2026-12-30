import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.LowAndHighDegrees
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.Decomposition
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.NilpotentIdeal
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.LowAndHighDegrees
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriFaces.CellFiltration
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.UnitaryOperators.GenericElement
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CyclicQuotientRepresentation
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CoefficientAnnihilator
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
section
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level dbl)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ConjugatePlaceIwahori
open LocalHeckeOperators LocalUnitaryEmbedding UnitaryDistantCommutation
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem mem_iwahori_iff_norm_lt_one₂ {w : Pl E} {N : ℕ} (g : GL (Fin N) (Fv E w)) :
    g ∈ AutomorphicRepresentationsGL.Iw w N ↔ g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) ∧ ∀ a b, b < a → ‖g.val a b‖ < 1 := SimpleTraceFormula.Iw.mem_I
theorem ix4_inl_val (i : Fin Rank.r) : ((IwahoriModel.VH.ix4 (.inl i) : Fin (2 * Rank.r)) : ℕ) = i := by
  simp [IwahoriModel.VH.ix4]
theorem ix4_inr_val (i : Fin Rank.r) : ((IwahoriModel.VH.ix4 (.inr i) : Fin (2 * Rank.r)) : ℕ) = Rank.r + (Rank.r - (i + 1)) := by
  simp [IwahoriModel.VH.ix4, Fin.val_rev]; omega
theorem tau_val (a : Fin (2 * Rank.r)) : ((tau a : Fin (2 * Rank.r)) : ℕ) = 2 * Rank.r - 1 - a := by
  obtain ⟨c, rfl⟩ := IwahoriModel.VH.ix4.surjective a
  have e : tau (IwahoriModel.VH.ix4 c) = IwahoriModel.VH.ix4 c.swap := by simp [tau]
  rw [e]
  rcases c with i | i
  · simp only [Sum.swap_inl]
    rw [ix4_inl_val, ix4_inr_val]; have := i.isLt; omega
  · simp only [Sum.swap_inr]
    rw [ix4_inl_val, ix4_inr_val]; have := i.isLt; omega
theorem tau_anti {a b : Fin (2 * Rank.r)} (h : b < a) : tau a < tau b := by
  rw [Fin.lt_def, tau_val, tau_val]
  rw [Fin.lt_def] at h
  have := a.isLt
  omega
theorem cmpUU_mem_iwahori_of_conj (u : Pl E) (j : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP u)) →* IwahoriModel.VH.UUa E) (hj : IwahoriModel.VH.IsLocalUnitaryEmbedding (UnitaryLift.cP u) j)
    (k : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP u))) (hk : k ∈ AutomorphicRepresentationsGL.Iw (UnitaryLift.cP u) (2 * Rank.r)) :
    IwahoriModel.VH.unitaryLocalComponent u (j k) ∈ AutomorphicRepresentationsGL.Iw u (2 * Rank.r) := by
  have hk' := (mem_iwahori_iff_norm_lt_one₂ _).1 (inv_mem hk)
  refine (mem_iwahori_iff_norm_lt_one₂ _).2 ⟨int_aux u j hj k ((mem_iwahori_iff_norm_lt_one₂ _).1 hk).1, fun a b hab => ?_⟩
  rw [ent u j hj, UnitaryLift.norm_cL]
  exact hk'.2 _ _ (tau_anti hab)
theorem cmpUU_mem_iwahori (w u : Pl E) (h : UnitaryLift.cP u = w) (j : GL (Fin (2 * Rank.r)) (Fv E w) →* IwahoriModel.VH.UUa E) (hj : IwahoriModel.VH.IsLocalUnitaryEmbedding w j)
    (k : GL (Fin (2 * Rank.r)) (Fv E w)) (hk : k ∈ AutomorphicRepresentationsGL.Iw w (2 * Rank.r)) : IwahoriModel.VH.unitaryLocalComponent u (j k) ∈ AutomorphicRepresentationsGL.Iw u (2 * Rank.r) := by
  subst h
  exact cmpUU_mem_iwahori_of_conj u j hj k hk
end ConjugatePlaceIwahori
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction sPlus)
open WeightedShifting.UnitaryIwahoriStatements (unitaryIwahoriLevel IsHeckeActionUnitaryIwahori)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
def IwahoriFixedDimensionBound₃ : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : Pl E) (N : ℕ) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)), 0 < N → ρ.Good →
  ∀ (n : ℕ) (y : Fin n → ρ.Y), (∀ i, ∀ z ∈ AutomorphicRepresentationsGL.Iw w N, ρ.π z (y i) = y i) → LinearIndependent ℂ y → n ≤ N.factorial
def SaturatedIdealPolarisation : Prop := ∀ (T : Type) [CommRing T] (I A : Ideal T) (M : ℕ), (∀ (n : ℕ) (t : T), n ≠ 0 → (n : T) * t ∈ A → t ∈ A) →
  (∀ Q ∈ I, Q ^ M ∈ A) → I ^ M ≤ A
def IwahoriLevelLifting [IwahoriModel.Rank] : Prop := AutomorphicCohomology.ForAllAdmissibleData fun N₁ E _ _ p _ S₀ S J ℓ => ∀ v : Pl E, S = sPlus S₀ v → v ∉ S₀ → cP v ≠ v →
  (∀ w ∉ S₀, J w = unitaryIwahoriLevel v w) → ∀ (ι : Ql p ≃+* ℂ) (E₀ : Fld) (k r₀ : ℕ) (w₀ : Pl E)
  (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) X (lam' : AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J →* Multiplicative (ZMod (p ^ k)))
  (ρ : Representation (Ol p) (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k))) (a : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).Act (IwahoriUnitaryHeckeRing p IwahoriModel.Rank.r S₀ v)),
  w₀ ∈ UnitaryTraceFormula.ovP E p → AutomorphicCohomology.IsCuspidalType p k r₀ (J w₀) lam X →
  (∀ x ∈ J w₀, ∀ j, IwahoriModel.VH.IsLocalUnitaryEmbedding w₀ j → IwahoriModel.VH.unitaryLocalComponent (cP w₀) (j x) ∈ J (cP w₀)) →
  (∀ γ h, lam' γ = lam ⟨IwahoriModel.VH.unitaryLocalComponent w₀ (IwahoriModel.VH.rationalToAdelicUnitary₂ E γ.1), h⟩) → IsARep p k lam' ρ → IsHeckeActionUnitaryIwahori p S₀ v a →
  ∃ (m : ℕ) (x : Fin m → IwahoriRefinedGaloisPoint p ι E₀ IwahoriModel.Rank.r S₀ v), ∀ Q ∈ iwahoriFamilyVanishingIdeal p ι x ^ (2 * IwahoriModel.Rank.r).factorial,
    ∀ y : AutomorphicCohomology.coefficientCohomology a ρ (AutomorphicCohomology.ιU S₀ J) (AutomorphicCohomology.middleDegree E), (IwahoriInteriorStatements.genI p IwahoriModel.Rank.r S₀ v ℓ * Q) • y ∈
      IntegralDuality.powerTorsionSubmodule (algebraMap (Ol p) (IwahoriUnitaryHeckeRing p IwahoriModel.Rank.r S₀ v) p) (AutomorphicCohomology.coefficientCohomology a ρ (AutomorphicCohomology.ιU S₀ J) (AutomorphicCohomology.middleDegree E))
def IwahoriLevelLiftingOfInputs : Prop := IwahoriFixedDimensionBound₃ → SaturatedIdealPolarisation → EichlerShimuraIwahori.CharpolyFrobeniusIwahori → NonPolarizableAndCovers.IwahoriRefinements → UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms → IntegralDuality.UnitarySPartExists → ∀ [IwahoriModel.Rank], IwahoriModel.VH.LocalUnitaryEmbeddingUnique →
  AutomorphicCohomology.CommutingOperatorsNilpotent.EigensystemLiftSplitPlaces → IwahoriLevelLifting
def InteriorLowDegreeIwahori (n : ℕ) : Prop := ∀ d : ℕ, ∃ N₁ : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (E₀ : Fld) (S : Finset (Pl F)) (v : Pl F), Fintype.card (AutomorphicRepresentationsGL.CP F) = d → UnitarySimilitudeShimura.Base F E₀ → UnitaryTraceFormula.IsLargeCMField F (2 * n) →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → v ∉ S → cP v ≠ v →
  ∀ m₀ : Pl F → ℕ, (∀ w, m₀ (cP w) = m₀ w) → ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad →
  MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∀ (k : ℕ) (m : Pl F → ℕ), (∀ w ∉ UnitaryTraceFormula.ovP F p, m w = m₀ w) → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
  ∃ (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (m' : Pl F → ℕ), Γ ≤ cong n S m ∧ (Γ.subgroupOf (cong n S m)).Normal ∧ cong n S m' ≤ Γ ∧
    (∀ w, m w ≤ m' w) ∧ (∀ w ∉ UnitaryTraceFormula.ovP F p, m' w = m₀ w) ∧
    ∀ (a : (iwahoriPairLevel p n S v).Act (TIw p n S v)), IsIwahoriOperatorAction p a → ∃ (J : Type) (_ : Fintype J) (x : J → IwahoriRefinedGaloisPoint p ι E₀ n S v),
      ∀ q < n ^ 2 * d, ∀ Q ∈ iwahoriFamilyVanishingIdeal p ι x ^ (2 * n).factorial, ∀ y ∈ IwahoriInteriorStatements.interiorClassesIwahoriLevel a Γ k q,
        twistedIwahoriSiegelSatake p n S v 0 (2 * IwahoriInteriorStatements.genI p n S v ℓ ^ (2 * N₁ + 1) * Q) • y = 0
def IwahoriLowDegreeReduction : Prop := InteriorDegreeStatements.IntLoG → UnitaryIwahoriStatements.IwahoriSiegelSatakeCompatibility → (∀ [IwahoriModel.Rank], IwahoriLevelLifting) → UnitaryIwahoriStatements.UnitaryIwahoriActionExists → SiegelProjectionExists →
  NeatInteriorStatements.DeepAtPLevelNeat → NeatInteriorStatements.InteriorAnnihilationCongruence → ∀ n, 0 < n → InteriorLowDegreeIwahori n
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IdealPowerInclusion
theorem powLe {T : Type} [CommRing T] (g : T) (V : Ideal T) (A M : ℕ) (hA : 1 ≤ A) :
    (Ideal.span {g} * V) ^ (A * M + A) ≤ (Ideal.span {g} * V ^ M) ^ A := by
  rw [mul_pow, mul_pow, ← pow_mul]
  exact Ideal.mul_mono (Ideal.pow_le_pow_right (by omega)) (Ideal.pow_le_pow_right (by rw [mul_comm]; omega))
end IdealPowerInclusion
theorem interiorIwahoriGaloisFamily_of (hF : IntegralDuality.FinTop) (hG : ∀ n, 0 < n → IwahoriInteriorStatements.GeometricDatumIwahoriLevel n) (hLo : ∀ n, 0 < n → InteriorLowDegreeIwahori n) :
    ∀ n, 0 < n → InteriorIwahoriGaloisFamily n := by
  intro n hn d B
  obtain ⟨N₁, h⟩ := hLo n hn d
  refine ⟨(2 * N₁ + 2) * (2 * n).factorial + (2 * N₁ + 2), ?_⟩
  intro F _ _ p _ ι E₀ S v hd hb hB hS hp hv hcv hvp hsp m₀ hm₀
  obtain ⟨bad, h⟩ := h F p ι E₀ S v hd hb hB hS hp hv hcv m₀ hm₀
  refine ⟨bad, ?_⟩
  intro ℓ hℓ hbad hsl k m hm hk
  obtain ⟨Γ, m', h1, h2, h3, h4, h5, h⟩ := h ℓ hℓ hbad hsl k m hm hk
  refine ⟨Γ, m', h1, h2, h3, h4, h5, ?_⟩
  intro a ha
  obtain ⟨J, hJ, x, hx⟩ := h a ha
  refine ⟨J, hJ, x, ?_⟩
  intro q hq t ht y hy
  by_cases hqd : q < n ^ 2 * d
  · exact InteriorAnnihilatorPower.killPow (twistedIwahoriSiegelSatake p n S v 0) ((p : IwahoriUnitaryHeckeRing p n S v) * IwahoriInteriorStatements.genI p n S v ℓ)
      (2 * IwahoriInteriorStatements.genI p n S v ℓ ^ (2 * N₁ + 1)) (iwahoriFamilyVanishingIdeal p ι x ^ (2 * n).factorial) (2 * N₁ + 2) (by omega)
      (IwahoriGeneratorDivisibility.dvdGenA p _ N₁ (TwoFactorDivisibility.twoDvd p)) (IwahoriInteriorStatements.interiorClassesIwahoriLevel a Γ k q) (hx q hqd) t
      (Ideal.map_mono (IdealPowerInclusion.powLe _ _ _ _ (by omega)) ht) y hy
  · rw [IwahoriInteriorHighDegreeVanishing.intHiI n hF (hG n hn) p S v d k q m m' Γ a hn hd hS hp hk h1 h3 (by omega) y hy, smul_zero]
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open IwahoriModel (Rank)
open UnitaryCusps.Face (sPlus)
open WeightedShifting.UnitaryIwahoriStatements (unitaryIwahoriLevel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace WeightedShifting.EnlargedPlaceSetLevels
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
def congruenceIwahoriLevel (S : Finset (Pl F)) (v : Pl F) (m : Pl F → ℕ) : AutomorphicCohomology.LocalLevelFamily F := fun w =>
  if w ∈ S then UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) (m w) else unitaryIwahoriLevel v w
def updatedCongruenceLevel (S : Finset (Pl F)) (v : Pl F) (m : Pl F → ℕ) (w₀ : Pl F) (J₀ : Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀)) :
    AutomorphicCohomology.LocalLevelFamily F :=
  Function.update (fun w => if w = cP w₀ then SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) else congruenceIwahoriLevel S v m w) w₀ J₀
variable {S : Finset (Pl F)} {v : Pl F} {m : Pl F → ℕ} {w₀ : Pl F} {J₀ : Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀)}
theorem updatedCongruenceLevel_self : updatedCongruenceLevel S v m w₀ J₀ w₀ = J₀ := by simp [updatedCongruenceLevel]
theorem updatedCongruenceLevel_of_ne {w : Pl F} (h : w ≠ w₀) :
    updatedCongruenceLevel S v m w₀ J₀ w = if w = cP w₀ then SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) else congruenceIwahoriLevel S v m w := by
  simp [updatedCongruenceLevel, h]
theorem updatedCongruenceLevel_conj (hc : cP w₀ ≠ w₀) : updatedCongruenceLevel S v m w₀ J₀ (cP w₀) = SymplecticTransfer.IntegralGLSubgroup (cP w₀) (Fin (2 * Rank.r)) := by
  rw [updatedCongruenceLevel_of_ne hc, if_pos rfl]
theorem updatedCongruenceLevel_of_ne_of_ne_conj {w : Pl F} (h : w ≠ w₀) (h' : w ≠ cP w₀) : updatedCongruenceLevel S v m w₀ J₀ w = congruenceIwahoriLevel S v m w := by
  rw [updatedCongruenceLevel_of_ne h, if_neg h']
theorem updatedCongruenceLevel_of_notMem (hw₀S : w₀ ∈ S) (hcS : cP w₀ ∈ S) {w : Pl F} (hw : w ∉ S) : updatedCongruenceLevel S v m w₀ J₀ w = unitaryIwahoriLevel v w := by
  have h : w ≠ w₀ := fun e => hw (e ▸ hw₀S)
  have h' : w ≠ cP w₀ := fun e => hw (e ▸ hcS)
  rw [updatedCongruenceLevel_of_ne_of_ne_conj h h']
  simp [congruenceIwahoriLevel, hw]
theorem unitaryIwahoriLevel_off {w : Pl F} (hw : w ∉ sPlus S v) : unitaryIwahoriLevel v w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  have h1 : w ≠ v := fun e => hw (by simp [sPlus, e])
  have h2 : w ≠ cP v := fun e => hw (by simp [sPlus, e])
  simp [unitaryIwahoriLevel, h1, h2]
theorem updatedCongruenceLevel_of_notMem_sPlus (hw₀S : w₀ ∈ S) (hcS : cP w₀ ∈ S) {w : Pl F} (hw : w ∉ sPlus S v) :
    updatedCongruenceLevel S v m w₀ J₀ w = SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  have hwS : w ∉ S := fun h => hw (by simp [sPlus, h])
  rw [updatedCongruenceLevel_of_notMem hw₀S hcS hwS, unitaryIwahoriLevel_off hw]
theorem unitaryIwahoriLevel_loc (w : Pl F) :
    IsOpen (unitaryIwahoriLevel v w : Set (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w)) ∧ unitaryIwahoriLevel v w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  unfold unitaryIwahoriLevel
  split_ifs
  · exact ⟨UnitaryCusps.IwahoriOpenLevel.isOpen_iwahori₅ w _, UnitaryCusps.IwahoriOpenLevel.iwahori_le_integralGL₁₁ w _⟩
  · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
theorem updatedCongruenceLevel_isOpen_and_le (hJ₀o : IsOpen (J₀ : Set (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀)))
    (hJ₀ : J₀ ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * Rank.r) (m w₀)) (w : Pl F) :
    IsOpen (updatedCongruenceLevel S v m w₀ J₀ w : Set (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w)) ∧ updatedCongruenceLevel S v m w₀ J₀ w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  by_cases h : w = w₀
  · subst h
    rw [updatedCongruenceLevel_self]
    exact ⟨hJ₀o, hJ₀.trans (UnitaryTraceFormula.LocalRepresentationTraces.principalCongruenceSubgroup_le_maximalCompact₂ UnitaryTraceFormula.os0 _)⟩
  · rw [updatedCongruenceLevel_of_ne h]
    split_ifs with h'
    · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
    · unfold congruenceIwahoriLevel
      split_ifs with h''
      · exact ⟨UnitaryTraceFormula.LocalRepresentationTraces.isOpen_principalCongruenceSubgroup₃ UnitaryTraceFormula.os0 _, UnitaryTraceFormula.LocalRepresentationTraces.principalCongruenceSubgroup_le_maximalCompact₂ UnitaryTraceFormula.os0 _⟩
      · exact unitaryIwahoriLevel_loc w
theorem split_sPlus (hsp : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (hcv : cP v ≠ v) :
    ∀ w ∈ sPlus S v, cP w ≠ w ∧ cP w ∈ sPlus S v := by
  intro w hw
  simp only [sPlus, Finset.mem_insert] at hw ⊢
  rcases hw with rfl | rfl | hw
  · exact ⟨hcv, Or.inr (Or.inl rfl)⟩
  · rw [InteriorLevelShape.cc]
    exact ⟨fun e => hcv e.symm, Or.inl rfl⟩
  · exact ⟨(hsp w hw).1, Or.inr (Or.inr (hsp w hw).2)⟩
theorem sub_sPlus : S ⊆ sPlus S v := fun w hw => by simp [sPlus, hw]
end WeightedShifting.EnlargedPlaceSetLevels
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open IwahoriModel (Rank)
open UnitaryCusps.Face (sPlus)
open WeightedShifting.UnitaryIwahoriStatements (unitaryIwahoriLevel)
open WeightedShifting.EnlargedPlaceSetLevels (updatedCongruenceLevel congruenceIwahoriLevel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace WeightedShifting.GenericElementRingMap
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
variable {S : Finset (Pl F)} {v : Pl F} {m : Pl F → ℕ} {w₀ : Pl F} {J₀ : Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀)}
theorem shp {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : 0 < k) (hN : NeatInteriorStatements.DeepAtPLevelNeat) (hsp : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S)
    (hov : UnitaryTraceFormula.ovP F p ⊆ S) (hcv : cP v ≠ v) (hw₀ : w₀ ∈ UnitaryTraceFormula.ovP F p)
    (hdeep : ∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w)
    (hJ₀o : IsOpen (J₀ : Set (AutomorphicComparison.GLv (Fin (2 * Rank.r)) w₀))) (hJ₀ : J₀ ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * Rank.r) (m w₀)) :
    AutomorphicCohomology.LevelShape p S (sPlus S v) (updatedCongruenceLevel S v m w₀ J₀) := by
  have hw₀S : w₀ ∈ S := hov hw₀
  have hcS : cP w₀ ∈ S := (hsp w₀ hw₀S).2
  refine ⟨⟨EnlargedPlaceSetLevels.updatedCongruenceLevel_isOpen_and_le hJ₀o hJ₀, (sPlus S v).finite_toSet.subset fun w hw => ?_⟩,
    fun w hw => EnlargedPlaceSetLevels.updatedCongruenceLevel_of_notMem_sPlus hw₀S hcS hw, EnlargedPlaceSetLevels.split_sPlus hsp hcv, EnlargedPlaceSetLevels.sub_sPlus,
    fun w => ⟨fun h => ?_, fun h => (hsp w h).2⟩, hov, ?_⟩
  · by_contra hS
    exact hw (EnlargedPlaceSetLevels.updatedCongruenceLevel_of_notMem_sPlus hw₀S hcS hS)
  · have := (hsp _ h).2
    rwa [InteriorLevelShape.cc] at this
  · refine hN F p k _ m hk (fun w hw => (hsp w (hov hw)).1) hdeep fun w hw => ?_
    have hc : cP w₀ ≠ w₀ := (hsp w₀ hw₀S).1
    by_cases h : w = w₀
    · subst h
      left
      rw [EnlargedPlaceSetLevels.updatedCongruenceLevel_self]
      exact hJ₀
    · by_cases h' : w = cP w₀
      · subst h'
        right
        rw [InteriorLevelShape.cc, EnlargedPlaceSetLevels.updatedCongruenceLevel_self]
        exact hJ₀
      · left
        rw [EnlargedPlaceSetLevels.updatedCongruenceLevel_of_ne_of_ne_conj h h']
        unfold congruenceIwahoriLevel
        rw [if_pos (show w ∈ S from hov hw)]
theorem levU_congr {Λ : Type} [CommRing Λ] {S₀ : Finset (Pl F)} {J J' : AutomorphicCohomology.LocalLevelFamily F} (h : ∀ w ∉ S₀, J w = J' w) :
    AutomorphicCohomology.unitaryLevelAwayFrom Λ S₀ J = AutomorphicCohomology.unitaryLevelAwayFrom Λ S₀ J' := by
  unfold AutomorphicCohomology.unitaryLevelAwayFrom
  congr 2
  funext w
  split_ifs with hw
  · rfl
  · exact h w hw
theorem map_finprod_mem_inj {M N α : Type} [CommMonoid M] [CommMonoid N] (g : M →* N) (hg : Function.Injective g)
    (s : Set α) (f : α → M) : g (∏ᶠ w ∈ s, f w) = ∏ᶠ w ∈ s, g (f w) := by
  rw [MonoidHom.map_finprod_of_injective g hg]
  congr 1
  funext w
  rw [MonoidHom.map_finprod_of_injective g hg]
theorem map_genN₃ {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') (N l : ℕ) (t : ℕ → T) :
    f (heckeResultantGenericElement N l t) = heckeResultantGenericElement N l (fun i => f (t i)) := by
  unfold heckeResultantGenericElement
  rw [map_mul, map_prod]
  congr 1
  · simp
  · show f.toIntAlgHom (aeval t _) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
end WeightedShifting.GenericElementRingMap
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open IwahoriModel (Rank)
open UnitaryCusps.Face (sPlus)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace WeightedShifting.IwahoriGenericElementProperty
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
theorem isGen_genI {p : ℕ} [Fact p.Prime] {S v} {S₀ : Finset (Pl F)} {J : AutomorphicCohomology.LocalLevelFamily F}
    {a : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).Act (IwahoriUnitaryHeckeRing p Rank.r S v)} (ha : UnitaryIwahoriStatements.IsHeckeActionUnitaryIwahori p S v a) {l : ℕ} (hl : l.Prime)
    (hs : MiddleDegreeVanishing.SplitsCompletelyIn F l) (hS : ∀ w ∈ sPlus S v, (l : 𝓞 F) ∉ w.asIdeal) :
    AutomorphicCohomology.IsGen a l (IwahoriInteriorStatements.genI p Rank.r S v l) := by
  let g : HeckeRingUnitaryAwayS p (2 * Rank.r) (sPlus S v) →+* IwahoriUnitaryHeckeRing p Rank.r S v :=
    (rename Sum.inl : HeckeRingUnitaryAwayS p (2 * Rank.r) (sPlus S v) →ₐ[Ol p] IwahoriUnitaryHeckeRing p Rank.r S v).toRingHom
  have hg : Function.Injective g := rename_injective _ Sum.inl_injective
  refine ⟨fun w i => g (tu p (2 * Rank.r) (sPlus S v) w i), ?_, fun w hw => ⟨by simp [g, tu], fun i h1 h2 => ?_⟩⟩
  · show g (gen p _ _ l) = _
    unfold gen
    have e := GenericElementRingMap.map_finprod_mem_inj g.toMonoidHom hg {w : Pl F | (l : 𝓞 F) ∈ w.asIdeal}
      (fun w => heckeResultantGenericElement (2 * Rank.r) l (tu p (2 * Rank.r) (sPlus S v) w))
    refine e.trans ?_
    exact finprod_congr fun w => finprod_congr fun _ => GenericElementRingMap.map_genN₃ g _ _ _
  · have hwS : w ∉ sPlus S v := fun h => hS w h hw
    have hc : cP w ≠ w := AutomorphicCohomology.splitC_ne F l hl hs w hw
    have e : tu p (2 * Rank.r) (sPlus S v) w i = X (⟨w, hwS, hc⟩, ⟨i, by omega⟩) := by
      unfold tu
      rw [if_neg (by omega), dif_pos ⟨hwS, hc, h2⟩]
    show AutomorphicCohomology.LocOp a w _ (rename Sum.inl (tu p (2 * Rank.r) (sPlus S v) w i))
    rw [e, rename_X]
    exact ha.1 (⟨w, hwS, hc⟩, ⟨i, by omega⟩)
end WeightedShifting.IwahoriGenericElementProperty
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol)
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction sPlus)
open WeightedShifting.UnitaryIwahoriStatements (unitaryIwahoriLevel)
open WeightedShifting.EnlargedPlaceSetLevels (updatedCongruenceLevel congruenceIwahoriLevel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace WeightedShifting.IwahoriSiegelAction
variable [IwahoriModel.Rank] {F : Fld} [NumberField F] [IsCMField F]
def iwahoriSatakeAction {p : ℕ} [Fact p.Prime] {S : Finset (Pl F)} {v : Pl F} (a : (iwahoriPairLevel p IwahoriModel.Rank.r S v).Act (TIw p IwahoriModel.Rank.r S v)) :
    (iwahoriPairLevel p IwahoriModel.Rank.r S v).Act (IwahoriUnitaryHeckeRing p IwahoriModel.Rank.r S v) where
  op t := a.op (twistedIwahoriSiegelSatake p IwahoriModel.Rank.r S v 0 t)
  mem t := a.mem _
  add s t := by rw [map_add]; exact a.add _ _
  mul s t := by rw [map_mul]; exact a.mul _ _
  alg s := by rw [AlgHom.commutes]; exact a.alg s
end WeightedShifting.IwahoriSiegelAction
namespace WeightedShifting
theorem iwahoriLowDegreeReduction_holds : IwahoriLowDegreeReduction := by
  intro hG hSat hLift hAct hPr hyp226 hRes n hn d
  letI : IwahoriModel.Rank := ⟨n, hn⟩
  obtain ⟨N₁, hN₁⟩ := hG d
  obtain ⟨N₂, hN₂⟩ := hLift d
  refine ⟨N₁, fun F _ _ p _ ι E₀ S v hd hB hBs hsp hov hvS hcv m₀ hm₀c => ?_⟩
  have hIQ := InteriorLevelAction.hasImagQuadraticSplitAtTwo_of_base₃ hB
  obtain ⟨bad1, hbad1⟩ := hN₁ F p (sPlus S v) (congruenceIwahoriLevel S v m₀) hd hIQ hBs
  obtain ⟨bad2, hbad2⟩ := hN₂ F p (sPlus S v) (congruenceIwahoriLevel S v m₀) hd hIQ hBs
  refine ⟨bad1 ∪ bad2 ∪ GenericHeckeElement.primesBelowPlaces₂ (sPlus S v), fun ℓ hℓ hℓb hspl k m hm₀ hdeep => ?_⟩
  simp only [Finset.mem_union, not_or] at hℓb
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := ZeroCoefficientCohomology.subsingleton_Ok_zero p
    refine ⟨cong n S m, m, le_rfl, ?_, le_rfl, fun _ => le_rfl, hm₀, fun a _ => ⟨PEmpty, inferInstance, PEmpty.elim,
      fun q _ Q _ y _ => by rw [ZeroCoefficientCohomology.cohomology_eq_zero_of_subsingleton _ _ _ q y]; exact smul_zero _⟩⟩
    rw [Subgroup.subgroupOf_self]
    infer_instance
  obtain ⟨w₀, hw₀, hmax⟩ := InteriorLevelAction.exists_w0 (Fact.out : p.Prime) hov m
  have hw₀S : w₀ ∈ S := hov hw₀
  have hc : cP w₀ ≠ w₀ := (hsp w₀ hw₀S).1
  have hcS : cP w₀ ∈ S := (hsp w₀ hw₀S).2
  obtain ⟨J₁, lam, X, hFS⟩ := AutomorphicCohomology.fSEx_holds F w₀ n p k (m w₀) Fact.out hw₀ hn
  have hShp := GenericElementRingMap.shp (v := v) (J₀ := J₁) k hk hyp226 hsp hov hcv hw₀ hdeep hFS.opn hFS.le
  obtain ⟨lam₁, hFS₁⟩ := InteriorLevelAction.cuspidalType_congr (EnlargedPlaceSetLevels.updatedCongruenceLevel_self (S := S) (v := v) (m := m)) ⟨lam, hFS⟩
  have hoff : ∀ w ∉ UnitaryTraceFormula.ovP F p, updatedCongruenceLevel S v m w₀ J₁ w = congruenceIwahoriLevel S v m₀ w := fun w hw => by
    have h1 : w ≠ w₀ := fun e => hw (e ▸ hw₀)
    have h2 : w ≠ cP w₀ := fun e => hw (e ▸ InteriorLevelAction.conjPlace_mem_placesOver₅ hw₀)
    rw [EnlargedPlaceSetLevels.updatedCongruenceLevel_of_ne_of_ne_conj h1 h2]
    simp [congruenceIwahoriLevel, hm₀ w hw]
  obtain ⟨ρ, hρ⟩ := aRepEx_holds (Ol p) (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S (updatedCongruenceLevel S v m w₀ J₁)) p k (lam₁.comp (InteriorLevelAction.cmpHom hw₀S))
    (Fact.out : p.Prime).pos
  have hKc : updatedCongruenceLevel S v m w₀ J₁ (cP w₀) = SymplecticTransfer.IntegralGLSubgroup (cP w₀) (Fin (2 * IwahoriModel.Rank.r)) := EnlargedPlaceSetLevels.updatedCongruenceLevel_conj hc
  have hrest : ∀ w ∈ S, w ≠ w₀ → w ≠ cP w₀ → updatedCongruenceLevel S v m w₀ J₁ w = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * IwahoriModel.Rank.r) (m w) :=
    fun w hw h1 h2 => by rw [EnlargedPlaceSetLevels.updatedCongruenceLevel_of_ne_of_ne_conj h1 h2]; simp [congruenceIwahoriLevel, hw]
  have hmc : ∀ w ∉ UnitaryTraceFormula.ovP F p, m (cP w) = m w := fun w hw => by
    have hcw : cP w ∉ UnitaryTraceFormula.ovP F p := fun h => hw (by have := InteriorLevelAction.conjPlace_mem_placesOver₅ h; rwa [InteriorLevelShape.cc] at this)
    rw [hm₀ _ hcw, hm₀ w hw, hm₀c]
  obtain ⟨ΓM, m', h1, h2, h3, h4, h5, hkill⟩ := hbad1 ℓ hℓ hℓb.1.1 hspl S _ hShp hoff k w₀ m lam₁ X
    (lam₁.comp (InteriorLevelAction.cmpHom hw₀S)) ρ hk hw₀ hFS₁ hKc (hmax _ (InteriorLevelAction.conjPlace_mem_placesOver₅ hw₀)) hrest hmc hdeep (fun γ h => rfl) hρ
  refine ⟨ΓM, m', h1, h2, h3, h4, fun w hw => (h5 w hw).trans (hm₀ w hw), fun a ha => ?_⟩
  have hvov : v ∉ UnitaryTraceFormula.ovP F p := fun h => hvS (hov h)
  obtain ⟨aU, haU⟩ := hAct F p S v (fun w hw => (hsp w hw).2) hvS hcv
  obtain ⟨pr, hpr⟩ := hPr (AutomorphicRepresentationsGL.FiniteAdeles₄ F)
  obtain ⟨hKeq, o, ho1, ho2⟩ := hSat F p S v aU a pr hBs.1.1 hsp hov hvS hcv hvov haU ha hpr
  have hlev : AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (updatedCongruenceLevel S v m w₀ J₁) = AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (unitaryIwahoriLevel v) :=
    GenericElementRingMap.levU_congr fun w hw => EnlargedPlaceSetLevels.updatedCongruenceLevel_of_notMem hw₀S hcS hw
  have hgen := IwahoriGenericElementProperty.isGen_genI haU hℓ hspl (GenericHeckeElement.not_mem_asIdeal_of_not_mem_primesBelowPlaces hℓ hℓb.2)
  obtain ⟨aU', hgen', ho1', hop1, hop2⟩ := InteriorLevelAction.exists_act_of_level_eq₂ hlev (fun L b => AutomorphicCohomology.IsGen b ℓ (IwahoriInteriorStatements.genI p n S v ℓ) ∧
      (∀ t, b.op t - MonoidAlgebra.mapDomain (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype (o t) ∈ L.ideal) ∧
      (∀ x : UnitaryTraceFormula.Ix (2 * IwahoriModel.Rank.r) (sPlus S v), AutomorphicCohomology.LocOp b x.1.1 (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _)
        (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin (2 * IwahoriModel.Rank.r))) (UnitaryTraceFormula.tk x.1.1 (2 * IwahoriModel.Rank.r) x.2)) (MvPolynomial.X (Sum.inl x))) ∧
      ∀ j : Fin (IwahoriModel.Rank.r + 1), AutomorphicCohomology.LocOp b v (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw v (2 * IwahoriModel.Rank.r))
        (UnitaryTraceFormula.tk v (2 * IwahoriModel.Rank.r) j)) (MvPolynomial.X (Sum.inr j)))
    aU ⟨hgen, ho1, haU.1, haU.2⟩
  obtain ⟨mm, x, hx⟩ := hbad2 ℓ hℓ hℓb.1.2 hspl S _ hShp hoff v rfl hvS hcv
    (fun w hw => EnlargedPlaceSetLevels.updatedCongruenceLevel_of_notMem hw₀S hcS hw) ι E₀ k (m w₀) w₀ lam₁ X
    (lam₁.comp (InteriorLevelAction.cmpHom hw₀S)) ρ aU' hw₀ hFS₁ (fun x hx j hj => by
      rw [hKc]
      apply AutomorphicCohomology.ComponentCommutation.comp_int
      rw [hj.self]
      exact UnitaryTraceFormula.LocalRepresentationTraces.principalCongruenceSubgroup_le_maximalCompact₂ UnitaryTraceFormula.os0 _ (hFS₁.le hx)) (fun γ h => rfl) hρ ⟨hop1, hop2⟩
  refine ⟨Fin mm, inferInstance, x, fun q hq Q hQ y hy => ?_⟩
  have hK' : ((AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (updatedCongruenceLevel S v m w₀ J₁)).K.comap (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype).map pr =
      (iwahoriPairLevel p n S v).K :=
    (congrArg (fun L : ArithmeticGroupCohomology.Level (Ol p) (IwahoriModel.VH.UUa F) => (L.K.comap (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype).map pr) hlev).trans hKeq
  have hlev2 : ArithmeticGroupCohomology.Level.triv (Ol p) (((AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (updatedCongruenceLevel S v m w₀ J₁)).K.comap
      (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype).map pr) = iwahoriPairLevel p n S v := congrArg (ArithmeticGroupCohomology.Level.triv (Ol p)) hK'
  obtain ⟨aM, ho2', hT⟩ := InteriorLevelAction.exists_act_of_level_eq₂ hlev2 (fun L b => (∀ t, b.op t - MonoidAlgebra.mapDomain pr (o t) ∈ L.ideal) ∧
      ∀ t' : IwahoriUnitaryHeckeRing p n S v, (∀ z ∈ IntegralDuality.InteriorCohomology (IntegralDuality.InvariantSubspaceFamily.prop ((IntegralDuality.stdRep F (Fin n)).comp ΓM.subtype)).spanDownwardFamily
        (AutomorphicCohomology.coefficientModule b (1 : Representation (Ol p) ΓM (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp ΓM.subtype)) q, t' • z = 0) →
        ∀ z ∈ IwahoriInteriorStatements.interiorClassesIwahoriLevel a ΓM k q, twistedIwahoriSiegelSatake p n S v 0 t' • z = 0)
    (IwahoriSiegelAction.iwahoriSatakeAction a) ⟨ho2, fun t' ht z hz => hRes _ _ _ _ _ _ _ (iwahoriPairLevel p n S v) a (IwahoriSiegelAction.iwahoriSatakeAction a) _ _ _ q _ t'
      (by show a.op (twistedIwahoriSiegelSatake p n S v 0 t') - a.op (twistedIwahoriSiegelSatake p n S v 0 t') ∈ _; rw [sub_self]; exact zero_mem _) ht z hz⟩
  have hq' : q < AutomorphicCohomology.middleDegree F := by rw [AutomorphicCohomology.middleDegree, hd]; exact hq
  have hk2 := hkill (IwahoriUnitaryHeckeRing p n S v) aU' o pr aM (IwahoriInteriorStatements.genI p n S v ℓ) (IwahoriInteriorStatements.genI p n S v ℓ * Q) hpr hgen' ho1' ho2'
    (hx Q hQ) q hq'
  rw [show (2 : IwahoriUnitaryHeckeRing p n S v) * IwahoriInteriorStatements.genI p n S v ℓ ^ (2 * N₁ + 1) * Q =
    2 * IwahoriInteriorStatements.genI p n S v ℓ ^ (2 * N₁) * (IwahoriInteriorStatements.genI p n S v ℓ * Q) by ring]
  exact hT _ hk2 y hy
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
namespace LevelRestrictionPair
open LocalHeckeOperators PlaceHeckeIdeal LocalUnitaryEmbedding DoubleCosetTransport UnitaryDistantCommutation UnitaryConjugatePair ConjugatePlaceIwahori
variable [Rank] {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem res_v (p : ℕ) [Fact p.Prime] (S : Finset (Pl E)) (v : Pl E) (hvS : v ∉ S) (hcS : UnitaryLift.cP v ∉ S)
    (j : GL (Fin (2 * Rank.r)) (Fv E v) →* IwahoriModel.VH.UUa E) (hj : IwahoriModel.VH.IsLocalUnitaryEmbedding v j) :
    (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (UnitaryIwahoriStatements.unitaryIwahoriLevel v)).res j = Level.triv (Ol p) (AutomorphicRepresentationsGL.Iw v (2 * Rank.r)) := by
  refine level_eq _ _ (Subgroup.ext fun k => ?_) fun _ => rfl
  show j k ∈ IwahoriModel.VH.unitaryProductLevel₂ (fun u => if u ∈ S then ⊤ else UnitaryIwahoriStatements.unitaryIwahoriLevel v u) ↔ _
  constructor
  · intro h
    have := mem_prodUnitary_iff.1 h v
    rw [hj.self] at this
    simpa [hvS, UnitaryIwahoriStatements.unitaryIwahoriLevel] using this
  · intro hk
    refine mem_prodUnitary_iff.2 fun u => ?_
    by_cases h1 : u = v
    · subst h1; rw [hj.self]; simpa [hvS, UnitaryIwahoriStatements.unitaryIwahoriLevel] using hk
    by_cases h2 : u = UnitaryLift.cP v
    · subst h2; simpa [hcS, UnitaryIwahoriStatements.unitaryIwahoriLevel] using cmpUU_mem_iwahori v (UnitaryLift.cP v) (AutomorphyLiftingStatement.cPl_cPl v) j hj k hk
    · rw [hj.other k u h1 h2]; exact one_mem _
theorem res_w (p : ℕ) [Fact p.Prime] (S : Finset (Pl E)) (v w : Pl E) (hwS : w ∉ S) (hcS : UnitaryLift.cP w ∉ S)
    (e1 : w ≠ v) (e2 : w ≠ UnitaryLift.cP v) (e3 : UnitaryLift.cP w ≠ v) (e4 : UnitaryLift.cP w ≠ UnitaryLift.cP v)
    (j : GL (Fin (2 * Rank.r)) (Fv E w) →* IwahoriModel.VH.UUa E) (hj : IwahoriModel.VH.IsLocalUnitaryEmbedding w j) :
    (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (UnitaryIwahoriStatements.unitaryIwahoriLevel v)).res j = Level.triv (Ol p) (LocalIntegralGLSubgroup w) := by
  refine level_eq _ _ (Subgroup.ext fun k => ?_) fun _ => rfl
  show j k ∈ IwahoriModel.VH.unitaryProductLevel₂ (fun u => if u ∈ S then ⊤ else UnitaryIwahoriStatements.unitaryIwahoriLevel v u) ↔ _
  constructor
  · intro h
    have := mem_prodUnitary_iff.1 h w
    rw [hj.self] at this
    simpa [hwS, UnitaryIwahoriStatements.unitaryIwahoriLevel, e1, e2] using this
  · intro hk
    refine mem_prodUnitary_iff.2 fun u => ?_
    by_cases h1 : u = w
    · subst h1; rw [hj.self]; simpa [hwS, UnitaryIwahoriStatements.unitaryIwahoriLevel, e1, e2] using hk
    by_cases h2 : u = UnitaryLift.cP w
    · subst h2; simpa [hcS, UnitaryIwahoriStatements.unitaryIwahoriLevel, e3, e4] using int_gen w (UnitaryLift.cP w) (AutomorphyLiftingStatement.cPl_cPl w) j hj k hk
    · rw [hj.other k u h1 h2]; exact one_mem _
theorem pairL (p : ℕ) [Fact p.Prime] (L : Level (Ol p) (IwahoriModel.VH.UUa E)) (w : Pl E)
    (j : GL (Fin (2 * Rank.r)) (Fv E w) →* IwahoriModel.VH.UUa E) (j' : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP w)) →* IwahoriModel.VH.UUa E)
    (hj : IwahoriModel.VH.IsLocalUnitaryEmbedding w j) (hj' : IwahoriModel.VH.IsLocalUnitaryEmbedding (UnitaryLift.cP w) j')
    (fc : ∀ x ∈ L.K, ∃ k, j k ∈ L.K ∧ ∀ h, Commute (x * (j k)⁻¹) (j h)) (rs : L.res j = Level.triv (Ol p) (LocalIntegralGLSubgroup w))
    (t : GL (Fin (2 * Rank.r)) (Fv E w))
    (t' : GL (Fin (2 * Rank.r)) (Fv E (UnitaryLift.cP w))) (ht : ∀ a b, a ≠ b → t.val a b = 0)
    (ht' : ∀ a b, a ≠ b → (t'⁻¹).val a b = 0) (ht'' : ∀ a b, a ≠ b → t'.val a b = 0) :
    dbl (Ol p) j (LocalIntegralGLSubgroup w) t * dbl (Ol p) j' (LocalIntegralGLSubgroup (UnitaryLift.cP w)) t' - dbl (Ol p) j' (LocalIntegralGLSubgroup (UnitaryLift.cP w)) t' * dbl (Ol p) j (LocalIntegralGLSubgroup w) t ∈
      L.ideal := by
  let φ := (IwahoriModel.VH.unitaryLocalComponent w).comp j'
  have hφ : ∀ g, φ g = IwahoriModel.VH.unitaryLocalComponent w (j' g) := fun g => rfl
  have hd : ∀ a b, a ≠ b → (φ t').val a b = 0 := diag_ent w j' hj' t' ht'
  have p1 := PlaceHeckeIdeal.place L w j fc rs t (φ t') ht hd
  have p2 := PlaceHeckeIdeal.place L w j fc rs (φ t') t hd ht
  have hjc : j' = j.comp φ := MonoidHom.ext fun g => (phi_eq w j j' hj hj' g).symm
  have hK : ∀ h, φ h ∈ LocalIntegralGLSubgroup w ↔ h ∈ LocalIntegralGLSubgroup (UnitaryLift.cP w) := fun h => ⟨fun hh => by
    have := int_gen w (UnitaryLift.cP w) (AutomorphyLiftingStatement.cPl_cPl w) j hj (φ h) hh
    rwa [hφ, phi_eq w j j' hj hj', hj'.self] at this, fun hh => int_aux w j' hj' h hh⟩
  have hs : ∀ k' ∈ LocalIntegralGLSubgroup w, ∃ k ∈ LocalIntegralGLSubgroup (UnitaryLift.cP w), φ k = k' := fun k' hk' =>
    ⟨IwahoriModel.VH.unitaryLocalComponent (UnitaryLift.cP w) (j k'), int_gen w (UnitaryLift.cP w) (AutomorphyLiftingStatement.cPl_cPl w) j hj k' hk', by
      rw [hφ, same_c' w (x := j' _) (y := j k') (by rw [hj'.self]), hj.self]⟩
  have o' := orb_fin (UnitaryLift.cP w) t' ht''
  have hT := tr (R := Ol p) φ (LocalIntegralGLSubgroup (UnitaryLift.cP w)) (LocalIntegralGLSubgroup w) hK hs t' o'
  have e' : dbl (Ol p) j (LocalIntegralGLSubgroup w) (φ t') - dbl (Ol p) j' (LocalIntegralGLSubgroup (UnitaryLift.cP w)) t' ∈ L.ideal := by
    rw [dbl_map _ _ _ (orb_fin w _ hd), dbl_map _ _ _ o', hjc, map_comp]
    have := place_ideal L w j fc rs _ (neg_mem hT)
    rw [neg_sub] at this
    have h2 := map_sub (MonoidAlgebra.mapDomainRingHom (Ol p) j) (dbl (Ol p) (MonoidHom.id _) (LocalIntegralGLSubgroup w) (φ t'))
      (MonoidAlgebra.mapDomain φ (dbl (Ol p) (MonoidHom.id _) (LocalIntegralGLSubgroup (UnitaryLift.cP w)) t'))
    simp only [MonoidAlgebra.mapDomainRingHom_apply] at h2
    rwa [h2] at this
  have e : dbl (Ol p) j (LocalIntegralGLSubgroup w) t - dbl (Ol p) j (LocalIntegralGLSubgroup w) t ∈ L.ideal := by rw [sub_self]; exact zero_mem _
  exact comm_congr _ p1.1 p2.1 p1.2 e e'
end LevelRestrictionPair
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
open UnitaryCusps.Face (iwahoriPairLevel TIw IsIwahoriOperatorAction HIw uVar sPlus satI)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace IwahoriGeneratorStatements
open UnitaryIwahoriStatements (unitaryIwahoriLevel IsHeckeActionUnitaryIwahori)
def IwahoriLevelLeviImage : Prop := ∀ [IwahoriModel.Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F)) (v : Pl F)
  (pr : IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* ArithmeticGroupCohomology.GLa F IwahoriModel.Rank.r),
  UnitaryLift.Unr F → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → v ∉ S → cP v ≠ v → IsSiegelProjection pr →
  ((AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (unitaryIwahoriLevel v)).K.comap (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype).map pr = (iwahoriPairLevel p IwahoriModel.Rank.r S v).K
def SatakeRelationOnGenerator : Prop := ∀ [IwahoriModel.Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F)) (v : Pl F)
  (A : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (unitaryIwahoriLevel v)).Act (IwahoriUnitaryHeckeRing p IwahoriModel.Rank.r S v)) (B : (iwahoriPairLevel p IwahoriModel.Rank.r S v).Act (TIw p IwahoriModel.Rank.r S v))
  (pr : IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* ArithmeticGroupCohomology.GLa F IwahoriModel.Rank.r),
  UnitaryLift.Unr F → (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → v ∉ S → cP v ≠ v → v ∉ UnitaryTraceFormula.ovP F p →
  IsHeckeActionUnitaryIwahori p S v A → IsIwahoriOperatorAction p B → IsSiegelProjection pr → ∀ x, ∃ y : MonoidAlgebra (Ol p) (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)),
    A.op (X x) - MonoidAlgebra.mapDomain (IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype y ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S (unitaryIwahoriLevel v)).ideal ∧
    B.op (twistedIwahoriSiegelSatake p IwahoriModel.Rank.r S v 0 (X x)) - MonoidAlgebra.mapDomain pr y ∈ (iwahoriPairLevel p IwahoriModel.Rank.r S v).ideal
end IwahoriGeneratorStatements
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IwahoriSiegelSatakeAssembly
theorem iwahoriSiegelSatakeCompatibility_of (hK : IwahoriGeneratorStatements.IwahoriLevelLeviImage) (hG : IwahoriGeneratorStatements.SatakeRelationOnGenerator) : UnitaryIwahoriStatements.IwahoriSiegelSatakeCompatibility := by
  intro _ F _ _ p _ S v A B pr hU hS hp hvS hvc hvp hA hB hpr
  exact ⟨hK F p S v pr hU hS hvS hvc hpr,
    CongruenceExtension.extend _ _ _ _ A B (twistedIwahoriSiegelSatake p IwahoriModel.Rank.r S v 0) (hG F p S v A B pr hU hS hp hvS hvc hvp hA hB hpr)⟩
end IwahoriSiegelSatakeAssembly
end WeightedShifting
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (Level)
open UnitaryCusps.Face (sPlus)
open WeightedShifting.UnitaryIwahoriStatements (unitaryIwahoriLevel IsHeckeActionUnitaryIwahori)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IwahoriLiftingStatements
variable [IwahoriModel.Rank]
def GenericElementAndOperatorSupport : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S : Finset (Pl E)),
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn E ℓ → ∀ (S₀ : Finset (Pl E)) (v : Pl E) (J : AutomorphicCohomology.LocalLevelFamily E)
    (a : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S₀ J).Act (IwahoriUnitaryHeckeRing p IwahoriModel.Rank.r S₀ v)), S = sPlus S₀ v → v ∉ S₀ → cP v ≠ v →
    (∀ w, cP w ∈ S₀ ↔ w ∈ S₀) → IsHeckeActionUnitaryIwahori p S₀ v a → AutomorphicCohomology.IsGen a ℓ (IwahoriInteriorStatements.genI p IwahoriModel.Rank.r S₀ v ℓ) ∧ AutomorphicCohomology.IsSupportedAwayFrom a S₀
def DecompositionForSubsetOfPlaces : Prop := IntegralDuality.UnitarySPartExists → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime]
  (S₀ S : Finset (Pl E)) (J : AutomorphicCohomology.LocalLevelFamily E) (ι : Ql p ≃+* ℂ) (k r₀ : ℕ) (w₀ : Pl E) (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) X
  (lam' : AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J →* Multiplicative (ZMod (p ^ k))) (ρ : Representation (Ol p) (AutomorphicCohomology.unitaryCongruenceSubgroup₂ S₀ J) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k))),
  AutomorphicCohomology.LevelShape p S₀ S J → w₀ ∈ UnitaryTraceFormula.ovP E p → AutomorphicCohomology.IsCuspidalType p k r₀ (J w₀) lam X →
  (∀ x ∈ J w₀, ∀ j, IsLocalUnitaryEmbedding w₀ j → unitaryLocalComponent (cP w₀) (j x) ∈ J (cP w₀)) →
  (∀ γ h, lam' γ = lam ⟨unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ E γ.1), h⟩) → IsARep p k lam' ρ →
  ∃ (I : Type) (_ : Fintype I) (l : I → AutomorphicCohomology.UnitaryWeight E) (L : I → Level ℂ (UUa E))
    (u : ∀ i, ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k) →ₛₗ[AutomorphicCohomology.toC ι] ((∀ c, Fin ((l i).d c)) → ℂ)), AutomorphicCohomology.SupercuspidalTypeDecomposition ι S ρ I l L u ∧ ∀ i, (l i).a = 0
def IwahoriMapsToConjugateIwahori : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (w : Pl E) (j : GLv (Fin (2 * IwahoriModel.Rank.r)) w →* UUa E),
  IsLocalUnitaryEmbedding w j → ∀ z ∈ AutomorphicRepresentationsGL.Iw w (2 * IwahoriModel.Rank.r), unitaryLocalComponent (cP w) (j z) ∈ AutomorphicRepresentationsGL.Iw (cP w) (2 * IwahoriModel.Rank.r)
def SphericalVectorsAtMostLine : Prop := ∀ (E : Fld) [NumberField E] (w : Pl E) (N : ℕ) (ρ : Rp (GLv (Fin N) w)), 0 < N → ρ.Good →
  ∀ (n : ℕ) (y : Fin n → ρ.Y), (∀ i, ∀ z ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), ρ.π z (y i) = y i) → LinearIndependent ℂ y → n ≤ 1
def WeightZeroCuspGaloisPoint : Prop := UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms → EichlerShimuraIwahori.CharpolyFrobeniusIwahori → ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)
  (E₀ : Fld) (S : Finset (Pl E)) (Pi : Cusp E (Fin (2 * IwahoriModel.Rank.r))), UnitaryTraceFormula.ovP E p ⊆ S → UnitaryTraceFormula.Coh 0 Pi → UnitaryTraceFormula.SphIn Pi →
  (∀ w ∉ S, (Pi.loc w).Sph) →
  ∃ x : GPt p ι E₀ (2 * IwahoriModel.Rank.r) S, (∀ (i : UnitaryTraceFormula.Ix (2 * IwahoriModel.Rank.r) S) (y : (Pi.loc i.1.1).Y),
    (∀ z ∈ SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin (2 * IwahoriModel.Rank.r)), (Pi.loc i.1.1).π z y = y) →
    (Pi.loc i.1.1).π.asAlgebraHom (AutomorphicCohomology.zC ι (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin (2 * IwahoriModel.Rank.r)))
      (UnitaryTraceFormula.tk i.1.1 (2 * IwahoriModel.Rank.r) i.2))) y = AutomorphicCohomology.toC ι (x.b i) • y) ∧
  ∀ (w : Pl E) (o : UnitarySimilitudeShimura.Over E w) α, w ∉ UnitaryTraceFormula.ovP E p → cP w ≠ w → NonPolarizableAndCovers.HasIwahoriEigenvector (Pi.loc w) α →
    (∀ φ, IsFrob E o.P φ → (AutomorphyLiftingStatement.gen x.r φ⁻¹).val.charpoly.map ι.toRingHom =
      UnitaryTraceFormula.NormalizedHeckePolynomial (2 * IwahoriModel.Rank.r) w (Finset.univ.val.map α)) ∧
    ∀ s ∈ Ine o.P ⊓ Gal E, IsNilpotent ((AutomorphyLiftingStatement.gen x.r s).val - 1)
def PlaceOverAndFrobeniusExist : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (w : Pl E), ∃ o : UnitarySimilitudeShimura.Over E w, ∃ φ, IsFrob E o.P φ
def FinitelyManyRefinements : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (w : Pl E) (N : ℕ) (f : Polynomial ℂ),
  {α : Fin N → ℂ | UnitaryTraceFormula.NormalizedHeckePolynomial N w (Finset.univ.val.map α) = f}.Finite
def RefinementEigenvaluesIntegral : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (N : ℕ)
  (r : Rep N (Ol p)) (w : Pl E) (o : UnitarySimilitudeShimura.Over E w) φ (α : Fin N → ℂ), w ∉ UnitaryTraceFormula.ovP E p → IsFrob E o.P φ →
  (AutomorphyLiftingStatement.gen r φ⁻¹).val.charpoly.map ι.toRingHom = UnitaryTraceFormula.NormalizedHeckePolynomial N w (Finset.univ.val.map α) →
  ∀ k ≤ N, ∃ b : Ol p, ι (b : Ql p) = NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N k)
def IwahoriEigenvectorGivesRefinement : Prop := IwahoriFixedDimensionBound₃ → NonPolarizableAndCovers.IwahoriRefinements → ∀ (E : Fld) [NumberField E] (w : Pl E) (N K : ℕ) (ρ : Rp (GLv (Fin N) w)),
  0 < N → ρ.Good → ∀ y ∈ UnitaryBaseChange.fx ρ (AutomorphicRepresentationsGL.Iw w N), y ≠ 0 → ∀ c : ℕ → ℂ,
  (∀ k ≤ K, UnitaryBaseChange.hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w (NonPolarizableAndCovers.fundamentalCoweight N k)) y = c k • y) →
  ∃ α, NonPolarizableAndCovers.HasIwahoriEigenvector ρ α ∧ ∀ k ≤ K, k ≤ N → c k = NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight N k)
def IwahoriDoubleCosetOperatorEq : Prop := ∀ (E : Fld) [NumberField E] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (w : Pl E) (N k : ℕ)
  (ρ : Rp (GLv (Fin N) w)) (y : ρ.Y), (∀ z ∈ AutomorphicRepresentationsGL.Iw w N, ρ.π z y = y) →
  ρ.π.asAlgebraHom (AutomorphicCohomology.zC ι (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw w N) (UnitaryTraceFormula.tk w N k))) y =
    UnitaryBaseChange.hk ρ (AutomorphicRepresentationsGL.Iw w N) (SymplecticTransfer.tμ N w (NonPolarizableAndCovers.fundamentalCoweight N k)) y
def NatEqUnitMulPrimePow : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), n ≠ 0 → ∃ (u : (Ol p)ˣ) (a : ℕ), (n : Ol p) = u * (p : Ol p) ^ a
def IsotypicVectorsLevelFixed : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (S₀ : Finset (Pl E)) (J : AutomorphicCohomology.LocalLevelFamily E) (L : Level ℂ (UUa E))
  (w : Pl E) (e : GLv (Fin (2 * IwahoriModel.Rank.r)) w →* UUa E) (σ : Rp (GLv (Fin (2 * IwahoriModel.Rank.r)) w)) (y : σ.Y),
  L.K = unitaryProductLevel₂ J → (∀ k : L.K, (∀ u ∈ S₀, unitaryLocalComponent u k.1 = 1) → L.χ k = 1) → w ∉ S₀ → cP w ∉ S₀ → cP w ≠ w →
  (∀ z ∈ J w, unitaryLocalComponent (cP w) (e z) ∈ J (cP w)) → IsLocalUnitaryEmbedding w e → AutomorphicCohomology.IsoAt L e σ y → ∀ z ∈ J w, σ.π z y = y
end IwahoriLiftingStatements
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryCusps.Face (sPlus)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LevelFamilyAssembly
variable [IwahoriModel.Rank] {E : Fld} [NumberField E] [IsCMField E]
theorem family (hO : IwahoriLiftingStatements.PlaceOverAndFrobeniusExist) (hF : IwahoriLiftingStatements.FinitelyManyRefinements) (hI : IwahoriLiftingStatements.RefinementEigenvaluesIntegral) {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
    (E₀ : Fld) (S₀ : Finset (Pl E)) (v : Pl E) (hv : v ∉ UnitaryTraceFormula.ovP E p) {m : ℕ} (Pi : Fin m → Cusp E (Fin (2 * IwahoriModel.Rank.r)))
    (x₀ : Fin m → GPt p ι E₀ (2 * IwahoriModel.Rank.r) (sPlus S₀ v))
    (polarization_condition : ∀ j (o : UnitarySimilitudeShimura.Over E v) α, NonPolarizableAndCovers.HasIwahoriEigenvector ((Pi j).loc v) α →
      (∀ φ, IsFrob E o.P φ → (AutomorphyLiftingStatement.gen (x₀ j).r φ⁻¹).val.charpoly.map ι.toRingHom =
        UnitaryTraceFormula.NormalizedHeckePolynomial (2 * IwahoriModel.Rank.r) v (Finset.univ.val.map α)) ∧
      ∀ s ∈ Ine o.P ⊓ Gal E, IsNilpotent ((AutomorphyLiftingStatement.gen (x₀ j).r s).val - 1)) :
    ∃ (M : ℕ) (x : Fin M → IwahoriRefinedGaloisPoint p ι E₀ IwahoriModel.Rank.r S₀ v), ∀ j α, NonPolarizableAndCovers.HasIwahoriEigenvector ((Pi j).loc v) α →
      ∃ n, (x n).b = (x₀ j).b ∧ (x n).α = α := by
  obtain ⟨o, φ, hφ⟩ := hO E v
  have hfin : ∀ j, {α | NonPolarizableAndCovers.HasIwahoriEigenvector ((Pi j).loc v) α}.Finite := fun j =>
    (hF E v (2 * IwahoriModel.Rank.r) ((AutomorphyLiftingStatement.gen (x₀ j).r φ⁻¹).val.charpoly.map ι.toRingHom)).subset
      (fun α hα => ((polarization_condition j o α hα).1 φ hφ).symm)
  have hk : ∀ k : Fin (IwahoriModel.Rank.r + 1), (k : ℕ) ≤ 2 * IwahoriModel.Rank.r := fun k => by have := k.isLt; omega
  let mk : (Σ j : Fin m, (hfin j).toFinset) → IwahoriRefinedGaloisPoint p ι E₀ IwahoriModel.Rank.r S₀ v := fun q =>
    { toGPt := x₀ q.1
      u := fun k => Classical.choose (hI E p ι (2 * IwahoriModel.Rank.r) (x₀ q.1).r v o φ q.2.1 hv hφ
        ((polarization_condition q.1 o q.2.1 ((hfin q.1).mem_toFinset.1 q.2.2)).1 φ hφ) k (hk k))
      α := q.2.1
      ne := ((hfin q.1).mem_toFinset.1 q.2.2).1
      refinementEigenvalue := fun k => Classical.choose_spec (hI E p ι (2 * IwahoriModel.Rank.r) (x₀ q.1).r v o φ q.2.1 hv hφ
        ((polarization_condition q.1 o q.2.1 ((hfin q.1).mem_toFinset.1 q.2.2)).1 φ hφ) k (hk k))
      frob := fun o' φ' h => (polarization_condition q.1 o' q.2.1 ((hfin q.1).mem_toFinset.1 q.2.2)).1 φ' h
      uni := fun o' => (polarization_condition q.1 o' q.2.1 ((hfin q.1).mem_toFinset.1 q.2.2)).2 }
  let e := Fintype.equivFin (Σ j : Fin m, (hfin j).toFinset)
  refine ⟨Fintype.card (Σ j : Fin m, (hfin j).toFinset), fun n => mk (e.symm n), fun j α hα => ?_⟩
  let q : Σ j : Fin m, (hfin j).toFinset := ⟨j, α, (hfin j).mem_toFinset.2 hα⟩
  have hq : e.symm (e q) = q := e.symm_apply_apply q
  refine ⟨e q, ?_, ?_⟩
  · show (mk (e.symm (e q))).b = _
    rw [hq]
  · show (mk (e.symm (e q))).α = _
    rw [hq]
end LevelFamilyAssembly
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace PolarizedColonIdeal
section colon
variable {T H : Type} [CommRing T] [AddCommGroup H] [Module T H]
def colon (g : T) (P : Submodule T H) : Ideal T where
  carrier := {t | ∀ y : H, (g * t) • y ∈ P}
  add_mem' := fun ha hb y => by rw [mul_add, add_smul]; exact P.add_mem (ha y) (hb y)
  zero_mem' := fun y => by rw [mul_zero, zero_smul]; exact P.zero_mem
  smul_mem' := fun c t ht y => by
    rw [smul_eq_mul, mul_left_comm, mul_smul]; exact P.smul_mem c (ht y)
theorem mem_colon {g t : T} {P : Submodule T H} : t ∈ colon g P ↔ ∀ y : H, (g * t) • y ∈ P := Iff.rfl
theorem sat_mem (hS : IwahoriLiftingStatements.NatEqUnitMulPrimePow) {p : ℕ} [Fact p.Prime] [Algebra (Ol p) T] (g : T) (n : ℕ) (t : T) (hn : n ≠ 0)
    (h : (n : T) * t ∈ colon g (IntegralDuality.powerTorsionSubmodule (algebraMap (Ol p) T p) H)) :
    t ∈ colon g (IntegralDuality.powerTorsionSubmodule (algebraMap (Ol p) T p) H) := by
  obtain ⟨u, a, hu⟩ := hS p n hn
  intro y
  obtain ⟨k, hk⟩ := h y
  refine ⟨k + a, ?_⟩
  have e : (n : T) = algebraMap (Ol p) T (u : Ol p) * algebraMap (Ol p) T p ^ a := by
    rw [← map_natCast (algebraMap (Ol p) T), hu, map_mul, map_pow]
  have hu1 : algebraMap (Ol p) T ((u⁻¹ : (Ol p)ˣ) : Ol p) * algebraMap (Ol p) T (u : Ol p) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have h2 : algebraMap (Ol p) T ((u⁻¹ : (Ol p)ˣ) : Ol p) • (algebraMap (Ol p) T p ^ k • (g * ((n : T) * t)) • y) = 0 := by
    rw [hk, smul_zero]
  rw [smul_smul, smul_smul] at h2
  rw [smul_smul]
  rw [← h2, e]
  congr 1
  linear_combination (-(algebraMap (Ol p) T p ^ (k + a) * (g * t))) * hu1
theorem smul_mem_ptors_of_mem_pow (hS : IwahoriLiftingStatements.NatEqUnitMulPrimePow) (hZ : SaturatedIdealPolarisation) {p : ℕ} [Fact p.Prime] [Algebra (Ol p) T] (g : T) (I : Ideal T) (M : ℕ)
    (h : ∀ Q ∈ I, ∀ y : H, (g * Q ^ M) • y ∈ IntegralDuality.powerTorsionSubmodule (algebraMap (Ol p) T p) H) :
    ∀ Q ∈ I ^ M, ∀ y : H, (g * Q) • y ∈ IntegralDuality.powerTorsionSubmodule (algebraMap (Ol p) T p) H :=
  fun Q hQ => hZ T I (colon g (IntegralDuality.powerTorsionSubmodule (algebraMap (Ol p) T p) H)) M (fun n t hn ht => sat_mem hS g n t hn ht) h hQ
end colon
theorem eval2_toC_eq_zero_of_eval_eq_zero₂ {σ : Type} {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (b : σ → Ol p) (Q : MvPolynomial σ (Ol p))
    (h : MvPolynomial.eval b Q = 0) : MvPolynomial.eval₂ (AutomorphicCohomology.toC ι) (fun x => AutomorphicCohomology.toC ι (b x)) Q = 0 := by
  have := MvPolynomial.eval₂_comp_left (AutomorphicCohomology.toC ι) (RingHom.id _) b Q
  simp only [RingHom.comp_id] at this
  rw [show (fun x => AutomorphicCohomology.toC ι (b x)) = AutomorphicCohomology.toC ι ∘ b from rfl, ← this]
  change AutomorphicCohomology.toC ι (MvPolynomial.eval b Q) = 0
  rw [h, map_zero]
end PolarizedColonIdeal
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IwahoriLiftEvaluationSums
variable [IwahoriModel.Rank] {E : Fld} [NumberField E] [IsCMField E]
abbrev SplitPlacesOff (S : Finset (Pl E)) : Type := {w : Pl E // w ∉ S ∧ cP w ≠ w}
def IwahoriPlaceVariables (S : Finset (Pl E)) : Option (SplitPlacesOff S) → Type
  | none => Fin (IwahoriModel.Rank.r + 1)
  | some _ => Fin (2 * IwahoriModel.Rank.r + 1)
def underlyingPlace {S : Finset (Pl E)} (v : Pl E) : Option (SplitPlacesOff S) → Pl E
  | none => v
  | some w => w.1
def eV {S : Finset (Pl E)} : (Σ b, IwahoriPlaceVariables S b) → UnitaryTraceFormula.Ix (2 * IwahoriModel.Rank.r) S ⊕ Fin (IwahoriModel.Rank.r + 1)
  | ⟨none, k⟩ => Sum.inr k
  | ⟨some w, i⟩ => Sum.inl (w, i)
def fV {S : Finset (Pl E)} : UnitaryTraceFormula.Ix (2 * IwahoriModel.Rank.r) S ⊕ Fin (IwahoriModel.Rank.r + 1) → Σ b, IwahoriPlaceVariables S b
  | Sum.inl x => ⟨some x.1, x.2⟩
  | Sum.inr k => ⟨none, k⟩
theorem variableIndex_left_inv {S : Finset (Pl E)} (x : UnitaryTraceFormula.Ix (2 * IwahoriModel.Rank.r) S ⊕ Fin (IwahoriModel.Rank.r + 1)) : eV (fV x) = x := by
  rcases x with x | k
  · rfl
  · rfl
def zv (p : ℕ) [Fact p.Prime] {S : Finset (Pl E)} (v : Pl E) :
    ∀ b, IwahoriPlaceVariables S b → MonoidAlgebra (Ol p) (GLv (Fin (2 * IwahoriModel.Rank.r)) (underlyingPlace v b))
  | none, k => ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw v (2 * IwahoriModel.Rank.r)) (UnitaryTraceFormula.tk v (2 * IwahoriModel.Rank.r) ((show Fin (IwahoriModel.Rank.r + 1) from k) : ℕ))
  | some w, i => ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w.1 (Fin (2 * IwahoriModel.Rank.r))) (UnitaryTraceFormula.tk w.1 (2 * IwahoriModel.Rank.r) ((show Fin (2 * IwahoriModel.Rank.r + 1) from i) : ℕ))
def IwahoriPlaceDimensionBound {S : Finset (Pl E)} : Option (SplitPlacesOff S) → ℕ
  | none => (2 * IwahoriModel.Rank.r).factorial
  | some _ => 1
theorem aeval_rename_fV {p : ℕ} [Fact p.Prime] (S : Finset (Pl E))
    (Q : MvPolynomial (UnitaryTraceFormula.Ix (2 * IwahoriModel.Rank.r) S ⊕ Fin (IwahoriModel.Rank.r + 1)) (Ol p)) :
    MvPolynomial.aeval (fun σ : Σ b, IwahoriPlaceVariables S b => (X (eV σ) : MvPolynomial (UnitaryTraceFormula.Ix (2 * IwahoriModel.Rank.r) S ⊕ Fin (IwahoriModel.Rank.r + 1)) (Ol p)))
      (rename fV Q) = Q := by
  rw [MvPolynomial.aeval_rename]
  have : ((fun σ : Σ b, IwahoriPlaceVariables S b => (X (eV σ) : MvPolynomial (UnitaryTraceFormula.Ix (2 * IwahoriModel.Rank.r) S ⊕ Fin (IwahoriModel.Rank.r + 1)) (Ol p))) ∘ fV) = X := by
    funext x; simp [variableIndex_left_inv]
  rw [this, MvPolynomial.aeval_X_left_apply]
theorem sum_F (S : Finset (Pl E)) : 1 + ∑ b ∈ ({none} : Finset (Option (SplitPlacesOff S))), (IwahoriPlaceDimensionBound b - 1) = (2 * IwahoriModel.Rank.r).factorial := by
  rw [Finset.sum_singleton]
  show 1 + ((2 * IwahoriModel.Rank.r).factorial - 1) = _
  have := Nat.factorial_pos (2 * IwahoriModel.Rank.r)
  omega
end IwahoriLiftEvaluationSums
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open UnitaryCusps.Face (sPlus)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GenericElementSupport
variable [Rank]
theorem off_var {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] {S : Finset (Pl E)} {J : AutomorphicCohomology.LocalLevelFamily E}
    {σ : Type} (a : (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S J).Act (MvPolynomial σ (Ol p))) (hcj : ∀ w, cP w ∈ S ↔ w ∈ S)
    (hX : ∀ n : σ, ∃ (w : Pl E) (z : MonoidAlgebra (Ol p) (GLv (Fin (2 * Rank.r)) w)), w ∉ S ∧ AutomorphicCohomology.LocOp a w z (X n)) :
    AutomorphicCohomology.IsSupportedAwayFrom a S := by
  intro t
  refine MvPolynomial.induction_on (motive := fun t => ∃ x, a.op t - x ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S J).ideal ∧
    AutomorphicCohomology.GenericElementExistence₂.Good S x) t ?_ ?_ ?_
  · intro c
    refine ⟨algebraMap (Ol p) _ c, ?_, AutomorphicCohomology.GenericElementExistence₂.good_alg c⟩
    rw [← MvPolynomial.algebraMap_eq]
    exact a.alg c
  · intro s t hs ht
    obtain ⟨x, hx, gx⟩ := hs
    obtain ⟨y, hy, gy⟩ := ht
    refine ⟨x + y, ?_, AutomorphicCohomology.GenericElementExistence₂.good_add gx gy⟩
    have e : a.op (s + t) - (x + y) = (a.op (s + t) - (a.op s + a.op t)) + ((a.op s - x) + (a.op t - y)) := by abel
    rw [e]
    exact Ideal.add_mem _ (a.add s t) (Ideal.add_mem _ hx hy)
  · intro s n hs
    obtain ⟨x, hx, gx⟩ := hs
    obtain ⟨w, z, hwS, hc, j, hj, hy⟩ := hX n
    refine ⟨x * MonoidAlgebra.mapDomain j z, ?_,
      AutomorphicCohomology.GenericElementExistence₂.good_mul gx (AutomorphicCohomology.GenericElementExistence₂.good_map hj hwS (fun h => hwS ((hcj _).mp h)) _)⟩
    have hk : ∀ z ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S J).ideal, z * a.op (MvPolynomial.X n) ∈ (AutomorphicCohomology.unitaryLevelAwayFrom (Ol p) S J).ideal :=
      fun z hz => a.mem _ z hz
    have e : ∀ y : MonoidAlgebra (Ol p) (UUa E), a.op (s * MvPolynomial.X n) - x * y =
        (a.op (s * MvPolynomial.X n) - a.op s * a.op (MvPolynomial.X n)) +
        ((a.op s - x) * a.op (MvPolynomial.X n) + x * (a.op (MvPolynomial.X n) - y)) := fun y => by noncomm_ring
    rw [e]
    exact Ideal.add_mem _ (a.mul _ _) (Ideal.add_mem _ (hk _ hx) (Ideal.mul_mem_left _ _ hy))
theorem crGen : IwahoriLiftingStatements.GenericElementAndOperatorSupport := by
  intro E _ _ p _ S
  refine ⟨S.biUnion fun w => (Ideal.absNorm w.asIdeal).primeFactors, ?_⟩
  intro ℓ hℓ hb hspl S₀ v J a hS hv hcv hcj ha
  refine ⟨IwahoriGenericElementProperty.isGen_genI ha hℓ hspl fun w hw hl => AutomorphicCohomology.GenericElementExistence₂.not_mem_of S hℓ hb hl (hS ▸ hw), off_var a hcj ?_⟩
  intro n
  rcases n with x | k
  · exact ⟨x.1.1, _, fun h => x.1.2.1 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)), ha.1 x⟩
  · exact ⟨v, _, hv, ha.2 k⟩
end GenericElementSupport
end WeightedShifting
end
end
