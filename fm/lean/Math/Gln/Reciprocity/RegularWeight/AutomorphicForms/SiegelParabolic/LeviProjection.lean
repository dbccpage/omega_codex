import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.NormValuationInequality
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FunctionComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
section
open NumberField Matrix
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl Fv)
open IwahoriModel (Rank)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa localComponentGL localToAdelicGL)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SiegelLeviProjection₂
open DualMatrixConjugation
variable [Rank]
theorem blockIndex_inl_eq_mk (a : Fin Rank.r) : IwahoriModel.VH.ix4 (.inl a) = ⟨a, by have := a.2; omega⟩ := Fin.ext (coe_blockIndex_inl a)
theorem blockIndex_inl_rev (a : Fin Rank.r) : (IwahoriModel.VH.ix4 (.inl a) : Fin (2 * Rank.r)).rev =
    ⟨Rank.r + a.rev, by have := a.rev.2; omega⟩ :=
  Fin.ext (by show _ = Rank.r + (a.rev : ℕ); rw [Fin.val_rev, Fin.val_rev, coe_blockIndex_inl]; have := a.2; omega)
theorem decide_blockIndex_inl_lt_inr (i k : Fin Rank.r) : decide (Rank.r ≤ ((IwahoriModel.VH.ix4 (.inl k) : Fin (2 * Rank.r)) : ℕ)) <
    decide (Rank.r ≤ ((IwahoriModel.VH.ix4 (.inr i) : Fin (2 * Rank.r)) : ℕ)) := by
  have := k.2
  rw [coe_blockIndex_inl, coe_blockIndex_inr, decide_eq_false (by omega), decide_eq_true (by omega)]
  decide
theorem decide_blockIndex_rev_inr_lt_inl (i k : Fin Rank.r) : decide (Rank.r ≤ ((IwahoriModel.VH.ix4 (.inr i) : Fin (2 * Rank.r)).rev : ℕ)) <
    decide (Rank.r ≤ ((IwahoriModel.VH.ix4 (.inl k) : Fin (2 * Rank.r)).rev : ℕ)) := by
  have := k.2
  have := i.2
  rw [Fin.val_rev, Fin.val_rev, coe_blockIndex_inl, coe_blockIndex_inr, decide_eq_false (by omega), decide_eq_true (by omega)]
  decide
variable {F : Fld} [NumberField F] [IsCMField F]
theorem exists_mem_siegel_proj_eq (w : Pl F) (hne : cP w ≠ w) (j : GL (Fin (2 * Rank.r)) (Fv F w) →* IwahoriModel.VH.UUa F) (hj : IwahoriModel.VH.IsLocalUnitaryEmbedding w j)
    (pr : IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r) (hpr : WeightedShifting.IsSiegelProjection pr)
    (pB : AutomorphicCohomology.parJ (Fv F w) (2 * Rank.r) Rank.r →* GL (Fin Rank.r) (Fv F w) × GL (Fin Rank.r) (Fv F w))
    (hpB : SiegelLocalSatakeStatements.IsSiegelLeviProjection pB) (g : AutomorphicCohomology.parJ (Fv F w) (2 * Rank.r) Rank.r) :
    ∃ h : j g.1 ∈ IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F), pr ⟨_, h⟩ =
      localToAdelicGL w (pB g).1 * localToAdelicGL (cP w) (ArithmeticGroupCohomology.SiegelBlockRelations.antiTransposeInv (UnitaryLift.cL (E := F) (w := w) rfl) (pB g).2) := by
  have hw : ∀ a b, (IwahoriModel.VH.unitaryLocalComponent w (j g.1)).val a b = g.1.val a b := fun a b => by rw [hj.self]
  have hc : ∀ a b, (IwahoriModel.VH.unitaryLocalComponent (cP w) (j g.1)).val a b = UnitaryLift.cL rfl ((g.1⁻¹).val b.rev a.rev) := fun a b => by
    rw [cmp_conj, hj.self]
  have hs : j g.1 ∈ IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
    show (UnitaryLift.mat (j g.1)).toBlocks₂₁ = 0
    refine Matrix.ext fun i k => ?_
    show UnitaryLift.mat (j g.1) (.inr i) (.inl k) = 0
    refine AutomorphicRepresentationsGL.ext_ev fun u => ?_
    rw [map_zero, ent]
    rcases eq_or_ne u w with rfl | h1
    · rw [hw]; exact g.2.1 (decide_blockIndex_inl_lt_inr i k)
    rcases eq_or_ne u (cP w) with rfl | h2
    · rw [hc, g.2.2 (decide_blockIndex_rev_inr_lt_inl i k), map_zero]
    · rw [hj.other _ _ h1 h2, Units.val_one]
      refine one_apply_ne fun e => ?_
      have := congrArg Fin.val e
      rw [coe_blockIndex_inl, coe_blockIndex_inr] at this
      omega
  refine ⟨hs, Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun u => ?_)⟩
  rw [hpr, ent, ← ResidueCardinalityCongruence.cmp_ent, map_mul]
  rcases eq_or_ne u w with rfl | h1
  · rw [hw, ResidueCardinalityCongruence.cmp_loc_self, ResidueCardinalityCongruence.cmp_loc_ne hne.symm, mul_one, (hpB g a b).1, blockIndex_inl_eq_mk, blockIndex_inl_eq_mk]
  rcases eq_or_ne u (cP w) with rfl | h2
  · rw [hc, ResidueCardinalityCongruence.cmp_loc_ne hne, ResidueCardinalityCongruence.cmp_loc_self, one_mul, ArithmeticGroupCohomology.SiegelBlockRelations.antiTransposeInv_val, ← Prod.snd_inv, ← map_inv,
      (hpB g⁻¹ b.rev a.rev).2]
    rw [blockIndex_inl_rev b, blockIndex_inl_rev a]
    rfl
  · rw [hj.other _ _ h1 h2, ResidueCardinalityCongruence.cmp_loc_ne h1, ResidueCardinalityCongruence.cmp_loc_ne h2, mul_one, Units.val_one, Units.val_one,
      blockIndex_inl_eq_mk, blockIndex_inl_eq_mk]
    by_cases hab : a = b
    · subst hab; simp
    · rw [one_apply_ne hab, one_apply_ne (fun e => hab (Fin.ext (by simpa using congrArg Fin.val e)))]
end SiegelLeviProjection₂
end WeightedShifting
end
end
section
open NumberField Matrix
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl Fv)
open IwahoriModel (Rank)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LocalSiegelParabolicEmbedding
theorem locEmb : SiegelLocalSatakeStatements.LocEmb := by
  intro _ F _ _ w j pr pB hU hne hj hpr hpB
  obtain ⟨τ', hd, hbij, hKx, -⟩ := ArithmeticGroupCohomology.SiegelBlockRelations.dual_ex w Rank.r
  have eτ : τ' = ArithmeticGroupCohomology.SiegelBlockRelations.antiTransposeInv (UnitaryLift.cL (E := F) (w := w) rfl) :=
    MonoidHom.ext fun d => Units.ext (Matrix.ext fun a b => hd d a b)
  subst eτ
  refine ⟨ArithmeticGroupCohomology.SiegelBlockRelations.antiTransposeInv (UnitaryLift.cL (E := F) (w := w) rfl), fun g hg => DualMatrixConjugation.dual_K w hg, ?_, ?_,
    fun g => SiegelLeviProjection₂.exists_mem_siegel_proj_eq w hne j hj pr hpr pB hpB g⟩
  · intro S _ i hi
    have hK : ∀ g, ArithmeticGroupCohomology.SiegelBlockRelations.antiTransposeInv (UnitaryLift.cL (E := F) (w := w) rfl) g ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin Rank.r) ↔
        g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r) := fun g => by
      rw [← ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄, ← ArithmeticGroupCohomology.LevelIdealQuotient.maximalCompact_eq_integralGL₄]; exact hKx g
    have h1 := DoubleCosetIsomorphism.dbl_iso (S := S) _ hbij _ _ hK (UnitaryTraceFormula.tk w Rank.r i)
    obtain ⟨k₁, hk₁, k₂, hk₂, he⟩ := DualHeckeDoubleCoset.dual_heckeDiagonal_mem_doubleCoset w Rank.r i
    rwa [DoubleCosetIsomorphism.doubleCosetElement_eq_of_mul (MonoidHom.id _) _ hk₁ hk₂ he] at h1
  · intro g hg
    rw [DualMatrixConjugation.dual_cmp, hj.self]
    exact DualMatrixConjugation.dual_K w hg
end LocalSiegelParabolicEmbedding
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem satakeSiegelGenerator_holds : SatakeGeneratorStatements.SatakeSiegelGenerator := UnitaryGeneratorCongruence.satakeSiegelGenerator_of LocalSiegelParabolicEmbedding.locEmb
end WeightedShifting
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ prodGL localComponentGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ConjugatePlacePrimeNorm
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}
theorem norm_natCast_conjPlace₂ (w : Pl F) (p : ℕ) : ‖(p : Fv F (cP w))‖ = ‖(p : Fv F w)‖ := by
  have := ArithmeticGroupCohomology.LatticeHeightProductFormula.norm_c (E := F) (p : AutomorphicRepresentationsGL.FiniteAdeles₄ F) (w := w) rfl
  have h2 : ∀ u : Pl F, (p : AutomorphicRepresentationsGL.FiniteAdeles₄ F) u = (p : Fv F u) := fun u => map_natCast (AutomorphicRepresentationsGL.ev u) p
  simpa [h2] using this
theorem norm_p2 (w : Pl F) {p : ℕ} (hp : p.Prime) (hw : (p : 𝓞 F) ∈ w.asIdeal) (hc : cP w ≠ w) :
    (SymplecticTransfer.qv w)⁻¹ ^ Module.finrank ℚ F ≤ ‖(p : Fv F w)‖ ^ 2 := by
  have p0 : (p : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have I0 : Ideal.span {(p : 𝓞 F)} ≠ ⊥ := by simpa using hp.ne_zero
  have h1 := NumberField.HeightOneSpectrum.embedding_mul_absNorm F w p0
  have h1' := NumberField.HeightOneSpectrum.embedding_mul_absNorm F (cP w) p0
  have e : ∀ u : Pl F, NumberField.FinitePlace.embedding u (algebraMap (𝓞 F) F (p : 𝓞 F)) = (p : Fv F u) := fun u => by simp
  rw [e] at h1 h1'
  rw [norm_natCast_conjPlace₂] at h1'
  have hN : Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ Module.finrank ℚ F := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have hfin := Ideal.hasFiniteMulSupport (R := 𝓞 F) I0
  have dA : w.maxPowDividing (Ideal.span {(p : 𝓞 F)}) ∣ Ideal.span {(p : 𝓞 F)} := by
    conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_factorization I0]
    exact finprod_mem_dvd _ hfin
  have dB : (cP w).maxPowDividing (Ideal.span {(p : 𝓞 F)}) ∣ Ideal.span {(p : 𝓞 F)} := by
    conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_factorization I0]
    exact finprod_mem_dvd _ hfin
  have hne : w.asIdeal ≠ (cP w).asIdeal := fun h => hc (IsDedekindDomain.HeightOneSpectrum.ext h.symm)
  have cop : IsCoprime (w.maxPowDividing (Ideal.span {(p : 𝓞 F)})) ((cP w).maxPowDividing (Ideal.span {(p : 𝓞 F)})) := by
    unfold IsDedekindDomain.HeightOneSpectrum.maxPowDividing
    refine IsCoprime.pow ?_
    rw [Ideal.isCoprime_iff_sup_eq]
    exact Ideal.IsMaximal.coprime_of_ne w.isMaximal (cP w).isMaximal hne
  have hAB : Ideal.absNorm (w.maxPowDividing (Ideal.span {(p : 𝓞 F)})) *
      Ideal.absNorm ((cP w).maxPowDividing (Ideal.span {(p : 𝓞 F)})) ≤ p ^ Module.finrank ℚ F := by
    refine Nat.le_of_dvd (pow_pos hp.pos _) ?_
    rw [← hN, ← map_mul]
    exact map_dvd _ (cop.mul_dvd dA dB)
  have h3 : p ≤ Ideal.absNorm w.asIdeal := by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hw)
    rw [hN] at this
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 this
    have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm w
    rw [hi] at h1 ⊢
    exact Nat.le_self_pow (by rintro rfl; simp at h1) p
  have hq : ((Ideal.absNorm (w.maxPowDividing (Ideal.span {(p : 𝓞 F)})) : ℕ) : ℝ) *
      ((Ideal.absNorm ((cP w).maxPowDividing (Ideal.span {(p : 𝓞 F)})) : ℕ) : ℝ) ≤ SymplecticTransfer.qv w ^ Module.finrank ℚ F := by
    unfold SymplecticTransfer.qv
    exact_mod_cast hAB.trans (Nat.pow_le_pow_left h3 _)
  have q0 : 0 < SymplecticTransfer.qv w := by unfold SymplecticTransfer.qv; exact_mod_cast hp.pos.trans_le h3
  have key : ‖(p : Fv F w)‖ ^ 2 * (((Ideal.absNorm (w.maxPowDividing (Ideal.span {(p : 𝓞 F)})) : ℕ) : ℝ) *
      ((Ideal.absNorm ((cP w).maxPowDividing (Ideal.span {(p : 𝓞 F)})) : ℕ) : ℝ)) = 1 := by
    calc _ = (‖(p : Fv F w)‖ * ((Ideal.absNorm (w.maxPowDividing (Ideal.span {(p : 𝓞 F)})) : ℕ) : ℝ)) *
        (‖(p : Fv F w)‖ * ((Ideal.absNorm ((cP w).maxPowDividing (Ideal.span {(p : 𝓞 F)})) : ℕ) : ℝ)) := by ring
      _ = 1 := by rw [h1, h1']; ring
  rw [inv_pow, inv_le_iff_one_le_mul₀ (pow_pos q0 _), ← key]
  exact mul_le_mul_of_nonneg_left hq (by positivity)
end ConjugatePlacePrimeNorm
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ prodGL localComponentGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CongruenceLevelNeat
open AutomorphicCohomology.CongruenceLevelIdempotent WeightedShifting.LocalHeckeOperators WeightedShifting.ConjugatePlacePrimeNorm
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}
theorem neat_prodGL_congruenceLevel (hC : IntegralDuality.CongruenceTorsionFree) {p : ℕ} (hp : p.Prime) {S : Finset (Pl F)} {m : Pl F → ℕ} (hS : UnitaryTraceFormula.ovP F p ⊆ S)
    (hc : ∀ w ∈ UnitaryTraceFormula.ovP F p, cP w ≠ w) (hm : ∀ w ∈ UnitaryTraceFormula.ovP F p, Module.finrank ℚ F ≤ m w) :
    ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ F n) (prodGL (principalLevelAtPlaces n S m)) := by
  intro g γ h hf
  obtain ⟨w, hw⟩ := exists_place_over_prime₂ (F := F) hp
  have h1 := mem_prod.1 h w
  rw [principalLevelAtPlaces, if_pos (show w ∈ S from hS hw)] at h1
  have h2 := ((((UnitaryTraceFormula.os0 F w n).2.2.2.2.2.1 _).2.2.1 _).1 h1).2
  have q1 : 1 ≤ SymplecticTransfer.qv w := by unfold SymplecticTransfer.qv; exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w).le
  have h3 := hC F (Fin n) w p _ hp hw (fun i j => Valued.toNormedField.norm_le_iff.1 ((h2 i j).trans (by
    rw [norm_pow]
    exact le_trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ q1) (hm w hw)) (norm_p2 w hp hw (hc w hw)))))
    ((localComponentGL w).isOfFinOrder (by
      have := (MulAut.conj g⁻¹).toMonoidHom.isOfFinOrder ((rationalToAdelicGL₅ F n).isOfFinOrder hf)
      simpa using this))
  have h4 : localComponentGL w (rationalToAdelicGL₅ F n γ) = 1 := by
    rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one] at h3
    exact mul_eq_right.1 h3.symm
  refine Units.ext (Matrix.ext fun i j => (algebraMap F (Fv F w)).injective ?_)
  have := congrArg (fun x : GL (Fin n) (Fv F w) => x.val i j) h4
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · simp [Matrix.one_apply]
theorem principalCongruence_antitone₅ (w : Pl F) : Antitone (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n) :=
  antitone_nat_of_succ_le fun j => ((UnitaryTraceFormula.os0 F w n).2.2.2.2.2.1 j).2.1
theorem prod_congruenceLevel_anti (S : Finset (Pl F)) {m M : Pl F → ℕ} (h : m ≤ M) : prodGL (principalLevelAtPlaces n S M) ≤ prodGL (principalLevelAtPlaces n S m) :=
  fun g hg => mem_prod.2 fun w => by
    have := mem_prod.1 hg w
    unfold principalLevelAtPlaces at this ⊢
    split_ifs at this ⊢
    · exact principalCongruence_antitone₅ w (h w) this
    · exact this
theorem prod_congruenceLevel_conj_mem (S : Finset (Pl F)) (m M : Pl F → ℕ) {x y : GLa F n} (hx : x ∈ prodGL (principalLevelAtPlaces n S m))
    (hy : y ∈ prodGL (principalLevelAtPlaces n S M)) : x * y * x⁻¹ ∈ prodGL (principalLevelAtPlaces n S M) := mem_prod.2 fun w => by
  have hx' := mem_prod.1 hx w
  have hy' := mem_prod.1 hy w
  rw [map_mul, map_mul, map_inv]
  unfold principalLevelAtPlaces at hx' hy' ⊢
  split_ifs at hx' hy' ⊢
  · exact ((UnitaryTraceFormula.os0 F w n).2.2.2.2.2.1 _).2.2.2 _ ((((UnitaryTraceFormula.os0 F w n).2.2.2.2.2.1 _).2.2.1 _).1 hx').1 _ hy'
  · exact mul_mem (mul_mem hx' hy') (inv_mem hx')
end CongruenceLevelNeat
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ prodGL localComponentGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IntermediateLevelNeat
open AutomorphicCohomology.CongruenceLevelIdempotent WeightedShifting.LocalHeckeOperators WeightedShifting.CongruenceLevelNeat
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}
def levK (e : GLa F n →* GLa F n) (S : Finset (Pl F)) (m M : Pl F → ℕ) (Γ : Subgroup (GLq F n))
    (hΓ : ∀ γ ∈ Γ, e (rationalToAdelicGL₅ F n γ) ∈ prodGL (principalLevelAtPlaces n S m)) : Subgroup (GLa F n) where
  carrier := {g | g ∈ prodGL (principalLevelAtPlaces n S m) ∧ ∃ γ ∈ Γ, (e (rationalToAdelicGL₅ F n γ))⁻¹ * e g ∈ prodGL (principalLevelAtPlaces n S M)}
  one_mem' := ⟨one_mem _, 1, one_mem _, by simp⟩
  mul_mem' := by
    rintro g h ⟨hg, γ, hγ, ha⟩ ⟨hh, γ', hγ', hb⟩
    refine ⟨mul_mem hg hh, γ * γ', mul_mem hγ hγ', ?_⟩
    have e1 : (e (rationalToAdelicGL₅ F n (γ * γ')))⁻¹ * e (g * h) = ((e (rationalToAdelicGL₅ F n γ'))⁻¹ * ((e (rationalToAdelicGL₅ F n γ))⁻¹ * e g) *
        (e (rationalToAdelicGL₅ F n γ'))⁻¹⁻¹) * ((e (rationalToAdelicGL₅ F n γ'))⁻¹ * e h) := by
      simp only [map_mul]; group
    rw [e1]
    exact mul_mem (prod_congruenceLevel_conj_mem S m M (inv_mem (hΓ γ' hγ')) ha) hb
  inv_mem' := by
    rintro g ⟨hg, γ, hγ, ha⟩
    refine ⟨inv_mem hg, γ⁻¹, inv_mem hγ, ?_⟩
    have e1 : (e (rationalToAdelicGL₅ F n γ⁻¹))⁻¹ * e g⁻¹ = e (rationalToAdelicGL₅ F n γ) * ((e (rationalToAdelicGL₅ F n γ))⁻¹ * e g)⁻¹ * (e (rationalToAdelicGL₅ F n γ))⁻¹ := by
      simp only [map_inv]; group
    rw [e1]
    exact prod_congruenceLevel_conj_mem S m M (hΓ γ hγ) (inv_mem ha)
variable {e : GLa F n →* GLa F n} {S : Finset (Pl F)} {m M : Pl F → ℕ} {Γ : Subgroup (GLq F n)}
  {hΓ : ∀ γ ∈ Γ, e (rationalToAdelicGL₅ F n γ) ∈ prodGL (principalLevelAtPlaces n S m)}
theorem levK_le : levK e S m M Γ hΓ ≤ prodGL (principalLevelAtPlaces n S m) := fun _ h => h.1
theorem sPart_levK_of_prodGL {Kp : Subgroup (GLa F n)} (sp : IntegralDuality.SPartProjection (rationalToAdelicGL₅ F n) (prodGL (principalLevelAtPlaces n S m)) Kp (WeightedShifting.cong n S m) e)
    (hM : ∀ γ, e (rationalToAdelicGL₅ F n γ) ∈ prodGL (principalLevelAtPlaces n S M) → γ ∈ Γ) :
    IntegralDuality.SPartProjection (rationalToAdelicGL₅ F n) (levK e S m M Γ hΓ) Kp Γ e := by
  refine ⟨sp.idem, sp.comm, ?_, ?_, ?_⟩
  · rintro k ⟨hk, γ, hγ, ha⟩
    exact ⟨sp.eK k hk, γ, hγ, by rwa [sp.idem]⟩
  · intro g
    rw [sp.memP g]
    refine ⟨fun h => ⟨h, 1, one_mem _, ?_⟩, fun h => h.1⟩
    simp [sp.idem]
  · intro γ
    refine ⟨fun h => ⟨hΓ γ h, γ, h, by rw [sp.idem, inv_mul_cancel]; exact one_mem _⟩, ?_⟩
    rintro ⟨-, γ₀, hγ₀, ha⟩
    have h1 : γ₀⁻¹ * γ ∈ Γ := hM _ (by rw [sp.idem] at ha; simpa using ha)
    simpa using mul_mem hγ₀ h1
theorem levGL_levK_of_le (h : m ≤ M) (heM : ∀ k ∈ prodGL (principalLevelAtPlaces n S M), e k ∈ prodGL (principalLevelAtPlaces n S M)) :
    IntegralDuality.IsGeneralLinearLevel (levK e S m M Γ hΓ) :=
  ⟨levK_le.trans (isGLLevel_prod_principalLevel S m).1, _, isLev S M, fun k hk => ⟨prod_congruenceLevel_anti S h hk, 1, one_mem _, by simpa using heM k hk⟩⟩
theorem neat_levK_of_prodGL (hN : ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ F n) (prodGL (principalLevelAtPlaces n S m))) : ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ F n) (levK e S m M Γ hΓ) :=
  fun g γ h hf => hN g γ (levK_le h) hf
end IntermediateLevelNeat
end WeightedShifting
end
end
