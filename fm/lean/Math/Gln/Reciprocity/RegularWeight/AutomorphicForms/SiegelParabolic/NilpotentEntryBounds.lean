import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GlobalIwasawa
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.UnipotentElements
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Hermitian.SkewHermitianDimension
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.MatrixIntegrality
section
open NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open Matrix
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq rationalToAdelicUnitary₂ unitaryLocalComponent ix4 siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace NilpotentEntryBound
open UpperRightBlock NilpotentBlockIndices
variable [Rank] {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem norm_star (w : Pl E) (e : E) : ‖toV w (star e)‖ = ‖toV (UnitaryLift.cP w) e‖ := by
  rw [← UnitaryLift.completionConj_embedding (UnitaryLift.conjPlace_conjPlace₆ w), UnitaryLift.norm_cL]
theorem bound (w : Pl E) (Y : Matrix (Fin Rank.r) (Fin Rank.r) E) {Z : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv E w)}
    (hZ : IsUpperRightBlockSupported Rank.r Z) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i j, ‖nl w Y (ix4 (Sum.inl i)) (ix4 (Sum.inr j)) - Z (ix4 (Sum.inl i)) (ix4 (Sum.inr j))‖ ≤ δ) :
    ∀ a b, ‖nl w Y a b - Z a b‖ ≤ δ := fun a b => by
  obtain ⟨p, rfl⟩ := ix4.surjective a
  obtain ⟨q, rfl⟩ := ix4.surjective b
  have z : ¬ ((ix4 p).val < Rank.r ∧ Rank.r ≤ (ix4 q).val) → ‖nl w Y (ix4 p) (ix4 q) - Z (ix4 p) (ix4 q)‖ ≤ δ :=
    fun c => by rw [nl_isUR w Y _ _ c, hZ _ _ c, sub_zero, norm_zero]; exact hδ
  rcases p with i | i <;> rcases q with j | j
  · exact z fun c => absurd c.2 (by rw [val_blockIndex_inl]; exact not_le.2 j.2)
  · exact h i j
  · exact z fun c => absurd c.1 (not_lt.2 (rank_le_val_blockIndex_inr i))
  · exact z fun c => absurd c.1 (not_lt.2 (rank_le_val_blockIndex_inr i))
theorem bound0 (w : Pl E) (Y : Matrix (Fin Rank.r) (Fin Rank.r) E) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i j, ‖toV w (Y i j)‖ ≤ δ) (h' : ∀ i j, ‖toV (UnitaryLift.cP w) (Y j i)‖ ≤ δ) : ∀ a b, ‖nl w Y a b‖ ≤ δ := fun a b => by
  have := bound w Y (Z := 0) (fun _ _ _ => rfl) hδ (fun i j => by
    rw [Matrix.zero_apply, sub_zero, nl_apply_inl_inr]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) ?_)
    rw [norm_neg, norm_star]; exact h' i j) a b
  rwa [Matrix.zero_apply, sub_zero] at this
end NilpotentEntryBound
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open Matrix
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq rationalToAdelicUnitary₂ unitaryLocalComponent ix4 siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ResidueCardinalityPowers
open UpperRightBlock UnipotentFunctionalApproximation NilpotentBlockIndices NilpotentEntryBound
theorem eps {ι : Type} (S : Finset ι) (f : ι → ℝ) (h0 : ∀ i, 0 < f i) (h1 : ∀ i, f i ≤ 1) :
    0 < ∏ i ∈ S, f i ∧ ∀ i ∈ S, ∏ j ∈ S, f j ≤ f i := by
  refine ⟨Finset.prod_pos fun i _ => h0 i, fun i hi => ?_⟩
  rw [← Finset.mul_prod_erase S f hi]
  exact mul_le_of_le_one_right (h0 i).le (Finset.prod_le_one₀ (fun _ _ => (h0 _).le) fun _ _ => h1 _)
theorem residueCard_inv_pow_le {E : Type} [Field E] [NumberField E] (w : Pl E) {a b : ℕ} (h : a ≤ b) :
    (SymplecticTransfer.qv w)⁻¹ ^ b ≤ (SymplecticTransfer.qv w)⁻¹ ^ a :=
  pow_le_pow_of_le_one (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le) h
theorem residueCard_inv_pow_pos {E : Type} [Field E] [NumberField E] (w : Pl E) (a : ℕ) : 0 < (SymplecticTransfer.qv w)⁻¹ ^ a :=
  pow_pos (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ w)) a
theorem inv_qv_pow_le_one {E : Type} [Field E] [NumberField E] (w : Pl E) (a : ℕ) : (SymplecticTransfer.qv w)⁻¹ ^ a ≤ 1 :=
  pow_le_one₀ (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le)
end ResidueCardinalityPowers

open UpperRightBlock UnipotentFunctionalApproximation NilpotentBlockIndices NilpotentEntryBound ResidueCardinalityPowers in
theorem unipotentFunctionalHitsOne_holds : UnipotentCoordinateStatements₂.UnipotentFunctionalHitsOne := by
  intro _ F _ _ p _ k S w₀ m J lam X pr prq hy
  obtain ⟨u, hu, hlu⟩ := hy.isCuspidalType₂.onto (Multiplicative.ofAdd 1)
  obtain ⟨r₁, hd⟩ := hy.isCuspidalType₂.deep
  have huK : u.1 ∈ SymplecticTransfer.IntegralGLSubgroup w₀ (Fin (2 * Rank.r)) :=
    (Subgroup.closure_le _).2 (fun g hg => hg.1) (hy.isCuspidalType₂.le u.2)
  have hB : ∀ a b, ‖(u.1.val - 1) a b‖ ≤ 1 := fun a b => by
    rw [Matrix.sub_apply, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((SymplecticTransfer.mem_integralGLSubgroup.1 huK).1 a b) ?_)
    rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp
  have hw₀S : w₀ ∈ S := hy.ovp hy.wzero
  have hc := hy.spl w₀ hw₀S
  let f : Pl F → ℝ := fun w => (SymplecticTransfer.qv w)⁻¹ ^ (m w + r₁)
  obtain ⟨hε0, hεw⟩ := eps S f (fun w => residueCard_inv_pow_pos w _) (fun w => inv_qv_pow_le_one w _)
  set ε := ∏ w ∈ S, f w with hεd
  have hε1 : ε ≤ 1 := (hεw w₀ hw₀S).trans (inv_qv_pow_le_one w₀ _)
  have hεm : ∀ w ∈ S, ε ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w := fun w hw => (hεw w hw).trans (residueCard_inv_pow_le w (by omega))
  have hεr : ε ≤ (SymplecticTransfer.qv w₀)⁻¹ ^ r₁ := (hεw w₀ hw₀S).trans (residueCard_inv_pow_le w₀ (by omega))
  let B : Fin Rank.r → Fin Rank.r → Fv F w₀ := fun i j => (u.1.val - 1) (ix4 (Sum.inl i)) (ix4 (Sum.inr j))
  choose Y hY _ using fun ij : Fin Rank.r × Fin Rank.r =>
    SymplecticTransfer.IteratedFiniteDifferences.strong_approx (Pi.single w₀ (B ij.1 ij.2) : (v : Pl F) → Fv F v)
      ((Set.finite_singleton w₀).eventually_cofinite_notMem.mono fun v hv => by
        rw [Pi.single_eq_of_ne (by simpa using hv), norm_zero]; exact zero_le_one) S hε0
  let Ym : Matrix (Fin Rank.r) (Fin Rank.r) F := fun i j => Y (i, j)
  have hYw : ∀ v ∈ S, v ≠ w₀ → ∀ i j, ‖toV v (Ym i j)‖ ≤ ε := fun v hv hne i j => by
    have := hY (i, j) v hv
    rwa [Pi.single_eq_of_ne hne, zero_sub, norm_neg] at this
  have hY0 : ∀ i j, ‖toV w₀ (Ym i j) - B i j‖ ≤ ε := fun i j => by
    have := hY (i, j) w₀ hw₀S
    rwa [Pi.single_eq_same, norm_sub_rev] at this
  have hYc : ∀ i j, ‖toV (UnitaryLift.cP w₀) (Ym i j)‖ ≤ ε := hYw _ hc.2 hc.1
  have hY1 : ∀ i j, ‖toV w₀ (Ym i j)‖ ≤ 1 := fun i j => by
    have e : toV w₀ (Ym i j) = (toV w₀ (Ym i j) - B i j) + B i j := by abel
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hY0 i j).trans hε1) (hB _ _))
  have hNu : IsUpperRightBlockSupported Rank.r (u.1.val - 1) := fun a b h => by rw [Matrix.sub_apply, hu a b h, sub_self]
  obtain ⟨hg₀, hl₀⟩ := lam_near lam hd u hu (nl_isUR w₀ Ym) (cmp_val w₀ Ym) hε1 hεr
    (bound w₀ Ym hNu hε0.le fun i j => by
      rw [nl_apply_inl_inr]
      have e : toV w₀ (Ym i j) - toV w₀ (star (Ym j i)) - (u.1.val - 1) (ix4 (Sum.inl i)) (ix4 (Sum.inr j)) =
          (toV w₀ (Ym i j) - B i j) + -toV w₀ (star (Ym j i)) := by simp only [B]; abel
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hY0 i j) ?_)
      rw [norm_neg, NilpotentEntryBound.norm_star]; exact hYc j i)
  have hmem : ∀ w ∈ S, unitaryLocalComponent w (rationalToAdelicUnitary₂ F (elt Ym)) ∈ J w := fun w hw => by
    by_cases h1 : w = w₀
    · subst h1; exact hg₀
    by_cases h2 : w = UnitaryLift.cP w₀
    · have h3 : UnitaryLift.cP w = w₀ := by rw [h2, UnitaryLift.conjPlace_conjPlace₆]
      rw [h2, hy.top, ← h2]
      refine unipotent_mem_integralGL_of_norm_le (nl_isUR w Ym) (cmp_val w Ym) le_rfl (bound0 w Ym zero_le_one (fun i j => (hYw w hw h1 i j).trans hε1)
        fun i j => ?_)
      rw [h3]; exact hY1 j i
    · rw [hy.level_eq_congruence w hw h1 h2]
      have h3 : UnitaryLift.cP w ≠ w₀ := fun e => h2 (by rw [← e, UnitaryLift.conjPlace_conjPlace₆])
      exact mem_principalCongruence_of_upperRight (nl_isUR w Ym) (cmp_val w Ym) hε1 (bound0 w Ym hε0.le (hYw w hw h1)
        fun i j => hYw _ (hy.spl w hw).2 h3 j i) _ (hεm w hw)
  have hsieg : elt Ym ∈ siegel F := by
    show (UnitaryLift.mat (elt Ym)).toBlocks₂₁ = 0
    rw [elt, UnitaryLift.mat_siegelUnipotent₃, Matrix.toBlocks_fromBlocks₂₁]
  have hcong : elt Ym ∈ unitaryCongruenceSubgroup S J :=
    Subgroup.mem_iInf.2 fun w => Subgroup.mem_iInf.2 fun hw => hmem w hw
  refine ⟨⟨elt Ym, hcong, hsieg⟩, ?_, hg₀, hl₀.trans hlu⟩
  refine MonoidHom.mem_ker.2 (Units.ext (Matrix.ext fun i j => ?_))
  rw [MonoidHom.comp_apply, hy.isSiegelProjection_rational]
  show UnitaryLift.mat (elt Ym) (Sum.inl i) (Sum.inl j) = (1 : Matrix (Fin Rank.r) (Fin Rank.r) F) i j
  rw [elt, UnitaryLift.mat_siegelUnipotent₃]
  simp
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SkewBlockLattice
open Matrix
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
  {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {prq : siegel F →* GLq F Rank.r}
theorem skew_blk (hp : IsSiegelProjection prq) (a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (ha : a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq) :
    (UnipotentBlockInjective.blk a)ᴴ = -UnipotentBlockInjective.blk a := by
  have e := UnipotentKernelTorsionFree.blockForm hp a ha
  have hu : UnitaryLift.mat a.1 * UnitaryLift.EvenFormMatrix Rank.r F * (UnitaryLift.mat a.1)ᴴ = UnitaryLift.EvenFormMatrix Rank.r F := a.1.2
  rw [e] at hu
  simp [UnitaryLift.EvenFormMatrix, fromBlocks_multiply, fromBlocks_conjTranspose] at hu
  unfold UnipotentBlockInjective.blk
  rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hu
theorem norm_iff (w : Pl F) (x : F) : ‖toV w x‖ ≤ 1 ↔ w.valuation F x ≤ 1 := by
  have hv : Valued.v (toV w x) = w.valuation F x :=
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w x
  rw [Valued.toNormedField.norm_le_one_iff, hv]
variable {p k : ℕ} [Fact p.Prime] {w₀ : Pl F} {m : Pl F → ℕ} {lam : J w₀ →* Multiplicative (ZMod (p ^ k))}
  {X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀))} {pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r}
theorem level_le_integralGL₂ (hy : SiegelDataStatements.Hy F p k S w₀ m J lam X pr prq) (w : Pl F) (hw : w ∈ S) :
    J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  by_cases h1 : w = w₀
  · subst h1; exact hy.isCuspidalType₂.le.trans (UnipotentEntryCongruence.principalCongruence_le_integralGL₄ _ _ _)
  by_cases h2 : w = cP w₀
  · subst h2; rw [hy.top]
  · rw [hy.level_eq_congruence w hw h1 h2]; exact UnipotentEntryCongruence.principalCongruence_le_integralGL₄ _ _ _
theorem cmp_mem (a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (w : Pl F) (hw : w ∈ S) : unitaryLocalComponent w (rationalToAdelicUnitary₂ F a.1) ∈ J w :=
  Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 a.2).1 w) hw)
theorem int_blk (hy : SiegelDataStatements.Hy F p k S w₀ m J lam X pr prq) (a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (w : Pl F) (hw : w ∈ S)
    (i j : Fin Rank.r) : ‖toV w (UnipotentBlockInjective.blk a i j)‖ ≤ 1 := by
  have h := (SymplecticTransfer.mem_integralGLSubgroup.1 (level_le_integralGL₂ hy w hw (cmp_mem a w hw))).1 (IwahoriModel.VH.ix4 (Sum.inl i)) (IwahoriModel.VH.ix4 (Sum.inr j))
  rw [← NilpotentBlockIndices.ent] at h
  exact h
theorem isInt (hy : SiegelDataStatements.Hy F p k S w₀ m J lam X pr prq) (B : Matrix (Fin Rank.r) (Fin Rank.r) F)
    (hB : B ∈ SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) (i j : Fin Rank.r) : IsIntegral ℤ (B i j) := by
  obtain ⟨a, ha, rfl, hi⟩ := hB
  have hv : ∀ v : Pl F, v.valuation F (UnipotentBlockInjective.blk a i j) ≤ 1 := fun v => by
    by_cases h : v ∈ S
    · exact (norm_iff v _).1 (int_blk hy a v h i j)
    · exact hi v h i j
  obtain ⟨y, hy'⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F _ hv
  rw [← hy']
  exact RingOfIntegers.isIntegral_coe y
theorem skew_Lc (hy : SiegelDataStatements.Hy F p k S w₀ m J lam X pr prq) (B : Matrix (Fin Rank.r) (Fin Rank.r) F)
    (hB : B ∈ SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) : Bᴴ = -B := by
  obtain ⟨a, ha, rfl, hi⟩ := hB
  exact skew_blk hy.isSiegelProjection_rational a ha
theorem small_nat (S : Finset (Pl F)) {ε : ℝ} (hε : 0 < ε) : ∃ M : ℕ, 0 < M ∧ ∀ w ∈ S, ‖toV w (M : F)‖ ≤ ε := by
  let Q : ℕ := ∏ w ∈ S, Ideal.absNorm w.asIdeal
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨Q ^ T, pow_pos (Finset.prod_pos fun w _ => ?_) T, fun w hw => ?_⟩
  · have := SymplecticTransfer.residueCard_pos₃ w
    unfold SymplecticTransfer.qv at this
    exact_mod_cast this
  have hQ : (Q : 𝓞 F) ∈ w.asIdeal := by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun w : Pl F => Ideal.absNorm w.asIdeal) hw
    have e : (Q : 𝓞 F) = (Ideal.absNorm w.asIdeal : 𝓞 F) * (c : 𝓞 F) := by
      rw [← Nat.cast_mul, ← hc]
    rw [e]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  have h1 : ‖toV w ((Q : 𝓞 F) : F)‖ ≤ (SymplecticTransfer.qv w)⁻¹ := (SymplecticTransfer.norm_lt_one_iff _).1 ((SymplecticTransfer.norm_toCompletion_lt_one_iff₂ _).2 hQ)
  have h2 : (SymplecticTransfer.qv w)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (SymplecticTransfer.two_le_residueCard₃ w)
  have e : ((Q ^ T : ℕ) : F) = ((Q : 𝓞 F) : F) ^ T := by push_cast; rfl
  rw [e, map_pow, norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) T).trans hT.le
end SkewBlockLattice
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SkewLatticeElements
open Matrix UpperRightBlock NilpotentBlockIndices NilpotentEntryBound ResidueCardinalityPowers SkewBlockLattice
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
  {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {prq : siegel F →* GLq F Rank.r}
  {p k : ℕ} [Fact p.Prime] {w₀ : Pl F} {m : Pl F → ℕ} {lam : J w₀ →* Multiplicative (ZMod (p ^ k))}
  {X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀))} {pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r}
theorem unipotentElement_mem_level_of_norm_le (hy : SiegelDataStatements.Hy F p k S w₀ m J lam X pr prq) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hεm : ∀ w ∈ S, ε ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w) {r₁ : ℕ} (hεr : ε ≤ (SymplecticTransfer.qv w₀)⁻¹ ^ r₁)
    (hd : ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * Rank.r) r₁, ∃ h : g ∈ J w₀, lam ⟨g, h⟩ = 1)
    (Y : Matrix (Fin Rank.r) (Fin Rank.r) F) (hYw : ∀ w ∈ S, ∀ i j, ‖toV w (Y i j)‖ ≤ ε) :
    ∀ w ∈ S, unitaryLocalComponent w (rationalToAdelicUnitary₂ F (elt Y)) ∈ J w := fun w hw => by
  have hb := bound0 w Y hε0.le (hYw w hw) (fun i j => hYw _ (hy.spl w hw).2 j i)
  by_cases h1 : w = w₀
  · subst h1
    exact (hd _ (mem_principalCongruence_of_upperRight (nl_isUR w Y) (cmp_val w Y) hε1 hb _ hεr)).1
  by_cases h2 : w = UnitaryLift.cP w₀
  · rw [h2, hy.top, ← h2]
    exact unipotent_mem_integralGL_of_norm_le (nl_isUR w Y) (cmp_val w Y) hε1 hb
  · rw [hy.level_eq_congruence w hw h1 h2]
    exact mem_principalCongruence_of_upperRight (nl_isUR w Y) (cmp_val w Y) hε1 hb _ (hεm w hw)
theorem blk_elt_eq_sub_conjTranspose (Y : Matrix (Fin Rank.r) (Fin Rank.r) F) (a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (ha : a.1 = elt Y) :
    UnipotentBlockInjective.blk a = Y - Yᴴ := by
  unfold UnipotentBlockInjective.blk
  rw [ha, elt, UnitaryLift.mat_siegelUnipotent₃, Matrix.toBlocks_fromBlocks₁₂]
  rfl
theorem mem_Lc (hy : SiegelDataStatements.Hy F p k S w₀ m J lam X pr prq) (C : Matrix (Fin Rank.r) (Fin Rank.r) F)
    (hC : Cᴴ = -C) (hi : ∀ i j, IsIntegral ℤ (C i j)) :
    ∃ n : ℕ, 0 < n ∧ n • C ∈ SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational := by
  obtain ⟨r₁, hd⟩ := hy.isCuspidalType₂.deep
  have hw₀S : w₀ ∈ S := hy.ovp hy.wzero
  let f : Pl F → ℝ := fun w => (SymplecticTransfer.qv w)⁻¹ ^ (m w + r₁)
  obtain ⟨hε0, hεw⟩ := eps S f (fun w => residueCard_inv_pow_pos w _) (fun w => inv_qv_pow_le_one w _)
  set ε := ∏ w ∈ S, f w with hεd
  have hε1 : ε ≤ 1 := (hεw w₀ hw₀S).trans (inv_qv_pow_le_one w₀ _)
  have hεm : ∀ w ∈ S, ε ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w := fun w hw => (hεw w hw).trans (residueCard_inv_pow_le w (by omega))
  have hεr : ε ≤ (SymplecticTransfer.qv w₀)⁻¹ ^ r₁ := (hεw w₀ hw₀S).trans (residueCard_inv_pow_le w₀ (by omega))
  obtain ⟨M, hM, hMS⟩ := small_nat S hε0
  have hCi : ∀ (w : Pl F) i j, ‖toV w (C i j)‖ ≤ 1 := fun w i j => SymplecticTransfer.norm_toCompletion_integer_le_one (v := w) ⟨C i j, hi i j⟩
  let Y : Matrix (Fin Rank.r) (Fin Rank.r) F := (M : F) • C
  have hYw : ∀ w ∈ S, ∀ i j, ‖toV w (Y i j)‖ ≤ ε := fun w hw i j => by
    simp only [Y, Matrix.smul_apply, smul_eq_mul, map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hCi w i j)).trans (hMS w hw)
  have hmem := unipotentElement_mem_level_of_norm_le hy hε0 hε1 hεm hεr hd Y hYw
  have hsieg : elt Y ∈ siegel F := by
    show (UnitaryLift.mat (elt Y)).toBlocks₂₁ = 0
    rw [elt, UnitaryLift.mat_siegelUnipotent₃, Matrix.toBlocks_fromBlocks₂₁]
  have hcong : elt Y ∈ unitaryCongruenceSubgroup S J :=
    Subgroup.mem_iInf.2 fun w => Subgroup.mem_iInf.2 fun hw => hmem w hw
  let a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) := ⟨elt Y, hcong, hsieg⟩
  have hker : a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq := by
    refine MonoidHom.mem_ker.2 (Units.ext (Matrix.ext fun i j => ?_))
    rw [MonoidHom.comp_apply, hy.isSiegelProjection_rational]
    show UnitaryLift.mat (elt Y) (Sum.inl i) (Sum.inl j) = (1 : Matrix (Fin Rank.r) (Fin Rank.r) F) i j
    rw [elt, UnitaryLift.mat_siegelUnipotent₃]
    simp
  have hb : UnipotentBlockInjective.blk a = (2 * M) • C := by
    rw [blk_elt_eq_sub_conjTranspose Y a rfl]
    refine Matrix.ext fun i j => ?_
    have e := congrFun (congrFun hC i) j
    rw [conjTranspose_apply, Matrix.neg_apply] at e
    rw [Matrix.sub_apply, conjTranspose_apply, Matrix.smul_apply, nsmul_eq_mul]
    show (M : F) * C i j - star ((M : F) * C j i) = ((2 * M : ℕ) : F) * C i j
    rw [star_mul', star_natCast, e]
    push_cast; ring
  refine ⟨2 * M, by omega, a, hker, hb, fun v hv i j => ?_⟩
  refine (norm_iff v _).1 ?_
  have hn : ‖toV v ((2 * M : ℕ) : F)‖ ≤ 1 := by
    have e : (((2 * M : ℕ) : 𝓞 F) : F) = ((2 * M : ℕ) : F) := map_natCast (algebraMap (𝓞 F) F) _
    rw [← e]; exact SymplecticTransfer.norm_toCompletion_integer_le_one _
  rw [Matrix.smul_apply, nsmul_eq_mul, map_mul, norm_mul]
  exact mul_le_one₀ hn (norm_nonneg _) (hCi v i j)
end SkewLatticeElements
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SkewLatticeRank
theorem conj_ex (F : Fld) [NumberField F] [IsCMField F] : ∃ ξ : F, ξ ≠ 0 ∧ star ξ = -ξ := by
  obtain ⟨x, hx⟩ : ∃ x : F, star x ≠ x := by
    by_contra h
    exact NumberField.IsCMField.complexConj_ne_one F (AlgEquiv.ext fun x => not_not.1 fun hx => h ⟨x, hx⟩)
  exact ⟨x - star x, sub_ne_zero.2 (Ne.symm hx), by rw [star_sub, star_star, neg_sub]⟩
theorem card_nat {α : Type} (inst : Fintype α) : @Fintype.card α inst = Nat.card α :=
  @Fintype.card_eq_nat_card α inst
theorem dim_eq [Rank] (F : Fld) [NumberField F] [IsCMField F] :
    2 * (Rank.r ^ 2 * Fintype.card (AutomorphicRepresentationsGL.CP F)) = Fintype.card (Fin Rank.r) ^ 2 * Module.finrank ℚ F := by
  have e : Fintype.card (AutomorphicRepresentationsGL.CP F) = InfinitePlace.nrComplexPlaces F := by
    have h1 : Fintype.card (AutomorphicRepresentationsGL.CP F) = Nat.card (AutomorphicRepresentationsGL.CP F) := Fintype.card_eq_nat_card
    have h2 : InfinitePlace.nrComplexPlaces F = Nat.card {w : InfinitePlace F // w.IsComplex} :=
      card_nat _
    exact h1.trans h2.symm
  rw [Fintype.card_fin, IsTotallyComplex.finrank, e]
  ring
end SkewLatticeRank
theorem lBas_holds : SkewLatticeStatements.UnipotentLatticeBasis := by
  intro _ F _ _ p _ k S w₀ m J lam X pr prq hy
  obtain ⟨ξ, hξ, hs⟩ := SkewLatticeRank.conj_ex F
  exact SkewHermitianLattice.lat_d hξ hs _ (SkewLatticeRank.dim_eq F) _ (SkewBlockLattice.skew_Lc hy) (SkewBlockLattice.isInt hy)
    (fun C hC hi => SkewLatticeElements.mem_Lc hy C hC hi)
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel ix4)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace UnipotentBlockDefect
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
  {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))}
theorem unipotentBlock_eq_of_levi_mul (γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (a : GL (Fin Rank.r) F) (b : UnitaryLift.Skew Rank.r F)
    (h : γ.1 = UnitaryLift.mH a * UnitaryLift.nH b) : UnipotentLatticeDatum.uB γ = b.1 := by
  unfold UnipotentLatticeDatum.uB
  rw [h, UnitaryLift.mat_siegelLevi_mul_siegelUnipotent, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    Matrix.inv_eq_left_inv (a.inv_mul), ← Matrix.mul_assoc, a.inv_mul, Matrix.one_mul]
theorem decomp (γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) : ∃ a b, γ.1 = UnitaryLift.mH a * UnitaryLift.nH b :=
  UnitaryLift.exists_eq_siegelLevi_mul_siegelUnipotent₂ (Subgroup.mem_inf.1 γ.2).2
theorem defect (g h : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (a a' : GL (Fin Rank.r) F) (b b' : UnitaryLift.Skew Rank.r F)
    (hg : g.1 = UnitaryLift.mH a * UnitaryLift.nH b) (hh : h.1 = UnitaryLift.mH a' * UnitaryLift.nH b') :
    UnipotentLatticeDatum.uB (g * h) - UnipotentLatticeDatum.uB g - UnipotentLatticeDatum.uB h = (UnitaryLift.skC (a'⁻¹).val b).1 - b.1 := by
  have e : (g * h).1 = UnitaryLift.mH (a * a') * UnitaryLift.nH (UnitaryLift.skC (a'⁻¹).val b + b') := by
    rw [Subgroup.coe_mul, hg, hh, UnitaryLift.evenLevi_mul_evenUnipotent_mul]
  rw [unipotentBlock_eq_of_levi_mul _ _ _ e, unipotentBlock_eq_of_levi_mul _ _ _ hg, unipotentBlock_eq_of_levi_mul _ _ _ hh]
  show (UnitaryLift.skC (a'⁻¹).val b).1 + b'.1 - b.1 - b'.1 = _
  abel
end UnipotentBlockDefect
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel ix4)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SiegelLocalEntries
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
def rationalPointComponent (w : Pl F) : UUq F →* GL (Fin (2 * Rank.r)) (Fv F w) := (unitaryLocalComponent w).comp (rationalToAdelicUnitary₂ F)
theorem L_ent (w : Pl F) (y : UUq F) (p q : UnitaryLift.EvenUnitaryIndex Rank.r) :
    (rationalPointComponent w y).val (ix4 p) (ix4 q) = toV w (UnitaryLift.mat y p q) := by
  rw [rationalPointComponent, MonoidHom.comp_apply, ← NilpotentBlockIndices.ent]; rfl
theorem lt_inl (i : Fin Rank.r) : (ix4 (Sum.inl i)).val < Rank.r := by rw [NilpotentBlockIndices.val_blockIndex_inl]; exact i.2
theorem not_blockIndex_inr_lt (i : Fin Rank.r) : ¬ (ix4 (Sum.inr i)).val < Rank.r := not_lt.2 (NilpotentBlockIndices.rank_le_val_blockIndex_inr i)
theorem siegelLevi_leviEmbedding (w : Pl F) (a : GL (Fin Rank.r) F) : AutomorphicCohomology.SgM (rationalPointComponent w (UnitaryLift.mH a)) := by
  intro x y hxy
  obtain ⟨p, rfl⟩ := ix4.surjective x
  obtain ⟨q, rfl⟩ := ix4.surjective y
  rw [L_ent, UnitaryLift.mat_siegelLevi₂]
  rcases p with i | i <;> rcases q with j | j
  · exact absurd ⟨fun _ => lt_inl j, fun _ => lt_inl i⟩ hxy
  · simp
  · simp
  · exact absurd ⟨fun h => absurd h (not_blockIndex_inr_lt i), fun h => absurd h (not_blockIndex_inr_lt j)⟩ hxy
theorem siegelUnipotent_unipotentEmbedding (w : Pl F) (b : UnitaryLift.Skew Rank.r F) : AutomorphicCohomology.SgU (rationalPointComponent w (UnitaryLift.nH b)) := by
  intro x y hxy
  obtain ⟨p, rfl⟩ := ix4.surjective x
  obtain ⟨q, rfl⟩ := ix4.surjective y
  rw [L_ent, UnitaryLift.mat_siegelUnipotent₃]
  rcases p with i | i <;> rcases q with j | j
  · simp [Matrix.one_apply, apply_ite (toV w)]
  · exact absurd ⟨lt_inl i, not_lt.1 (not_blockIndex_inr_lt j)⟩ hxy
  · simp
  · simp [Matrix.one_apply, apply_ite (toV w)]
theorem siegelParabolic_of_mem_siegel (w : Pl F) (γ : UUq F) (hs : γ ∈ siegel F) : AutomorphicCohomology.SgP (rationalPointComponent w γ) := by
  intro x y hy hx
  obtain ⟨p, rfl⟩ := ix4.surjective x
  obtain ⟨q, rfl⟩ := ix4.surjective y
  rw [L_ent]
  rcases p with i | i
  · exact absurd (lt_of_lt_of_le (lt_inl i) hx) (lt_irrefl _)
  rcases q with j | j
  · have h0 : UnitaryLift.mat γ (Sum.inr i) (Sum.inl j) = 0 := congrFun (congrFun hs i) j
    rw [h0, map_zero]
  · exact absurd hy (not_blockIndex_inr_lt j)
theorem mul_same {w : Pl F} {n : ℕ} {x y : GL (Fin (2 * n)) (Fv F w)} (hx : AutomorphicCohomology.SgM x) (hy : AutomorphicCohomology.SgU y)
    (a b : Fin (2 * n)) (h : a.val < n ↔ b.val < n) : (x * y).val a b = x.val a b := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single b]
  · rw [hy b b (fun ⟨h1, h2⟩ => absurd h1 (not_lt.2 h2)), Matrix.one_apply_eq, mul_one]
  · intro c _ hcb
    by_cases hc : (a.val < n ↔ c.val < n)
    · rw [hy c b (fun ⟨h1, h2⟩ => absurd ((hc.symm.trans h).1 h1) (not_lt.2 h2)), Matrix.one_apply_ne hcb, mul_zero]
    · rw [hx a c hc, zero_mul]
  · simp
end SiegelLocalEntries
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel ix4)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace NilpotentMatrixAdditive
open SiegelLocalEntries
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
def nilM (w : Pl F) (Y : Matrix (Fin Rank.r) (Fin Rank.r) F) : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w) :=
  Matrix.of fun x y => toV w ((fromBlocks 0 Y 0 0 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) (ix4.symm x) (ix4.symm y))
theorem E_sub (w : Pl F) (Y Y' : Matrix (Fin Rank.r) (Fin Rank.r) F) : nilM w (Y - Y') = nilM w Y - nilM w Y' := by
  refine Matrix.ext fun x y => ?_
  obtain ⟨p, rfl⟩ := ix4.surjective x
  obtain ⟨q, rfl⟩ := ix4.surjective y
  simp only [nilM, Matrix.of_apply, Matrix.sub_apply, Equiv.symm_apply_apply]
  rcases p with i | i <;> rcases q with j | j <;> simp
theorem E_nsmul (w : Pl F) (c : ℕ) (Y : Matrix (Fin Rank.r) (Fin Rank.r) F) : nilM w (c • Y) = c • nilM w Y := by
  refine Matrix.ext fun x y => ?_
  obtain ⟨p, rfl⟩ := ix4.surjective x
  obtain ⟨q, rfl⟩ := ix4.surjective y
  simp only [nilM, Matrix.of_apply, Matrix.smul_apply, Equiv.symm_apply_apply]
  rcases p with i | i <;> rcases q with j | j
  · simp
  · show toV w ((c • Y) i j) = c • toV w (Y i j)
    rw [Matrix.smul_apply, map_nsmul]
  · simp
  · simp
theorem component_unipotentEmbedding_val (w : Pl F) (b : UnitaryLift.Skew Rank.r F) : (rationalPointComponent w (UnitaryLift.nH b)).val = 1 + nilM w b.1 := by
  refine Matrix.ext fun x y => ?_
  obtain ⟨p, rfl⟩ := ix4.surjective x
  obtain ⟨q, rfl⟩ := ix4.surjective y
  rw [L_ent, UnitaryLift.mat_siegelUnipotent₃, Matrix.add_apply, nilM, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases p with i | i <;> rcases q with j | j <;> simp [Matrix.one_apply, apply_ite (toV w)]
end NilpotentMatrixAdditive
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel ix4)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace CuspidalTypeLatticeParts
open SiegelLocalEntries NilpotentMatrixAdditive
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
theorem parts {p k r₀ : ℕ} {w : Pl F} {J : Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {lam : J →* Multiplicative (ZMod (p ^ k))}
    {X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w))}
    (hf : AutomorphicCohomology.IsCuspidalType (w := w) (n := Rank.r) p k r₀ J lam X) (γ : UUq F) (hs : γ ∈ siegel F)
    (a : GL (Fin Rank.r) F) (b : UnitaryLift.Skew Rank.r F) (hγ : γ = UnitaryLift.mH a * UnitaryLift.nH b) (hJ : rationalPointComponent w γ ∈ J) :
    rationalPointComponent w (UnitaryLift.mH a) ∈ J ∧ rationalPointComponent w (UnitaryLift.nH b) ∈ J := by
  obtain ⟨m, hm, u, hu, hM, hU, e⟩ := hf.dec _ hJ (siegelParabolic_of_mem_siegel w γ hs)
  have e2 : rationalPointComponent w γ = rationalPointComponent w (UnitaryLift.mH a) * rationalPointComponent w (UnitaryLift.nH b) := by rw [hγ, map_mul]
  have hmm : m = rationalPointComponent w (UnitaryLift.mH a) := by
    refine Units.ext (Matrix.ext fun x y => ?_)
    by_cases h : (x.val < Rank.r ↔ y.val < Rank.r)
    · rw [← mul_same hM hU x y h, ← e, e2, mul_same (siegelLevi_leviEmbedding w a) (siegelUnipotent_unipotentEmbedding w b) x y h]
    · rw [hM x y h, siegelLevi_leviEmbedding w a x y h]
  have huu : u = rationalPointComponent w (UnitaryLift.nH b) := by
    have h3 := e.symm.trans e2
    rw [hmm] at h3
    exact mul_left_cancel h3
  exact ⟨hmm ▸ hm, huu ▸ hu⟩
theorem w0_mem {p k r₀ : ℕ} (hp : p ≠ 0) {w : Pl F} {J : Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))}
    {lam : J →* Multiplicative (ZMod (p ^ k))} {X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w))}
    (hf : AutomorphicCohomology.IsCuspidalType (w := w) (n := Rank.r) p k r₀ J lam X) (g h : UUq F) (hsg : g ∈ siegel F) (hsh : h ∈ siegel F)
    (hJg : rationalPointComponent w g ∈ J) (hJh : rationalPointComponent w h ∈ J) (a a' : GL (Fin Rank.r) F) (b b' : UnitaryLift.Skew Rank.r F)
    (hg : g = UnitaryLift.mH a * UnitaryLift.nH b) (hh : h = UnitaryLift.mH a' * UnitaryLift.nH b') (z : Matrix (Fin Rank.r) (Fin Rank.r) F)
    (hz : p ^ k • z = (UnitaryLift.skC (a'⁻¹).val b).1 - b.1) : nilM w z ∈ X := by
  have hnb := (parts hf g hsg a b hg hJg).2
  have hma := (parts hf h hsh a' b' hh hJh).1
  have hx : (rationalPointComponent w (UnitaryLift.nH b)).val - 1 ∈ X := (hf.rad _).1 ⟨hnb, siegelUnipotent_unipotentEmbedding w b⟩
  have hm : rationalPointComponent w (UnitaryLift.mH a'⁻¹) ∈ J := by rw [map_inv, map_inv]; exact inv_mem hma
  obtain ⟨x', hx', e⟩ := hf.triv _ hm (siegelLevi_leviEmbedding w a'⁻¹) _ hx
  have e2 : (rationalPointComponent w (UnitaryLift.mH a'⁻¹)).val * ((rationalPointComponent w (UnitaryLift.nH b)).val - 1) * ((rationalPointComponent w (UnitaryLift.mH a'⁻¹))⁻¹).val =
      (rationalPointComponent w (UnitaryLift.nH (UnitaryLift.skC (a'⁻¹).val b))).val - 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, ← map_inv, ← map_mul, ← map_mul, UnitaryLift.evenLevi_conj_evenUnipotent]
  rw [e2, component_unipotentEmbedding_val, component_unipotentEmbedding_val, add_sub_cancel_left, add_sub_cancel_left, ← E_sub, ← hz, E_nsmul] at e
  have hp' : p ^ k ≠ 0 := pow_ne_zero k hp
  have : nilM w z = x' := by
    have h4 : ((p ^ k : ℕ) : Fv F w) • nilM w z = ((p ^ k : ℕ) : Fv F w) • x' := by
      rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]; exact e
    have h5 : ((p ^ k : ℕ) : Fv F w) ≠ 0 := by
      rw [show ((p ^ k : ℕ) : Fv F w) = toV w ((p ^ k : ℕ) : F) from (map_natCast _ _).symm]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hp')
    exact smul_right_injective _ h5 h4
  rw [this]; exact hx'
end CuspidalTypeLatticeParts
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel ix4)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace EntryBoundProducts
open SiegelLocalEntries
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
def entBd {ι κ : Type} (w : Pl F) (P : Matrix ι κ F) (e : ℝ) : Prop := ∀ i j, ‖toV w (P i j)‖ ≤ e
theorem bd_mul {ι κ μ : Type} [Fintype κ] {w : Pl F} {P : Matrix ι κ F} {Q : Matrix κ μ F} {e f : ℝ}
    (hP : entBd w P e) (hQ : entBd w Q f) (he : 0 ≤ e) (hf : 0 ≤ f) : entBd w (P * Q) (e * f) := fun i j => by
  rw [Matrix.mul_apply, map_sum]
  refine SymplecticTransfer.norm_sum_le_of_le_local _ _ (mul_nonneg he hf) fun l _ => ?_
  rw [map_mul, norm_mul]
  exact mul_le_mul (hP i l) (hQ l j) (norm_nonneg _) he
theorem bd_sub {ι κ : Type} {w : Pl F} {P Q : Matrix ι κ F} {e : ℝ} (hP : entBd w P e) (hQ : entBd w Q e) :
    entBd w (P - Q) e := fun i j => by rw [Matrix.sub_apply, map_sub]; exact SymplecticTransfer.norm_sub_le_of_le_local (hP i j) (hQ i j)
theorem bd_add {ι κ : Type} {w : Pl F} {P Q : Matrix ι κ F} {e : ℝ} (hP : entBd w P e) (hQ : entBd w Q e) :
    entBd w (P + Q) e := fun i j => by rw [Matrix.add_apply, map_add]; exact SymplecticTransfer.norm_add_le_of_le_local (hP i j) (hQ i j)
theorem bd_mono {ι κ : Type} {w : Pl F} {P : Matrix ι κ F} {e f : ℝ} (hP : entBd w P e) (h : e ≤ f) : entBd w P f :=
  fun i j => (hP i j).trans h
theorem norm_entry_le_of_mem_principalCongruence (w : Pl F) (y : UUq F) (m : ℕ) (h : rationalPointComponent w y ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) (p q : UnitaryLift.EvenUnitaryIndex Rank.r) :
    ‖toV w (UnitaryLift.mat y p q - (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) p q)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m ∧
      ‖toV w (UnitaryLift.mat y p q)‖ ≤ 1 := by
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff] at h
  obtain ⟨h1, h2⟩ := h
  have h3 := (SymplecticTransfer.mem_integralGLSubgroup.1 h1).1 (ix4 p) (ix4 q)
  have h4 := h2 (ix4 p) (ix4 q)
  rw [L_ent] at h3
  rw [Matrix.sub_apply, L_ent] at h4
  refine ⟨?_, h3⟩
  rw [map_sub]
  convert h4 using 3
  simp [Matrix.one_apply, apply_ite (toV w)]
end EntryBoundProducts
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel ix4)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace BlockEntryBound
open SiegelLocalEntries EntryBoundProducts
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
theorem blk_bd (w : Pl F) (y : UUq F) (m : ℕ) (h : rationalPointComponent w y ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) :
    entBd w ((UnitaryLift.mat y).toBlocks₁₁ - 1) ((SymplecticTransfer.qv w)⁻¹ ^ m) ∧ entBd w (UnitaryLift.mat y).toBlocks₁₂ ((SymplecticTransfer.qv w)⁻¹ ^ m) ∧
    entBd w ((UnitaryLift.mat y).toBlocks₂₂ - 1) ((SymplecticTransfer.qv w)⁻¹ ^ m) ∧ entBd w (UnitaryLift.mat y).toBlocks₁₁ 1 ∧ entBd w (UnitaryLift.mat y).toBlocks₂₂ 1 := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · simpa [Matrix.toBlocks₁₁, Matrix.one_apply] using (norm_entry_le_of_mem_principalCongruence w y m h (.inl i) (.inl j)).1
  · simpa [Matrix.toBlocks₁₂, Matrix.one_apply] using (norm_entry_le_of_mem_principalCongruence w y m h (.inl i) (.inr j)).1
  · simpa [Matrix.toBlocks₂₂, Matrix.one_apply] using (norm_entry_le_of_mem_principalCongruence w y m h (.inr i) (.inr j)).1
  · exact (norm_entry_le_of_mem_principalCongruence w y m h (.inl i) (.inl j)).2
  · exact (norm_entry_le_of_mem_principalCongruence w y m h (.inr i) (.inr j)).2
theorem inv_levi_eq_toBlocks11 (g : UUq F) (a : GL (Fin Rank.r) F) (b : UnitaryLift.Skew Rank.r F) (hg : g = UnitaryLift.mH a * UnitaryLift.nH b) :
    (a⁻¹).val = (UnitaryLift.mat g⁻¹).toBlocks₁₁ := by
  have e : UnitaryLift.mat g⁻¹ = UnitaryLift.mat (UnitaryLift.nH (-b)) * UnitaryLift.mat (UnitaryLift.mH a⁻¹) := by
    rw [hg, _root_.mul_inv_rev, ← map_inv, ← UnitaryLift.evenUnipotent_neg]; rfl
  rw [e, UnitaryLift.mat_siegelUnipotent₃, UnitaryLift.mat_siegelLevi₂, fromBlocks_multiply, toBlocks_fromBlocks₁₁]
  simp
theorem delta_bd (w : Pl F) (m : ℕ) (g h : UUq F) (a a' : GL (Fin Rank.r) F) (b b' : UnitaryLift.Skew Rank.r F)
    (hg : g = UnitaryLift.mH a * UnitaryLift.nH b) (hh : h = UnitaryLift.mH a' * UnitaryLift.nH b') (Lg : rationalPointComponent w g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m)
    (Lh : rationalPointComponent w h ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) :
    entBd w ((UnitaryLift.skC (a'⁻¹).val b).1 - b.1) ((SymplecticTransfer.qv w)⁻¹ ^ m * (SymplecticTransfer.qv w)⁻¹ ^ m) := by
  set ε := (SymplecticTransfer.qv w)⁻¹ ^ m with hε
  have he : 0 ≤ ε := pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) m
  have he1 : ε ≤ 1 := pow_le_one₀ (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le)
  have Lgi : rationalPointComponent w g⁻¹ ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m := by rw [map_inv]; exact inv_mem Lg
  have Lhi : rationalPointComponent w h⁻¹ ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m := by rw [map_inv]; exact inv_mem Lh
  have e2 : a.val * b.1 = (UnitaryLift.mat g).toBlocks₁₂ := by rw [hg, UnitaryLift.mat_siegelLevi_mul_siegelUnipotent, toBlocks_fromBlocks₁₂]
  have e4 : (a'⁻¹).valᴴ = (UnitaryLift.mat h).toBlocks₂₂ := by rw [hh, UnitaryLift.mat_siegelLevi_mul_siegelUnipotent, toBlocks_fromBlocks₂₂]
  have hb : b.1 = (a⁻¹).val * (a.val * b.1) := by
    rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have Bb : entBd w b.1 ε := by
    rw [hb, inv_levi_eq_toBlocks11 g a b hg, e2]
    exact bd_mono (bd_mul (blk_bd w _ m Lgi).2.2.2.1 (blk_bd w _ m Lg).2.1 zero_le_one he) (by rw [one_mul])
  have Bc : entBd w ((a'⁻¹).val - 1) ε := by rw [inv_levi_eq_toBlocks11 h a' b' hh]; exact (blk_bd w _ m Lhi).1
  have Bch : entBd w ((a'⁻¹).valᴴ) 1 := by rw [e4]; exact (blk_bd w _ m Lh).2.2.2.2
  have Bch1 : entBd w ((a'⁻¹).valᴴ - 1) ε := by rw [e4]; exact (blk_bd w _ m Lh).2.2.1
  have ed : (UnitaryLift.skC (a'⁻¹).val b).1 - b.1 =
      ((a'⁻¹).val - 1) * b.1 * (a'⁻¹).valᴴ + b.1 * ((a'⁻¹).valᴴ - 1) := by
    rw [UnitaryLift.skewCongruence_val]; noncomm_ring
  rw [ed]
  refine bd_add (bd_mono (bd_mul (bd_mul Bc Bb he he) Bch (mul_nonneg he he) zero_le_one) (by rw [mul_one]))
    (bd_mul Bb Bch1 he he)
end BlockEntryBound
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel ix4)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace LocalNormOfPrime
variable {F : Fld} [NumberField F]
theorem norm_p (w : Pl F) (p : ℕ) (hp : p.Prime) (hw : (p : 𝓞 F) ∈ w.asIdeal) :
    (SymplecticTransfer.qv w)⁻¹ ^ Module.finrank ℚ F ≤ ‖(p : Fv F w)‖ := by
  set N := Module.finrank ℚ F
  have hx : (p : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have key := NumberField.HeightOneSpectrum.embedding_mul_absNorm F w hx
  have e1 : ‖NumberField.FinitePlace.embedding w (algebraMap (𝓞 F) F (p : 𝓞 F))‖ = ‖(p : Fv F w)‖ := by
    rw [map_natCast, map_natCast]
  rw [e1] at key
  set Nn := Ideal.absNorm (w.maxPowDividing (Ideal.span {(p : 𝓞 F)}))
  have hsp : Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ N := by
    rw [Ideal.absNorm_span_singleton, show (p : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) from (map_natCast _ _).symm,
      Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  have h1 : Nn ∣ p ^ N := by
    rw [← hsp]
    refine Ideal.absNorm_dvd_absNorm_of_le ?_
    have h0 : Ideal.span {(p : 𝓞 F)} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hx
    exact (Ideal.iInf_maxPowDividing_eq h0).symm.le.trans
      (iInf_le (fun i : IsDedekindDomain.HeightOneSpectrum (𝓞 F) => i.maxPowDividing (Ideal.span {(p : 𝓞 F)})) w)
  have h2 : Ideal.absNorm w.asIdeal ∣ p ^ N := by
    rw [← hsp]; exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hw)
  obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hp).1 h2
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [pow_zero, Ideal.absNorm_eq_one_iff] at hf
    exact w.isPrime.ne_top hf
  have hpq : (p : ℝ) ≤ SymplecticTransfer.qv w := by
    rw [SymplecticTransfer.qv, hf, Nat.cast_pow]
    exact le_self_pow₀ (by exact_mod_cast hp.one_lt.le) hf0
  have hNn : (Nn : ℝ) ≤ SymplecticTransfer.qv w ^ N := by
    have : (Nn : ℝ) ≤ (p : ℝ) ^ N := by exact_mod_cast Nat.le_of_dvd (pow_pos hp.pos N) h1
    exact this.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hpq N)
  have hpos : (0 : ℝ) < Nn := by
    rcases Nat.eq_zero_or_pos Nn with h | h
    · rw [h, Nat.cast_zero, mul_zero] at key; exact absurd key zero_ne_one
    · exact_mod_cast h
  have hn : ‖(p : Fv F w)‖ = 1 / Nn := by rw [eq_div_iff hpos.ne']; exact_mod_cast key
  rw [hn, inv_pow, ← one_div]
  exact one_div_le_one_div_of_le hpos hNn
theorem norm_p_one (w : Pl F) (p : ℕ) (hw : (p : 𝓞 F) ∉ w.asIdeal) : ‖(p : Fv F w)‖ = 1 := by
  have h1 := SymplecticTransfer.norm_toCompletion_integer_le_one (v := w) (p : 𝓞 F)
  have h2 := mt (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := w) (p : 𝓞 F)).1 hw
  have e : toV w ((p : 𝓞 F) : F) = (p : Fv F w) := by simp
  rw [e] at h1 h2
  exact le_antisymm h1 (not_lt.1 h2)
end LocalNormOfPrime
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel ix4)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace LevelValuationBound
open SiegelLocalEntries
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
  {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))}
theorem memJ (γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (w : Pl F) (hw : w ∈ S) : rationalPointComponent w γ.1 ∈ J w := by
  have h := (Subgroup.mem_inf.1 γ.2).1
  exact Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 h w) hw)
theorem val_le (v : Pl F) (x : F) (h : ‖toV v x‖ ≤ 1) : v.valuation F x ≤ 1 := by
  have h1 := (SymplecticTransfer.mem_int_iff (toV v x)).2 h
  rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] at h1
  have e : Valued.v (toV v x) = v.valuation F x := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x
  rw [e] at h1; exact h1
theorem real_bd {e P D : ℝ} (he : 0 ≤ e) (hP : 0 < P) (heP : e ≤ P) (hD : D ≤ e * e) : P⁻¹ * D ≤ e := by
  rw [inv_mul_le_iff₀ hP]
  nlinarith
end LevelValuationBound
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel ix4)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace PrimePowerEntryBound
open SiegelLocalEntries LevelValuationBound
variable {F : Fld} [NumberField F]
theorem residueCard_inv_pow_le_norm_pow (w : Pl F) (p k M : ℕ) (hp : p.Prime) (hd : (p : 𝓞 F) ∈ w.asIdeal → k * Module.finrank ℚ F ≤ M) :
    (SymplecticTransfer.qv w)⁻¹ ^ M ≤ ‖(p : Fv F w)‖ ^ k := by
  have hq0 : 0 ≤ (SymplecticTransfer.qv w)⁻¹ := inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le
  have hq1 : (SymplecticTransfer.qv w)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le
  by_cases hwp : (p : 𝓞 F) ∈ w.asIdeal
  · calc (SymplecticTransfer.qv w)⁻¹ ^ M ≤ (SymplecticTransfer.qv w)⁻¹ ^ (Module.finrank ℚ F * k) :=
          pow_le_pow_of_le_one hq0 hq1 (by rw [mul_comm]; exact hd hwp)
      _ = ((SymplecticTransfer.qv w)⁻¹ ^ Module.finrank ℚ F) ^ k := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hq0 _) (LocalNormOfPrime.norm_p w p hp hwp) k
  · rw [LocalNormOfPrime.norm_p_one w p hwp, one_pow]; exact pow_le_one₀ hq0 hq1
theorem ent_z {ι : Type} (w : Pl F) (p k n : ℕ) (Δ : Matrix ι ι F) (i j : ι) :
    ‖toV w ((n • (((p : F) ^ k)⁻¹ • Δ)) i j)‖ ≤ (‖(p : Fv F w)‖ ^ k)⁻¹ * ‖toV w (Δ i j)‖ := by
  rw [Matrix.smul_apply, Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul, map_mul, map_mul, map_natCast, map_inv₀,
    map_pow, map_natCast, norm_mul, norm_mul, norm_inv, norm_pow]
  calc ‖(n : Fv F w)‖ * ((‖(p : Fv F w)‖ ^ k)⁻¹ * ‖toV w (Δ i j)‖)
        ≤ 1 * ((‖(p : Fv F w)‖ ^ k)⁻¹ * ‖toV w (Δ i j)‖) :=
        mul_le_mul_of_nonneg_right (SiegelUnipotentShape.nat_norm_le w n) (by positivity)
    _ = _ := one_mul _
end PrimePowerEntryBound
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel ix4)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace UnipotentCoordinateAdditive
open SiegelLocalEntries LevelValuationBound PrimePowerEntryBound
theorem lAdd : SkewLatticeStatements.UnipotentLatticeAdditivity := by
  intro _ F _ _ p _ k S w₀ m J lam X pr prq hy g h
  have hp : p.Prime := Fact.out
  obtain ⟨a, b, hg⟩ := UnipotentBlockDefect.decomp g
  obtain ⟨a', b', hh⟩ := UnipotentBlockDefect.decomp h
  have hΔ := UnipotentBlockDefect.defect g h a a' b b' hg hh
  set Δ := (UnitaryLift.skC (a'⁻¹).val b).1 - b.1 with hΔdef
  have hΔs : Δᴴ = -Δ := by
    rw [hΔdef, conjTranspose_sub, UnitaryLift.skew_star, UnitaryLift.skew_star, neg_sub_neg, neg_sub]
  have hc0 : (p : F) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  have hcs : star (((p : F) ^ k)⁻¹) = ((p : F) ^ k)⁻¹ := by simp
  set z0 := ((p : F) ^ k)⁻¹ • Δ with hz0
  have hpz0 : p ^ k • z0 = Δ := by
    rw [hz0, ← Nat.cast_smul_eq_nsmul F, smul_smul, Nat.cast_pow, mul_inv_cancel₀ hc0, one_smul]
  obtain ⟨n, hn, hint⟩ := SiegelUnipotentShape.small_mul p hp
    (fun q : Fin Rank.r × Fin Rank.r => algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (z0 q.1 q.2))
  set z := n • z0 with hzdef
  have hzs : zᴴ = -z := by
    rw [hzdef, hz0, conjTranspose_nsmul, conjTranspose_smul, hcs, hΔs, smul_neg, smul_neg]
  refine ⟨n, hn, z, ?_, ?_⟩
  swap
  · rw [hΔ, hzdef, smul_comm (p ^ k) n z0, hpz0]
  let zS : UnitaryLift.Skew Rank.r F := ⟨z, by rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hzs⟩
  let a0 : UUq F := UnitaryLift.nH zS
  have hm0 : UnitaryLift.mat a0 = fromBlocks 1 z 0 1 := UnitaryLift.mat_siegelUnipotent₃ zS
  have hsg : a0 ∈ siegel F := by
    show (UnitaryLift.mat a0).toBlocks₂₁ = 0
    rw [hm0, toBlocks_fromBlocks₂₁]
  have hw0S : w₀ ∈ S := hy.ovp hy.wzero
  have hf := hy.isCuspidalType₂
  have hE0 : NilpotentMatrixAdditive.nilM w₀ z0 ∈ X := CuspidalTypeLatticeParts.w0_mem hp.ne_zero hf g.1 h.1 (Subgroup.mem_inf.1 g.2).2
    (Subgroup.mem_inf.1 h.2).2 (memJ g w₀ hw0S) (memJ h w₀ hw0S) a a' b b' hg hh z0 hpz0
  have hE : NilpotentMatrixAdditive.nilM w₀ z ∈ X := by
    rw [hzdef, NilpotentMatrixAdditive.E_nsmul, ← Nat.cast_smul_eq_nsmul (Fv F w₀)]
    exact hf.smul _ (SiegelUnipotentShape.nat_norm_le w₀ n) _ hE0
  have hJ0 : rationalPointComponent w₀ a0 ∈ J w₀ := ((hf.rad _).2 (by rw [NilpotentMatrixAdditive.component_unipotentEmbedding_val, add_sub_cancel_left]; exact hE)).1
  have hint0 : ∀ i j, ‖toV w₀ (z i j)‖ ≤ 1 := fun i j => by
    have := (EntryBoundProducts.norm_entry_le_of_mem_principalCongruence w₀ a0 (m w₀) (hf.le hJ0) (.inl i) (.inr j)).2
    rwa [hm0, fromBlocks_apply₁₂] at this
  have hintc : ∀ i j, ‖toV (cP w₀) (z i j)‖ ≤ 1 := fun i j => by
    have e : z i j = -star (z j i) := by
      have := congrFun (congrFun hzs i) j
      rw [conjTranspose_apply, Matrix.neg_apply] at this
      rw [this, neg_neg]
    rw [e, map_neg, norm_neg]
    have h1 := ConjugateApproximation.star_le (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (z j i)) (cP w₀) 0
      (by rw [ConjugateApproximation.conjPlace_conjPlace₅, pow_zero]; exact hint0 j i)
    rw [pow_zero, ← ArithmeticGroupCohomology.alg_star F (z j i)] at h1
    exact h1
  let u0 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := fromBlocks 0 (z.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) 0 0
  have hr : UnitaryLift.mat (rationalToAdelicUnitary₂ F a0) = 1 + u0 := by
    show (UnitaryLift.mat a0).map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = _
    rw [hm0]
    ext (i | i) (j | j) <;> simp [u0, Matrix.one_apply, apply_ite (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))]
  have hu0 : u0 * u0 = 0 := by simp [u0, fromBlocks_multiply]
  have hu0b : ∀ (w : Pl F) (e : ℝ), 0 ≤ e → (∀ i j, ‖toV w (z i j)‖ ≤ e) → ∀ i j, ‖AutomorphicRepresentationsGL.ev w (u0 i j)‖ ≤ e := by
    intro w e he hb i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [u0, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, map_zero, norm_zero, Matrix.map_apply]
    · exact he
    · exact hb i j
    · exact he
    · exact he
  have hcong : a0 ∈ unitaryCongruenceSubgroup S J := by
    refine Subgroup.mem_iInf.2 fun w => Subgroup.mem_iInf.2 fun hw => Subgroup.mem_comap.2 ?_
    change rationalPointComponent w a0 ∈ J w
    by_cases h0 : w = w₀
    · rw [h0]; exact hJ0
    by_cases h1 : w = cP w₀
    · rw [h1, hy.top]
      exact UnipotentEntryCongruence.integralGL_unip _ _ u0 hr hu0 (hu0b _ 1 zero_le_one hintc)
    rw [hy.level_eq_congruence w hw h0 h1]
    have hq0 : 0 ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w := pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) _
    refine UnipotentEntryCongruence.mem_principalCongruence_of_sq_eq_zero w _ u0 hr hu0 (m w) (hu0b _ _ hq0 fun i j => ?_)
    have Lg : rationalPointComponent w g.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) (m w) := hy.level_eq_congruence w hw h0 h1 ▸ memJ g w hw
    have Lh : rationalPointComponent w h.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) (m w) := hy.level_eq_congruence w hw h0 h1 ▸ memJ h w hw
    have hd := BlockEntryBound.delta_bd w (m w) g.1 h.1 a a' b b' hg hh Lg Lh i j
    have hpk := residueCard_inv_pow_le_norm_pow w p k (m w) hp (fun hwp => hy.deep w hwp)
    have hP : 0 < ‖(p : Fv F w)‖ ^ k := pow_pos (norm_pos_iff.2 (by
      rw [show ((p : Fv F w)) = toV w (p : F) from (map_natCast _ _).symm]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.ne_zero))) k
    exact (ent_z w p k n Δ i j).trans (real_bd hq0 hP hpk hd)
  have hpq : prq ⟨a0, hsg⟩ = 1 := by
    ext i j
    rw [hy.isSiegelProjection_rational, hm0]
    simp [Matrix.one_apply]
  let γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) := ⟨a0, hcong, hsg⟩
  show ∃ a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F), a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq ∧ UnipotentBlockInjective.blk a = z ∧
    ∀ v ∉ S, ∀ i j, v.valuation F (z i j) ≤ 1
  refine ⟨γ, hpq, ?_, fun v hv i j => ?_⟩
  · show (UnitaryLift.mat a0).toBlocks₁₂ = z
    rw [hm0, toBlocks_fromBlocks₁₂]
  · have hvp : (p : 𝓞 F) ∉ v.asIdeal := fun hh' => hv (hy.ovp hh')
    have h2 := hint v hvp (i, j)
    rw [← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) n, ← map_mul] at h2
    apply val_le
    rw [hzdef, Matrix.smul_apply, nsmul_eq_mul]
    exact h2
end UnipotentCoordinateAdditive
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem lAdd_holds : SkewLatticeStatements.UnipotentLatticeAdditivity := UnipotentCoordinateAdditive.lAdd
end WeightedShifting
end
section
namespace WeightedShifting
theorem unipotentLatticeAdditiveMap_holds : UnipotentLatticeStatement.UnipotentLatticeAdditiveMap :=
  UnipotentLatticeAssembly.assemble (UnipotentLatticeDatumProof.unipotentLatticeExists_of_basis lBas_holds (SkewLatticeIntegrality.lInt (SkewLatticeUnipotent.lUni localUnipotentFactor_holds)) lAdd_holds)
end WeightedShifting
end
