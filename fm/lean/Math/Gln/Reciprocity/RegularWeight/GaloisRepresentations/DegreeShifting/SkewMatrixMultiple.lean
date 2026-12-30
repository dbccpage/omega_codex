import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.TensorLatticeStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.NilpotentEntryBounds
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.AlgebraicLatticeFiltration
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriFaces.CellFiltration
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GlobalIwasawa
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
namespace NormFunctor
namespace SkewMatrixIwahoriLevel
open WeightedShifting WeightedShifting.SiegelLocalEntries WeightedShifting.LevelValuationBound WeightedShifting.PrimePowerEntryBound WeightedShifting.SiegelBlockStatements WeightedShifting.SiegelIwahoriStatements
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
theorem nilM_smul (w : Pl F) (c : F) (Y : Matrix (Fin Rank.r) (Fin Rank.r) F) :
    NilpotentMatrixAdditive.nilM w (c • Y) = toV w c • NilpotentMatrixAdditive.nilM w Y := by
  refine Matrix.ext fun x y => ?_
  obtain ⟨p, rfl⟩ := ix4.surjective x
  obtain ⟨q, rfl⟩ := ix4.surjective y
  simp only [NilpotentMatrixAdditive.nilM, Matrix.of_apply, Matrix.smul_apply, Equiv.symm_apply_apply]
  rcases p with i | i <;> rcases q with j | j
  · simp
  · show toV w ((c • Y) i j) = toV w c • toV w (Y i j)
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, smul_eq_mul]
  · simp
  · simp
theorem norm_of_val (v : Pl F) (x : F) (h : v.valuation F x ≤ 1) : ‖toV v x‖ ≤ 1 := by
  rw [← SymplecticTransfer.mem_int_iff, IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
  have e : Valued.v (toV v x) = v.valuation F x :=
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x
  rw [e]; exact h
theorem integralGL_le_congruenceSubgroup_zero (w : Pl F) (n : ℕ) : SymplecticTransfer.IntegralGLSubgroup w (Fin n) ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n 0 := by
  intro g hg
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff]
  refine ⟨hg, fun a b => ?_⟩
  rw [pow_zero, Matrix.sub_apply, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((SymplecticTransfer.mem_integralGLSubgroup.1 hg).1 a b) ?_)
  rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp
theorem unitaryLocalLevel_le (iw : Prop) (w : Pl F) : unitaryLocalLevel iw w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  unfold unitaryLocalLevel; split_ifs
  · exact (Subgroup.closure_le _).2 fun g hg => hg.1
  · exact le_rfl
theorem unipotent_component_mem_iwahori (w : Pl F) (y : UUa F) (z : Matrix (Fin Rank.r) (Fin Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (hy : UnitaryLift.mat y = 1 + fromBlocks 0 z 0 0) (hK : unitaryLocalComponent w y ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) :
    unitaryLocalComponent w y ∈ AutomorphicRepresentationsGL.Iw w (2 * Rank.r) := by
  refine Subgroup.subset_closure ⟨hK, fun a b hab => ?_⟩
  have e := UnipotentEntryCongruence.cmp_sub w y _ hy a b
  obtain ⟨p, rfl⟩ := ix4.surjective a
  obtain ⟨q, rfl⟩ := ix4.surjective b
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at e
  have hne : ix4 p ≠ ix4 q := fun h => by rw [h] at hab; exact lt_irrefl _ hab
  have h0 : AutomorphicRepresentationsGL.ev w ((fromBlocks 0 z 0 0 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) p q) = 0 := by
    rcases p with i | i <;> rcases q with j | j
    · simp
    · exfalso
      have h1 := NilpotentBlockIndices.val_blockIndex_inl i
      have h2 := NilpotentBlockIndices.rank_le_val_blockIndex_inr j
      have h3 : (ix4 (Sum.inr j)).val < (ix4 (Sum.inl i)).val := hab
      omega
    · simp
    · simp
  rw [h0, Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at e
  rw [e, norm_zero]; exact zero_lt_one
end SkewMatrixIwahoriLevel
end NormFunctor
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
namespace NormFunctor
namespace SkewMatrixPowerDivisibility
open WeightedShifting WeightedShifting.SiegelLocalEntries WeightedShifting.LevelValuationBound WeightedShifting.PrimePowerEntryBound WeightedShifting.SiegelBlockStatements WeightedShifting.SiegelIwahoriStatements NormFunctor.SkewMatrixIwahoriLevel
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
theorem mem_pow_lattice_of_norm_le {iw : Prop} {p : ℕ} [Fact p.Prime] {k : ℕ} {S : Finset (Pl F)} {w w₀ : Pl F} {m : Pl F → ℕ}
    {J : ∀ u : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F u))} {lam : J w₀ →* Multiplicative (ZMod (p ^ k))}
    {X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀))}
    {pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r} {prq : siegel F →* GLq F Rank.r}
    (hy : SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) (Δ : Matrix (Fin Rank.r) (Fin Rank.r) F) (hΔs : Δᴴ = -Δ)
    (h0 : NilpotentMatrixAdditive.nilM w₀ (((p : F) ^ k)⁻¹ • Δ) ∈ X)
    (hw : ∀ i j, ‖toV w (Δ i j)‖ ≤ ‖(p : Fv F w)‖ ^ k)
    (hkm : ∀ u ∈ S, u ≠ w₀ → u ≠ cP w₀ → u ≠ w → u ≠ cP w → ∀ i j,
      ‖toV u (Δ i j)‖ ≤ ‖(p : Fv F u)‖ ^ k * (SymplecticTransfer.qv u)⁻¹ ^ m u) :
    CoprimeMultipleMemPrimePowLattice (SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) p k Δ := by
  have hp : p.Prime := Fact.out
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
  have hpos : ∀ u : Pl F, 0 < ‖(p : Fv F u)‖ ^ k := fun u => pow_pos (norm_pos_iff.2 (by
      rw [show ((p : Fv F u)) = toV u (p : F) from (map_natCast _ _).symm]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.ne_zero))) k
  have hzb : ∀ u i j, ‖toV u (z i j)‖ ≤ (‖(p : Fv F u)‖ ^ k)⁻¹ * ‖toV u (Δ i j)‖ :=
    fun u i j => ent_z u p k n Δ i j
  refine ⟨n, hn, z, ?_, ?_⟩
  swap
  · rw [hzdef, smul_comm (p ^ k) n z0, hpz0]
  let zS : UnitaryLift.Skew Rank.r F := ⟨z, by rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose]; exact hzs⟩
  let a0 : UUq F := UnitaryLift.nH zS
  have hm0 : UnitaryLift.mat a0 = fromBlocks 1 z 0 1 := UnitaryLift.mat_siegelUnipotent₃ zS
  have hsg : a0 ∈ siegel F := by
    show (UnitaryLift.mat a0).toBlocks₂₁ = 0
    rw [hm0, toBlocks_fromBlocks₂₁]
  have hw0S : w₀ ∈ S := hy.ovp hy.wzero
  have hf := hy.isCuspidalType₂
  have hE : NilpotentMatrixAdditive.nilM w₀ z ∈ X := by
    rw [hzdef, NilpotentMatrixAdditive.E_nsmul, ← Nat.cast_smul_eq_nsmul (Fv F w₀)]
    exact hf.smul _ (SiegelUnipotentShape.nat_norm_le w₀ n) _ h0
  have hJ0 : rationalPointComponent w₀ a0 ∈ J w₀ := ((hf.rad _).2 (by rw [NilpotentMatrixAdditive.component_unipotentEmbedding_val, add_sub_cancel_left]; exact hE)).1
  have hint0 : ∀ i j, ‖toV w₀ (z i j)‖ ≤ 1 := fun i j => by
    have := (EntryBoundProducts.norm_entry_le_of_mem_principalCongruence w₀ a0 (m w₀) (hf.le hJ0) (.inl i) (.inr j)).2
    rwa [hm0, fromBlocks_apply₁₂] at this
  have hstar : ∀ v : Pl F, (∀ i j, ‖toV v (z i j)‖ ≤ 1) → ∀ i j, ‖toV (cP v) (z i j)‖ ≤ 1 := fun v hv i j => by
    have e : z i j = -star (z j i) := by
      have := congrFun (congrFun hzs i) j
      rw [conjTranspose_apply, Matrix.neg_apply] at this
      rw [this, neg_neg]
    rw [e, map_neg, norm_neg]
    have h1 := ConjugateApproximation.star_le (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (z j i)) (cP v) 0
      (by rw [ConjugateApproximation.conjPlace_conjPlace₅, pow_zero]; exact hv j i)
    rw [pow_zero, ← ArithmeticGroupCohomology.alg_star F (z j i)] at h1
    exact h1
  have hintc := hstar w₀ hint0
  have hwS : w ∈ S := hy.ovp hy.wover
  have hintw : ∀ i j, ‖toV w (z i j)‖ ≤ 1 := fun i j =>
    (hzb w i j).trans (by rw [inv_mul_le_iff₀ (hpos w), mul_one]; exact hw i j)
  have hintwc := hstar w hintw
  let u0 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := fromBlocks 0 (z.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) 0 0
  have hr : UnitaryLift.mat (rationalToAdelicUnitary₂ F a0) = 1 + u0 := by
    show (UnitaryLift.mat a0).map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = _
    rw [hm0]
    ext (i | i) (j | j) <;> simp [u0, Matrix.one_apply, apply_ite (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))]
  have hu0 : u0 * u0 = 0 := by simp [u0, fromBlocks_multiply]
  have hu0b : ∀ (v : Pl F) (e : ℝ), 0 ≤ e → (∀ i j, ‖toV v (z i j)‖ ≤ e) → ∀ i j, ‖AutomorphicRepresentationsGL.ev v (u0 i j)‖ ≤ e := by
    intro v e he hb i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [u0, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, map_zero, norm_zero, Matrix.map_apply]
    · exact he
    · exact hb i j
    · exact he
    · exact he
  have hcong : a0 ∈ unitaryCongruenceSubgroup S J := by
    refine Subgroup.mem_iInf.2 fun v => Subgroup.mem_iInf.2 fun hv => Subgroup.mem_comap.2 ?_
    change rationalPointComponent v a0 ∈ J v
    by_cases h0' : v = w₀
    · rw [h0']; exact hJ0
    by_cases h1 : v = cP w₀
    · rw [h1, hy.top]
      exact UnipotentEntryCongruence.integralGL_unip _ _ u0 hr hu0 (hu0b _ 1 zero_le_one hintc)
    by_cases h2 : v = w
    · have hK := UnipotentEntryCongruence.integralGL_unip w _ u0 hr hu0 (hu0b _ 1 zero_le_one hintw)
      rw [h2, hy.jw]; unfold unitaryLocalLevel; split_ifs
      · exact unipotent_component_mem_iwahori w _ _ hr hK
      · exact hK
    by_cases h3 : v = cP w
    · rw [h3, hy.level_conjPlace_eq_integral]
      exact UnipotentEntryCongruence.integralGL_unip _ _ u0 hr hu0 (hu0b _ 1 zero_le_one hintwc)
    rw [hy.level_eq_congruence v hv h0' h1 h2 h3]
    have hq0 : 0 ≤ (SymplecticTransfer.qv v)⁻¹ ^ m v := pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ v).le) _
    refine UnipotentEntryCongruence.mem_principalCongruence_of_sq_eq_zero v _ u0 hr hu0 (m v) (hu0b _ _ hq0 fun i j => ?_)
    refine (hzb v i j).trans ?_
    rw [inv_mul_le_iff₀ (hpos v)]
    exact hkm v hv h0' h1 h2 h3 i j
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
end SkewMatrixPowerDivisibility
end NormFunctor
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
namespace NormFunctor
namespace TrivialActionVanishing
open WeightedShifting WeightedShifting.SiegelLocalEntries WeightedShifting.LevelValuationBound WeightedShifting.PrimePowerEntryBound WeightedShifting.SiegelBlockStatements WeightedShifting.SiegelIwahoriStatements NormFunctor.SkewMatrixIwahoriLevel
theorem one_sub_le [Rank] {F : Fld} [NumberField F] [IsCMField F] (v : Pl F) (e : F) (h : ‖toV v e‖ ≤ 1) :
    ‖toV v (1 - e)‖ ≤ 1 := by
  rw [map_sub, map_one, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) (by rw [norm_neg]; exact h))
theorem trivW : LeviActsTriviallyModPrimePow := by
  intro _ iw F _ _ p _ k S w w₀ m J lam X pr prq hy hm e he γ Y hY
  have hp : p.Prime := Fact.out
  obtain ⟨hint, hst, hew, jumpPattern_of_ne⟩ := he
  have hnorm : ∀ v, ‖toV v e‖ ≤ 1 := fun v => norm_of_val v e (hint v)
  obtain ⟨g, hgK, rfl, -⟩ := hY
  obtain ⟨a, b, hg⟩ := UnipotentBlockDefect.decomp g
  obtain ⟨a', b', hh⟩ := UnipotentBlockDefect.decomp γ⁻¹
  have hb : UnipotentBlockInjective.blk g = b.1 := by rw [← UnipotentBlockInjective.uB_eq_blk_of_mem_ker hy.isSiegelProjection_rational g hgK]; exact UnipotentBlockDefect.unipotentBlock_eq_of_levi_mul g a b hg
  have hA : aB γ = (a'⁻¹).val := by
    rw [BlockEntryBound.inv_levi_eq_toBlocks11 _ a' b' hh, Subgroup.coe_inv, inv_inv]; rfl
  have hD : aB γ * UnipotentBlockInjective.blk g * (aB γ)ᴴ - UnipotentBlockInjective.blk g = (UnitaryLift.skC (a'⁻¹).val b).1 - b.1 := by
    rw [hA, hb, UnitaryLift.skewCongruence_val]
  rw [hD]
  set D := (UnitaryLift.skC (a'⁻¹).val b).1 - b.1 with hDdef
  have hDs : Dᴴ = -D := by
    rw [hDdef, conjTranspose_sub, UnitaryLift.skew_star, UnitaryLift.skew_star, neg_sub_neg, neg_sub]
  have hc0 : (p : F) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  have hf := hy.isCuspidalType₂
  have hw0S : w₀ ∈ S := hy.ovp hy.wzero
  have hwS : w ∈ S := hy.ovp hy.wover
  apply SkewMatrixPowerDivisibility.mem_pow_lattice_of_norm_le hy
  · rw [conjTranspose_smul, hDs, smul_neg, star_sub, star_one, hst]
  · have hz' := CuspidalTypeLatticeParts.w0_mem hp.ne_zero hf g.1 (γ⁻¹).1 (Subgroup.mem_inf.1 g.2).2 (Subgroup.mem_inf.1 (γ⁻¹).2).2
      (memJ g w₀ hw0S) (memJ γ⁻¹ w₀ hw0S) a a' b b' hg hh (((p : F) ^ k)⁻¹ • D)
      (by rw [← Nat.cast_smul_eq_nsmul F, smul_smul, Nat.cast_pow, mul_inv_cancel₀ hc0, one_smul])
    rw [smul_comm, nilM_smul]
    exact hf.smul _ (one_sub_le w₀ e (hnorm w₀)) _ hz'
  · intro i j
    have Lg : rationalPointComponent w g.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) 0 :=
      integralGL_le_congruenceSubgroup_zero _ _ (unitaryLocalLevel_le iw w (by rw [← hy.jw]; exact memJ g w hwS))
    have Lh : rationalPointComponent w (γ⁻¹).1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) 0 :=
      integralGL_le_congruenceSubgroup_zero _ _ (unitaryLocalLevel_le iw w (by rw [← hy.jw]; exact memJ γ⁻¹ w hwS))
    have hd := BlockEntryBound.delta_bd w 0 g.1 (γ⁻¹).1 a a' b b' hg hh Lg Lh i j
    rw [pow_zero, mul_one] at hd
    have h1 : ‖toV w (1 - e)‖ ≤ ‖(p : Fv F w)‖ ^ k := by rw [map_sub, map_one, norm_sub_rev]; exact hew
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, norm_mul]
    calc ‖toV w (1 - e)‖ * ‖toV w (D i j)‖ ≤ ‖(p : Fv F w)‖ ^ k * 1 :=
          mul_le_mul h1 hd (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
      _ = _ := mul_one _
  · intro u hu h0 h1 h2 h3 i j
    have Lg : rationalPointComponent u g.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u (2 * Rank.r) (m u) := by
      rw [← hy.level_eq_congruence u hu h0 h1 h2 h3]; exact memJ g u hu
    have Lh : rationalPointComponent u (γ⁻¹).1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u (2 * Rank.r) (m u) := by
      rw [← hy.level_eq_congruence u hu h0 h1 h2 h3]; exact memJ γ⁻¹ u hu
    have hd := BlockEntryBound.delta_bd u (m u) g.1 (γ⁻¹).1 a a' b b' hg hh Lg Lh i j
    have hpk := residueCard_inv_pow_le_norm_pow u p k (m u) hp (fun hup => hy.deep u hup h2 h3)
    have hq0 : 0 ≤ (SymplecticTransfer.qv u)⁻¹ ^ m u := pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ u).le) _
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, norm_mul]
    calc ‖toV u (1 - e)‖ * ‖toV u (D i j)‖ ≤ 1 * ((SymplecticTransfer.qv u)⁻¹ ^ m u * (SymplecticTransfer.qv u)⁻¹ ^ m u) :=
          mul_le_mul (one_sub_le u e (hnorm u)) hd (norm_nonneg _) zero_le_one
      _ ≤ ‖(p : Fv F u)‖ ^ k * (SymplecticTransfer.qv u)⁻¹ ^ m u := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right hpk hq0
theorem vanW : KernelLocalPartVanishesModPrimePow := by
  intro _ iw F _ _ p _ k S w w₀ m J lam X pr prq hy e he a ha hKw
  have hp : p.Prime := Fact.out
  obtain ⟨hint, hst, hew, jumpPattern_of_ne⟩ := he
  have hnorm : ∀ v, ‖toV v e‖ ≤ 1 := fun v => norm_of_val v e (hint v)
  obtain ⟨a₀, b, hg⟩ := UnipotentBlockDefect.decomp a
  have hb : UnipotentBlockInjective.blk a = b.1 := by rw [← UnipotentBlockInjective.uB_eq_blk_of_mem_ker hy.isSiegelProjection_rational a ha]; exact UnipotentBlockDefect.unipotentBlock_eq_of_levi_mul a a₀ b hg
  have hbk : ∀ (u : Pl F) (M : ℕ), rationalPointComponent u a.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u (2 * Rank.r) M → ∀ i j,
      ‖toV u (b.1 i j)‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ M := fun u M hM i j => by
    rw [← hb]; exact (BlockEntryBound.blk_bd u a.1 M hM).2.1 i j
  rw [hb]
  have hf := hy.isCuspidalType₂
  have hw0S : w₀ ∈ S := hy.ovp hy.wzero
  have hpos : ∀ u : Pl F, 0 < ‖(p : Fv F u)‖ ^ k := fun u => pow_pos (norm_pos_iff.2 (by
      rw [show ((p : Fv F u)) = toV u (p : F) from (map_natCast _ _).symm]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.ne_zero))) k
  have hep : ∀ u : Pl F, u ≠ w → u ≠ cP w → ‖toV u e‖ ≤ ‖(p : Fv F u)‖ ^ k := fun u h1 h2 => by
    by_cases hup : u ∈ UnitaryTraceFormula.ovP F p
    · exact jumpPattern_of_ne u hup h1 h2
    · rw [LocalNormOfPrime.norm_p_one u p hup, one_pow]; exact hnorm u
  apply SkewMatrixPowerDivisibility.mem_pow_lattice_of_norm_le hy
  · rw [conjTranspose_smul, UnitaryLift.skew_star, smul_neg, hst]
  · have hnb := (CuspidalTypeLatticeParts.parts hf a.1 (Subgroup.mem_inf.1 a.2).2 a₀ b hg (memJ a w₀ hw0S)).2
    have hx : NilpotentMatrixAdditive.nilM w₀ b.1 ∈ X := by
      have := (hf.rad _).1 ⟨hnb, SiegelLocalEntries.siegelUnipotent_unipotentEmbedding w₀ b⟩
      rwa [NilpotentMatrixAdditive.component_unipotentEmbedding_val, add_sub_cancel_left] at this
    rw [smul_smul, nilM_smul]
    refine hf.smul _ ?_ _ hx
    rw [map_mul, norm_mul, map_inv₀, norm_inv, map_pow, map_natCast, norm_pow, inv_mul_le_iff₀ (hpos w₀), mul_one]
    exact hep w₀ hy.ne1 hy.ne2
  · intro i j
    have hpk := residueCard_inv_pow_le_norm_pow w p k (k * Module.finrank ℚ F) hp (fun _ => le_rfl)
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, norm_mul]
    calc ‖toV w e‖ * ‖toV w (b.1 i j)‖ ≤ 1 * ‖(p : Fv F w)‖ ^ k :=
          mul_le_mul (hnorm w) ((hbk w _ hKw i j).trans hpk) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · intro u hu h0 h1 h2 h3 i j
    have Lg : rationalPointComponent u a.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u (2 * Rank.r) (m u) := by
      rw [← hy.level_eq_congruence u hu h0 h1 h2 h3]; exact memJ a u hu
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, norm_mul]
    exact mul_le_mul (hep u h2 h3) (hbk u _ Lg i j) (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
end TrivialActionVanishing
end NormFunctor
end
end
section
namespace WeightedShifting
theorem trivW_holds : WeightedShifting.SiegelBlockStatements.LeviActsTriviallyModPrimePow := NormFunctor.TrivialActionVanishing.trivW
theorem vanW_holds : WeightedShifting.SiegelBlockStatements.KernelLocalPartVanishesModPrimePow := NormFunctor.TrivialActionVanishing.vanW
end WeightedShifting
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
namespace NormFunctor
namespace CongruenceIwahoriSkewLattice
open Matrix WeightedShifting WeightedShifting.UpperRightBlock WeightedShifting.NilpotentBlockIndices WeightedShifting.NilpotentEntryBound WeightedShifting.ResidueCardinalityPowers WeightedShifting.SkewBlockLattice
theorem principalCongruence_le_iwahori {F : Type} [Field F] [NumberField F] (w : Pl F) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n N ≤ AutomorphicRepresentationsGL.Iw w n := by
  refine (Subgroup.closure_le _).2 fun g hg => Subgroup.subset_closure ⟨hg.1, fun a b hab => ?_⟩
  have h := hg.2 a b
  rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hab), sub_zero] at h
  have h0 : 0 ≤ (SymplecticTransfer.qv w)⁻¹ := inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le
  have h1 : (SymplecticTransfer.qv w)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)
  exact h.trans_lt ((pow_le_of_le_one h0 h1.le (by omega)).trans_lt h1)
theorem unitaryLocalLevel_le [Rank] {F : Fld} [NumberField F] [IsCMField F] (iw : Prop) (w : Pl F) :
    unitaryLocalLevel iw w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  unfold unitaryLocalLevel
  split_ifs
  · exact UnitaryCusps.IwahoriOpenLevel.iwahori_le_integralGL₁₁ w _
  · exact le_rfl
theorem congruenceSubgroup_one_le_unitaryLocalLevel [Rank] {F : Fld} [NumberField F] [IsCMField F] (iw : Prop) (w : Pl F) :
    UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) 1 ≤ unitaryLocalLevel iw w := by
  unfold unitaryLocalLevel
  split_ifs
  · exact principalCongruence_le_iwahori w _ le_rfl
  · exact WeightedShifting.UnipotentEntryCongruence.principalCongruence_le_integralGL₄ _ _ _
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
  {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {prq : siegel F →* GLq F Rank.r}
  {iw : Prop} {p k : ℕ} [Fact p.Prime] {w w₀ : Pl F} {m : Pl F → ℕ} {lam : J w₀ →* Multiplicative (ZMod (p ^ k))}
  {X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀))} {pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r}
theorem level_le_integralGL_of_siegelIwahori (hy : SiegelIwahoriStatements.SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) (u : Pl F) (hu : u ∈ S) :
    J u ≤ SymplecticTransfer.IntegralGLSubgroup u (Fin (2 * Rank.r)) := by
  by_cases h1 : u = w₀
  · subst h1; exact hy.isCuspidalType₂.le.trans (UnipotentEntryCongruence.principalCongruence_le_integralGL₄ _ _ _)
  by_cases h2 : u = cP w₀
  · subst h2; rw [hy.top]
  by_cases h3 : u = w
  · subst h3; rw [hy.jw]; exact unitaryLocalLevel_le iw u
  by_cases h4 : u = cP w
  · subst h4; rw [hy.level_conjPlace_eq_integral]
  · rw [hy.level_eq_congruence u hu h1 h2 h3 h4]; exact UnipotentEntryCongruence.principalCongruence_le_integralGL₄ _ _ _
theorem norm_unipotentBlock_le_one (hy : SiegelIwahoriStatements.SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) (a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (u : Pl F)
    (hu : u ∈ S) (i j : Fin Rank.r) : ‖toV u (UnipotentBlockInjective.blk a i j)‖ ≤ 1 := by
  have h := (SymplecticTransfer.mem_integralGLSubgroup.1 (level_le_integralGL_of_siegelIwahori hy u hu (cmp_mem a u hu))).1 (IwahoriModel.VH.ix4 (Sum.inl i)) (IwahoriModel.VH.ix4 (Sum.inr j))
  rw [← NilpotentBlockIndices.ent] at h
  exact h
theorem isIntW (hy : SiegelIwahoriStatements.SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) (B : Matrix (Fin Rank.r) (Fin Rank.r) F)
    (hB : B ∈ SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) (i j : Fin Rank.r) : IsIntegral ℤ (B i j) := by
  obtain ⟨a, ha, rfl, hi⟩ := hB
  have hv : ∀ v : Pl F, v.valuation F (UnipotentBlockInjective.blk a i j) ≤ 1 := fun v => by
    by_cases h : v ∈ S
    · exact (norm_iff v _).1 (norm_unipotentBlock_le_one hy a v h i j)
    · exact hi v h i j
  obtain ⟨y, hy'⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F _ hv
  rw [← hy']
  exact RingOfIntegers.isIntegral_coe y
theorem skew_of_mem_skewLattice (hy : SiegelIwahoriStatements.SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) (B : Matrix (Fin Rank.r) (Fin Rank.r) F)
    (hB : B ∈ SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) : Bᴴ = -B := by
  obtain ⟨a, ha, rfl, hi⟩ := hB
  exact skew_blk hy.isSiegelProjection_rational a ha
end CongruenceIwahoriSkewLattice
end NormFunctor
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
namespace NormFunctor
namespace SkewLatticeBasis
open Matrix WeightedShifting WeightedShifting.UpperRightBlock WeightedShifting.NilpotentBlockIndices WeightedShifting.NilpotentEntryBound WeightedShifting.ResidueCardinalityPowers WeightedShifting.SkewBlockLattice NormFunctor.CongruenceIwahoriSkewLattice
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
  {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {prq : siegel F →* GLq F Rank.r}
  {iw : Prop} {p k : ℕ} [Fact p.Prime] {w w₀ : Pl F} {m : Pl F → ℕ} {lam : J w₀ →* Multiplicative (ZMod (p ^ k))}
  {X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀))} {pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r}
theorem cmpUU_ratUU_elt_mem_of_norm_le (hy : SiegelIwahoriStatements.SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hεm : ∀ u ∈ S, ε ≤ (SymplecticTransfer.qv u)⁻¹ ^ m u) (hεq : ∀ u ∈ S, ε ≤ (SymplecticTransfer.qv u)⁻¹ ^ 1) {r₁ : ℕ} (hεr : ε ≤ (SymplecticTransfer.qv w₀)⁻¹ ^ r₁)
    (hd : ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₀ (2 * Rank.r) r₁, ∃ h : g ∈ J w₀, lam ⟨g, h⟩ = 1)
    (Y : Matrix (Fin Rank.r) (Fin Rank.r) F) (hYw : ∀ u ∈ S, ∀ i j, ‖toV u (Y i j)‖ ≤ ε) :
    ∀ u ∈ S, unitaryLocalComponent u (rationalToAdelicUnitary₂ F (elt Y)) ∈ J u := fun u hu => by
  have hb := bound0 u Y hε0.le (hYw u hu) (fun i j => hYw _ (hy.spl u hu).2 j i)
  by_cases h1 : u = w₀
  · subst h1
    exact (hd _ (mem_principalCongruence_of_upperRight (nl_isUR u Y) (cmp_val u Y) hε1 hb _ hεr)).1
  by_cases h2 : u = UnitaryLift.cP w₀
  · rw [h2, hy.top, ← h2]
    exact unipotent_mem_integralGL_of_norm_le (nl_isUR u Y) (cmp_val u Y) hε1 hb
  by_cases h3 : u = w
  · rw [h3, hy.jw, ← h3]
    exact congruenceSubgroup_one_le_unitaryLocalLevel iw u (mem_principalCongruence_of_upperRight (nl_isUR u Y) (cmp_val u Y) hε1 hb _ (hεq u hu))
  by_cases h4 : u = UnitaryLift.cP w
  · rw [h4, hy.level_conjPlace_eq_integral, ← h4]
    exact unipotent_mem_integralGL_of_norm_le (nl_isUR u Y) (cmp_val u Y) hε1 hb
  · rw [hy.level_eq_congruence u hu h1 h2 h3 h4]
    exact mem_principalCongruence_of_upperRight (nl_isUR u Y) (cmp_val u Y) hε1 hb _ (hεm u hu)
theorem exists_nsmul_mem_skewLattice (hy : SiegelIwahoriStatements.SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) (C : Matrix (Fin Rank.r) (Fin Rank.r) F)
    (hC : Cᴴ = -C) (hi : ∀ i j, IsIntegral ℤ (C i j)) :
    ∃ n : ℕ, 0 < n ∧ n • C ∈ SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational := by
  obtain ⟨r₁, hd⟩ := hy.isCuspidalType₂.deep
  have hw₀S : w₀ ∈ S := hy.ovp hy.wzero
  let f : Pl F → ℝ := fun u => (SymplecticTransfer.qv u)⁻¹ ^ (m u + r₁ + 1)
  obtain ⟨hε0, hεw⟩ := eps S f (fun u => residueCard_inv_pow_pos u _) (fun u => inv_qv_pow_le_one u _)
  set ε := ∏ u ∈ S, f u with hεd
  have hε1 : ε ≤ 1 := (hεw w₀ hw₀S).trans (inv_qv_pow_le_one w₀ _)
  have hεm : ∀ u ∈ S, ε ≤ (SymplecticTransfer.qv u)⁻¹ ^ m u := fun u hu => (hεw u hu).trans (residueCard_inv_pow_le u (by omega))
  have hεq : ∀ u ∈ S, ε ≤ (SymplecticTransfer.qv u)⁻¹ ^ 1 := fun u hu => (hεw u hu).trans (residueCard_inv_pow_le u (by omega))
  have hεr : ε ≤ (SymplecticTransfer.qv w₀)⁻¹ ^ r₁ := (hεw w₀ hw₀S).trans (residueCard_inv_pow_le w₀ (by omega))
  obtain ⟨M, hM, hMS⟩ := small_nat S hε0
  have hCi : ∀ (u : Pl F) i j, ‖toV u (C i j)‖ ≤ 1 := fun u i j => SymplecticTransfer.norm_toCompletion_integer_le_one (v := u) ⟨C i j, hi i j⟩
  let Y : Matrix (Fin Rank.r) (Fin Rank.r) F := (M : F) • C
  have hYw : ∀ u ∈ S, ∀ i j, ‖toV u (Y i j)‖ ≤ ε := fun u hu i j => by
    simp only [Y, Matrix.smul_apply, smul_eq_mul, map_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hCi u i j)).trans (hMS u hu)
  have hmem := cmpUU_ratUU_elt_mem_of_norm_le hy hε0 hε1 hεm hεq hεr hd Y hYw
  have hsieg : elt Y ∈ siegel F := by
    show (UnitaryLift.mat (elt Y)).toBlocks₂₁ = 0
    rw [elt, UnitaryLift.mat_siegelUnipotent₃, Matrix.toBlocks_fromBlocks₂₁]
  have hcong : elt Y ∈ unitaryCongruenceSubgroup S J :=
    Subgroup.mem_iInf.2 fun u => Subgroup.mem_iInf.2 fun hu => hmem u hu
  let a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) := ⟨elt Y, hcong, hsieg⟩
  have hker : a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq := by
    refine MonoidHom.mem_ker.2 (Units.ext (Matrix.ext fun i j => ?_))
    rw [MonoidHom.comp_apply, hy.isSiegelProjection_rational]
    show UnitaryLift.mat (elt Y) (Sum.inl i) (Sum.inl j) = (1 : Matrix (Fin Rank.r) (Fin Rank.r) F) i j
    rw [elt, UnitaryLift.mat_siegelUnipotent₃]
    simp
  have hb : UnipotentBlockInjective.blk a = (2 * M) • C := by
    rw [SkewLatticeElements.blk_elt_eq_sub_conjTranspose Y a rfl]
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
theorem lBasW : SiegelBlockStatements.LatticeHasIntegerBasis := by
  intro _ iw F _ _ p _ k S w w₀ m J lam X pr prq hy
  obtain ⟨ξ, hξ, hs⟩ := SkewLatticeRank.conj_ex F
  exact SkewHermitianLattice.lat_d hξ hs _ (SkewLatticeRank.dim_eq F) _ (skew_of_mem_skewLattice hy) (isIntW hy)
    (fun C hC hi => exists_nsmul_mem_skewLattice hy C hC hi)
end SkewLatticeBasis
end NormFunctor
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
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel ix4)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace NormFunctor
namespace CongruenceSubgroupScaling
open Matrix WeightedShifting WeightedShifting.UpperRightBlock WeightedShifting.NilpotentBlockIndices WeightedShifting.SkewBlockLattice NormFunctor.CongruenceIwahoriSkewLattice
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
def nz (u : Pl F) (Z : Matrix (Fin Rank.r) (Fin Rank.r) F) : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F u) :=
  Matrix.of fun a b => toV u ((fromBlocks 0 Z 0 0 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) (ix4.symm a) (ix4.symm b))
theorem cmp_nz (u : Pl F) (x : UUq F) (Z : Matrix (Fin Rank.r) (Fin Rank.r) F) (h : UnitaryLift.mat x = fromBlocks 1 Z 0 1) :
    (unitaryLocalComponent u (rationalToAdelicUnitary₂ F x)).val = 1 + nz u Z := by
  refine Matrix.ext fun a b => ?_
  obtain ⟨p, rfl⟩ := ix4.surjective a
  obtain ⟨q, rfl⟩ := ix4.surjective b
  rw [← ent]
  show toV u (UnitaryLift.mat x p q) = _
  rw [h, Matrix.add_apply, nz, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases p with i | i <;> rcases q with j | j <;> simp [Matrix.one_apply, apply_ite (toV u)]
theorem upperRight_nz (u : Pl F) (Z : Matrix (Fin Rank.r) (Fin Rank.r) F) : IsUpperRightBlockSupported Rank.r (nz u Z) := fun a b h => by
  obtain ⟨p, rfl⟩ := ix4.surjective a
  obtain ⟨q, rfl⟩ := ix4.surjective b
  rw [nz, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases p with i | i <;> rcases q with j | j
  · simp
  · exact absurd ⟨(val_blockIndex_inl i).trans_lt i.2, rank_le_val_blockIndex_inr j⟩ h
  · simp
  · simp
theorem nz_smul (u : Pl F) (c : F) (Z : Matrix (Fin Rank.r) (Fin Rank.r) F) : nz u (c • Z) = toV u c • nz u Z := by
  refine Matrix.ext fun a b => ?_
  obtain ⟨p, rfl⟩ := ix4.surjective a
  obtain ⟨q, rfl⟩ := ix4.surjective b
  rw [Matrix.smul_apply, nz, nz, Matrix.of_apply, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases p with i | i <;> rcases q with j | j <;> simp
theorem upperRightBlock_smul {u : Pl F} {N : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F u)} (hN : IsUpperRightBlockSupported Rank.r N) (c : Fv F u) :
    IsUpperRightBlockSupported Rank.r (c • N) := fun a b h => by rw [Matrix.smul_apply, hN a b h, smul_zero]
theorem nrm_N {u : Pl F} {g : GL (Fin (2 * Rank.r)) (Fv F u)} {N : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F u)}
    (hg : g.val = 1 + N) (a b : Fin (2 * Rank.r)) : N a b = (g.val - 1) a b := by
  rw [hg, add_sub_cancel_left]
theorem one_add_smul_mem_integralGL {u : Pl F} {g g' : GL (Fin (2 * Rank.r)) (Fv F u)} {N : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F u)}
    (hN : IsUpperRightBlockSupported Rank.r N) {c : Fv F u} (hc : ‖c‖ ≤ 1) (hg : g.val = 1 + N) (hg' : g'.val = 1 + c • N)
    (hm : g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin (2 * Rank.r))) : g' ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin (2 * Rank.r)) := by
  refine unipotent_mem_integralGL_of_norm_le (upperRightBlock_smul hN c) hg' le_rfl fun a b => ?_
  have h1 : ‖N a b‖ ≤ 1 := by
    rw [nrm_N hg, Matrix.sub_apply]
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((SymplecticTransfer.mem_integralGLSubgroup.1 hm).1 a b) ?_)
    rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_one₀ hc (norm_nonneg _) h1
theorem one_add_smul_mem_congruenceSubgroup {u : Pl F} {M : ℕ} {g g' : GL (Fin (2 * Rank.r)) (Fv F u)} {N : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F u)}
    (hN : IsUpperRightBlockSupported Rank.r N) {c : Fv F u} (hc : ‖c‖ ≤ 1) (hg : g.val = 1 + N) (hg' : g'.val = 1 + c • N)
    (hm : g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u (2 * Rank.r) M) : g' ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u (2 * Rank.r) M := by
  obtain ⟨-, hS⟩ := (SmallMatrixCongruence.mem_principalCongruence_iff_integral _ _ g).1 hm
  refine mem_principalCongruence_of_upperRight (upperRightBlock_smul hN c) hg' (ResidueCardinalityPowers.inv_qv_pow_le_one u M) (fun a b => ?_) M le_rfl
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, nrm_N hg]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hS a b)
theorem one_add_smul_mem_iwahori {u : Pl F} {g g' : GL (Fin (2 * Rank.r)) (Fv F u)} {N : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F u)}
    (hN : IsUpperRightBlockSupported Rank.r N) {c : Fv F u} (hc : ‖c‖ ≤ 1) (hg : g.val = 1 + N) (hg' : g'.val = 1 + c • N)
    (hm : g ∈ AutomorphicRepresentationsGL.Iw u (2 * Rank.r)) : g' ∈ AutomorphicRepresentationsGL.Iw u (2 * Rank.r) := by
  refine Subgroup.subset_closure ⟨one_add_smul_mem_integralGL hN hc hg hg' (UnitaryCusps.IwahoriOpenLevel.iwahori_le_integralGL₁₁ u _ hm), fun a b hab => ?_⟩
  have h0 : (c • N) a b = 0 := upperRightBlock_smul hN c a b (by
    intro h; have : b.val < a.val := hab; omega)
  rw [hg', Matrix.add_apply, h0, add_zero, Matrix.one_apply_ne (ne_of_gt hab), norm_zero]
  exact zero_lt_one
end CongruenceSubgroupScaling
end NormFunctor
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
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel ix4)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace NormFunctor
namespace SkewLatticeScalarStability
open Matrix WeightedShifting WeightedShifting.UpperRightBlock WeightedShifting.NilpotentBlockIndices WeightedShifting.SkewBlockLattice NormFunctor.CongruenceIwahoriSkewLattice NormFunctor.CongruenceSubgroupScaling
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
  {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {prq : siegel F →* GLq F Rank.r}
  {iw : Prop} {p k : ℕ} [Fact p.Prime] {w w₀ : Pl F} {m : Pl F → ℕ} {lam : J w₀ →* Multiplicative (ZMod (p ^ k))}
  {X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀))} {pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r}
theorem loc_sc (hy : SiegelIwahoriStatements.SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) (u : Pl F) (hu : u ∈ S)
    {g g' : GL (Fin (2 * Rank.r)) (Fv F u)} {N : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F u)}
    (hN : IsUpperRightBlockSupported Rank.r N) {c : Fv F u} (hc : ‖c‖ ≤ 1) (hg : g.val = 1 + N) (hg' : g'.val = 1 + c • N) (hm : g ∈ J u) :
    g' ∈ J u := by
  by_cases h1 : u = w₀
  · subst h1
    have hU : ∀ {h : GL (Fin (2 * Rank.r)) (Fv F u)} {M : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F u)},
        IsUpperRightBlockSupported Rank.r M → h.val = 1 + M → AutomorphicCohomology.SgU (n := Rank.r) h := fun {h M} hM e a b hab => by
      rw [e, Matrix.add_apply, hM a b hab, add_zero]
    have hx : g.val - 1 ∈ X := (hy.isCuspidalType₂.rad g).1 ⟨hm, hU hN hg⟩
    rw [hg, add_sub_cancel_left] at hx
    refine ((hy.isCuspidalType₂.rad g').2 ?_).1
    rw [hg', add_sub_cancel_left]
    exact hy.isCuspidalType₂.smul c hc N hx
  by_cases h2 : u = cP w₀
  · subst h2; rw [hy.top] at hm ⊢; exact one_add_smul_mem_integralGL hN hc hg hg' hm
  by_cases h3 : u = w
  · subst h3; rw [hy.jw] at hm ⊢
    revert hm; unfold unitaryLocalLevel; split_ifs
    · exact one_add_smul_mem_iwahori hN hc hg hg'
    · exact one_add_smul_mem_integralGL hN hc hg hg'
  by_cases h4 : u = cP w
  · subst h4; rw [hy.level_conjPlace_eq_integral] at hm ⊢; exact one_add_smul_mem_integralGL hN hc hg hg' hm
  · rw [hy.level_eq_congruence u hu h1 h2 h3 h4] at hm ⊢; exact one_add_smul_mem_congruenceSubgroup hN hc hg hg' hm
theorem smul_mem_lattice_of_integral (hy : SiegelIwahoriStatements.SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) (f : F) (hf : star f = f)
    (hS : ∀ u ∈ S, ‖toV u f‖ ≤ 1) (Y : Matrix (Fin Rank.r) (Fin Rank.r) F) (hY : Y ∈ SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational)
    (hoff : ∀ v ∉ S, ∀ i j, v.valuation F ((f • Y) i j) ≤ 1) : f • Y ∈ SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational := by
  obtain ⟨a, ha, rfl, hi⟩ := hY
  have hform : UnitaryLift.mat a.1 = fromBlocks 1 (UnipotentBlockInjective.blk a) 0 1 := UnipotentKernelTorsionFree.blockForm hy.isSiegelProjection_rational a ha
  have hsk : (f • UnipotentBlockInjective.blk a)ᴴ = -(f • UnipotentBlockInjective.blk a) := by
    rw [conjTranspose_smul, hf, skew_blk hy.isSiegelProjection_rational a ha, smul_neg]
  let s : UnitaryLift.Skew Rank.r F := ⟨f • UnipotentBlockInjective.blk a, by rw [skewAdjoint.mem_iff, star_eq_conjTranspose]; exact hsk⟩
  have hsieg : UnitaryLift.nH s ∈ siegel F := by
    show (UnitaryLift.mat (UnitaryLift.nH s)).toBlocks₂₁ = 0
    rw [UnitaryLift.mat_siegelUnipotent₃, Matrix.toBlocks_fromBlocks₂₁]
  have hcong : UnitaryLift.nH s ∈ unitaryCongruenceSubgroup S J := by
    refine Subgroup.mem_iInf.2 fun u => Subgroup.mem_iInf.2 fun hu => ?_
    show unitaryLocalComponent u (rationalToAdelicUnitary₂ F (UnitaryLift.nH s)) ∈ J u
    refine loc_sc hy u hu (upperRight_nz u (UnipotentBlockInjective.blk a)) (hS u hu) (cmp_nz u a.1 _ hform) ?_ (cmp_mem a u hu)
    rw [cmp_nz u _ (f • UnipotentBlockInjective.blk a) (UnitaryLift.mat_siegelUnipotent₃ s), nz_smul]
  let a' : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) := ⟨UnitaryLift.nH s, hcong, hsieg⟩
  have hker : a' ∈ SiegelDataStatements.siegelUnipotentKernel S J prq := by
    refine MonoidHom.mem_ker.2 (Units.ext (Matrix.ext fun i j => ?_))
    rw [MonoidHom.comp_apply, hy.isSiegelProjection_rational]
    show UnitaryLift.mat (UnitaryLift.nH s) (Sum.inl i) (Sum.inl j) = (1 : Matrix (Fin Rank.r) (Fin Rank.r) F) i j
    rw [UnitaryLift.mat_siegelUnipotent₃]
    simp
  refine ⟨a', hker, ?_, hoff⟩
  show (UnitaryLift.mat (UnitaryLift.nH s)).toBlocks₁₂ = _
  rw [UnitaryLift.mat_siegelUnipotent₃, Matrix.toBlocks_fromBlocks₁₂]
theorem norm_toV_natCast_le_one₂ (u : Pl F) (n : ℕ) : ‖toV u (n : F)‖ ≤ 1 := by
  have e : ((n : 𝓞 F) : F) = (n : F) := map_natCast (algebraMap (𝓞 F) F) _
  rw [← e]; exact SymplecticTransfer.norm_toCompletion_integer_le_one _
theorem gSm (hy : SiegelIwahoriStatements.SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) (f : F) (hf : star f = f)
    (hS : ∀ u ∈ S, ‖toV u f‖ ≤ 1) (Y : Matrix (Fin Rank.r) (Fin Rank.r) F)
    (hY : Y ∈ SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational) :
    ∃ n : ℕ, n.Coprime p ∧ n • (f • Y) ∈ SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational := by
  obtain ⟨n, hn, -, hv⟩ := ClearingDenominators₂.exists_coprime_mul_matrix_valuation_le_one p S hy.ovp (f • Y)
  have e : n • (f • Y) = ((n : F) * f) • Y := by
    rw [← Nat.cast_smul_eq_nsmul F, smul_smul]
  refine ⟨n, hn, e ▸ smul_mem_lattice_of_integral hy _ (by rw [star_mul', star_natCast, hf]) (fun u hu => ?_) Y hY (fun v hv' i j => ?_)⟩
  · rw [map_mul, norm_mul]; exact mul_le_one₀ (norm_toV_natCast_le_one₂ u n) (norm_nonneg _) (hS u hu)
  · have := hv v hv' i j
    rw [Matrix.smul_apply, smul_eq_mul] at this
    rwa [Matrix.smul_apply, smul_eq_mul, mul_assoc]
theorem smulW : SiegelBlockStatements.LatticeChineseRemainderStable := by
  intro _ iw F _ _ p _ k S w w₀ m J lam X pr prq hy e he Y hY
  refine smul_mem_lattice_of_integral hy e he.2.1 (fun u hu => (norm_iff u e).2 (he.1 u)) Y hY (fun v hv i j => ?_)
  obtain ⟨a, ha, rfl, hi⟩ := hY
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]
  exact mul_le_one' (he.1 v) (hi v hv i j)
end SkewLatticeScalarStability
end NormFunctor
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
namespace NormFunctor
namespace UnipotentFactorIntegrality
open Matrix WeightedShifting WeightedShifting.SiegelLeviMatrix NormFunctor.CongruenceIwahoriSkewLattice
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
  {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {prq : siegel F →* GLq F Rank.r}
  {iw : Prop} {p k : ℕ} [Fact p.Prime] {w w₀ : Pl F} {m : Pl F → ℕ} {lam : J w₀ →* Multiplicative (ZMod (p ^ k))}
  {X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀))} {pr : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F) →* GLa F Rank.r}
theorem unipotent_factor_mem_integralGL {u : Pl F} (g v : GL (Fin (2 * Rank.r)) (Fv F u)) (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin (2 * Rank.r)))
    (hU : AutomorphicCohomology.SgU (n := Rank.r) v) (hM : AutomorphicCohomology.SgM (n := Rank.r) (g * v⁻¹)) : v ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin (2 * Rank.r)) :=
  (LocalUnipotentPart.uPart g v hg hU hM zero_le_one (fun a b _ _ => (SymplecticTransfer.mem_integralGLSubgroup.1 hg).1 a b)).1
theorem unipotent_factor_mem_level (hy : SiegelIwahoriStatements.SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) (u : Pl F) (hu : u ∈ S)
    (g v : GL (Fin (2 * Rank.r)) (Fv F u)) (hg : g ∈ J u) (hP : AutomorphicCohomology.SgP (n := Rank.r) g) (hU : AutomorphicCohomology.SgU (n := Rank.r) v)
    (hM : AutomorphicCohomology.SgM (n := Rank.r) (g * v⁻¹)) : v ∈ J u := by
  by_cases h0 : u = w₀
  · subst h0; exact BlockMatrixUniqueness.caseZero hy.isCuspidalType₂ g v hg hP hU hM
  by_cases h1 : u = cP w₀
  · subst h1; rw [hy.top] at hg ⊢; exact unipotent_factor_mem_integralGL g v hg hU hM
  by_cases h2 : u = w
  · subst h2; rw [hy.jw] at hg ⊢
    revert hg; unfold unitaryLocalLevel; split_ifs
    · intro hg
      refine Subgroup.subset_closure ⟨unipotent_factor_mem_integralGL g v (UnitaryCusps.IwahoriOpenLevel.iwahori_le_integralGL₁₁ u _ hg) hU hM, fun a b hab => ?_⟩
      have hb : b.val < a.val := hab
      rw [hU a b (by omega), Matrix.one_apply_ne (ne_of_gt hab), norm_zero]
      exact zero_lt_one
    · exact fun hg => unipotent_factor_mem_integralGL g v hg hU hM
  by_cases h3 : u = cP w
  · subst h3; rw [hy.level_conjPlace_eq_integral] at hg ⊢; exact unipotent_factor_mem_integralGL g v hg hU hM
  · rw [hy.level_eq_congruence u hu h0 h1 h2 h3] at hg ⊢
    obtain ⟨hK, hS⟩ := (SmallMatrixCongruence.mem_principalCongruence_iff_integral _ _ g).1 hg
    refine (SmallMatrixCongruence.mem_principalCongruence_iff_integral _ _ v).2 (LocalUnipotentPart.uPart g v hK hU hM (SmallMatrixCongruence.qpos (w := u) 0 _) fun a b ha hb => ?_)
    have hab : a ≠ b := by rintro rfl; omega
    have := hS a b
    rwa [Matrix.sub_apply, Matrix.one_apply_ne hab, sub_zero] at this
theorem exists_mem_ker_unipotentBlock_eq (hy : SiegelIwahoriStatements.SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) (γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) :
    ∃ a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq, UnipotentBlockInjective.blk a = UnipotentLatticeDatum.uB γ := by
  have hγs : γ.1 ∈ siegel F := (Subgroup.mem_inf.1 γ.2).2
  have hγc : γ.1 ∈ unitaryCongruenceSubgroup S J := (Subgroup.mem_inf.1 γ.2).1
  have hx := skew (UnitaryLift.mat γ.1) hγs γ.1.2
  have hs : unip _ hx ∈ siegel F := by
    show (UnitaryLift.mat (unip _ hx)).toBlocks₂₁ = 0
    rw [unip_mat]; simp
  have hc : unip _ hx ∈ unitaryCongruenceSubgroup S J := by
    simp only [unitaryCongruenceSubgroup, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply] at hγc ⊢
    intro u hu
    exact unipotent_factor_mem_level hy u hu _ _ (hγc u hu) (sgP u γ.1 hγs) (sgU u _ hx) (sgM u γ.1 hγs hx)
  refine ⟨⟨unip _ hx, Subgroup.mem_inf.2 ⟨hc, hs⟩⟩, ?_, ?_⟩
  · show prq ⟨unip _ hx, hs⟩ = 1
    refine Units.ext (Matrix.ext fun i j => ?_)
    rw [hy.isSiegelProjection_rational ⟨unip _ hx, hs⟩ i j]
    show UnitaryLift.mat (unip _ hx) (.inl i) (.inl j) = _
    rw [unip_mat]; simp
  · show (UnitaryLift.mat (unip _ hx)).toBlocks₁₂ = UnipotentLatticeDatum.uB γ
    rw [unip_mat]; simp [UnipotentLatticeDatum.uB]
theorem exists_coprime_nsmul_mem_skewLattice (hy : SiegelIwahoriStatements.SiegelIwahoriHypotheses iw F p k S w w₀ m J lam X pr prq) (γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) :
    ∃ n : ℕ, n.Coprime p ∧ n • UnipotentLatticeDatum.uB γ ∈ SkewLatticeStatements.Lc (S := S) (J := J) hy.isSiegelProjection_rational := by
  obtain ⟨a, ha, hb⟩ := exists_mem_ker_unipotentBlock_eq hy γ
  obtain ⟨n, hn, -, hv⟩ := ClearingDenominators₂.exists_coprime_mul_matrix_valuation_le_one p S hy.ovp (UnipotentLatticeDatum.uB γ)
  refine ⟨n, hn, a ^ n, (SiegelDataStatements.siegelUnipotentKernel S J prq).pow_mem ha n, by rw [UnipotentBlockInjective.blk_pow hy.isSiegelProjection_rational a ha n, hb], fun v hvS i j => ?_⟩
  rw [Matrix.smul_apply, nsmul_eq_mul]
  exact hv v hvS i j
theorem one_toBlocks_upper_left : (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F).toBlocks₁₁ = 1 := by
  ext i j; simp [toBlocks₁₁, one_apply]
theorem one_toBlocks_upper_right : (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F).toBlocks₁₂ = 0 := by
  ext i j; simp [toBlocks₁₂, one_apply]
theorem aB_one : SiegelBlockStatements.aB (1 : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) = 1 := by
  unfold SiegelBlockStatements.aB; simp [UnitaryLift.mat, one_toBlocks_upper_left]
theorem uD_one_eq_zero : SiegelBlockStatements.uD (1 : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) = 0 := by
  unfold SiegelBlockStatements.uD; simp [UnitaryLift.mat, one_toBlocks_upper_right]
theorem unipotentBlock_inv_eq_neg (γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) : UnipotentLatticeDatum.uB γ⁻¹ = -SiegelBlockStatements.uD γ := by
  have h1 := UnipotentBlockConjugation.aB_mul γ γ⁻¹
  have h2 := UnipotentBlockConjugation.unipotentPart_mul γ γ⁻¹
  rw [mul_inv_cancel, aB_one] at h1
  rw [mul_inv_cancel, uD_one_eq_zero] at h2
  have hinv : (SiegelBlockStatements.aB γ⁻¹)⁻¹ = SiegelBlockStatements.aB γ := Matrix.inv_eq_left_inv h1.symm
  unfold UnipotentLatticeDatum.uB
  rw [show (UnitaryLift.mat γ⁻¹.1).toBlocks₁₁ = SiegelBlockStatements.aB γ⁻¹ from rfl, hinv]
  rw [eq_neg_iff_add_eq_zero, add_comm, h2]
  unfold SiegelBlockStatements.uD
  rw [show (UnitaryLift.mat γ⁻¹.1).toBlocks₁₁ = SiegelBlockStatements.aB γ⁻¹ from rfl, Matrix.mul_assoc, Matrix.mul_assoc,
    ← conjTranspose_mul, ← h1, conjTranspose_one, Matrix.mul_one]
theorem lIntW : SiegelBlockStatements.UnipotentCoordinatePIntegral := by
  intro _ iw F _ _ p _ k S w w₀ m J lam X pr prq hy γ
  obtain ⟨n, hn, h⟩ := exists_coprime_nsmul_mem_skewLattice hy γ⁻¹
  refine ⟨n, hn, ?_⟩
  have e : n • SiegelBlockStatements.uD γ = -(n • UnipotentLatticeDatum.uB γ⁻¹) := by rw [unipotentBlock_inv_eq_neg, smul_neg, neg_neg]
  rw [e]; exact neg_mem h
end UnipotentFactorIntegrality
end NormFunctor
end
end
section
namespace WeightedShifting
theorem lBasW_holds : SiegelBlockStatements.LatticeHasIntegerBasis := NormFunctor.SkewLatticeBasis.lBasW
theorem lIntW_holds : SiegelBlockStatements.UnipotentCoordinatePIntegral := NormFunctor.UnipotentFactorIntegrality.lIntW
theorem smulW_holds : SiegelBlockStatements.LatticeChineseRemainderStable := NormFunctor.SkewLatticeScalarStability.smulW
end WeightedShifting
end
