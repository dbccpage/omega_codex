import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.CharacterTwist
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.KernelMapStatements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.MonomialMatrices
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa siegel)
open NormFunctor (GQ LvJ)
open Classicality (AuxiliaryLocalData GlobalLevelData UnitaryGlobalData hU)
open IntegralDuality.UnitaryBlockComponents (Nup)
open scoped Classical

noncomputable section
namespace IntegralDuality
def UnipotentInSiegelParabolic : Prop := ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (l q : ℕ) [Fact l.Prime] (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U)
  (S : Finset (Pl L)) (Jt : AutomorphicCohomology.LocalLevelFamily L) (𝒬t : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)) (twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ)
  (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r), WeightedShifting.IsSiegelProjection prA → UnitaryGlobalData 𝒬t twistedPlaceIndex →
  ∀ n (i : Fin q) (u : GL (Fin (2 * Rank.r)) (TameTaylorWilesSystems.Fv (Λ.w n i))), u ∈ Nup Valued.v Rank.r →
    ∃ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), prA x = 1 ∧ x.1 = ((𝒬t.D n).j (Pi.mulSingle i u : GQ (Λ.w n) (2 * Rank.r))).1
end IntegralDuality
end
end
section
open Matrix
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace BlockIndexUnipotentInverse
variable [Rank]

theorem blockIndex_inl (b : Fin Rank.r) : IwahoriModel.VH.ix4 (.inl b) = UnitaryBlockComponents.eB Rank.r (.inl b) := by
  refine Fin.ext ?_
  simp [IwahoriModel.VH.ix4, UnitaryBlockComponents.eB, finSumFinEquiv_apply_left]

theorem blockIndex_inr (a : Fin Rank.r) : IwahoriModel.VH.ix4 (.inr a) = UnitaryBlockComponents.eB Rank.r (.inr a.rev) := by
  refine Fin.ext ?_
  simp [IwahoriModel.VH.ix4, UnitaryBlockComponents.eB, finSumFinEquiv_apply_right, Fin.val_rev]

section loc
variable {F : Type} [Field F]

def IsLowerLeftZeroUpperLeftOne (N : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) F) : Prop :=
  ∀ a b : Fin Rank.r, N (IwahoriModel.VH.ix4 (.inr a)) (IwahoriModel.VH.ix4 (.inl b)) = 0 ∧
    N (IwahoriModel.VH.ix4 (.inl a)) (IwahoriModel.VH.ix4 (.inl b)) = if a = b then 1 else 0
def Qq (N : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) F) : Prop :=
  ∀ a b : Fin Rank.r, N (IwahoriModel.VH.ix4 (.inr a)) (IwahoriModel.VH.ix4 (.inl b)) = 0 ∧
    N (IwahoriModel.VH.ix4 (.inr a)) (IwahoriModel.VH.ix4 (.inr b)) = if a = b then 1 else 0

theorem isLowerLeftZeroUpperLeftOne_one : IsLowerLeftZeroUpperLeftOne (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) F) := by
  intro a b
  refine ⟨?_, ?_⟩
  · rw [one_apply_ne]; intro h; exact Sum.inr_ne_inl (IwahoriModel.VH.ix4.injective h)
  · by_cases h : a = b
    · subst h; simp
    · rw [one_apply_ne, if_neg h]; intro e; exact h (Sum.inl_injective (IwahoriModel.VH.ix4.injective e))

theorem secondBlockCondition_one : Qq (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) F) := by
  intro a b
  refine ⟨?_, ?_⟩
  · rw [one_apply_ne]; intro h; exact Sum.inr_ne_inl (IwahoriModel.VH.ix4.injective h)
  · by_cases h : a = b
    · subst h; simp
    · rw [one_apply_ne, if_neg h]; intro e; exact h (Sum.inr_injective (IwahoriModel.VH.ix4.injective e))

theorem blk_apply (M : Matrix (Fin Rank.r ⊕ Fin Rank.r) (Fin Rank.r ⊕ Fin Rank.r) F) (x y : Fin Rank.r ⊕ Fin Rank.r) :
    reindex (UnitaryBlockComponents.eB Rank.r) (UnitaryBlockComponents.eB Rank.r) M (UnitaryBlockComponents.eB Rank.r x) (UnitaryBlockComponents.eB Rank.r y) = M x y := by
  simp [reindex_apply, submatrix_apply]

theorem blockComponents_up (B : Matrix (Fin Rank.r) (Fin Rank.r) F) :
    IsLowerLeftZeroUpperLeftOne (reindex (UnitaryBlockComponents.eB Rank.r) (UnitaryBlockComponents.eB Rank.r) (fromBlocks 1 B 0 1)) := by
  intro a b
  rw [blockIndex_inr, blockIndex_inl, blockIndex_inl, blk_apply, blk_apply]
  simp [one_apply]

theorem secondBlockCondition_upperUnipotent (B : Matrix (Fin Rank.r) (Fin Rank.r) F) :
    Qq (reindex (UnitaryBlockComponents.eB Rank.r) (UnitaryBlockComponents.eB Rank.r) (fromBlocks 1 B 0 1)) := by
  intro a b
  rw [blockIndex_inr, blockIndex_inl, blockIndex_inr, blk_apply, blk_apply]
  simp [one_apply, Fin.rev_inj]

theorem inv_up (u : GL (Fin (2 * Rank.r)) F) (B : Matrix (Fin Rank.r) (Fin Rank.r) F)
    (h : u.val = reindex (UnitaryBlockComponents.eB Rank.r) (UnitaryBlockComponents.eB Rank.r) (fromBlocks 1 B 0 1)) :
    u⁻¹.val = reindex (UnitaryBlockComponents.eB Rank.r) (UnitaryBlockComponents.eB Rank.r) (fromBlocks 1 (-B) 0 1) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [h]
  have e : reindex (UnitaryBlockComponents.eB Rank.r) (UnitaryBlockComponents.eB Rank.r) (fromBlocks 1 B 0 1) *
      reindex (UnitaryBlockComponents.eB Rank.r) (UnitaryBlockComponents.eB Rank.r) (fromBlocks 1 (-B) 0 1) =
      reindex (UnitaryBlockComponents.eB Rank.r) (UnitaryBlockComponents.eB Rank.r) (fromBlocks 1 B 0 1 * fromBlocks (1 : Matrix (Fin Rank.r) (Fin Rank.r) F) (-B) 0 1) :=
    ((reindexAlgEquiv F F (UnitaryBlockComponents.eB Rank.r)).map_mul _ _).symm
  rw [e, fromBlocks_multiply]
  simp [fromBlocks_one]

theorem pq_of_rev_transpose {F' : Type} [Field F'] (c : F →+* F') (N : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) F) (hN : Qq N)
    (M : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) F') (hM : ∀ i j, M i j = c (N j.rev i.rev)) : IsLowerLeftZeroUpperLeftOne M := by
  intro a b
  simp only [hM, ← BlockSwapUnitary.ix4_swp_eq_rev]
  refine ⟨?_, ?_⟩
  · show c (N (IwahoriModel.VH.ix4 (.inr b)) (IwahoriModel.VH.ix4 (.inl a))) = 0
    rw [(hN b a).1, map_zero]
  · show c (N (IwahoriModel.VH.ix4 (.inr b)) (IwahoriModel.VH.ix4 (.inr a))) = _
    rw [(hN b a).2]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h, map_zero]
end loc

end BlockIndexUnipotentInverse
end IntegralDuality
end
end
section
open Matrix NumberField
open AdelicSymplecticBasics (Pl Fv)
open IwahoriModel (Rank)
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace SiegelParabolicMembership
variable [Rank] {L : Type} [Field L] [NumberField L] [IsCMField L]

theorem component_blockIndex_entry (w : Pl L) (g : IwahoriModel.VH.UUa L) (p p' : UnitaryLift.EvenUnitaryIndex Rank.r) :
    (IwahoriModel.VH.unitaryLocalComponent w g).val (IwahoriModel.VH.ix4 p) (IwahoriModel.VH.ix4 p') = AutomorphicRepresentationsGL.ev w (UnitaryLift.mat g p p') := by
  simp [IwahoriModel.VH.unitaryLocalComponent, IwahoriModel.VH.reindexGL₃, ArithmeticGroupCohomology.localComponentGL, UnitaryLift.mat, reindex_apply, submatrix_apply]

theorem mem_siegel (g : IwahoriModel.VH.UUa L) (h : ∀ w, BlockIndexUnipotentInverse.IsLowerLeftZeroUpperLeftOne (IwahoriModel.VH.unitaryLocalComponent w g).val) : g ∈ IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) := by
  show (UnitaryLift.mat g).toBlocks₂₁ = 0
  refine Matrix.ext fun a b => ?_
  show UnitaryLift.mat g (.inr a) (.inl b) = 0
  exact AutomorphicRepresentationsGL.ext_ev fun w => by rw [← component_blockIndex_entry, (h w a b).1, map_zero]

theorem siegelProjection_eq_one (prA : IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* ArithmeticGroupCohomology.GLa L Rank.r) (hpr : WeightedShifting.IsSiegelProjection prA) (x : IwahoriModel.VH.siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L))
    (h : ∀ w, BlockIndexUnipotentInverse.IsLowerLeftZeroUpperLeftOne (IwahoriModel.VH.unitaryLocalComponent w x.1).val) : prA x = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [hpr]
  refine AutomorphicRepresentationsGL.ext_ev fun w => ?_
  rw [← component_blockIndex_entry, (h w a b).2, Units.val_one, one_apply]
  split_ifs
  · exact (map_one _).symm
  · exact (map_zero _).symm

end SiegelParabolicMembership
end IntegralDuality
end
end
section
open NumberField
open UnitaryLift (cP)
noncomputable section
namespace IntegralDuality

theorem unipotentInSiegelParabolic_holds : UnipotentInSiegelParabolic := by
  intro _ L _ _ l q _ U Λ S Jt 𝒬t twistedPlaceIndex prA hpr hU n i u hu
  obtain ⟨B, -, hB⟩ := hu
  have hp : ∀ k, IwahoriModel.VH.unitaryLocalComponent (Λ.w n k) ((𝒬t.D n).j (Pi.mulSingle i u : NormFunctor.GQ (Λ.w n) (2 * IwahoriModel.Rank.r))).1 =
      (Pi.mulSingle i u : NormFunctor.GQ (Λ.w n) (2 * IwahoriModel.Rank.r)) k := fun k => by
    rw [← hU.proj, (𝒬t.D n).pj]
  have hP : ∀ w', BlockIndexUnipotentInverse.IsLowerLeftZeroUpperLeftOne (IwahoriModel.VH.unitaryLocalComponent w' ((𝒬t.D n).j (Pi.mulSingle i u : NormFunctor.GQ (Λ.w n) (2 * IwahoriModel.Rank.r))).1).val := by
    intro w'
    by_cases h1 : ∃ k, w' = Λ.w n k
    · obtain ⟨k, rfl⟩ := h1
      rw [hp]
      by_cases hk : k = i
      · subst hk
        rw [Pi.mulSingle_eq_same, hB]
        exact BlockIndexUnipotentInverse.blockComponents_up B
      · rw [Pi.mulSingle_eq_of_ne hk, Units.val_one]
        exact BlockIndexUnipotentInverse.isLowerLeftZeroUpperLeftOne_one
    by_cases h2 : ∃ k, w' = cP (Λ.w n k)
    · obtain ⟨k, rfl⟩ := h2
      refine BlockIndexUnipotentInverse.pq_of_rev_transpose (UnitaryLift.cL (rfl : cP (Λ.w n k) = cP (Λ.w n k))) _ ?_ _
        (fun a b => BlockSwapUnitary.cmpUU_val_eq_conj_inv_rev _ _ _ rfl a b)
      rw [map_inv, hp]
      by_cases hk : k = i
      · subst hk
        rw [Pi.mulSingle_eq_same, BlockIndexUnipotentInverse.inv_up u B hB]
        exact BlockIndexUnipotentInverse.secondBlockCondition_upperUnipotent (-B)
      · rw [Pi.mulSingle_eq_of_ne hk, inv_one, Units.val_one]
        exact BlockIndexUnipotentInverse.secondBlockCondition_one
    · push Not at h1 h2
      rw [hU.emb n _ w' fun k => ⟨h1 k, h2 k⟩, Units.val_one]
      exact BlockIndexUnipotentInverse.isLowerLeftZeroUpperLeftOne_one
  exact ⟨⟨_, SiegelParabolicMembership.mem_siegel _ hP⟩, SiegelParabolicMembership.siegelProjection_eq_one prA hpr _ hP, rfl⟩

end IntegralDuality

end
end
section

open Matrix
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup HasDiagonalPowersModMaximal StandardIwahori)
open IntegralDuality.UnitaryBlockComponents (eB blk blockDiagonalGL₂ blk_val Nup LowerBlockUnipotentMaximalIdeal)
open scoped Classical

noncomputable section
namespace IntegralDuality.IntegralBlockUnipotent
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ} {m M : ℕ}

def ri : GL (Fin m ⊕ Fin m) F →* GL (Fin (2 * m)) F := Units.map (reindexAlgEquiv F F (eB m)).toMonoidHom
theorem ri_val_eq_reindex (g : GL (Fin m ⊕ Fin m) F) : (ri g).val = reindex (eB m) (eB m) g.val := rfl
theorem ri_injective : Function.Injective (ri : GL (Fin m ⊕ Fin m) F →* GL (Fin (2 * m)) F) := fun a b h =>
  Units.ext ((reindexAlgEquiv F F (eB m)).injective (congrArg Units.val h))
theorem blk_eq (p : GL (Fin m) F × GL (Fin m) F) : blk p = ri (blockDiagonalGL₂ p) := rfl

def upperBlockUnipotent (B : Matrix (Fin m) (Fin m) F) : GL (Fin m ⊕ Fin m) F :=
  ⟨fromBlocks 1 B 0 1, fromBlocks 1 (-B) 0 1, by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
def lowerBlockUnipotent (C : Matrix (Fin m) (Fin m) F) : GL (Fin m ⊕ Fin m) F :=
  ⟨fromBlocks 1 0 C 1, fromBlocks 1 0 (-C) 1, by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩
def reindexedUpperUnipotent (B : Matrix (Fin m) (Fin m) F) : GL (Fin (2 * m)) F := ri (upperBlockUnipotent B)
def nlo (C : Matrix (Fin m) (Fin m) F) : GL (Fin (2 * m)) F := ri (lowerBlockUnipotent C)

theorem upperUnipotent_mul₂ (B B' : Matrix (Fin m) (Fin m) F) : reindexedUpperUnipotent B * reindexedUpperUnipotent B' = reindexedUpperUnipotent (B + B') := by
  rw [reindexedUpperUnipotent, reindexedUpperUnipotent, reindexedUpperUnipotent, ← map_mul]; congr 1; ext1; simp [upperBlockUnipotent, fromBlocks_multiply, add_comm]
theorem upperUnipotent_zero₂ : reindexedUpperUnipotent (0 : Matrix (Fin m) (Fin m) F) = 1 := by
  rw [reindexedUpperUnipotent, ← map_one ri]; congr 1; ext1; simp [upperBlockUnipotent, fromBlocks_one]
theorem upperUnipotent_inv₂ (B : Matrix (Fin m) (Fin m) F) : (reindexedUpperUnipotent B)⁻¹ = reindexedUpperUnipotent (-B) :=
  inv_eq_of_mul_eq_one_right (by rw [upperUnipotent_mul₂, add_neg_cancel, upperUnipotent_zero₂])
theorem lowerUnipotent_mul (C C' : Matrix (Fin m) (Fin m) F) : nlo C * nlo C' = nlo (C + C') := by
  rw [nlo, nlo, nlo, ← map_mul]; congr 1; ext1; simp [lowerBlockUnipotent, fromBlocks_multiply, add_comm]
theorem lowerUnipotent_zero₂ : nlo (0 : Matrix (Fin m) (Fin m) F) = 1 := by
  rw [nlo, ← map_one ri]; congr 1; ext1; simp [lowerBlockUnipotent, fromBlocks_one]
theorem lowerUnipotent_inv (C : Matrix (Fin m) (Fin m) F) : (nlo C)⁻¹ = nlo (-C) :=
  inv_eq_of_mul_eq_one_right (by rw [lowerUnipotent_mul, add_neg_cancel, lowerUnipotent_zero₂])

theorem blk_inv_val (p : GL (Fin m) F × GL (Fin m) F) : (blockDiagonalGL₂ p)⁻¹.val = fromBlocks p.1⁻¹.val 0 0 p.2⁻¹.val := rfl

theorem blockDiagonal_conj_upperUnipotent (a b : GL (Fin m) F) (B : Matrix (Fin m) (Fin m) F) :
    (blk (a, b))⁻¹ * reindexedUpperUnipotent B * blk (a, b) = reindexedUpperUnipotent (a⁻¹.val * B * b.val) := by
  rw [blk_eq, reindexedUpperUnipotent, reindexedUpperUnipotent, ← map_inv, ← map_mul, ← map_mul]; congr 1; ext1
  simp only [Units.val_mul, blk_inv_val, upperBlockUnipotent]
  show fromBlocks _ 0 0 _ * fromBlocks 1 B 0 1 * fromBlocks a.val 0 0 b.val = _
  simp [fromBlocks_multiply, Matrix.mul_assoc]
theorem blockDiagonal_conj_lowerUnipotent (a b : GL (Fin m) F) (C : Matrix (Fin m) (Fin m) F) :
    (blk (a, b))⁻¹ * nlo C * blk (a, b) = nlo (b⁻¹.val * C * a.val) := by
  rw [blk_eq, nlo, nlo, ← map_inv, ← map_mul, ← map_mul]; congr 1; ext1
  simp only [Units.val_mul, blk_inv_val, lowerBlockUnipotent]
  show fromBlocks _ 0 0 _ * fromBlocks 1 0 C 1 * fromBlocks a.val 0 0 b.val = _
  simp [fromBlocks_multiply, Matrix.mul_assoc]
theorem upperUnipotent_mul_blockDiagonal_val (a b : GL (Fin m) F) (B : Matrix (Fin m) (Fin m) F) :
    (reindexedUpperUnipotent B * blk (a, b)).val = reindex (eB m) (eB m) (fromBlocks a.val (B * b.val) 0 b.val) := by
  rw [blk_eq, reindexedUpperUnipotent, ← map_mul, ri_val_eq_reindex]; congr 1
  show fromBlocks 1 B 0 1 * fromBlocks a.val 0 0 b.val = _
  simp [fromBlocks_multiply]

theorem blockEquiv_inl_val (i : Fin m) : ((eB m) (Sum.inl i)).val = i.val := by simp [eB]
theorem blockEquiv_inr_val (i : Fin m) : ((eB m) (Sum.inr i)).val = m + i.val := by simp [eB]; omega
omit [Field F] in
theorem re_app {R : Type} (X : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) (x y : Fin m ⊕ Fin m) :
    reindex (eB m) (eB m) X (eB m x) (eB m y) = X x y := by simp

theorem upperUnipotent_mem_of_integral (B : Matrix (Fin m) (Fin m) F) (h : ∀ i j, v (B i j) ≤ 1) : reindexedUpperUnipotent B ∈ Nup v m := ⟨B, h, rfl⟩
theorem exists_eq_upperUnipotent {g : GL (Fin (2 * m)) F} (h : g ∈ Nup v m) : ∃ B, (∀ i j, v (B i j) ≤ 1) ∧ g = reindexedUpperUnipotent B := by
  obtain ⟨B, hB, e⟩ := h; exact ⟨B, hB, Units.ext e⟩
theorem exists_eq_lowerUnipotent {g : GL (Fin (2 * m)) F} (h : g ∈ LowerBlockUnipotentMaximalIdeal v m) : ∃ C, (∀ i j, v (C i j) < 1) ∧ g = nlo C := by
  obtain ⟨C, hC, e⟩ := h; exact ⟨C, hC, Units.ext e⟩
theorem lowerUnipotent_mem_of_valuation_lt_one (C : Matrix (Fin m) (Fin m) F) (h : ∀ i j, v (C i j) < 1) : nlo C ∈ LowerBlockUnipotentMaximalIdeal v m := ⟨C, h, rfl⟩

theorem tri_mem {a b : GL (Fin m) F} {B : Matrix (Fin m) (Fin m) F} (h : reindexedUpperUnipotent B * blk (a, b) ∈ IwahoriPowerDiagonalSubgroup v (2 * m) M) :
    a ∈ IwahoriPowerDiagonalSubgroup v m M ∧ b ∈ IwahoriPowerDiagonalSubgroup v m M := by
  have hv := upperUnipotent_mul_blockDiagonal_val a b B
  obtain ⟨⟨⟨h1, h2⟩, hd⟩, hm⟩ := h
  have e : ∀ x y, (reindexedUpperUnipotent B * blk (a, b)).val (eB m x) (eB m y) = fromBlocks a.val (B * b.val) 0 b.val x y := fun x y => by
    rw [hv, re_app]
  have hdet : (reindexedUpperUnipotent B * blk (a, b)).val.det = a.val.det * b.val.det := by
    rw [hv, det_reindex_self, det_fromBlocks_zero₂₁]
  have la : ∀ i j, v (a.val i j) ≤ 1 := fun i j => by simpa [e] using h1 (eB m (.inl i)) (eB m (.inl j))
  have lb : ∀ i j, v (b.val i j) ≤ 1 := fun i j => by simpa [e] using h1 (eB m (.inr i)) (eB m (.inr j))
  have da := TameTaylorWilesSystems.ParahoricHeckeTheory.det_le la
  have db := TameTaylorWilesSystems.ParahoricHeckeTheory.det_le lb
  rw [hdet, map_mul] at hd
  refine ⟨⟨⟨⟨la, fun i j hij => ?_⟩, TameTaylorWilesSystems.ParahoricHeckeTheory.eq_one_of_mul da db hd⟩, fun i => ?_⟩,
    ⟨⟨⟨lb, fun i j hij => ?_⟩, TameTaylorWilesSystems.ParahoricHeckeTheory.eq_one_of_mul db da (by rw [mul_comm]; exact hd)⟩, fun i => ?_⟩⟩
  · have := h2 (eB m (.inl i)) (eB m (.inl j)) (by show ((eB m) (Sum.inl j)).val < ((eB m) (Sum.inl i)).val; rw [blockEquiv_inl_val, blockEquiv_inl_val]; exact hij)
    simpa [e] using this
  · obtain ⟨y, hy, hy'⟩ := hm (eB m (.inl i)); exact ⟨y, hy, by simpa [e] using hy'⟩
  · have := h2 (eB m (.inr i)) (eB m (.inr j)) (by show ((eB m) (Sum.inr j)).val < ((eB m) (Sum.inr i)).val; rw [blockEquiv_inr_val, blockEquiv_inr_val]; have : j.val < i.val := hij; omega)
    simpa [e] using this
  · obtain ⟨y, hy, hy'⟩ := hm (eB m (.inr i)); exact ⟨y, hy, by simpa [e] using hy'⟩

theorem integral_of_upperUnipotent_mem {B : Matrix (Fin m) (Fin m) F} (h : reindexedUpperUnipotent B ∈ IwahoriPowerDiagonalSubgroup v (2 * m) M) : ∀ i j, v (B i j) ≤ 1 := fun i j => by
  have := h.1.1.1 (eB m (.inl i)) (eB m (.inr j))
  have e : (reindexedUpperUnipotent B).val (eB m (.inl i)) (eB m (.inr j)) = B i j := by rw [reindexedUpperUnipotent, ri_val_eq_reindex, re_app]; rfl
  rwa [e] at this
end IntegralDuality.IntegralBlockUnipotent
end
end
section

open Matrix
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup)
open IntegralDuality.UnitaryBlockComponents (blk Nup LowerBlockUnipotentMaximalIdeal BlkMem IwahoriBlockFactorisation UnipotentBlocksNormalised)
open IntegralDuality.IntegralBlockUnipotent
open scoped Classical

noncomputable section
namespace IntegralDuality.CosetSystemFibreSum
def IsDoubleCosetSystem {G : Type} [Group G] (J : Subgroup G) (g : G) (Z : Finset G) : Prop :=
  (∀ z ∈ Z, ∃ c ∈ J, ∃ c' ∈ J, z = c * g * c') ∧ ∀ c ∈ J, ∃! z, z ∈ Z ∧ z⁻¹ * (c * g) ∈ J

theorem isDoubleCosetSystem_eq {G : Type} [Group G] {J : Subgroup G} {g : G} {Z : Finset G} (hZ : IsDoubleCosetSystem J g Z) {p p' : G}
    (hp : p ∈ Z) (hp' : p' ∈ Z) (h : p⁻¹ * p' ∈ J) : p = p' := by
  obtain ⟨c, hc, c', hc', e⟩ := hZ.1 p hp
  have h1 : p⁻¹ * (c * g) ∈ J := by
    have : p⁻¹ * (c * g) = c'⁻¹ := by rw [e]; group
    rw [this]; exact J.inv_mem hc'
  have h2 : p'⁻¹ * (c * g) ∈ J := by
    have : p'⁻¹ * (c * g) = (p⁻¹ * p')⁻¹ * (p⁻¹ * (c * g)) := by group
    rw [this]; exact J.mul_mem (J.inv_mem h) h1
  exact (hZ.2 c hc).unique ⟨hp, h1⟩ ⟨hp', h2⟩

variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ} {m M : ℕ}

theorem blk_inv (x y : GL (Fin m) F) : (blk (x, y))⁻¹ = blk (x⁻¹, y⁻¹) := by rw [← map_inv]; rfl
theorem blk_mul (x y x' y' : GL (Fin m) F) : blk (x, y) * blk (x', y') = blk (x * x', y * y') := by
  rw [← map_mul]; rfl

theorem fac_up (hF : IwahoriBlockFactorisation) {c : GL (Fin (2 * m)) F} (hc : c ∈ IwahoriPowerDiagonalSubgroup v (2 * m) M) :
    ∃ B : Matrix (Fin m) (Fin m) F, (∀ i j, v (B i j) ≤ 1) ∧ ∃ x ∈ IwahoriPowerDiagonalSubgroup v m M, ∃ y ∈ IwahoriPowerDiagonalSubgroup v m M,
      ∃ C : Matrix (Fin m) (Fin m) F, (∀ i j, v (C i j) < 1) ∧ c = reindexedUpperUnipotent B * blk (x, y) * nlo C := by
  obtain ⟨n₁, hn₁, x, hx, y, hy, n₂, hn₂, e⟩ := hF F Γ v m M c⁻¹ ((IwahoriPowerDiagonalSubgroup v (2 * m) M).inv_mem hc)
  obtain ⟨C, hC, rfl⟩ := exists_eq_lowerUnipotent hn₁
  obtain ⟨B, hB, rfl⟩ := exists_eq_upperUnipotent hn₂
  refine ⟨-B, fun i j => by simpa using hB i j, x⁻¹, (IwahoriPowerDiagonalSubgroup v m M).inv_mem hx, y⁻¹, (IwahoriPowerDiagonalSubgroup v m M).inv_mem hy, -C,
    fun i j => by simpa using hC i j, ?_⟩
  rw [← inv_inv c, e, _root_.mul_inv_rev, _root_.mul_inv_rev, upperUnipotent_inv₂, lowerUnipotent_inv, blk_inv, mul_assoc]

variable (tA tB : GL (Fin m) F)
theorem rep (hF : IwahoriBlockFactorisation) (hN : UnipotentBlocksNormalised) (ht : ∀ C : Matrix (Fin m) (Fin m) F, (∀ i j, v (C i j) < 1) →
    ∀ i j, v ((tB⁻¹.val * C * tA.val) i j) < 1) {c : GL (Fin (2 * m)) F} (hc : c ∈ IwahoriPowerDiagonalSubgroup v (2 * m) M) :
    ∃ B : Matrix (Fin m) (Fin m) F, (∀ i j, v (B i j) ≤ 1) ∧ ∃ x ∈ IwahoriPowerDiagonalSubgroup v m M, ∃ y ∈ IwahoriPowerDiagonalSubgroup v m M,
      (reindexedUpperUnipotent B * blk (x * tA, y * tB))⁻¹ * (c * blk (tA, tB)) ∈ IwahoriPowerDiagonalSubgroup v (2 * m) M := by
  obtain ⟨B, hB, x, hx, y, hy, C, hC, rfl⟩ := fac_up hF hc
  refine ⟨B, hB, x, hx, y, hy, ?_⟩
  have e : (reindexedUpperUnipotent B * blk (x * tA, y * tB))⁻¹ * (reindexedUpperUnipotent B * blk (x, y) * nlo C * blk (tA, tB)) =
      (blk (tA, tB))⁻¹ * nlo C * blk (tA, tB) := by
    rw [← blk_mul]; group
  rw [e, blockDiagonal_conj_lowerUnipotent]
  exact (hN F Γ v m M).1 _ (lowerUnipotent_mem_of_valuation_lt_one _ (ht C hC))

def LiesOverBlockPair (v : Valuation F Γ) (M : ℕ) (z : GL (Fin (2 * m)) F) (p q : GL (Fin m) F) : Prop :=
  ∃ B : Matrix (Fin m) (Fin m) F, (∀ i j, v (B i j) ≤ 1) ∧ (reindexedUpperUnipotent B * blk (p, q))⁻¹ * z ∈ IwahoriPowerDiagonalSubgroup v (2 * m) M

variable {tA tB}
theorem exists_liesOver_blockPair (hB : BlkMem) (hF : IwahoriBlockFactorisation) (hN : UnipotentBlocksNormalised) (ht : ∀ C : Matrix (Fin m) (Fin m) F, (∀ i j, v (C i j) < 1) →
    ∀ i j, v ((tB⁻¹.val * C * tA.val) i j) < 1) {Z : Finset (GL (Fin (2 * m)) F)} {ZA ZB : Finset (GL (Fin m) F)}
    (hZ : IsDoubleCosetSystem (IwahoriPowerDiagonalSubgroup v (2 * m) M) (blk (tA, tB)) Z) (hA : IsDoubleCosetSystem (IwahoriPowerDiagonalSubgroup v m M) tA ZA) (hZB : IsDoubleCosetSystem (IwahoriPowerDiagonalSubgroup v m M) tB ZB)
    {z : GL (Fin (2 * m)) F} (hz : z ∈ Z) : ∃ p ∈ ZA, ∃ q ∈ ZB, LiesOverBlockPair v M z p q := by
  obtain ⟨c, hc, c', hc', rfl⟩ := hZ.1 z hz
  obtain ⟨B, hB', x, hx, y, hy, h⟩ := rep tA tB hF hN ht hc
  obtain ⟨p, ⟨hp, hp'⟩, -⟩ := hA.2 x hx
  obtain ⟨q, ⟨hq, hq'⟩, -⟩ := hZB.2 y hy
  refine ⟨p, hp, q, hq, B, hB', ?_⟩
  have e : (reindexedUpperUnipotent B * blk (p, q))⁻¹ * (c * blk (tA, tB) * c') =
      blk (p⁻¹ * (x * tA), q⁻¹ * (y * tB)) * ((reindexedUpperUnipotent B * blk (x * tA, y * tB))⁻¹ * (c * blk (tA, tB))) * c' := by
    rw [← blk_mul, ← blk_inv]; group
  rw [e]
  exact (IwahoriPowerDiagonalSubgroup v (2 * m) M).mul_mem ((IwahoriPowerDiagonalSubgroup v (2 * m) M).mul_mem ((hB F Γ v m M _ _).2 ⟨hp', hq'⟩) h) hc'

theorem liesOver_blockPair_unique {ZA ZB : Finset (GL (Fin m) F)} (hA : IsDoubleCosetSystem (IwahoriPowerDiagonalSubgroup v m M) tA ZA) (hZB : IsDoubleCosetSystem (IwahoriPowerDiagonalSubgroup v m M) tB ZB)
    {z : GL (Fin (2 * m)) F} {p p' q q' : GL (Fin m) F} (hp : p ∈ ZA) (hp' : p' ∈ ZA) (hq : q ∈ ZB) (hq' : q' ∈ ZB)
    (h : LiesOverBlockPair v M z p q) (h' : LiesOverBlockPair v M z p' q') : p = p' ∧ q = q' := by
  obtain ⟨B, -, h1⟩ := h
  obtain ⟨B', -, h2⟩ := h'
  have h3 := (IwahoriPowerDiagonalSubgroup v (2 * m) M).mul_mem h1 ((IwahoriPowerDiagonalSubgroup v (2 * m) M).inv_mem h2)
  have e : (reindexedUpperUnipotent B * blk (p, q))⁻¹ * z * ((reindexedUpperUnipotent B' * blk (p', q'))⁻¹ * z)⁻¹ =
      reindexedUpperUnipotent (p⁻¹.val * (-B + B') * q.val) * blk (p⁻¹ * p', q⁻¹ * q') := by
    rw [← blockDiagonal_conj_upperUnipotent, ← upperUnipotent_mul₂, ← upperUnipotent_inv₂, ← blk_mul, ← blk_inv]; group
  rw [e] at h3
  obtain ⟨ha, hb⟩ := tri_mem h3
  exact ⟨isDoubleCosetSystem_eq hA hp hp' ha, isDoubleCosetSystem_eq hZB hq hq' hb⟩

theorem apply_eq_blockDiagonal_of_liesOver {V : Type} [AddCommGroup V] {Φ : GL (Fin (2 * m)) F → V}
    (hJ : ∀ x, ∀ k ∈ IwahoriPowerDiagonalSubgroup v (2 * m) M, Φ (x * k) = Φ x) (hU : ∀ B : Matrix (Fin m) (Fin m) F, (∀ i j, v (B i j) ≤ 1) → ∀ x, Φ (reindexedUpperUnipotent B * x) = Φ x)
    {z : GL (Fin (2 * m)) F} {p q : GL (Fin m) F} (h : LiesOverBlockPair v M z p q) : Φ z = Φ (blk (p, q)) := by
  obtain ⟨B, hB, h⟩ := h
  have e : z = reindexedUpperUnipotent B * blk (p, q) * ((reindexedUpperUnipotent B * blk (p, q))⁻¹ * z) := by group
  rw [e, hJ _ _ h, hU B hB]

theorem sum_fib (hB : BlkMem) (hF : IwahoriBlockFactorisation) (hN : UnipotentBlocksNormalised) (ht : ∀ C : Matrix (Fin m) (Fin m) F, (∀ i j, v (C i j) < 1) →
    ∀ i j, v ((tB⁻¹.val * C * tA.val) i j) < 1) {Z : Finset (GL (Fin (2 * m)) F)} {ZA ZB : Finset (GL (Fin m) F)}
    (hZ : IsDoubleCosetSystem (IwahoriPowerDiagonalSubgroup v (2 * m) M) (blk (tA, tB)) Z) (hA : IsDoubleCosetSystem (IwahoriPowerDiagonalSubgroup v m M) tA ZA) (hZB : IsDoubleCosetSystem (IwahoriPowerDiagonalSubgroup v m M) tB ZB)
    {V : Type} [AddCommGroup V] {Φ : GL (Fin (2 * m)) F → V}
    (hJ : ∀ x, ∀ k ∈ IwahoriPowerDiagonalSubgroup v (2 * m) M, Φ (x * k) = Φ x) (hU : ∀ B : Matrix (Fin m) (Fin m) F, (∀ i j, v (B i j) ≤ 1) → ∀ x, Φ (reindexedUpperUnipotent B * x) = Φ x) :
    ∑ z ∈ Z, Φ z = ∑ p ∈ ZA, ∑ q ∈ ZB, (Z.filter fun z => LiesOverBlockPair v M z p q).card • Φ (blk (p, q)) := by
  have h1 : ∀ p ∈ ZA, ∀ q ∈ ZB, (Z.filter fun z => LiesOverBlockPair v M z p q).card • Φ (blk (p, q)) =
      ∑ z ∈ Z, if LiesOverBlockPair v M z p q then Φ z else 0 := fun p _ q _ => by
    rw [← Finset.sum_filter, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun z hz => (apply_eq_blockDiagonal_of_liesOver hJ hU (Finset.mem_filter.1 hz).2).symm
  rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => h1 p hp q hq]
  simp_rw [Finset.sum_comm (s := ZB) (t := Z), Finset.sum_comm (s := ZA) (t := Z)]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨p, hp, q, hq, h⟩ := exists_liesOver_blockPair hB hF hN ht hZ hA hZB hz
  rw [Finset.sum_eq_single_of_mem p hp, Finset.sum_eq_single_of_mem q hq, if_pos h]
  · intro q' hq' ne; rw [if_neg fun h' => ne (liesOver_blockPair_unique hA hZB hp hp hq' hq h' h).2]
  · intro p' hp' ne
    refine Finset.sum_eq_zero fun q' hq' => ?_
    rw [if_neg fun h' => ne (liesOver_blockPair_unique hA hZB hp' hp hq' hq h' h).1]
end IntegralDuality.CosetSystemFibreSum
end
end
section

open Matrix
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup)
open scoped Classical

noncomputable section
namespace IntegralDuality.IntegralBlockMatrix
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ} {m M : ℕ}

def HasValuationIntegralEntries (v : Valuation F Γ) (X : Matrix (Fin m) (Fin m) F) : Prop := ∀ i j, v (X i j) ≤ 1

theorem int_mul {X Y : Matrix (Fin m) (Fin m) F} (hX : HasValuationIntegralEntries v X) (hY : HasValuationIntegralEntries v Y) : HasValuationIntegralEntries v (X * Y) :=
  ((TameTaylorWilesSystems.ParahoricHeckeTheory.Rb v (fun _ : Fin m => 0)).mul_mem ⟨hX, fun _ _ h => absurd h (lt_irrefl _)⟩
    ⟨hY, fun _ _ h => absurd h (lt_irrefl _)⟩).1
theorem int_sub {X Y : Matrix (Fin m) (Fin m) F} (hX : HasValuationIntegralEntries v X) (hY : HasValuationIntegralEntries v Y) : HasValuationIntegralEntries v (X - Y) := fun i j => by
  rw [Matrix.sub_apply]; exact le_trans (Valuation.map_sub _ _ _) (max_le (hX i j) (hY i j))
theorem integralEntries_of_mem_iwahoriPower {c : GL (Fin m) F} (h : c ∈ IwahoriPowerDiagonalSubgroup v m M) : HasValuationIntegralEntries v c.val := h.1.1.1
theorem integralEntries_inv_of_mem_iwahoriPower {c : GL (Fin m) F} (h : c ∈ IwahoriPowerDiagonalSubgroup v m M) : HasValuationIntegralEntries v c⁻¹.val := ((IwahoriPowerDiagonalSubgroup v m M).inv_mem h).1.1.1

theorem int_conj {c c' : GL (Fin m) F} (hc : c ∈ IwahoriPowerDiagonalSubgroup v m M) (hc' : c' ∈ IwahoriPowerDiagonalSubgroup v m M) {X : Matrix (Fin m) (Fin m) F} :
    HasValuationIntegralEntries v (c.val * X * c'.val) ↔ HasValuationIntegralEntries v X := by
  refine ⟨fun h => ?_, fun h => int_mul (int_mul (integralEntries_of_mem_iwahoriPower hc) h) (integralEntries_of_mem_iwahoriPower hc')⟩
  have e : X = c⁻¹.val * (c.val * X * c'.val) * c'⁻¹.val := by
    simp only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  rw [e]; exact int_mul (int_mul (integralEntries_inv_of_mem_iwahoriPower hc) h) (integralEntries_inv_of_mem_iwahoriPower hc')

def du (d : Fin m → Fˣ) : GL (Fin m) F :=
  ⟨diagonal fun i => (d i : F), diagonal fun i => ((d i)⁻¹ : Fˣ), by simp [diagonal_mul_diagonal],
    by simp [diagonal_mul_diagonal]⟩
def initialSegmentUnit (π : Fˣ) (a : ℕ) (i : Fin m) : Fˣ := if i.val < a then π else 1
def dgp (π : Fˣ) (a : ℕ) : GL (Fin m) F := du (initialSegmentUnit π a)

theorem ent (π : Fˣ) (a b : ℕ) (D : Matrix (Fin m) (Fin m) F) (i j : Fin m) :
    (((dgp π a : GL (Fin m) F)⁻¹.val * D * (dgp π b : GL (Fin m) F).val : Matrix (Fin m) (Fin m) F) i j) = ((initialSegmentUnit π a i)⁻¹ : Fˣ) * D i j * (initialSegmentUnit π b j : F) := by
  simp [dgp, du, diagonal_mul, mul_diagonal]

variable {π : Fˣ} (hπ : v (π : F) < 1) (hd : ∀ x : F, v x < 1 → v x ≤ v (π : F))
include hπ hd in
theorem k1 {a b : ℕ} {D : Matrix (Fin m) (Fin m) F} (hD : HasValuationIntegralEntries v D)
    (h : ∀ i j : Fin m, i.val < a → b ≤ j.val → v (D i j) < 1) : HasValuationIntegralEntries v ((dgp π a)⁻¹.val * D * (dgp π b).val) := by
  intro i j
  have x0 : v (π : F) ≠ 0 := by simp
  rw [ent]
  by_cases ha : i.val < a <;> by_cases hb : j.val < b <;> simp only [initialSegmentUnit, ha, hb, if_true, if_false, inv_one,
    Units.val_one, Units.val_inv_eq_inv_val, map_mul, map_inv₀, one_mul, mul_one]
  · rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ x0, one_mul]; exact hD i j
  · have := hd _ (h i j ha (not_lt.1 hb))
    calc (v (π : F))⁻¹ * v (D i j) ≤ (v (π : F))⁻¹ * v (π : F) := mul_le_mul' le_rfl this
      _ = 1 := inv_mul_cancel₀ x0
  · exact mul_le_one' (hD i j) hπ.le
  · exact hD i j
include hπ in
theorem k2 {a b : ℕ} {D : Matrix (Fin m) (Fin m) F} (hD : HasValuationIntegralEntries v ((dgp π a)⁻¹.val * D * (dgp π b).val))
    (i j : Fin m) (ha : i.val < a) (hb : b ≤ j.val) : v (D i j) < 1 := by
  have x0 : v (π : F) ≠ 0 := by simp
  have h := hD i j
  rw [ent] at h
  simp only [initialSegmentUnit, ha, not_lt.2 hb, if_true, if_false, Units.val_one, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
    mul_one] at h
  have h2 : v (D i j) ≤ v (π : F) := by
    calc v (D i j) = v (π : F) * ((v (π : F))⁻¹ * v (D i j)) := by rw [← mul_assoc, mul_inv_cancel₀ x0, one_mul]
      _ ≤ v (π : F) * 1 := mul_le_mul' le_rfl h
      _ = v (π : F) := mul_one _
  exact lt_of_le_of_lt h2 hπ
end IntegralDuality.IntegralBlockMatrix
end
end
section

open Matrix
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup)
open IntegralDuality.UnitaryBlockComponents (blk BlkMem UnipotentBlocksNormalised)
open IntegralDuality.IntegralBlockUnipotent IntegralDuality.CosetSystemFibreSum IntegralDuality.IntegralBlockMatrix
open scoped Classical

noncomputable section
namespace IntegralDuality.CosetFibreCardinality
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ} {m M : ℕ}

def dmE {a b : ℕ} {ρ : Finset F} (E : Fin a × Fin (m - b) → ρ) : Matrix (Fin m) (Fin m) F := fun i j =>
  if h : i.val < a ∧ b ≤ j.val then (E (⟨i.val, h.1⟩, ⟨j.val - b, by have := j.isLt; omega⟩) : F) else 0

theorem cornerMatrix_integral {a b : ℕ} {ρ : Finset F} (hρ : ∀ y ∈ ρ, v y ≤ 1) (E : Fin a × Fin (m - b) → ρ) : HasValuationIntegralEntries v (dmE E) :=
  fun i j => by
    unfold dmE; split_ifs
    · exact hρ _ (E _).2
    · simp

theorem cornerMatrix_apply {a b : ℕ} {ρ : Finset F} (E : Fin a × Fin (m - b) → ρ) (i : Fin m) (j : Fin m) (hi : i.val < a)
    (hj : b ≤ j.val) : dmE E i j = (E (⟨i.val, hi⟩, ⟨j.val - b, by have := j.isLt; omega⟩) : F) := by
  unfold dmE; rw [dif_pos ⟨hi, hj⟩]

theorem cancel (c₁ c₂ : GL (Fin m) F) (X : Matrix (Fin m) (Fin m) F) :
    c₁⁻¹.val * (c₁.val * X * c₂⁻¹.val) * c₂.val = X := by
  simp only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]

theorem tr (hN : UnipotentBlocksNormalised) {tA tB c₁ c₁' c₂ c₂' p q : GL (Fin m) F} (h1 : c₁' ∈ IwahoriPowerDiagonalSubgroup v m M) (h2 : c₂' ∈ IwahoriPowerDiagonalSubgroup v m M)
    (hp : p = c₁ * tA * c₁') (hq : q = c₂ * tB * c₂') (X : Matrix (Fin m) (Fin m) F) :
    reindexedUpperUnipotent (p⁻¹.val * X * q.val) ∈ IwahoriPowerDiagonalSubgroup v (2 * m) M ↔ HasValuationIntegralEntries v (tA⁻¹.val * (c₁⁻¹.val * X * c₂.val) * tB.val) := by
  have e : p⁻¹.val * X * q.val = c₁'⁻¹.val * (tA⁻¹.val * (c₁⁻¹.val * X * c₂.val) * tB.val) * c₂'.val := by
    rw [hp, hq]; simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  rw [e, ← int_conj ((IwahoriPowerDiagonalSubgroup v m M).inv_mem h1) h2]
  exact ⟨fun h => integral_of_upperUnipotent_mem h, fun h => (hN F Γ v m M).2.1 _ (upperUnipotent_mem_of_integral _ h)⟩

variable {π : Fˣ} {ρ : Finset F}
theorem card_fib (hB : BlkMem) (hN : UnipotentBlocksNormalised) (hπ : v (π : F) < 1) (hd : ∀ x : F, v x < 1 → v x ≤ v (π : F))
    (hρ1 : ∀ y ∈ ρ, v y ≤ 1) (hρ2 : ∀ x : F, v x ≤ 1 → ∃ y ∈ ρ, v (x - y) < 1)
    (hρ3 : ∀ y ∈ ρ, ∀ y' ∈ ρ, v (y - y') < 1 → y = y') {a b : ℕ} (ha : a ≤ m)
    {Z : Finset (GL (Fin (2 * m)) F)} {ZA ZB : Finset (GL (Fin m) F)}
    (hZ : IsDoubleCosetSystem (IwahoriPowerDiagonalSubgroup v (2 * m) M) (blk (dgp π a, dgp π b)) Z) (hA : IsDoubleCosetSystem (IwahoriPowerDiagonalSubgroup v m M) (dgp π a) ZA)
    (hZB : IsDoubleCosetSystem (IwahoriPowerDiagonalSubgroup v m M) (dgp π b) ZB) {p q : GL (Fin m) F} (hp : p ∈ ZA) (hq : q ∈ ZB) :
    (Z.filter fun z => LiesOverBlockPair v M z p q).card = ρ.card ^ (a * (m - b)) := by
  set tA : GL (Fin m) F := dgp π a
  set tB : GL (Fin m) F := dgp π b
  set J := IwahoriPowerDiagonalSubgroup v (2 * m) M
  obtain ⟨c₁, hc₁, c₁', hc₁', hpe⟩ := hA.1 p hp
  obtain ⟨c₂, hc₂, c₂', hc₂', hqe⟩ := hZB.1 q hq
  have hT := tr (tA := tA) (tB := tB) (c₁ := c₁) (c₂ := c₂) hN hc₁' hc₂' hpe hqe
  let BE : (Fin a × Fin (m - b) → ρ) → Matrix (Fin m) (Fin m) F := fun E => c₁.val * dmE E * c₂⁻¹.val
  have hBE : ∀ E, HasValuationIntegralEntries v (BE E) := fun E => int_mul (int_mul (integralEntries_of_mem_iwahoriPower hc₁) (cornerMatrix_integral hρ1 E)) (integralEntries_inv_of_mem_iwahoriPower hc₂)
  let cE : (Fin a × Fin (m - b) → ρ) → GL (Fin (2 * m)) F := fun E => reindexedUpperUnipotent (BE E) * blk (c₁, c₂)
  have hcE : ∀ E, cE E ∈ J := fun E =>
    J.mul_mem ((hN F Γ v m M).2.1 _ (upperUnipotent_mem_of_integral _ (hBE E))) ((hB F Γ v m M _ _).2 ⟨hc₁, hc₂⟩)
  have e1 : ∀ E, reindexedUpperUnipotent (BE E) * blk (p, q) = cE E * blk (tA, tB) * blk (c₁', c₂') := fun E => by
    simp only [cE, hpe, hqe, mul_assoc, blk_mul]
  let zf : (Fin a × Fin (m - b) → ρ) → GL (Fin (2 * m)) F := fun E => Classical.choose (hZ.2 (cE E) (hcE E)).exists
  have hzf : ∀ E, zf E ∈ Z ∧ (zf E)⁻¹ * (cE E * blk (tA, tB)) ∈ J := fun E =>
    Classical.choose_spec (hZ.2 (cE E) (hcE E)).exists
  have hov' : ∀ E, (reindexedUpperUnipotent (BE E) * blk (p, q))⁻¹ * zf E ∈ J := fun E => by
    rw [e1]
    have : (cE E * blk (tA, tB) * blk (c₁', c₂'))⁻¹ * zf E =
        (blk (c₁', c₂'))⁻¹ * ((zf E)⁻¹ * (cE E * blk (tA, tB)))⁻¹ := by group
    rw [this]
    exact J.mul_mem (J.inv_mem ((hB F Γ v m M _ _).2 ⟨hc₁', hc₂'⟩)) (J.inv_mem (hzf E).2)
  have hov : ∀ E, LiesOverBlockPair v M (zf E) p q := fun E => ⟨BE E, hBE E, hov' E⟩
  have key : ∀ B B' : Matrix (Fin m) (Fin m) F, ∀ z, (reindexedUpperUnipotent B * blk (p, q))⁻¹ * z ∈ J →
      (reindexedUpperUnipotent B' * blk (p, q))⁻¹ * z ∈ J → reindexedUpperUnipotent (p⁻¹.val * (-B + B') * q.val) ∈ J := fun B B' z h h' => by
    have h3 := J.mul_mem h (J.inv_mem h')
    have e : (reindexedUpperUnipotent B * blk (p, q))⁻¹ * z * ((reindexedUpperUnipotent B' * blk (p, q))⁻¹ * z)⁻¹ = reindexedUpperUnipotent (p⁻¹.val * (-B + B') * q.val) := by
      rw [← blockDiagonal_conj_upperUnipotent, ← upperUnipotent_mul₂, ← upperUnipotent_inv₂]; group
    rwa [e] at h3
  have eD : ∀ E E', c₁⁻¹.val * (-BE E + BE E') * c₂.val = dmE E' - dmE E := fun E E' => by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, cancel, cancel]; abel
  have hcard := Finset.card_bij (s := (Finset.univ : Finset (Fin a × Fin (m - b) → ρ)))
    (t := Z.filter fun z => LiesOverBlockPair v M z p q) (fun E _ => zf E)
    (fun E _ => Finset.mem_filter.2 ⟨(hzf E).1, hov E⟩) ?inj ?sur
  · rw [← hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe]
  case inj =>
    intro E _ E' _ hEE
    have h0 := key (BE E) (BE E') (zf E) (hov' E) (by rw [hEE]; exact hov' E')
    have h1 := (hT _).1 h0
    rw [eD] at h1
    funext x
    apply Subtype.ext
    have hb2 : b + x.2.val < m := by have := x.2.isLt; omega
    have hx := k2 hπ h1 ⟨x.1.val, lt_of_lt_of_le x.1.isLt ha⟩ ⟨b + x.2.val, hb2⟩ x.1.isLt (by simp)
    rw [Matrix.sub_apply, cornerMatrix_apply E' ⟨x.1.val, lt_of_lt_of_le x.1.isLt ha⟩ ⟨b + x.2.val, hb2⟩ x.1.isLt (by simp),
      cornerMatrix_apply E ⟨x.1.val, lt_of_lt_of_le x.1.isLt ha⟩ ⟨b + x.2.val, hb2⟩ x.1.isLt (by simp)] at hx
    have key2 : ∀ y, y = x → v ((E' y : F) - E y) < 1 → (E x : F) = E' x := by
      rintro _ rfl h; exact (hρ3 _ (E' _).2 _ (E _).2 h).symm
    apply key2 _ _ hx
    exact Prod.ext (Fin.ext rfl) (Fin.ext (by simp))
  case sur =>
    intro z hz
    obtain ⟨hzZ, B, hB', hzB⟩ := Finset.mem_filter.1 hz
    have hD : HasValuationIntegralEntries v (c₁⁻¹.val * B * c₂.val) := int_mul (int_mul (integralEntries_inv_of_mem_iwahoriPower hc₁) hB') (integralEntries_of_mem_iwahoriPower hc₂)
    let R : Fin m → Fin m → F := fun i j => Classical.choose (hρ2 _ (hD i j))
    have hR : ∀ i j, R i j ∈ ρ ∧ v ((c₁⁻¹.val * B * c₂.val) i j - R i j) < 1 := fun i j =>
      Classical.choose_spec (hρ2 _ (hD i j))
    let E : Fin a × Fin (m - b) → ρ := fun x =>
      ⟨R ⟨x.1.val, lt_of_lt_of_le x.1.isLt ha⟩ ⟨b + x.2.val, by have := x.2.isLt; omega⟩, (hR _ _).1⟩
    refine ⟨E, Finset.mem_univ _, (hZ.2 (cE E) (hcE E)).unique (hzf E) ⟨hzZ, ?_⟩⟩
    have e2 : cE E * blk (tA, tB) = reindexedUpperUnipotent (BE E) * blk (p, q) * (blk (c₁', c₂'))⁻¹ := by rw [e1]; group
    have e3 : z⁻¹ * (reindexedUpperUnipotent (BE E) * blk (p, q) * (blk (c₁', c₂'))⁻¹) = ((reindexedUpperUnipotent B * blk (p, q))⁻¹ * z)⁻¹ *
        reindexedUpperUnipotent (p⁻¹.val * (-B + BE E) * q.val) * (blk (c₁', c₂'))⁻¹ := by
      rw [← blockDiagonal_conj_upperUnipotent, ← upperUnipotent_mul₂, ← upperUnipotent_inv₂]; group
    rw [e2, e3]
    refine J.mul_mem (J.mul_mem (J.inv_mem hzB) ((hT _).2 ?_)) (J.inv_mem ((hB F Γ v m M _ _).2 ⟨hc₁', hc₂'⟩))
    have e4 : c₁⁻¹.val * (-B + BE E) * c₂.val = dmE E - c₁⁻¹.val * B * c₂.val := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, cancel]; abel
    rw [e4]
    refine k1 hπ hd (int_sub (cornerMatrix_integral hρ1 E) hD) fun i j hi hj => ?_
    rw [Matrix.sub_apply, cornerMatrix_apply E i j hi hj]
    have gen : ∀ i' j' : Fin m, i' = i → j' = j → v (R i' j' - (c₁⁻¹.val * B * c₂.val) i j) < 1 := by
      rintro _ _ rfl rfl; rw [Valuation.map_sub_swap]; exact (hR _ _).2
    exact gen _ _ (Fin.ext rfl) (Fin.ext (by simp; omega))
end IntegralDuality.CosetFibreCardinality
end
end
