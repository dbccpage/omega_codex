import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.CharacterTwist
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.OrbitDecomposition

open Matrix NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent siegel)
open NormFunctor (GQ LvJ)
open Classicality (AuxiliaryLocalData GlobalLevelData IsDbl UnitaryGlobalData GeneralLinearGlobalData hU posB)
open IntegralDuality.UnitaryBlockComponents (eB blk thM)
open IntegralDuality.PlaceTransportTheta (trP thH leviEmbedding cPc)
open scoped Classical
set_option linter.unusedSectionVars false

noncomputable section
namespace IntegralDuality
namespace LeviSectionComponents
variable [Rank]

theorem ix4_inl (a : Fin Rank.r) : IwahoriModel.VH.ix4 (Sum.inl a) = posB Rank.r false a := by
  refine Fin.ext ?_; simp [IwahoriModel.VH.ix4, posB, finSumFinEquiv_apply_left]

theorem ix4_inr_rev (a : Fin Rank.r) : IwahoriModel.VH.ix4 (Sum.inr a.rev) = posB Rank.r true a := by
  refine Fin.ext ?_; simp [IwahoriModel.VH.ix4, posB, finSumFinEquiv_apply_right]; omega

theorem ix4_symm_posB_false (a : Fin Rank.r) : IwahoriModel.VH.ix4.symm (posB Rank.r false a) = Sum.inl a := by
  rw [← ix4_inl, Equiv.symm_apply_apply]

theorem ix4_symm_posB_true (a : Fin Rank.r) : IwahoriModel.VH.ix4.symm (posB Rank.r true a) = Sum.inr a.rev := by
  rw [← ix4_inr_rev, Equiv.symm_apply_apply]

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem cmpUU_val_eq_ev_mat (w : Pl E) (x : IwahoriModel.VH.UUa E) (i j : Fin (2 * Rank.r)) :
    (IwahoriModel.VH.unitaryLocalComponent w x).val i j = AutomorphicRepresentationsGL.ev w (UnitaryLift.mat x (IwahoriModel.VH.ix4.symm i) (IwahoriModel.VH.ix4.symm j)) := rfl

theorem cmpGL_val (w : Pl E) (g : ArithmeticGroupCohomology.GLa E Rank.r) (a b : Fin Rank.r) : (ArithmeticGroupCohomology.localComponentGL w g).val a b = AutomorphicRepresentationsGL.ev w (g.val a b) := rfl

end LeviSectionComponents

theorem saCmp : UnitaryBlockComponents.SaCmp := by
  intro _ L _ _ prA sA hpr hsA w g a b
  simp only [LeviSectionComponents.cmpUU_val_eq_ev_mat, LeviSectionComponents.ix4_symm_posB_false, LeviSectionComponents.ix4_symm_posB_true, LeviSectionComponents.cmpGL_val]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hpr (sA g) a b, (hsA g).1]
  · have h := congrFun (congrFun (hsA g).2 a) b.rev
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.zero_apply] at h
    rw [h, map_zero]
  · have h := congrFun (congrFun (sA g).2 a.rev) b
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply] at h
    rw [h, map_zero]

namespace LeviSectionComponents

theorem blockIndexMap_inl (m : ℕ) (a : Fin m) : eB m (Sum.inl a) = posB m false a := by
  refine Fin.ext ?_; simp [eB, posB]
theorem blockIndexMap_inr (m : ℕ) (a : Fin m) : eB m (Sum.inr a) = posB m true a := by
  refine Fin.ext ?_; simp [eB, posB]; omega

theorem pos_cases (m : ℕ) (i : Fin (2 * m)) : ∃ a, i = posB m false a ∨ i = posB m true a := by
  obtain ⟨s, rfl⟩ := (eB m).surjective i
  rcases s with a | a
  · exact ⟨a, Or.inl (blockIndexMap_inl m a)⟩
  · exact ⟨a, Or.inr (blockIndexMap_inr m a)⟩

theorem rev_t (m : ℕ) (a : Fin m) : (posB m true a).rev = posB m false a.rev := by
  refine Fin.ext ?_; simp [posB, Fin.val_rev]; omega
theorem rev_f (m : ℕ) (a : Fin m) : (posB m false a).rev = posB m true a.rev := by
  refine Fin.ext ?_; simp [posB, Fin.val_rev]; omega

section
variable {F : Type} [Field F] {m : ℕ}
theorem blk_e (x y : GL (Fin m) F) (s t : Fin m ⊕ Fin m) :
    (blk (x, y)).val (eB m s) (eB m t) = fromBlocks x.val 0 0 y.val s t := by
  rw [UnitaryBlockComponents.blk_val]; simp
theorem blk_upper_left (x y : GL (Fin m) F) (a b : Fin m) : (blk (x, y)).val (posB m false a) (posB m false b) = x.val a b := by
  rw [← blockIndexMap_inl, ← blockIndexMap_inl, blk_e]; rfl
theorem blk_upper_right (x y : GL (Fin m) F) (a b : Fin m) : (blk (x, y)).val (posB m false a) (posB m true b) = 0 := by
  rw [← blockIndexMap_inl, ← blockIndexMap_inr, blk_e]; rfl
theorem blk_lower_left (x y : GL (Fin m) F) (a b : Fin m) : (blk (x, y)).val (posB m true a) (posB m false b) = 0 := by
  rw [← blockIndexMap_inr, ← blockIndexMap_inl, blk_e]; rfl
theorem blk_tt (x y : GL (Fin m) F) (a b : Fin m) : (blk (x, y)).val (posB m true a) (posB m true b) = y.val a b := by
  rw [← blockIndexMap_inr, ← blockIndexMap_inr, blk_e]; rfl

theorem gl_ext {g g' : GL (Fin (2 * m)) F}
    (h : ∀ (s t : Bool) (a b : Fin m), g.val (posB m s a) (posB m t b) = g'.val (posB m s a) (posB m t b)) : g = g' := by
  ext i j
  obtain ⟨a, ha⟩ := pos_cases m i
  obtain ⟨b, hb⟩ := pos_cases m j
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> exact h _ _ a b
end

variable {L : Fld} [NumberField L]
theorem trP_cmpGL {u w : Pl L} (h : u = w) {m : ℕ} (g : GLa L m) : trP h m (localComponentGL u g) = localComponentGL w g := by
  subst h; rfl

variable [Rank] [IsCMField L]

theorem sa_cmp (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r) (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (hpr : WeightedShifting.IsSiegelProjection prA)
    (hsA : ∀ g, prA (sA g) = g ∧ (UnitaryLift.mat (sA g).1).toBlocks₁₂ = 0) (w u : Pl L) (h : cP u = w) (g : GLa L Rank.r) :
    unitaryLocalComponent w (sA g).1 = blk (localComponentGL w g, thH (UnitaryLift.cL h) Rank.r (localComponentGL u g)) := by
  apply gl_ext
  intro s t a b
  have S := saCmp _ prA sA hpr hsA w g
  cases s <;> cases t
  · rw [blk_upper_left, (S a b).1]
  · rw [blk_upper_right, (S a b).2.1]
  · rw [blk_lower_left, (S a b).2.2]
  · rw [blk_tt, unitaryComponentConjPlace_holds _ _ w u h, rev_t, rev_t, ← Subgroup.coe_inv, ← map_inv, (saCmp _ prA sA hpr hsA u g⁻¹ b.rev a.rev).1]
    show _ = thM _ _ a b
    simp [thM, map_inv]

end LeviSectionComponents

theorem saJ : PlaceTransportTheta.SaJ := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ prA sA hpr hsA hd hUd hGd n y
  have hc₁ : ∀ i, Λ₂.w n (Fin.castAdd q i) = Λ.w n i := fun i => (hd.fst n i).fst.symm
  have hc₂ : ∀ i, Λ₂.w n (Fin.natAdd q i) = cP (Λ.w n i) := fun i => (hd.snd n i).fst.symm
  have hy : ∀ k, y k = localComponentGL (Λ₂.w n k) ((𝒬₂.D n).j y) := fun k => by rw [← hGd.proj, (𝒬₂.D n).pj]
  have hA : ∀ i, unitaryLocalComponent (Λ.w n i) (sA ((𝒬₂.D n).j y)).1 = unitaryLocalComponent (Λ.w n i) ((𝒬t.D n).j (leviEmbedding hd n y)).1 := fun i => by
    rw [LeviSectionComponents.sa_cmp prA sA hpr hsA (Λ.w n i) (Λ₂.w n (Fin.natAdd q i)) (cPc hd n i), ← hUd.proj, (𝒬t.D n).pj]
    show _ = blk (trP (hd.fst n i).fst.symm Rank.r (y (Fin.castAdd q i)), thH (UnitaryLift.cL (cPc hd n i)) Rank.r (y (Fin.natAdd q i)))
    rw [hy (Fin.castAdd q i), hy (Fin.natAdd q i), LeviSectionComponents.trP_cmpGL]
  apply uUext
  intro w
  by_cases h1 : ∃ i, w = Λ.w n i
  · obtain ⟨i, rfl⟩ := h1; exact hA i
  by_cases h2 : ∃ i, w = cP (Λ.w n i)
  · obtain ⟨i, rfl⟩ := h2
    ext a b
    rw [unitaryComponentConjPlace_holds _ _ _ (Λ.w n i) rfl a b, unitaryComponentConjPlace_holds _ _ _ (Λ.w n i) rfl a b, map_inv, map_inv, hA i]
  simp only [not_exists] at h1 h2
  have hne : ∀ k, w ≠ Λ₂.w n k := fun k => Fin.addCases (fun i => by rw [hc₁]; exact h1 i) (fun i => by rw [hc₂]; exact h2 i) k
  have hne' : ∀ k, cP w ≠ Λ₂.w n k := fun k => Fin.addCases
    (fun i => by rw [hc₁]; intro e; exact h2 i (by rw [← e, UnitaryLift.conjPlace_conjPlace₆]))
    (fun i => by rw [hc₂]; intro e; exact h1 i (by rw [← UnitaryLift.conjPlace_conjPlace₆ w, e, UnitaryLift.conjPlace_conjPlace₆])) k
  rw [hUd.emb n _ w fun i => ⟨h1 i, h2 i⟩, LeviSectionComponents.sa_cmp prA sA hpr hsA w (cP w) (UnitaryLift.conjPlace_conjPlace₆ w), hGd.emb n y w hne,
    hGd.emb n y (cP w) hne', map_one, ← map_one blk]
  rfl
end IntegralDuality
