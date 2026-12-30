import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.CharacterTwist
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.RightTranslationCongruences
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa localComponentGL localToAdelicGL prodGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open Classicality (posB)
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace AdelicComponentLevel

theorem posB_cases {m : ℕ} (i : Fin (2 * m)) : (∃ a, i = posB m false a) ∨ ∃ a, i = posB m true a := by
  by_cases h : (i : ℕ) < m
  · exact Or.inl ⟨⟨i, h⟩, Fin.ext (by simp [posB])⟩
  · refine Or.inr ⟨⟨i - m, by omega⟩, Fin.ext ?_⟩
    simp [posB]; omega

theorem rev_posB_true {m : ℕ} (b : Fin m) : (posB m true b).rev = posB m false b.rev := by
  apply Fin.ext; simp [posB, Fin.val_rev]; omega

section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L]

theorem cmp_sA_eq (hS : UnitaryBlockComponents.SaCmp) (hC : UnitaryBlockComponents.UnitaryComponentConjPlace) (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r)
    (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (hpr : WeightedShifting.IsSiegelProjection prA)
    (hsA : ∀ g, prA (sA g) = g ∧ (UnitaryLift.mat (sA g).1).toBlocks₁₂ = 0) (w : Pl L) (g g' : GLa L Rank.r)
    (h1 : localComponentGL w g = localComponentGL w g') (h2 : localComponentGL (cP w) g = localComponentGL (cP w) g') : unitaryLocalComponent w (sA g).1 = unitaryLocalComponent w (sA g').1 := by
  have hcc : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
  refine Units.ext (Matrix.ext fun i j => ?_)
  have hinv : ∀ x : GLa L Rank.r, (sA x).1⁻¹ = (sA x⁻¹).1 := fun x => by rw [map_inv]; rfl
  rcases posB_cases i with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases posB_cases j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [(hS L prA sA hpr hsA w g a b).1, (hS L prA sA hpr hsA w g' a b).1, h1]
  · rw [(hS L prA sA hpr hsA w g a b).2.1, (hS L prA sA hpr hsA w g' a b).2.1]
  · rw [(hS L prA sA hpr hsA w g a b).2.2, (hS L prA sA hpr hsA w g' a b).2.2]
  · rw [hC L _ w (cP w) hcc, hC L _ w (cP w) hcc, hinv, hinv, rev_posB_true, rev_posB_true,
      (hS L prA sA hpr hsA (cP w) g⁻¹ b.rev a.rev).1, (hS L prA sA hpr hsA (cP w) g'⁻¹ b.rev a.rev).1, map_inv, map_inv, h2]

theorem cmp_sA_one (hS : UnitaryBlockComponents.SaCmp) (hC : UnitaryBlockComponents.UnitaryComponentConjPlace) (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r)
    (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (hpr : WeightedShifting.IsSiegelProjection prA)
    (hsA : ∀ g, prA (sA g) = g ∧ (UnitaryLift.mat (sA g).1).toBlocks₁₂ = 0) (w : Pl L) (g : GLa L Rank.r)
    (h1 : localComponentGL w g = 1) (h2 : localComponentGL (cP w) g = 1) : unitaryLocalComponent w (sA g).1 = 1 := by
  have := cmp_sA_eq hS hC prA sA hpr hsA w g 1 (by rw [h1, map_one]) (by rw [h2, map_one])
  rw [this, map_one]; exact map_one (unitaryLocalComponent w)

theorem split_of (hC : UnitaryBlockComponents.UnitaryComponentConjPlace) (hr : 0 < Rank.r) {w : Pl L} {j : GL (Fin (2 * Rank.r)) (Fv L w) →* UUa L}
    (hj : IsLocalUnitaryEmbedding w j) : cP w ≠ w := by
  intro h
  have h2 : (2 : Fv L w) ≠ 0 := two_ne_zero
  let c : (Fv L w)ˣ := Units.mk0 2 h2
  let g : GL (Fin (2 * Rank.r)) (Fv L w) := ⟨Matrix.diagonal fun _ => (c : Fv L w), Matrix.diagonal fun _ => ((c⁻¹ : (Fv L w)ˣ) : Fv L w),
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩
  let i0 : Fin (2 * Rank.r) := ⟨0, by omega⟩
  have := hC L (j g) w w h i0 i0
  rw [hj.self, ← map_inv, hj.self] at this
  have e1 : g.val i0 i0 = 2 := by simp [g, c]
  have e2 : (g⁻¹).val i0.rev i0.rev = 2⁻¹ := by
    show (Matrix.diagonal fun _ => ((c⁻¹ : (Fv L w)ˣ) : Fv L w)) i0.rev i0.rev = _
    simp [c]
  rw [e1, e2, map_inv₀, map_ofNat] at this
  have h4 : (2 : Fv L w) * 2 = 1 := by
    calc (2 : Fv L w) * 2 = 2 * 2⁻¹ := by rw [← this]
      _ = 1 := mul_inv_cancel₀ h2
  have : (3 : Fv L w) = 0 := by linear_combination h4
  exact three_ne_zero this

theorem part_ex {m : ℕ} (T : Finset (Pl L)) (u : GLa L m) :
    ∃ x : GLa L m, (∀ v ∈ T, localComponentGL v x = localComponentGL v u) ∧ ∀ v ∉ T, localComponentGL v x = 1 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun v _ => map_one _⟩
  | insert a T ha ih =>
    obtain ⟨x, hx1, hx2⟩ := ih
    refine ⟨localToAdelicGL a (localComponentGL a u) * x, fun v hv => ?_, fun v hv => ?_⟩
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [map_mul, NormFunctor.LocalComponentCommutation.cmp_loc, hx2 v ha, mul_one]
      · have hva : v ≠ a := fun e => ha (e ▸ hv)
        rw [map_mul, NormFunctor.LocalComponentCommutation.cmp_loc_ne hva, hx1 v hv, one_mul]
    · have hva : v ≠ a := fun e => hv (e ▸ Finset.mem_insert_self _ _)
      rw [map_mul, NormFunctor.LocalComponentCommutation.cmp_loc_ne hva, hx2 v (fun h => hv (Finset.mem_insert_of_mem h)), one_mul]

theorem mem_prodUnitary_iff₂ {J : ∀ w : Pl L, Subgroup (GL (Fin (2 * Rank.r)) (Fv L w))} {x : UUa L} :
    x ∈ unitaryProductLevel₂ J ↔ ∀ w, unitaryLocalComponent w x ∈ J w := by
  simp [unitaryProductLevel₂, Subgroup.mem_iInf, Subgroup.mem_comap]

theorem mem_prodGL {m : ℕ} {J : ∀ w : Pl L, Subgroup (GL (Fin m) (Fv L w))} {x : GLa L m} :
    x ∈ prodGL J ↔ ∀ w, localComponentGL w x ∈ J w := by
  simp [prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]

theorem sA_lev (hS : UnitaryBlockComponents.SaCmp) (hC : UnitaryBlockComponents.UnitaryComponentConjPlace) {l : ℕ} {S : Finset (Pl L)} {Jl : NormFunctor.LvJ L Rank.r}
    {Jt : AutomorphicCohomology.LocalLevelFamily L} (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r) (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L))
    (hpr : WeightedShifting.IsSiegelProjection prA) (hsA : ∀ g, prA (sA g) = g ∧ (UnitaryLift.mat (sA g).1).toBlocks₁₂ = 0)
    (hLev : Classicality.CompatibleLevels l S Jl Jt prA sA) (u : GLa L Rank.r) (hu : u ∈ NormFunctor.levelAwayFromPrime l Jl) :
    (sA u).1 ∈ Classicality.hU l S Jt ∧ (sA u).1 ∈ Classicality.levelFullAtPrime l Jt := by
  obtain ⟨S₀, hS₀, hshp⟩ := hLev.shp
  have hmem : ∀ v, v ∈ S₀ ↔ v ∈ UnitaryTraceFormula.ovP L l := fun v => by rw [← hS₀]; rfl
  obtain ⟨x, hx1, hx2⟩ := part_ex S₀ u
  have hu' : x⁻¹ * u ∈ prodGL Jl := by
    rw [mem_prodGL]
    intro v
    by_cases hv : v ∈ S₀
    · rw [map_mul, map_inv, hx1 v hv, inv_mul_cancel]; exact one_mem _
    · rw [map_mul, map_inv, hx2 v hv, inv_one, one_mul]
      have := (mem_prodGL.1 hu) v
      rwa [if_neg (fun h => hv ((hmem v).2 h))] at this
  have hsec := mem_prodUnitary_iff₂.1 (hLev.sec _ hu')
  have key : ∀ w, w ∉ UnitaryTraceFormula.ovP L l → unitaryLocalComponent w (sA u).1 ∈ Jt w := by
    intro w hw
    have hw0 : w ∉ S₀ := fun h => hw ((hmem w).1 h)
    have hc0 : cP w ∉ S₀ := fun h => hw0 ((hshp.cj w).1 h)
    have e := cmp_sA_eq hS hC prA sA hpr hsA w u (x⁻¹ * u)
      (by rw [map_mul, map_inv, hx2 w hw0, inv_one, one_mul])
      (by rw [map_mul, map_inv, hx2 (cP w) hc0, inv_one, one_mul])
    rw [e]; exact hsec w
  constructor
  · rw [Classicality.hU, mem_prodUnitary_iff₂]
    intro w
    by_cases h : w ∈ S ∧ w ∉ UnitaryTraceFormula.ovP L l
    · rw [if_pos h]; exact key w h.2
    · rw [if_neg h]; exact Subgroup.mem_top _
  · rw [Classicality.levelFullAtPrime, mem_prodUnitary_iff₂]
    intro w
    by_cases h : w ∈ UnitaryTraceFormula.ovP L l
    · rw [if_pos h]; exact Subgroup.mem_top _
    · rw [if_neg h]; exact key w h
end
end AdelicComponentLevel
end IntegralDuality
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa localComponentGL localToAdelicGL prodGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open Classicality (posB)
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace LevelLocalDecomposition
open AdelicComponentLevel
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U}
  {Λ₂ : Classicality.AuxiliaryLocalData L l (q + q) U} {S : Finset (Pl L)} {Jl : NormFunctor.LvJ L Rank.r} {Jt : AutomorphicCohomology.LocalLevelFamily L}
  {𝒬t : Classicality.GlobalLevelData Λ (2 * Rank.r) (Classicality.hU l S Jt)} {𝒬₂ : Classicality.GlobalLevelData Λ₂ Rank.r (GLa L Rank.r)} {twistedPlaceIndex : ∀ n, 𝒬t.I n → Pl L × ℕ}
  {ix₂ : ∀ n, 𝒬₂.I n → Pl L × ℕ × Bool}

theorem locGL_mem_level_bot (hGL : Classicality.GeneralLinearGlobalData 𝒬₂ Jl ix₂) (n : ℕ) {w : Pl L} (hJ : Jl w = SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) (hl : w ∉ UnitaryTraceFormula.ovP L l)
    (hQ : ∀ a, w ≠ Λ₂.w n a) : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r), localToAdelicGL w k ∈ (𝒬₂.D n).lev ⊥ := by
  intro k hk
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · rw [hGL.K, NormFunctor.levelAwayFromPrime, mem_prodGL]
    intro v
    by_cases hv : v = w
    · subst hv; rw [NormFunctor.LocalComponentCommutation.cmp_loc, if_neg hl, hJ]; exact hk
    · rw [NormFunctor.LocalComponentCommutation.cmp_loc_ne hv]; exact one_mem _
  · rw [Subgroup.mem_comap, Subgroup.mem_bot]
    funext i
    rw [hGL.proj]
    exact NormFunctor.LocalComponentCommutation.cmp_loc_ne (Ne.symm (hQ i)) k

theorem level_bot_eq_locGL_mul (hGL : Classicality.GeneralLinearGlobalData 𝒬₂ Jl ix₂) (n : ℕ) {w : Pl L} (hJ : Jl w = SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r)) (hl : w ∉ UnitaryTraceFormula.ovP L l)
    (hQ : ∀ a, w ≠ Λ₂.w n a) : ∀ k ∈ (𝒬₂.D n).lev ⊥, ∃ κ ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r), ∃ k' ∈ (𝒬₂.D n).lev ⊥,
      k = localToAdelicGL w κ * k' ∧ ∀ h, Commute k' (localToAdelicGL w h) := by
  intro k hk
  have hκ : localComponentGL w k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r) := by
    have h1 := (Subgroup.mem_inf.1 hk).1
    rw [hGL.K, NormFunctor.levelAwayFromPrime, mem_prodGL] at h1
    have := h1 w
    rwa [if_neg hl, hJ] at this
  have hl' := locGL_mem_level_bot hGL n hJ hl hQ _ hκ
  refine ⟨localComponentGL w k, hκ, (localToAdelicGL w (localComponentGL w k))⁻¹ * k, mul_mem (inv_mem hl') hk, by group, fun h => ?_⟩
  refine NormFunctor.LocalComponentCommutation.comm_of ?_ h
  rw [map_mul, map_inv, NormFunctor.LocalComponentCommutation.cmp_loc, inv_mul_cancel]

theorem f_inv (hS : UnitaryBlockComponents.SaCmp) (hC : UnitaryBlockComponents.UnitaryComponentConjPlace) (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r)
    (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (hpr : WeightedShifting.IsSiegelProjection prA)
    (hsA : ∀ g, prA (sA g) = g ∧ (UnitaryLift.mat (sA g).1).toBlocks₁₂ = 0) (hLev : Classicality.CompatibleLevels l S Jl Jt prA sA)
    (hDbl : Classicality.IsDbl Λ Λ₂) (hUU : Classicality.UnitaryGlobalData 𝒬t twistedPlaceIndex) (hGL : Classicality.GeneralLinearGlobalData 𝒬₂ Jl ix₂) (n : ℕ)
    (Jq : Subgroup (NormFunctor.GQ (Λ.w n) (2 * Rank.r))) {V : Type} (f : Classicality.OpenSiegelOrbit (Classicality.hU l S Jt) → V)
    (hf : ∀ h ∈ (𝒬t.D n).lev Jq, ∀ z, f (h • z) = f z) :
    ∀ u ∈ (𝒬₂.D n).lev ⊥, ∀ g, f (Classicality.SectionRestrictionMapDefs.siegelSectionPoint sA (Classicality.hU l S Jt) (g * u)) = f (Classicality.SectionRestrictionMapDefs.siegelSectionPoint sA (Classicality.hU l S Jt) g) := by
  intro u hu g
  have hu1 := (Subgroup.mem_inf.1 hu).1
  rw [hGL.K] at hu1
  have hu2 : (𝒬₂.D n).p u = 1 := Subgroup.mem_bot.1 (Subgroup.mem_comap.1 (Subgroup.mem_inf.1 hu).2)
  have hl := sA_lev hS hC prA sA hpr hsA hLev u hu1
  let h : Classicality.hU l S Jt := ⟨(sA u).1, hl.1⟩
  have hh : h ∈ (𝒬t.D n).lev Jq := by
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
    · rw [hUU.K]; exact Subgroup.mem_subgroupOf.2 hl.2
    · rw [Subgroup.mem_comap]
      have : (𝒬t.D n).p h = 1 := by
        funext i
        rw [hUU.proj]
        obtain ⟨e1, -⟩ := hDbl.fst n i
        obtain ⟨e2, -⟩ := hDbl.snd n i
        refine cmp_sA_one hS hC prA sA hpr hsA _ u ?_ ?_
        · have := congrFun hu2 (Fin.castAdd q i)
          rw [hGL.proj] at this
          have key : ∀ v (hv : v = Λ₂.w n (Fin.castAdd q i)), localComponentGL v u = 1 := by rintro _ rfl; exact this
          exact key _ e1
        · have := congrFun hu2 (Fin.natAdd q i)
          rw [hGL.proj] at this
          have key : ∀ v (hv : v = Λ₂.w n (Fin.natAdd q i)), localComponentGL v u = 1 := by rintro _ rfl; exact this
          exact key _ e2
      rw [this]; exact one_mem _
  have e : Classicality.SectionRestrictionMapDefs.siegelSectionPoint sA (Classicality.hU l S Jt) (g * u) = h⁻¹ • Classicality.SectionRestrictionMapDefs.siegelSectionPoint sA (Classicality.hU l S Jt) g := by
    apply Subtype.ext
    show (sA (g * u)).1 = (sA g).1 * ((h⁻¹ : Classicality.hU l S Jt).1)⁻¹
    rw [map_mul]
    simp [h]
  rw [e]
  exact hf _ (inv_mem hh) _

theorem j_lev (hUU : Classicality.UnitaryGlobalData 𝒬t twistedPlaceIndex) (n : ℕ) (Jq : Subgroup (NormFunctor.GQ (Λ.w n) (2 * Rank.r))) {w : Pl L}
    {j : GL (Fin (2 * Rank.r)) (Fv L w) →* UUa L} (hj : IsLocalUnitaryEmbedding w j)
    (hjK : ∀ g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), unitaryLocalComponent (cP w) (j g) ∈ SymplecticTransfer.IntegralGLSubgroup (cP w) (Fin (2 * Rank.r)))
    (hwS : w ∉ S) (hcS : cP w ∉ S) (hoff : ∀ v ∉ S, Jt v = SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r)))
    (hQ : ∀ a, w ≠ Λ.w n a ∧ w ≠ cP (Λ.w n a)) :
    ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), j k ∈ ((𝒬t.D n).lev Jq).map (Classicality.hU l S Jt).subtype := by
  intro k hk
  have hcc : ∀ v : Pl L, cP (cP v) = v := fun v => AutomorphyLiftingStatement.cPl_cPl v
  have hmem : ∀ v, v ∉ S → unitaryLocalComponent v (j k) ∈ Jt v := by
    intro v hv
    rw [hoff v hv]
    by_cases h1 : v = w
    · subst h1; rw [hj.self]; exact hk
    · by_cases h2 : v = cP w
      · subst h2; exact hjK k hk
      · rw [hj.other k v h1 h2]; exact one_mem _
  have hone : ∀ v, v ∈ S → unitaryLocalComponent v (j k) = 1 := by
    intro v hv
    have h1 : v ≠ w := fun e => hwS (e ▸ hv)
    have h2 : v ≠ cP w := fun e => hcS (e ▸ hv)
    exact hj.other k v h1 h2
  have hU' : j k ∈ Classicality.hU l S Jt := by
    rw [Classicality.hU, mem_prodUnitary_iff₂]
    intro v
    by_cases h : v ∈ S ∧ v ∉ UnitaryTraceFormula.ovP L l
    · rw [if_pos h, hone v h.1]; exact one_mem _
    · rw [if_neg h]; exact Subgroup.mem_top _
  refine ⟨⟨j k, hU'⟩, Subgroup.mem_inf.2 ⟨?_, ?_⟩, rfl⟩
  · rw [hUU.K]
    refine Subgroup.mem_subgroupOf.2 ?_
    show j k ∈ Classicality.levelFullAtPrime l Jt
    rw [Classicality.levelFullAtPrime, mem_prodUnitary_iff₂]
    intro v
    by_cases h : v ∈ UnitaryTraceFormula.ovP L l
    · rw [if_pos h]; exact Subgroup.mem_top _
    · rw [if_neg h]
      by_cases hv : v ∈ S
      · rw [hone v hv]; exact one_mem _
      · exact hmem v hv
  · rw [Subgroup.mem_comap]
    have : (𝒬t.D n).p ⟨j k, hU'⟩ = 1 := by
      funext i
      rw [hUU.proj]
      refine hj.other k _ (fun e => (hQ i).1 e.symm) (fun e => (hQ i).2 ?_)
      rw [e, hcc]
    rw [this]; exact one_mem _
end LevelLocalDecomposition
end IntegralDuality
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa localComponentGL localToAdelicGL prodGL dbl transl Level)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
open Classicality.SectionRestrictionMapDefs (siegelSectionPoint)
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace ParabolicFunctionExtension
open TranslationPushforwardHecke AdelicComponentLevel LevelLocalDecomposition
variable [Rank] {L : Fld} [NumberField L] [IsCMField L]

def jPar {w : Pl L} (j : GL (Fin (2 * Rank.r)) (Fv L w) →* UUa L)
    (hP : ∀ g : AutomorphicCohomology.parJ (Fv L w) (2 * Rank.r) Rank.r, j g.1 ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) :
    AutomorphicCohomology.parJ (Fv L w) (2 * Rank.r) Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) where
  toFun g := ⟨j g.1, hP g⟩
  map_one' := Subtype.ext (map_one j)
  map_mul' a b := Subtype.ext (map_mul j _ _)

section completedBaseChange₂
variable (H : Subgroup (UUa L)) {V : Type} [AddCommGroup V]
def fExt (f : Classicality.OpenSiegelOrbit H → V) (x : UUa L) : V := if hx : ∃ y : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), y.1⁻¹ * x ∈ H then f ⟨x, hx⟩ else 0

theorem fExt_eq (f : Classicality.OpenSiegelOrbit H → V) (z : Classicality.OpenSiegelOrbit H) : fExt H f z.1 = f z := by
  unfold fExt; rw [dif_pos z.2]; rfl

theorem fExt_inv (f : Classicality.OpenSiegelOrbit H → V) (K : Subgroup H) (hf : ∀ h ∈ K, ∀ z, f (h • z) = f z) :
    ∀ k ∈ K.map H.subtype, ∀ x, fExt H f (x * k) = fExt H f x := by
  rintro _ ⟨h, hh, rfl⟩ x
  show fExt H f (x * h.1) = fExt H f x
  by_cases hx : ∃ y : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), y.1⁻¹ * x ∈ H
  · have hx' : ∃ y : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), y.1⁻¹ * (x * h.1) ∈ H := hx.elim fun y hy => ⟨y, by rw [← mul_assoc]; exact mul_mem hy h.2⟩
    let z : Classicality.OpenSiegelOrbit H := ⟨x, hx⟩
    have e : f ⟨x * h.1, hx'⟩ = f (h⁻¹ • z) := congrArg f (Subtype.ext (by
      show x * h.1 = x * ((h⁻¹ : H).1)⁻¹
      simp))
    unfold fExt
    rw [dif_pos hx', dif_pos hx, e]
    exact hf _ (inv_mem hh) _
  · have hx' : ¬ ∃ y : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), y.1⁻¹ * (x * h.1) ∈ H := fun ⟨y, hy⟩ => hx ⟨y, by
      have := mul_mem hy (inv_mem h.2)
      rwa [mul_assoc, mul_inv_cancel_right] at this⟩
    unfold fExt
    rw [dif_neg hx', dif_neg hx]
end completedBaseChange₂

theorem fExt_sA {V : Type} [AddCommGroup V] (H : Subgroup (UUa L)) (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r)
    (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (hsA : ∀ g, prA (sA g) = g) (f : Classicality.OpenSiegelOrbit H → V)
    (hfU : ∀ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), prA x = 1 → ∀ z, f (x • z) = f z) (g : GLa L Rank.r) (p : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) :
    fExt H f ((sA g).1 * p.1) = f (siegelSectionPoint sA H (g * prA p)) := by
  set x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) := sA g * p * (sA (g * prA p))⁻¹
  have hx : prA x = 1 := by simp [x, hsA]
  have e : (sA g).1 * p.1 = (x • siegelSectionPoint sA H (g * prA p)).1 := by
    show _ = x.1 * (sA (g * prA p)).1
    simp [x, mul_assoc]
  rw [e, fExt_eq, hfU x hx]

theorem lhs_eq {l : ℕ} {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} {q : ℕ} {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U}
    {𝒬t : Classicality.GlobalLevelData Λ (2 * Rank.r) (Classicality.hU l S Jt)} (n : ℕ) (Xi : Multiset (Classicality.hU l S Jt))
    (Jq : Subgroup (NormFunctor.GQ (Λ.w n) (2 * Rank.r))) {w : Pl L} (k : ℕ) {j : GL (Fin (2 * Rank.r)) (Fv L w) →* UUa L}
    (hAx : NormFunctor.opS ℤ (Xi.map Subtype.val) - dbl ℤ j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) k) ∈
      (Level.triv ℤ (((𝒬t.D n).lev ⊥).map (Classicality.hU l S Jt).subtype)).ideal)
    (hjL : ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), j x ∈ ((𝒬t.D n).lev Jq).map (Classicality.hU l S Jt).subtype)
    (hP : ∀ g : AutomorphicCohomology.parJ (Fv L w) (2 * Rank.r) Rank.r, j g.1 ∈ siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L))
    (o : MonoidAlgebra ℤ (AutomorphicCohomology.parJ (Fv L w) (2 * Rank.r) Rank.r))
    (h1 : dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) k) -
      MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv L w) (2 * Rank.r) Rank.r).subtype o ∈
        (Level.triv ℤ (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))).ideal)
    (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GLa L Rank.r) (sA : GLa L Rank.r →* siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)) (hsA : ∀ g, prA (sA g) = g)
    {V : Type} [AddCommGroup V] (f : Classicality.OpenSiegelOrbit (Classicality.hU l S Jt) → V)
    (hfU : ∀ x : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L), prA x = 1 → ∀ z, f (x • z) = f z)
    (hfK : ∀ h ∈ (𝒬t.D n).lev Jq, ∀ z, f (h • z) = f z) (g : GLa L Rank.r) :
    (Xi.map fun h => f (h⁻¹ • siegelSectionPoint sA (Classicality.hU l S Jt) g)).sum =
      transl V (MonoidAlgebra.mapDomain prA (MonoidAlgebra.mapDomain (jPar j hP) o))
        (fun g' => f (siegelSectionPoint sA (Classicality.hU l S Jt) g')) g := by
  have hcong : NormFunctor.opS ℤ (Xi.map Subtype.val) - MonoidAlgebra.mapDomain (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)).subtype
      (MonoidAlgebra.mapDomain (jPar j hP) o) ∈ (Level.triv ℤ (((𝒬t.D n).lev Jq).map (Classicality.hU l S Jt).subtype)).ideal := by
    have hle : ((𝒬t.D n).lev ⊥).map (Classicality.hU l S Jt).subtype ≤ ((𝒬t.D n).lev Jq).map (Classicality.hU l S Jt).subtype :=
      Subgroup.map_mono (inf_le_inf_left _ (Subgroup.comap_mono bot_le))
    have e1 : MonoidAlgebra.mapDomain (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L)).subtype (MonoidAlgebra.mapDomain (jPar j hP) o) =
        MonoidAlgebra.mapDomain j (MonoidAlgebra.mapDomain (AutomorphicCohomology.parJ (Fv L w) (2 * Rank.r) Rank.r).subtype o) := by
      rw [← WeightedShifting.ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq, ← WeightedShifting.ResidueCardinalityCongruence.mapDomain_comp_monoidHom_eq]; rfl
    have e2 : dbl ℤ j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) k) =
        MonoidAlgebra.mapDomain j (dbl ℤ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) k)) := by
      rw [WeightedShifting.ResidueCardinalityCongruence.map_dbl, MonoidHom.comp_id]
    have hm := WeightedShifting.ResidueCardinalityCongruence.mapDomain_mem_triv_ideal (R := ℤ) j _ (((𝒬t.D n).lev Jq).map (Classicality.hU l S Jt).subtype) hjL h1
    have hm' : MonoidAlgebra.mapDomainAlgHom ℤ ℤ j _ ∈ (Level.triv ℤ (((𝒬t.D n).lev Jq).map (Classicality.hU l S Jt).subtype)).ideal := hm
    rw [map_sub] at hm'
    rw [e1, ← sub_add_sub_cancel _ (dbl ℤ j (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) k))]
    refine add_mem (ideal_mono hle hAx) ?_
    rw [e2]
    exact hm'
  have hinv := fExt_inv (Classicality.hU l S Jt) f ((𝒬t.D n).lev Jq) hfK
  have step1 : (Xi.map fun h => f (h⁻¹ • siegelSectionPoint sA (Classicality.hU l S Jt) g)).sum =
      transl V (NormFunctor.opS ℤ (Xi.map Subtype.val)) (fExt (Classicality.hU l S Jt) f) (sA g).1 := by
    rw [transl_multisetSum_apply, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun h _ => ?_
    rw [← fExt_eq (Classicality.hU l S Jt) f]
    congr 1
  rw [step1, transl_congr hcong hinv]
  exact TranslationPushforwardHecke.transl_map _ _ _ _ _ _ _ fun p => fExt_sA (Classicality.hU l S Jt) prA sA hsA f hfU g p
end ParabolicFunctionExtension
end IntegralDuality
end
end
