import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.GeneratorSmallness
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.ElementarySymmetricFunctions
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryCohomology.InducedModuleRepresentation
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TransportToStratum
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.PassageToFibre
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.CentralCharacter
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ResidualTorusValueProof
open T UnitTorsionStatements SmallGenerators ResidualTorusValues BlockSymmetricValues EsymmOfSumsAndRoots
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}
theorem apply_C_inl_eq_vz (𝒢 : PointGaloisData Z) (z' : ConePolynomialRing F →+* Ql l) (x : Fin q × Bool × Fin (2 * Rank.r + 1)) (w : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n)
    (hw : ∀ n, InvariantRing.val _ _ (w n) = Z.ρ n (F.𝒬t.laurentToHecke F.I n (blockEsymmSub (firstBlock Rank.r) 𝒢.τ x))) :
    z' (fun n => MvPolynomial.C (TensorExtensionRing.inl _ _ _ (w n))) = vz 𝒢 z' x := by
  have h : ∃ w : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n, ∀ n, InvariantRing.val _ _ (w n) = Z.ρ n (F.𝒬t.laurentToHecke F.I n (blockEsymmSub (firstBlock Rank.r) 𝒢.τ x)) := ⟨w, hw⟩
  rw [vz, dif_pos h]
  have e : h.choose = w := funext fun n => Subtype.ext ((h.choose_spec n).trans (hw n).symm)
  rw [e]
theorem vz_eq_zero_of_phiL_eq_zero (𝒢 : PointGaloisData Z) (z' : ConePolynomialRing F →+* Ql l) (x : Fin q × Bool × Fin (2 * Rank.r + 1))
    (h : blockEsymmSub (firstBlock Rank.r) 𝒢.τ x = 0) : vz 𝒢 z' x = 0 := by
  rw [← apply_C_inl_eq_vz 𝒢 z' x 0 (fun n => by rw [h]; simp)]
  have e : (fun n => MvPolynomial.C (TensorExtensionRing.inl _ _ _ ((0 : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n) n)) : ConePolynomialRing F) = 0 := by
    funext n; simp
  rw [e, map_zero]
end
theorem card_blk (m : ℕ) : (firstBlock m).card = m := by
  rw [firstBlock, Finset.card_image_of_injective _ (fun a b h => by
    simp only [posB, Bool.false_eq_true, if_false, Fin.mk.injEq] at h; exact Fin.ext h)]
  simp
theorem card_blk' (m : ℕ) (b : Bool) : (if b then firstBlock m else (firstBlock m)ᶜ).card = m := by
  cases b
  · simp only [Bool.false_eq_true, if_false]; rw [Finset.card_compl, card_blk]; simp; omega
  · simp [card_blk]
theorem phiL_eq_zero {O : Type} [CommRing O] {q : ℕ} [Rank] (τ : PlaceRankIndex q (2 * Rank.r) → Oˣ) (x : Fin q × Bool × Fin (2 * Rank.r + 1))
    (h : (x.2.2 : ℕ) = 0 ∨ Rank.r < x.2.2) : blockEsymmSub (firstBlock Rank.r) τ x = 0 := by
  rcases h with h | h
  · rw [blockEsymmSub, h, Multiset.esymm, Multiset.esymm]; simp [← AddMonoidAlgebra.one_def]
  · rw [blockEsymmSub, esymm_big _ _ (by rw [Multiset.card_map, ← Finset.card_def, card_blk']; exact h),
      esymm_big _ _ (by rw [Multiset.card_map, ← Finset.card_def, card_blk']; exact h)]; simp
theorem esymm_card' {R : Type} [CommRing R] (s : Multiset R) (k : ℕ) (h : Multiset.card s = k) : s.esymm k = s.prod := by
  subst h; exact esymm_card s
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F}
theorem vals (𝒢 : PointGaloisData Z) (z' : ConePolynomialRing F →+* Ql l) (i : Fin q)
    (hF : ∀ d : ℕ, d ≤ 2 * Rank.r → ∑ k ∈ Finset.range (d + 1), cv 𝒢 z' i true k * cv 𝒢 z' i false (d - k) =
        (Finset.univ.val.map fun a => (((𝒢.τ (i, a) : (OE E)ˣ) : OE E) : Ql l)).esymm d)
    (hD : ‖vz 𝒢 z' (i, true, ⟨Rank.r, by omega⟩)‖ < 1) : ∃ tv : Fin (2 * Rank.r) → Ql l,
      (∀ x : Fin q × Bool × Fin (2 * Rank.r + 1), x.1 = i → ∀ w : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n,
        (∀ n, InvariantRing.val _ _ (w n) = Z.ρ n (F.𝒬t.laurentToHecke F.I n (blockEsymmSub (firstBlock Rank.r) 𝒢.τ x))) →
        z' (fun n => MvPolynomial.C (TensorExtensionRing.inl _ _ _ (w n))) =
          ((if x.2.1 then firstBlock Rank.r else (firstBlock Rank.r)ᶜ).val.map tv).esymm x.2.2 -
          ((if x.2.1 then firstBlock Rank.r else (firstBlock Rank.r)ᶜ).val.map
            fun a => (((𝒢.τ (i, a) : (OE E)ˣ) : OE E) : Ql l)).esymm x.2.2) ∧
      Finset.univ.val.map tv = Finset.univ.val.map (fun a => (((𝒢.τ (i, a) : (OE E)ˣ) : OE E) : Ql l)) ∧
      ‖((firstBlock Rank.r).val.map tv).prod - ∏ a ∈ firstBlock Rank.r, (((𝒢.τ (i, a) : (OE E)ˣ) : OE E) : Ql l)‖ < 1 := by
  obtain ⟨s₁, hs₁, e₁⟩ := exists_roots Rank.r (cv 𝒢 z' i true)
  obtain ⟨s₂, hs₂, e₂⟩ := exists_roots Rank.r (cv 𝒢 z' i false)
  obtain ⟨f₁, hf₁⟩ := exists_map (firstBlock Rank.r) s₁ (by rw [card_blk, hs₁])
  obtain ⟨f₂, hf₂⟩ := exists_map (firstBlock Rank.r)ᶜ s₂ (by rw [Finset.card_compl, card_blk, hs₂]; simp; omega)
  set tv : Fin (2 * Rank.r) → Ql l := fun a => if a ∈ firstBlock Rank.r then f₁ a else f₂ a with htv
  have m₁ : (firstBlock Rank.r).val.map tv = s₁ := by
    rw [← hf₁]; exact Multiset.map_congr rfl fun a ha => if_pos ha
  have m₂ : (firstBlock Rank.r)ᶜ.val.map tv = s₂ := by
    rw [← hf₂]; exact Multiset.map_congr rfl fun a ha => if_neg (Finset.mem_compl.1 ha)
  have key : ∀ (b : Bool) (d : ℕ) (hd : d < 2 * Rank.r + 1),
      ((if b then firstBlock Rank.r else (firstBlock Rank.r)ᶜ).val.map tv).esymm d = cv 𝒢 z' i b d := by
    intro b d hd
    have hm : (if b then firstBlock Rank.r else (firstBlock Rank.r)ᶜ).val.map tv = if b then s₁ else s₂ := by
      cases b <;> simp [m₁, m₂]
    rw [hm]
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      rw [cv, dif_pos hd, vz_eq_zero_of_phiL_eq_zero 𝒢 z' (i, b, ⟨0, hd⟩) (phiL_eq_zero _ _ (Or.inl rfl)), esymm_zero', esymm_zero', zero_add]
    by_cases hr : d ≤ Rank.r
    · cases b
      · exact e₂ d hr (by omega)
      · exact e₁ d hr (by omega)
    · rw [cv, dif_pos hd, vz_eq_zero_of_phiL_eq_zero 𝒢 z' (i, b, ⟨d, hd⟩) (phiL_eq_zero _ _ (Or.inr (by simp; omega))), esymm_big, esymm_big, zero_add]
      · rw [Multiset.card_map, ← Finset.card_def, card_blk']; omega
      · cases b <;> simp [hs₁, hs₂] <;> omega
  refine ⟨tv, ?_, ?_, ?_⟩
  · rintro ⟨i', b, d⟩ hx w hw
    simp only at hx
    subst hx
    dsimp only
    rw [apply_C_inl_eq_vz 𝒢 z' _ w hw, key b d d.isLt, cv, dif_pos d.isLt]
    simp only [Fin.eta]
    ring
  · have hu : (Finset.univ : Finset (Fin (2 * Rank.r))).val = (firstBlock Rank.r).val + (firstBlock Rank.r)ᶜ.val := by
      have e := Finset.disjUnion_eq_union (firstBlock Rank.r) (firstBlock Rank.r)ᶜ disjoint_compl_right
      rw [Finset.union_compl] at e
      rw [← e]; rfl
    conv_lhs => rw [hu, Multiset.map_add, m₁, m₂]
    refine eq_of_esymm _ _ (by simp [hs₁, hs₂]; omega) fun d hd h0 => ?_
    simp only [Multiset.card_add, hs₁, hs₂] at hd
    rw [esymm_add, ← hF d (by omega)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have k₁ := key true k (by omega)
    have k₂ := key false (d - k) (by omega)
    simp only [if_true, m₁, Bool.false_eq_true, if_false, m₂] at k₁ k₂
    rw [k₁, k₂]
  · have k₁ := key true Rank.r (by omega)
    simp only [if_true] at k₁
    have hp : ((firstBlock Rank.r).val.map tv).prod = ((firstBlock Rank.r).val.map tv).esymm Rank.r :=
      (esymm_card' _ _ (by rw [Multiset.card_map, ← Finset.card_def, card_blk])).symm
    have hq : ∏ a ∈ firstBlock Rank.r, (((𝒢.τ (i, a) : (OE E)ˣ) : OE E) : Ql l) = ((firstBlock Rank.r).val.map fun a => (((𝒢.τ (i, a) : (OE E)ˣ) : OE E) : Ql l)).esymm Rank.r := by
      rw [Finset.prod_eq_multiset_prod]
      exact (esymm_card' _ _ (by rw [Multiset.card_map, ← Finset.card_def, card_blk])).symm
    rw [hp, hq, k₁, cv, dif_pos (by omega)]
    simp only [if_true, add_sub_cancel_right]
    exact hD
end
theorem residualTorusValue_of (hF : BlockValuesMulEsymm) (hD : BlockDeterminantSmall) : ResidualTorusValue := by
  intro _ l _ E L _ _ q U _ _ F Z hF₀ hZ₀ hZ 𝒢 hG M s hs o Φ hΦ j z' h₁ h₂ i
  exact vals 𝒢 z' i (hF l E L q U F Z hF₀ hZ₀ hZ 𝒢 hG M s hs o Φ hΦ j z' h₁ h₂ i)
    (hD l E L q U F Z hF₀ hZ₀ hZ 𝒢 hG M s hs o Φ hΦ j z' h₁ h₂ i)
theorem residualTorusValueOf_of (hF : BlockValuesMulEsymmOf) (hD : BlockDeterminantSmallOf) : ResidualTorusValueOf := fun a b c d e => residualTorusValue_of (hF a b c d e) (hD a b c d e)
end ResidualTorusValueProof
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory IsLocalRing
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FiltrationFromDiagonal
open T UnitTorsionStatements

theorem natNe {l : ℕ} [Fact l.Prime] {E : Cf l} : ((l : ℕ) : OE E) ≠ 0 := by
  intro h
  have h1 : ((((l : ℕ) : OE E)) : Ql l) = 0 := by rw [h]; rfl
  push_cast at h1
  have h2 : algebraMap ℚ_[l] (Ql l) ((l : ℕ) : ℚ_[l]) = 0 := by rw [map_natCast]; exact h1
  have h3 := (algebraMap ℚ_[l] (Ql l)).injective (h2.trans (map_zero _).symm)
  exact (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) h3

theorem zbFilOfD (hMF : MonomialModuleCompactness) (hD : WeightSpaceBounds.DiagonalMonomialAction) : WeightSpaceBounds.MonomialFiltrationData := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ
  have fd := hF.fd
  have hϖ := hF.coefficientConditions.irr
  let f : PowerSeries (OE E) →+* PS E 2 := (Φ.f : PowerSeries (OE E) →+* PS E 2)
  have hfC : ∀ a, f (PowerSeries.C a) = MvPowerSeries.C a := TwoVariableRenaming.fC f hΦ.x0
  have hG : CompleteLocalCoefficient (PS E 2) (f (PowerSeries.C F.ϖ)) := by rw [hfC]; exact PowerSeriesVariableMap.goodBase_twoVar_powerSeries fd hϖ
  obtain ⟨hD1, hD2⟩ := hD l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ
  have mf := hMF (PowerSeries (OE E)) (PS E 2) _ _ _ _ (F.Pt.comapGlobalGroup (siegel L).subtype) (PowerSeries.C F.ϖ) LocalDataAtPrime.deg Z.C Φ.𝔞 f
    (Sum.inl ()) Φ.Mt [] [MvPowerSeries.X 0, MvPowerSeries.X 1] (Z.h + 1) hG hΦ.mt hD1 hD2
    (fun x hx => by
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact WeightRingMaximalIdeal.xMax _)
    (by rw [hfC]; exact WeightRingMaximalIdeal.wrC _ hϖ.ne_zero) (by rw [hfC]; exact WeightRingMaximalIdeal.regB_uniformizer_X_zero_X_one fd hϖ)
  rw [hfC] at mf
  obtain ⟨e, w0, hl0⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible natNe hϖ
  have he : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · exfalso
      have hm := hF.coefficientConditions.pm
      rw [hl0, h0, pow_zero, mul_one] at hm
      exact (mem_maximalIdeal _).1 hm w0.isUnit
    · exact h0
  have hua : IsUnit (algebraMap ℤ_[l] (OE E) (Φ.ε (.inl ())) * ((Z.u₀ * Φ.c₀ : (OE E)ˣ) : OE E)) :=
    ((Φ.ε (.inl ())).isUnit.map _).mul (Units.isUnit _)
  have hv : IsUnit (MvPowerSeries.C (algebraMap ℤ_[l] (OE E) (Φ.ε (.inl ())) * ((Z.u₀ * Φ.c₀ : (OE E)ˣ) : OE E)) *
      (1 + MvPowerSeries.X 1) : PS E 2) :=
    (hua.map _).mul (MvPowerSeries.isUnit_iff_constantCoeff.2 (by simp))
  refine ⟨hG.noe, hG.cpl, MvPowerSeries.C F.ϖ, hv.unit, Units.map (MvPowerSeries.C (σ := Fin 2) (R := OE E)).toMonoidHom w0,
    Z.h + 1, Z.h, e, [MvPowerSeries.X 0, MvPowerSeries.X 1], Nat.lt_succ_self _, ?_, he, (hfC _ ▸ hG.mem), ?_, mf.2.1, mf.1, ?_⟩
  · rw [← map_natCast (MvPowerSeries.C (σ := Fin 2) (R := OE E)), hl0, map_mul, map_pow, mul_comm]
    rfl
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact WeightRingMaximalIdeal.xMax _
  · rw [IsUnit.unit_spec]
    simp only [PowerSeriesCellFamily.uB, PowerSeriesCellFamily.ut, map_mul, map_pow, mul_assoc]
end FiltrationFromDiagonal
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory IsLocalRing
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace FinitenessScalarExtension

theorem finAll_ext {O A Γ 𝒢 σ Y : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [Group 𝒢] [MulAction Γ Y]
    {U : Ultrafilter ℕ} {R₀ : ℕ → Type} [∀ n, CommRing (R₀ n)] [∀ n, Algebra O (R₀ n)]
    {𝒳₀ : Classicality.PrimeToPFunctor O Γ U R₀} {𝒳 : Classicality.PrimeToPFunctor A Γ U fun n => Classicality.TensorExtensionRing O A (R₀ n)} {e}
    (hE : Classicality.IsExt 𝒳₀ 𝒳 e) (hb : ∀ n X, Function.Bijective (e n X)) {P : Classicality.HeckeMonoidDatum Γ 𝒢 σ} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y} {D : ℕ}
    (hF : Classicality.FinAll 𝒳₀ P 𝒜 ℬ D) : Classicality.FinAll 𝒳 P 𝒜 ℬ D := by
  intro N hS
  obtain ⟨h₁, h₂⟩ := hF (Classicality.BaseChangeRestrictedMaps.profiniteRestrictBase N) (Classicality.BaseChangeTransfer₂.sees hE hS)
  have := Classicality.BaseChangeTransfer₂.transfer Classicality.twLaw_holds hE hb P.bare 𝒜 ℬ N
  exact ⟨this.1.2 h₁, (this.2.1 D).2 h₂⟩
end FinitenessScalarExtension

end AutomorphicCohomology
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory IsLocalRing
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace SiegelInflatedWeights

section
variable {V Emb : Type} {m : ℕ} (pl : Emb → V) (o : V → Bool) (β : Emb × Bool → Fin m → ℤ) (sh : ℤ) (e : Emb)
theorem wtU_posW (b : Bool) (i : Fin m) : Classicality.wtU pl o β sh e (Classicality.cellBlockPosition m (o (pl e)) b i) =
    β (e, b) i + if o (pl e) then (if b then -sh else sh) else 0 := by
  have hi := i.2
  cases h : o (pl e) <;> cases b <;> simp [Classicality.wtU, Classicality.cellBlockPosition, Classicality.posB, h, sub_eq_add_neg]
end
theorem wtG_wtU {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : Classicality.LocalDataAtPrime p O E) {m : ℕ}
    (o : L.V → Bool) (β : L.dbl.Emb → Fin m → ℤ) (sh : ℤ) : Classicality.wtG o (Classicality.wtU L.pl o β sh) sh = β := by
  funext e i
  obtain ⟨e, b⟩ := e
  show Classicality.wtU L.pl o β sh e (Classicality.cellBlockPosition m (o (L.pl e)) b i) + (if o (L.pl e) then (if b then sh else -sh) else 0) = _
  rw [wtU_posW]
  cases o (L.pl e) <;> cases b <;> simp

section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] (π : siegel L →* ArithmeticGroupCohomology.GLq L Rank.r) (s : ArithmeticGroupCohomology.GLq L Rank.r →* siegel L)
  (hs : ∀ g, π (s g) = g)
include hs
omit hs in
theorem bd_iff (A : Set (Classicality.SiegelLinesAndSubspaces π)) : (Classicality.bdP π).mem A ↔ (Classicality.bdG L Rank.r).mem ((show Classicality.SiegelLinesAndSubspaces π ≃ Classicality.GLLines L Rank.r from Equiv.refl _) '' A) := by
  have : ((show Classicality.SiegelLinesAndSubspaces π ≃ Classicality.GLLines L Rank.r from Equiv.refl _) '' A : Set (Classicality.GLLines L Rank.r)) = A := Set.image_id A
  rw [this]; exact Iff.rfl
theorem infl₂ : Classicality.Infl π s IntegralDuality.InvariantDownwardFamily.all (Classicality.bdP π) IntegralDuality.InvariantDownwardFamily.all (Classicality.bdG L Rank.r) :=
  ⟨hs, Equiv.refl _, fun _ _ => rfl, fun _ => Iff.rfl, bd_iff π ⟩
end

theorem l_max {l : ℕ} [Fact l.Prime] (E : Cf l) (h : (l : OE E) ∈ maximalIdeal (OE E)) : (l : PS E 2) ∈ maximalIdeal (PS E 2) := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, map_natCast]
  rwa [mem_maximalIdeal, mem_nonunits_iff] at h
end SiegelInflatedWeights

end AutomorphicCohomology
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory IsLocalRing
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology

theorem weightSpaceBoundGL_holds : Classicality.WeightSpaceBounds.WeightSpaceBoundGL := by
  intro _ l _ E L _ _ q U _ _ F Z _ _ hZ 𝒢 _ o Φ hΦ
  obtain ⟨D, hD, -⟩ := hZ.gc
  exact ⟨D, FinitenessScalarExtension.finAll_ext hΦ.ex₂.1 hΦ.ex₂.2.1 hD⟩
theorem siegelStratumBoundOf_holds : Classicality.WeightSpaceBounds.SiegelStratumBoundOf := by
  intro hIw hSg hCe hBr hG _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ
  obtain ⟨D, hD⟩ := hG l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ
  have cellCondition := hB.cellCondition o hΦ.cl
  obtain ⟨r, d, -⟩ := hCe l (OE E) E F.ϖ F.Lc hF.coefficientConditions Rank.r (AutomorphicCohomology.middleDegree L) _ _ _ _ F.Gl.π F.Gl.s F.Gl.ιP
    (F.Pt.comapGlobalGroup (siegel L).subtype) F.PG (Classicality.exU F.v₀) (.inl ()) o (Classicality.monomialImages F.v₀ o) Z.C (Classicality.wtU F.Lc.pl o Z.β Rank.r)
    (Classicality.wtU F.Lc.pl o Z.η 0) Φ.𝔞 Z.𝔟 cellCondition hΦ.pts (by rw [SiegelInflatedWeights.wtG_wtU, SiegelInflatedWeights.wtG_wtU]; exact hZ.pts)
  have hl : ((l : ℕ) : PS E 2) ∈ Φ.𝒳₂.I := by
    rw [hΦ.ex₂.2.2]; exact SiegelInflatedWeights.l_max E hF.coefficientConditions.pm
  have hF' := hIw l _ (PS E 2) _ _ _ _ _ _ _ _ _ _ _ _ F.Gl.π F.Gl.s _ _ _ _ _ _ _ _ _ _ _ d U _ Φ.𝒳₂ IntegralDuality.InvariantDownwardFamily.all (Classicality.bdP F.Gl.π)
    IntegralDuality.InvariantDownwardFamily.all (Classicality.bdG L Rank.r) D hl (SiegelInflatedWeights.infl₂ _ _ cellCondition.sec) hD
  exact ⟨_, (hBr _ _ _ _ _ _ _ _ _ _ _).1 _ hF'⟩
end AutomorphicCohomology

end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory IsLocalRing
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq siegel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ConeLimitFiniteness
open T UnitTorsionStatements
theorem weightSpaceMap_eq₃ [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
    {F : UnitaryHeckeFrame l E L q U} {Z : TwistedFamilyData F} [IsLocalRing (PS E 2)] {o : F.Lc.V → Bool} (Φ : PowerSeriesCellFamily Z o)
    (h1 : ∀ n, Φ.𝒳t.s n = TensorExtensionRing.inr (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n))
    (h2 : ∀ n, Φ.𝒳₂.s n = TensorExtensionRing.inr (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n)) :
    weightSpaceMap Φ = (Φ.𝒳₂.inf F.Gl.π).al (IxU Rank.r) := by
  ext x n : 2
  have hm : ∀ y, (Algebra.TensorProduct.map (Z.ρW n) (AlgHom.id (OE E) (PS E 2))) (TensorExtensionRing.inr (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n) y) =
      TensorExtensionRing.inr (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n) y := fun y => by
    simp only [TensorExtensionRing.inr, AlgHom.toRingHom_eq_coe]
    erw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  simp only [weightSpaceMap, PowerSeriesCellFamily.ρ₀, piMvPolynomialMap, PrimeToPFunctor.al, PrimeToPFunctor.inf, RingHom.comp_apply, RingHom.pi_apply, Pi.evalRingHom_apply, h1, h2]
  exact (MvPolynomial.map_C _ _).trans (congrArg MvPolynomial.C (hm x))
theorem tpFinOf (hFM : FinitenessAndCompactness) (hOf : TwOf) (hLes : TowerLongExactSequence) (hLaw : TwLaw) (hFin : TwFin) (hNak : TowerNakayama) (hDep : TwDep)
    (hBP : WeightSpaceBounds.SiegelStratumBound) (hFil : WeightSpaceBounds.MonomialFiltrationData) : ConeLimitFiniteOverWeightSpace := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hB 𝒢 h𝒢 M s hD o Φ hΦ j
  obtain ⟨D, hBd⟩ := hBP l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ
  obtain ⟨hN, hC, ϖ, v, w, k, h, e, ls, hk, hp, he, hϖ, hls, hNil, hFD, huB⟩ := hFil l E L q U F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ
  have key := hFM hOf hLes hLaw hFin hNak hDep (PS E 2) _ _ (IxU Rank.r) _ U _ (Φ.𝒳₂.inf F.Gl.π)
    (F.Pt.comapGlobalGroup (siegel L).subtype) IntegralDuality.InvariantDownwardFamily.all (bdP F.Gl.π) D hBd
  have := hN; have := hC
  have k2 := (key Φ.Mt (Sum.inl ()) ϖ v w k h e l ls hk hp he hϖ hls (le_of_eq hΦ.ex₂.2.2) hNil hFD).1 j
  rw [huB] at k2
  rw [weightSpaceMap_eq₃ Φ hΦ.ext.1.s₁ hΦ.ex₂.1.s₁]
  exact k2
end ConeLimitFiniteness
namespace WeightSpaceBounds
theorem coneLimitFiniteOfBounds_holds : ConeLimitFiniteOfBounds := fun hFM hOf hLes hLaw hFin hNak hDep hBP hFil =>
  ConeLimitFiniteness.tpFinOf hFM hOf hLes hLaw hFin hNak hDep hBP hFil
theorem coneLimitFiniteOfDiagonal_holds : ConeLimitFiniteOfDiagonal := fun hFM hMF hIw hSg hOf hLes hLaw hFin hNak hDep hCe hBr hDg =>
  coneLimitFiniteOfBounds_holds hFM hOf hLes hLaw hFin hNak hDep (AutomorphicCohomology.siegelStratumBoundOf_holds hIw hSg hCe hBr AutomorphicCohomology.weightSpaceBoundGL_holds)
    (FiltrationFromDiagonal.zbFilOfD hMF hDg)
theorem zbFilOfD_holds : MonomialFiltrationDataOfDiagonal := FiltrationFromDiagonal.zbFilOfD
end WeightSpaceBounds
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open AutomorphicComparison (GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InteriorCohomologyKernel
namespace InteriorAnnihilation
def PlacesOverPrimeExist : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 =>
  F.pv F.v₀ ∈ UnitaryTraceFormula.ovP L l ∧ cP (F.pv F.v₀) ∈ UnitaryTraceFormula.ovP L l ∧ ∃ w₀ ∈ UnitaryTraceFormula.ovP L l, w₀ ≠ F.pv F.v₀ ∧ w₀ ≠ cP (F.pv F.v₀)
def CompatibleIntegralAlgebra : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∃ _ : Algebra (OE E) (Ol l), ∀ o : OE E, AutomorphicCohomology.toQ (p := l) o = o
def TowerIdealAnnihilates : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o) (D : ClassicalWeightData F) (n i : ℕ), Φ.Ok →
  (Φ.𝒳t.I ^ Φ.𝒳t.κ n • ⊤ : Submodule (PS E 2) (D.V.q i).X) = ⊥ → (F.I ^ F.Λ.κ n • ⊤ : Submodule (OE E) (aO D i).X) = ⊥
def ScalarsCompatible : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o) (n K : ℕ)
  (x : MvPolynomial (Option ℕ) (MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n))) → Ql l), Φ.Ok → ApH K x →
  (∀ o' : OE E, ‖x (MvPolynomial.C (Φ.𝒳t.al _ (MvPowerSeries.C o') n)) - (o' : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K) →
  ∀ o' : OE E, ‖x (PolynomialHeckeRing.φ F n (algebraMap (OE E) (PolynomialHeckeRing F n) o')) - (o' : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K
def AnnihilatorKillsInteriorClasses : Prop := ∀ [Rank] (L : Fld) [NumberField L] [IsCMField L] (T : Type) [CommRing T] (𝓜 : Rep.{0} T (UUq L)) (b : T),
  (∀ y : 𝓜.V, b • y = 0) → ∀ y ∈ IntegralDuality.InteriorCohomology (bdU L) 𝓜 (AutomorphicCohomology.middleDegree L), b • y = 0
def GenAbs : Prop := T.ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ (n ℓ K N₁ : ℕ) (g : F.𝒬t.T F.I n) (𝓜 : Rep.{0} (PolynomialHeckeRing F n) (UUq L))
  (x : MvPolynomial (Option ℕ) (MvPolynomial (IxU Rank.r) (TensorExtensionRing (OE E) (PS E 2) (F.𝒬t.WeylInvariantLevelRing F.I n))) → Ql l),
  ApH K x → ℓ.Prime → MiddleDegreeVanishing.SplitsCompletelyIn L ℓ → (∀ v : Pl L, (ℓ : 𝓞 L) ∈ v.asIdeal → v ∉ F.PlacesWithAuxiliary n) → IsGenU F.𝒬t F.twistedPlaceIndex F.I n ℓ g →
  (∀ a a' (y : 𝓜.V), F.twistedPlaceIndex n a = F.twistedPlaceIndex n a' → PolynomialHeckeRing.c F n (MvPolynomial.X a - MvPolynomial.X a') • y = 0) →
  ∃ b : PolynomialHeckeRing F n, (∀ y : 𝓜.V, b • y = 0) ∧
    ‖MvPolynomial.aeval (fun y => x (PolynomialHeckeRing.φ F n (PolynomialHeckeRing.c F n (F.iU n y)))) (WeightedShifting.gen l (2 * Rank.r) (F.PlacesWithAuxiliary n) ℓ) ^ N₁ -
      x (MvPolynomial.C (F.tU n g)) ^ N₁ - x (PolynomialHeckeRing.φ F n b)‖ ≤ ‖(l : Ql l)‖ ^ K
end InteriorAnnihilation
end InteriorCohomologyKernel
end Classicality
end
end
section

open AutomorphyLiftingStatement (Ql Ol)

noncomputable section
namespace Classicality
namespace InteriorCohomologyKernel
namespace PadicNormEstimates
variable {l : ℕ} [Fact l.Prime]

theorem norm_coe_Ol_le_one (r : Ol l) : ‖(r : Ql l)‖ ≤ 1 := by
  have := r.2
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe] at this
  exact this

theorem norm_mul_sub_mul_le_of_le_one {a a' b b' : Ql l} {ε : ℝ} (ha : ‖a - a'‖ ≤ ε) (hb : ‖b - b'‖ ≤ ε) (h1 : ‖a'‖ ≤ 1) (h2 : ‖b‖ ≤ 1) :
    ‖a * b - a' * b'‖ ≤ ε := by
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    calc ‖a - a'‖ * ‖b‖ ≤ ε * 1 := mul_le_mul ha h2 (norm_nonneg _) ((norm_nonneg _).trans ha)
      _ = ε := mul_one ε
  · rw [norm_mul]
    calc ‖a'‖ * ‖b - b'‖ ≤ 1 * ε := mul_le_mul h1 hb (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε

theorem norm_mul_le_one_of_le_one₂ {a b : Ql l} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb

theorem nrm_le {a a' : Ql l} {ε : ℝ} (hε : ε ≤ 1) (h : ‖a - a'‖ ≤ ε) (h' : ‖a'‖ ≤ 1) : ‖a‖ ≤ 1 := by
  have e : a = (a - a') + a' := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h.trans hε) h')

theorem norm_pow_sub_pow_le_of_le_one {a a' : Ql l} {ε : ℝ} (ha : ‖a - a'‖ ≤ ε) (h1 : ‖a‖ ≤ 1) (h2 : ‖a'‖ ≤ 1) (k : ℕ) :
    ‖a ^ k - a' ^ k‖ ≤ ε := by
  induction k with
  | zero => simpa using (norm_nonneg _).trans ha
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact norm_mul_sub_mul_le_of_le_one ih ha (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h2) h1

theorem norm_aeval_sub_aeval_le {σ : Type} (u u' : σ → Ql l) {ε : ℝ} (hε : 0 ≤ ε) (hu : ∀ i, ‖u i - u' i‖ ≤ ε) (h1 : ∀ i, ‖u i‖ ≤ 1)
    (h2 : ∀ i, ‖u' i‖ ≤ 1) (Q : MvPolynomial σ (Ol l)) :
    ‖MvPolynomial.aeval u Q - MvPolynomial.aeval u' Q‖ ≤ ε ∧ ‖MvPolynomial.aeval u Q‖ ≤ 1 ∧ ‖MvPolynomial.aeval u' Q‖ ≤ 1 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C, sub_self, norm_zero]; exact ⟨hε, norm_coe_Ol_le_one a, norm_coe_Ol_le_one a⟩
  | add p q hp hq =>
    simp only [map_add]
    refine ⟨?_, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.2.1 hq.2.1),
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.2.2 hq.2.2)⟩
    have e : MvPolynomial.aeval u p + MvPolynomial.aeval u q - (MvPolynomial.aeval u' p + MvPolynomial.aeval u' q) =
      (MvPolynomial.aeval u p - MvPolynomial.aeval u' p) + (MvPolynomial.aeval u q - MvPolynomial.aeval u' q) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.1 hq.1)
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine ⟨norm_mul_sub_mul_le_of_le_one hp.1 (hu i) hp.2.2 (h1 i), ?_, ?_⟩
    · rw [norm_mul]; exact mul_le_one₀ hp.2.1 (norm_nonneg _) (h1 i)
    · rw [norm_mul]; exact mul_le_one₀ hp.2.2 (norm_nonneg _) (h2 i)


section aph
variable {R : Type} [CommRing R] {K : ℕ} {x : R → Ql l}

theorem norm_map_mul_sub_le (hx : ApH K x) (a b : R) : ‖x (a * b) - x a * x b‖ ≤ ‖(l : Ql l)‖ ^ K := ((hx.2.2 a b).2)

theorem norm_map_pow_sub_le (hx : ApH K x) (a : R) (k : ℕ) : ‖x (a ^ k) - x a ^ k‖ ≤ ‖(l : Ql l)‖ ^ K := by
  have hε1 : ‖(l : Ql l)‖ ^ K ≤ 1 := pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one (Ql l) l)
  induction k with
  | zero => simpa using hx.2.1
  | succ k ih =>
    have e : x (a ^ (k + 1)) - x a ^ (k + 1) = (x (a ^ k * a) - x (a ^ k) * x a) + (x (a ^ k) * x a - x a ^ k * x a) := by
      rw [pow_succ]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_map_mul_sub_le hx _ _) ?_)
    exact norm_mul_sub_mul_le_of_le_one ih (by rw [sub_self, norm_zero]; exact (norm_nonneg _).trans ih) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx.1 a)) (hx.1 a)

theorem norm_map_natCast_sub_le (hx : ApH K x) (k : ℕ) : ‖x (k : R) - (k : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K := by
  induction k with
  | zero =>
    have h0 := (hx.2.2 0 0).1
    simp only [add_zero] at h0
    have e : x 0 - (x 0 + x 0) = -x 0 := by ring
    rw [e, norm_neg] at h0
    simpa using h0
  | succ k ih =>
    have e : x ((k + 1 : ℕ) : R) - ((k + 1 : ℕ) : Ql l) = (x ((k : R) + 1) - (x k + x 1)) + ((x k - k) + (x 1 - 1)) := by
      push_cast; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx.2.2 _ _).1
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih hx.2.1)))

theorem norm_map_mul_natCast_mul_pow_sub_le (hx : ApH K x) (a b : R) (k m : ℕ) :
    ‖x (a * (k : R) * b ^ m) - x a * (k : Ql l) * x b ^ m‖ ≤ ‖(l : Ql l)‖ ^ K := by
  have hε1 : ‖(l : Ql l)‖ ^ K ≤ 1 := pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one (Ql l) l)
  have hk : ‖(k : Ql l)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one (Ql l) k
  have h1 : ‖x (a * (k : R)) - x a * (k : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K := by
    have e : x (a * (k : R)) - x a * (k : Ql l) = (x (a * (k : R)) - x a * x k) + (x a * x k - x a * k) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_map_mul_sub_le hx _ _)
      (norm_mul_sub_mul_le_of_le_one (by rw [sub_self, norm_zero]; exact pow_nonneg (norm_nonneg _) K) (norm_map_natCast_sub_le hx k) (hx.1 a) (hx.1 _)))
  have e : x (a * (k : R) * b ^ m) - x a * (k : Ql l) * x b ^ m =
      (x (a * (k : R) * b ^ m) - x (a * (k : R)) * x (b ^ m)) + (x (a * (k : R)) * x (b ^ m) - x a * (k : Ql l) * x b ^ m) := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_map_mul_sub_le hx _ _)
    (norm_mul_sub_mul_le_of_le_one h1 (norm_map_pow_sub_le hx b m) (norm_mul_le_one_of_le_one₂ (hx.1 a) hk) (hx.1 _)))

theorem apH_comp_ringHom {R' : Type} [CommRing R'] (hx : ApH K x) (φ : R' →+* R) : ApH (p := l) K (fun t => x (φ t)) := by
  refine ⟨fun b => hx.1 _, by simpa using hx.2.1, fun b b' => ?_⟩
  simp only [map_add, map_mul]
  exact hx.2.2 _ _
end aph

theorem norm_aeval_le_one₂ {σ : Type} (u : σ → Ql l) (h : ∀ i, ‖u i‖ ≤ 1) (Q : MvPolynomial σ (Ol l)) :
    ‖MvPolynomial.aeval u Q‖ ≤ 1 :=
  (norm_aeval_sub_aeval_le u u (le_refl 0) (fun i => by simp) h h Q).2.1

theorem sub_max (a b : Ql l) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _

theorem close {a b : Ql l} {ε : ℝ} (ha : ‖a‖ ≤ ε) (hab : ‖a - b‖ ≤ ε) : ‖b‖ ≤ ε := by
  have e : b = a - (a - b) := by ring
  rw [e]; exact (sub_max _ _).trans (max_le ha hab)

theorem fin {ε : ℝ} {gt a0 cd xg xξ xξ' G E E' xb : Ql l} {M N : ℕ} (h1 : ‖gt‖ ≤ 1) (h2 : ‖xξ‖ ≤ 1) (h3 : ‖E‖ ≤ 1)
    (h4 : ‖xg‖ ≤ 1) (hξ : xξ = xξ') (hE : E = E') (hD : ‖gt * xξ * G ^ N * E‖ ≤ ε) (hG : ‖G ^ N - xg ^ N - xb‖ ≤ ε)
    (hb : ‖gt * xb‖ ≤ ε) (hA : ‖gt - a0 * cd * xg ^ M‖ ≤ ε) : ‖a0 * cd * xg ^ (M + N) * xξ' * E'‖ ≤ ε := by
  subst hξ hE
  have hxE : ‖xξ * E‖ ≤ 1 := norm_mul_le_one_of_le_one₂ h2 h3
  have hxgN : ‖xg ^ N‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h4
  have e : a0 * cd * xg ^ (M + N) * xξ * E = gt * xξ * G ^ N * E - xξ * E * (gt * (G ^ N - xg ^ N - xb) + gt * xb) -
      (gt - a0 * cd * xg ^ M) * (xg ^ N * (xξ * E)) := by rw [pow_add]; ring
  rw [e]
  refine (sub_max _ _).trans (max_le ((sub_max _ _).trans (max_le hD ?_)) ?_)
  · rw [norm_mul]
    have : ‖gt * (G ^ N - xg ^ N - xb) + gt * xb‖ ≤ ε := by
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hb)
      rw [norm_mul]
      calc ‖gt‖ * ‖G ^ N - xg ^ N - xb‖ ≤ 1 * ε := mul_le_mul h1 hG (norm_nonneg _) zero_le_one
        _ = ε := one_mul ε
    calc ‖xξ * E‖ * ‖gt * (G ^ N - xg ^ N - xb) + gt * xb‖ ≤ 1 * ε := mul_le_mul hxE this (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε
  · rw [norm_mul]
    calc ‖gt - a0 * cd * xg ^ M‖ * ‖xg ^ N * (xξ * E)‖ ≤ ε * 1 := mul_le_mul hA (norm_mul_le_one_of_le_one₂ hxgN hxE) (norm_nonneg _) ((norm_nonneg _).trans hA)
      _ = ε := mul_one ε

end PadicNormEstimates
end InteriorCohomologyKernel
end Classicality
end
end
