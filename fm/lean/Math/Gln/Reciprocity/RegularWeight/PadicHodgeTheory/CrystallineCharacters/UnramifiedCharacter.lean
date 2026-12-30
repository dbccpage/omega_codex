import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.CrystallineLimit
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.CharacterLimits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.WeilDeligneFrobenius
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeRhamRestriction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.RamifiedExtension
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.ExtensionContainingConjugates
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.UnramifiedPowers
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.CoboundaryLattice
section

open scoped NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge IsDedekindDomain NumberField EichlerShimuraIwahori.EmbeddingPlaceFrobenius

namespace PeriodModule
namespace UnramifiedCharacterExistence
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem unit_val {E : PadicCoeffField p} (x : (LocalLiftingRing.OE E)ˣ) : ((x : LocalLiftingRing.OE E) : Qp p) ∈ E ∧ ‖((x : LocalLiftingRing.OE E) : Qp p)‖ = 1 := by
  have h1 : ‖((x : LocalLiftingRing.OE E) : Qp p)‖ ≤ 1 := AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subring.mem_inf.1 (x : LocalLiftingRing.OE E).2).2
  have h2 : ‖(((x⁻¹ : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) : Qp p)‖ ≤ 1 :=
    AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subring.mem_inf.1 ((x⁻¹ : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E).2).2
  have e : ((x : LocalLiftingRing.OE E) : Qp p) * (((x⁻¹ : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) : Qp p) = 1 := by
    have := congrArg (fun y : LocalLiftingRing.OE E => (y : Qp p)) x.mul_inv
    simp only [Subring.coe_mul, Subring.coe_one] at this
    exact this
  refine ⟨(Subring.mem_inf.1 (x : LocalLiftingRing.OE E).2).1, le_antisymm h1 ?_⟩
  have e2 := congrArg norm e
  rw [norm_mul, norm_one] at e2
  by_contra hc
  push Not at hc
  have : ‖((x : LocalLiftingRing.OE E) : Qp p)‖ * ‖(((x⁻¹ : (LocalLiftingRing.OE E)ˣ) : LocalLiftingRing.OE E) : Qp p)‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) h2) hc
  linarith

theorem unrEx {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : RDx H f) (E : PadicCoeffField p)
    [FiniteDimensional ℚ_[p] E] {z : Qp p} (hzE : z ∈ E) (hz : ‖z‖ = 1) : ∃ χ : Γ p → (PadicHodge.OE E)ˣ, IsUnramifiedCharWithValue₂ H f χ z := by
  obtain ⟨k, fd, e⟩ := ex_k H hH
  have : NumberField k := ⟨⟩
  have := (padicEmbeddingPlaceChoice p).max.isPrime
  have hpr : ((padicEmbeddingPlaceChoice p).P.comap (algebraMap (𝓞 k) Zb)).IsPrime := Ideal.comap_isPrime _ _
  have hne : (padicEmbeddingPlaceChoice p).P.comap (algebraMap (𝓞 k) Zb) ≠ ⊥ := fun h => by
    have : ((p : ℕ) : 𝓞 k) ∈ (padicEmbeddingPlaceChoice p).P.comap (algebraMap (𝓞 k) Zb) := by
      rw [Ideal.mem_comap, map_natCast]; exact (padicEmbeddingPlaceChoice p).mem
    rw [h, Ideal.mem_bot] at this
    exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero this
  let w : HeightOneSpectrum (𝓞 k) := ⟨_, hpr, hne⟩
  let v : UnitarySimilitudeShimura.Over k w := ⟨(padicEmbeddingPlaceChoice p).P, (padicEmbeddingPlaceChoice p).max, rfl⟩
  obtain ⟨⟨f₁, hf₁⟩, h⟩ := EichlerShimuraIwahori.rDw p k w v (padicEmbeddingPlaceChoice p).mem
  obtain ⟨h1, g₁, hg₁, d₁, hφ⟩ := h (padicEmbeddingPlaceChoice p).j (padicEmbeddingPlaceChoice p).ind f₁ hf₁
  have hD := NonPolarizableAndCovers.FiniteFieldPolynomialRoots.exD v (padicEmbeddingPlaceChoice p).ind hf₁ h1
  rw [e] at h1 hg₁ hD
  have le1 : f₁ ≤ f := SemistableCompatibility.FrobeniusElementResidueDegree.sub_root hf.1 h1.1 fun ζ hζ g hg => hD.2 g hg ζ hζ
  have e2 : f = f₁ := le_antisymm (Nat.le_of_dvd h1.1 (hf.2 f₁ h1)) le1
  subst e2
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
  have mz : z ∈ LocalLiftingRing.OE E := Subring.mem_inf.2 ⟨hzE, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 hz.le⟩
  have mzi : z⁻¹ ∈ LocalLiftingRing.OE E := Subring.mem_inf.2 ⟨(show z⁻¹ ∈ E from inv_mem hzE), AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (by rw [norm_inv, hz, inv_one])⟩
  let a : (LocalLiftingRing.OE E)ˣ := ⟨⟨z⁻¹, mzi⟩, ⟨z, mz⟩, Subtype.ext (inv_mul_cancel₀ hz0), Subtype.ext (mul_inv_cancel₀ hz0)⟩
  obtain ⟨u, hu, huφ, hui, huc⟩ := LocalGlobalTorsion.T.GaloisCharacterChoice.ex_unr (E := E) inferInstance fd (padicEmbeddingPlaceChoice p).max hφ a
  have hloc : ∀ γ ∈ H, res (padicEmbeddingPlaceChoice p).j γ ∈ loc k (padicEmbeddingPlaceChoice p).P := fun γ hγ => by
    rw [← e] at hγ; exact hγ
  have hine : ∀ γ ∈ H, Deg γ 0 0 → res (padicEmbeddingPlaceChoice p).j γ ∈ Ine (padicEmbeddingPlaceChoice p).P ⊓ Gal k := fun γ hγ hd => by
    refine Subgroup.mem_inf.2 ⟨?_, (Subgroup.mem_inf.1 (hloc γ hγ)).2⟩
    intro x
    refine ((padicEmbeddingPlaceChoice p).ind _).2 ?_
    have := hd ((padicEmbeddingPlaceChoice p).j x) (LocalLiftingRing.B.norm_int _ x)
    rw [pow_zero, pow_one, pow_one] at this
    have e' : (((res (padicEmbeddingPlaceChoice p).j γ • x - x : Zb)) : Qb) = res (padicEmbeddingPlaceChoice p).j γ (x : Qb) - (x : Qb) := rfl
    rw [e', map_sub, res_spec]
    exact this
  have hu1 : u 1 = 1 := by
    have := hu 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact (mul_left_cancel (a := u 1) (by rw [mul_one]; exact this.symm))
  set vf : Γ p → Qp p := fun γ => ((u (res (padicEmbeddingPlaceChoice p).j γ) : LocalLiftingRing.OE E) : Qp p) with hvf_def
  have hvf : ∀ γ ∈ H, vf γ ∈ E ∧ ‖vf γ‖ = 1 := fun γ _ => unit_val _
  have hval : ∀ γ ∈ H, (((IntegralUnitCharacter.mkU H vf hvf γ : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) = vf γ :=
    fun γ hγ => IntegralUnitCharacter.mkUnit_val₂ hvf hγ
  refine ⟨IntegralUnitCharacter.mkU H vf hvf, ?_, fun γ hγ hd => ?_, fun γ hγ hd => ?_⟩
  · refine UnitValueMap.isContinuousRep_of_norm_sub_one_le hH ?_ (fun x hx y hy => ?_) fun k₀ => ?_
    · change (((IntegralUnitCharacter.mkU H vf hvf 1 : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) = 1
      rw [hval 1 (one_mem _)]
      simp [vf, hu1]
    · change (((IntegralUnitCharacter.mkU H vf hvf (x * y) : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) =
        (((IntegralUnitCharacter.mkU H vf hvf x : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) * (((IntegralUnitCharacter.mkU H vf hvf y : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p)
      rw [hval _ (mul_mem hx hy), hval x hx, hval y hy]
      simp only [vf, map_mul, hu _ (hloc x hx) _ (hloc y hy), Units.val_mul, Subring.coe_mul]
    · obtain ⟨N, fdN, hN⟩ := huc (‖(p : Qp p)‖ ^ k₀) (pow_pos PrincipalUnitRoots.norm_p_pos₃ _)
      obtain ⟨hop, heq, -⟩ := (PadicHodge.trans p).op (padicEmbeddingPlaceChoice p).P (padicEmbeddingPlaceChoice p).j N (padicEmbeddingPlaceChoice p).ind fdN
      refine ⟨localGaloisComap (padicEmbeddingPlaceChoice p).j N (padicEmbeddingPlaceChoice p).P, hop, fun g hg gH => ?_⟩
      rw [heq] at hg
      change ‖(((IntegralUnitCharacter.mkU H vf hvf g : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) : Qp p) - 1‖ ≤ _
      rw [hval g gH]
      exact hN _ (hloc g gH) hg
  · refine Units.ext (Subtype.ext ?_)
    rw [hval γ hγ]
    simp [vf, hui _ (hine γ hγ hd)]
  · rw [hval γ hγ]
    have dd := SemistableCompatibility.SemistableTwistWeilDeligne.deg_comp d₁ hd
    have hin : g₁⁻¹ * γ ∈ H := mul_mem (inv_mem hg₁) hγ
    have i1 := hui _ (hine _ hin dd)
    have e3 : res (padicEmbeddingPlaceChoice p).j γ = res (padicEmbeddingPlaceChoice p).j g₁ * res (padicEmbeddingPlaceChoice p).j (g₁⁻¹ * γ) := by
      rw [map_mul, map_inv, mul_inv_cancel_left]
    have e4 : u (res (padicEmbeddingPlaceChoice p).j γ) = u (res (padicEmbeddingPlaceChoice p).j g₁) := by
      rw [e3, hu _ (hloc g₁ hg₁) _ (hloc _ hin), i1, mul_one]
    have e5 : u (res (padicEmbeddingPlaceChoice p).j g₁) = a⁻¹ := by
      have := hu _ (hloc g₁ hg₁) _ (inv_mem (hloc g₁ hg₁))
      rw [mul_inv_cancel, hu1, huφ] at this
      exact eq_inv_of_mul_eq_one_left this.symm
    simp only [vf, e4, e5]
    rfl

end
end UnramifiedCharacterExistence
end PeriodModule
end
section

open PadicHodge

namespace PeriodModule
namespace RamifiedCharacterConstruction
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_eq {x A : Qp p} {e d f : ℕ} {a : ℤ} (he : 0 < e) (hf : 0 < f) (hA : ‖A‖ ^ e = ‖(p : Qp p)‖ ^ a)
    (hx : ‖x‖ ^ (f * e * d) = ‖(p : Qp p)‖ ^ (f * 1)) : ‖x ^ ((d : ℤ) * a)‖ = ‖A‖ := by
  have h1 : ‖x‖ ^ (e * d) = ‖(p : Qp p)‖ := by
    rw [mul_one, mul_assoc, pow_mul', ] at hx
    exact (pow_left_inj₀ (pow_nonneg (norm_nonneg _) _) (norm_nonneg _) hf.ne').1 hx
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) he.ne').1 ?_
  rw [hA, norm_zpow, ← h1, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
  congr 1
  push_cast; ring

end
end RamifiedCharacterConstruction

namespace RamifiedCharacterConstruction
noncomputable section
open scoped Classical

theorem ramChr_of (p : ℕ) [Fact p.Prime] (hL : EichlerShimuraIwahori.Laws p) (hS : EichlerShimuraIwahori.Slope1 p) (hD : PhiModuleTheory.T.DeRhamBasisLaws p) (hC : CrystallineCharacterLaws p) :
    RamChr p := by
  intro H f A E hH hf hA hE
  obtain ⟨e, a, e0, hea⟩ := UniformizerPowerApproximation.exists_norm_pow_eq_norm_p_zpow hA
  obtain ⟨H', hle, hH', hf', hrank⟩ := TotallyRamifiedExtension.ramExt hH hf (Nat.mul_pos hf.1.1 e0)
  obtain ⟨E₀, fE₀, hB₀⟩ := SemistableCompatibility.FiniteExtContainingConjugates.exists_big hH'
  set E₁ := E ⊔ E₀
  have fE₁ : FiniteDimensional ℚ_[p] E₁ := IntermediateField.finiteDimensional_sup E E₀
  have hB₁ : Big H' E₁ := fun c hc γ => le_sup_right (a := E) (hB₀ c hc γ)
  obtain ⟨ψ, hcr, hrp, hdbs⟩ := SingleWeightCrystallineCharacter.exists_crystalline_char_weight_one hD E₁ H' hH' hB₁ 1
  obtain ⟨Am, hAm⟩ := hL.ex 1 H' (chL ψ) f hf'.1 hcr
  have hx : EichlerShimuraIwahori.HasFrobeniusMatrix H' (chL ψ) f (Matrix.scalar (Fin 1) (Am 0 0)) := UnramifiedPowerCharacter.m1_scal Am ▸ hAm
  set x := Am 0 0
  have xE : x ∈ E₁ := CharacterPeriodGaloisAction.frobenius_eigenvalue_mem_field hL hH' hf'.1 hx
  have hsl := FrobeniusSlopePoint.slope_pt hS hH' hf'.1 hcr hx 1 1 (fun δ => by rw [Nat.cast_one]; exact hdbs δ)
  rw [hrank] at hsl
  set d := Module.finrank ℚ_[p] (IntermediateField.fixedField H)
  set t : ℤ := (d : ℤ) * a
  have hxt : ‖x ^ t‖ = ‖A‖ := RamifiedCharacterConstruction.norm_eq e0 hf.1.1 hea hsl
  have hA0 : 0 < ‖A‖ := norm_pos_iff.2 hA
  have hxt0 : x ^ t ≠ 0 := norm_pos_iff.1 (hxt ▸ hA0)
  set u := A / x ^ t
  have hu1 : ‖u‖ = 1 := by rw [norm_div, hxt, div_self hA0.ne']
  set E₂ := E₁ ⊔ IntermediateField.adjoin ℚ_[p] {A}
  have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {A}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral A)
  have fE₂ : FiniteDimensional ℚ_[p] E₂ := IntermediateField.finiteDimensional_sup _ _
  have h12 : E₁ ≤ E₂ := le_sup_left
  have huE : u ∈ E₂ := div_mem (le_sup_right (a := E₁) (IntermediateField.mem_adjoin_simple_self ℚ_[p] A))
    (zpow_mem (h12 xE) t)
  obtain ⟨χ, hχ⟩ := UnramifiedCharacterExistence.unrEx hH' hf' E₂ huE hu1
  have cχ : Classicality.IsCrystallineCharacter H' f χ u 0 := hC.unr E₂ H' f χ u fE₂ hf' hχ
  set e₁ : Γ p → ℤ := fun δ => if (∀ c : Qp p, (∀ h ∈ H', h c = c) → δ c = (1 : Γ p) c) then 1 else 0
  have cψ : Classicality.IsCrystallineCharacter H' f ψ x e₁ := ⟨hrp, hcr, hx, hdbs⟩
  have cψ₂ : Classicality.IsCrystallineCharacter H' f (UnitValueMap.extendCharacterValues h12 ψ) x e₁ :=
    hC.fld E₁ E₂ H' f ψ _ x e₁ fE₁ fE₂ (fun h _ => (show ∀ (v : (PadicHodge.OE E₂)ˣ) (w : (PadicHodge.OE E₁)ˣ),
      UnitValueMap.unitValue v = UnitValueMap.unitValue w → ((v : PadicHodge.OE E₂) : Qp p) = ((w : PadicHodge.OE E₁) : Qp p) from fun _ _ e => e) _ _
      (UnitValueMap.unitValue_extendCharacterValues h12 ψ h)) cψ
  have cη := hC.mul E₂ H' f _ χ (x ^ t) u (t • e₁) 0 (hC.zpow E₂ H' f _ x e₁ t cψ₂) cχ
  rw [mul_div_cancel₀ A hxt0] at cη
  refine ⟨H', E₂, _, _, hle, hH', hf', le_trans le_sup_left h12, fE₂,
    fun c hc γ => h12 (hB₁ c hc γ), cη, fun δ δ' hs => ?_⟩
  have hc : (∀ c : Qp p, (∀ h ∈ H', h c = c) → δ c = (1 : Γ p) c) ↔
      (∀ c : Qp p, (∀ h ∈ H', h c = c) → δ' c = (1 : Γ p) c) :=
    ⟨fun h c hc => (hs c hc).symm.trans (h c hc), fun h c hc => (hs c hc).trans (h c hc)⟩
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, add_zero, smul_eq_mul, e₁, hc]

end
end RamifiedCharacterConstruction
end PeriodModule
end
section

namespace PeriodModule

theorem ramChr (p : ℕ) [Fact p.Prime] : RamChr p :=
  RamifiedCharacterConstruction.ramChr_of p (EichlerShimuraIwahori.laws_holds p) (EichlerShimuraIwahori.slope1T p) (PhiModuleTheory.T.deRhamBasis_laws p) (chrLw p)

end PeriodModule
end
section

open PadicHodge

namespace PeriodModule
namespace WeightZeroUnramifiedCharacter
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem beta_norm {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ} {ψ : Γ p → (OE E)ˣ} {β : Qp p}
    (hH : IsOpen (H : Set (Γ p))) (hf : RDx H f) (hc : Classicality.IsCrystallineCharacter H f ψ β 0) : ‖β‖ = 1 := by
  obtain ⟨-, hcr, hfm, hdb⟩ := hc
  have := PadicHodge.fin_fixed H hH
  have h1 := FrobeniusSlopePoint.slope_pt (EichlerShimuraIwahori.slope1T p) hH hf.1 hcr hfm 0 1 (fun δ => by
    simp only [Nat.cast_zero, ite_self]; exact hdb δ)
  rw [mul_zero, pow_zero] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Module.finrank_pos.ne').1 h1

theorem unr_main {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {f : ℕ} {ψ : Γ p → (OE E)ˣ}
    {β : Qp p} (hB : Big H E) (hH : IsOpen (H : Set (Γ p))) (hf : RDx H f) (hc : Classicality.IsCrystallineCharacter H f ψ β 0) :
    ∃ χ : Γ p → (OE E)ˣ, IsUnramifiedCharWithValue₂ H f χ β ∧ ∀ h ∈ H, ψ h = χ h := by
  have hβE : β ∈ E := CharacterPeriodGaloisAction.frobenius_eigenvalue_mem_field (EichlerShimuraIwahori.laws_holds p) hH hf.1 hc.2.2.1
  have hβ1 := beta_norm hH hf hc
  have hβ0 : β ≠ 0 := norm_ne_zero_iff.1 (by rw [hβ1]; exact one_ne_zero)
  obtain ⟨χ, hχ⟩ := UnramifiedCharacterExistence.unrEx hH hf E hβE hβ1
  have L := chrLw p
  have cu := L.unr E H f χ β inferInstance hf hχ
  have ci := L.zpow E H f χ β 0 (-1) cu
  have cm := L.mul E H f ψ (χ ^ (-1 : ℤ)) β (β ^ (-1 : ℤ)) 0 ((-1 : ℤ) • 0) hc ci
  rw [show β * β ^ (-1 : ℤ) = 1 by rw [zpow_neg_one, mul_inv_cancel₀ hβ0],
    show (0 : Γ p → ℤ) + (-1 : ℤ) • 0 = 0 by simp] at cm
  have U := crysUniq p hB hH hf cm
  refine ⟨χ, hχ, fun h hh => ?_⟩
  have := U h hh
  rw [Pi.mul_apply, Pi.pow_apply, zpow_neg_one] at this
  exact mul_inv_eq_one.1 this

end
end WeightZeroUnramifiedCharacter

theorem crysUnr (p : ℕ) [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)} {f : ℕ}
    {ψ : Γ p → (OE E)ˣ} {β : Qp p} (hB : Big H E) (hH : IsOpen (H : Set (Γ p))) (hf : RDx H f)
    (hc : Classicality.IsCrystallineCharacter H f ψ β 0) : (∃ χ : Γ p → (OE E)ˣ, IsUnramifiedCharWithValue₂ H f χ β ∧ ∀ h ∈ H, ψ h = χ h) ∧
      ∀ h ∈ H, Deg h 0 0 → ψ h = 1 := by
  obtain ⟨χ, hχ, he⟩ := WeightZeroUnramifiedCharacter.unr_main hB hH hf hc
  exact ⟨⟨χ, hχ, he⟩, fun h hh hd => (he h hh).trans (hχ.2.1 h hh hd)⟩

end PeriodModule
end
