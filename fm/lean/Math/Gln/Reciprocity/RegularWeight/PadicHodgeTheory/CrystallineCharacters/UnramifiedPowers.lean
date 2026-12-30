import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.CharacterLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeRhamRestriction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.ResidueDegreeElements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.TorsionFreeQuotient
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
section

open PadicHodge Filter Topology

namespace PeriodModule
namespace UnramifiedIntegralCharacter
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PrincipalUnitRoots PadicExponentPower UnramifiedPowerCharacter UnitValueMap

theorem exists_unramified_crystalline_character (hL : EichlerShimuraIwahori.Laws p) {E : PadicCoeffField p} {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f t : ℕ}
    (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (hf' : EichlerShimuraIwahori.ResidueFieldDegreeDivides H (f * t)) {g₀ : Γ p} (hg₀ : g₀ ∈ H) (hd : Deg g₀ 0 (f * t))
    {c₁ : Qp p} (hE : c₁ ∈ E) (hc₁' : ‖c₁ - 1‖ ≤ ‖(p : Qp p)‖) :
    ∃ χ : Γ p → (OE E)ˣ, CharacterGroupOperations.IsCrystallineCharacter₂ H f χ ((c₁ ^ (f * t))⁻¹) 0 ∧
      Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((χ h : (OE E)ˣ) : OE E)) ∧
      ∀ g ∈ H, ‖unitValue (χ g) - 1‖ ≤ ‖c₁ - 1‖ := by
  have := IntermediateField.adjoin.finiteDimensional (K := ℚ_[p]) (Algebra.IsIntegral.isIntegral c₁)
  have hle : adjoinSingleField c₁ ≤ E := IntermediateField.adjoin_simple_le_iff.2 hE
  have rep := isRep_unramifiedCharUnit hc₁' hH
  have unr := unramifiedCharUnit_unramified hc₁' H
  have cr := PadicHodge.crystalline_weight_zero_of_unramified p 1 H _ rep unr
  obtain ⟨A, hA⟩ := hL.ex 1 H _ f hf cr.1
  rw [m1_scal A] at hA
  have hU := hL.unr 1 H _ (f * t) g₀ hf' rep unr hg₀ hd
  rw [m1_scal (chL (unramifiedCharUnit hc₁') g₀).val, CharacterGroupOperations.charRep_val] at hU
  simp only [Matrix.diagonal_apply_eq] at hU
  rw [unramifiedCharUnit_val, unramifiedCharValue_frobenius hc₁' hd] at hU
  have ea : A 0 0 ^ t = (c₁ ^ (f * t))⁻¹ := NearTrivialCharacterContinuity.frobeniusMatrix_scalar_unique hL hH hf' (NearTrivialCharacterContinuity.frobeniusMatrix_scalar_pow hA t) hU
  have ch : CharacterGroupOperations.IsCrystallineCharacter₂ H f (unramifiedCharUnit hc₁') (A 0 0) 0 := ⟨cr.1, hA, fun δ => by simpa using NearTrivialCharacterContinuity.dbs_weight_zero_of_unramified cr.1 cr.2 δ⟩
  have near : ∀ g, ‖unramifiedCharValue c₁ g ^ t - 1‖ ≤ ‖unramifiedCharValue c₁ g - 1‖ := fun g => IntegralUnitCharacter.nrm_pow (norm_unramifiedCharValue hc₁' g).le t
  have rp0 : Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => (((unramifiedCharUnit hc₁' ^ t) h : (OE (adjoinSingleField c₁))ˣ) : OE (adjoinSingleField c₁))) := by
    refine IntegralUnitCharacter.isContinuousRep_of_continuous_char H hH _ (Units.ext (Subtype.ext ?_)) (fun a _ b _ => Units.ext (Subtype.ext ?_)) fun k => ?_
    · rw [unramifiedCharUnit_pow_val, unramifiedCharValue_one hc₁', one_pow]; rfl
    · rw [Units.val_mul, Subalgebra.coe_mul, unramifiedCharUnit_pow_val, unramifiedCharUnit_pow_val, unramifiedCharUnit_pow_val, unramifiedCharValue_mul hc₁', mul_pow]
    · obtain ⟨U, hU, h⟩ := exists_open_norm_unramifiedCharValue_sub_one_le hc₁' k
      refine ⟨U, hU, fun g hg _ => ?_⟩
      rw [unramifiedCharUnit_pow_val, ← npQ]
      exact (near g).trans (h g hg)
  refine ⟨extendCharacterValues hle (unramifiedCharUnit hc₁' ^ t), isCrystallineCharacter_extendCharacterValues hle (ea ▸ isCrystallineCharacter_pow_weight_zero hH ch t), isContinuousRep_extendCharacterValues hH hle rp0, fun g _ => ?_⟩
  rw [unitValue_extendCharacterValues]
  change ‖((((unramifiedCharUnit hc₁' ^ t) g : (OE (adjoinSingleField c₁))ˣ) : OE (adjoinSingleField c₁)) : Qp p) - 1‖ ≤ _
  rw [unramifiedCharUnit_pow_val]
  exact (near g).trans (norm_unramifiedCharValue_sub_one_le hc₁' g)

end
end UnramifiedIntegralCharacter
end PeriodModule
end
section

open PadicHodge Filter Topology

namespace PeriodModule
namespace CrystallineCharacterField
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PrincipalUnitRoots UnitValueMap

open scoped Classical in
theorem setupE (hL : EichlerShimuraIwahori.Laws p) (hS : EichlerShimuraIwahori.Slope1 p) (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p))
    (f : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p) (hB : PeriodModule.Big H E) (hD : Classicality.EmbeddingRepresentatives H f T π) :
    ∃ (M₀ J : ℕ) (ψ : Γ p → Γ p → (OE E)ˣ) (x : Γ p → Qp p), 0 < M₀ ∧ 0 < J ∧
      (∀ δ, CharacterGroupOperations.IsCrystallineCharacter₂ H f (ψ δ) (x δ) (fun δ' => if Classicality.SameFixedFieldEmbedding H δ' δ then (M₀ : ℤ) else 0)) ∧
      (∀ δ, Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((ψ δ h : (OE E)ˣ) : OE E))) ∧
      (∀ δ, ∀ h ∈ H, ‖unitValue (ψ δ h) - 1‖ ≤ ‖(p : Qp p)‖ ^ 2) ∧ (∀ δ, x δ ∈ E) ∧
      (∀ δ ∈ T, π δ ≠ 0 ∧ ‖(x δ / π δ ^ M₀) ^ J - 1‖ < 1) := by
  have hH := hD.op
  have hRD := hD.rd.1
  obtain ⟨M₀, M₀pos, hψ⟩ := CrystallineCharacterOverBase.exists_char_deRham_weight_over_base (PhiModuleTheory.T.deRhamBasis_laws p) E H hH hB
  choose ψ hψ using hψ
  have hx : ∀ δ, ∃ x : Qp p, EichlerShimuraIwahori.HasFrobeniusMatrix H (chL (ψ δ)) f (Matrix.scalar (Fin 1) x) := fun δ => by
    obtain ⟨A, hA⟩ := hL.ex 1 H _ f hRD (hψ δ).1
    exact ⟨A 0 0, UnramifiedPowerCharacter.m1_scal A ▸ hA⟩
  choose x hx using hx
  have hcard := FrobeniusSlopePoint.card_T hH hD.rep
  obtain ⟨δ₁, hδ₁, -⟩ := hD.rep 1
  have Tne : 0 < T.card := Finset.card_pos.2 ⟨δ₁, hδ₁.1⟩
  have nπ : ∀ δ ∈ T, 0 < ‖π δ‖ := fun δ hδ => by
    have h2 := hD.abs δ hδ
    by_contra h0
    have : ‖π δ‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
    rw [this, zero_pow Tne.ne'] at h2
    exact (pow_pos (PrincipalUnitRoots.norm_p_pos₃ (p := p)) f).ne' h2.symm
  have nx : ∀ δ ∈ T, ‖x δ‖ = ‖π δ‖ ^ M₀ := fun δ hδ => by
    have h1 := FrobeniusSlopePoint.slope_pt hS hH hRD (hψ δ).1 (hx δ) M₀ δ (hψ δ).2.2.2
    have h2 := hD.abs δ hδ
    rw [← hcard] at h1
    refine (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _) Tne.ne').1 ?_
    rw [h1, pow_mul, ← h2]; ring
  have nu : ∀ δ ∈ T, ‖x δ / π δ ^ M₀‖ = 1 := fun δ hδ => by
    rw [norm_div, norm_pow, nx δ hδ, div_self (pow_pos (nπ δ hδ) _).ne']
  have hj : ∀ δ ∈ T, ∃ j, 0 < j ∧ ‖(x δ / π δ ^ M₀) ^ j - 1‖ < 1 := fun δ hδ => FrobeniusSlopePoint.unit_pow (nu δ hδ)
  choose! j hj0 hj using hj
  refine ⟨M₀, ∏ δ ∈ T, j δ, ψ, x, M₀pos, Finset.prod_pos hj0,
    fun δ => ⟨(hψ δ).1, hx δ, (hψ δ).2.2.2⟩, fun δ => (hψ δ).2.1, fun δ h hh => ?_,
    fun δ => CharacterPeriodGaloisAction.frobenius_eigenvalue_mem_field hL hH hRD (hx δ), fun δ hδ => ⟨?_, ?_⟩⟩
  · have := (p_pow_dvd_integers_iff_norm_le E 2 _).1 ((hψ δ).2.2.1 h hh)
    simpa [npQ] using this
  · exact norm_pos_iff.1 (nπ δ hδ)
  · obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem j hδ
    rw [hm, pow_mul]
    exact (IntegralUnitCharacter.nrm_pow (by rw [norm_pow, nu δ hδ, one_pow]) m).trans_lt (hj δ hδ)

end
end CrystallineCharacterField
end PeriodModule
end
section

open PadicHodge Filter Topology

namespace PeriodModule
namespace CrystallineCharacterStep
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PrincipalUnitRoots UnitValueMap CharacterLimitStep

open scoped Classical in
theorem stepE (hL : EichlerShimuraIwahori.Laws p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)}
    (hH : IsOpen (H : Set (Γ p))) {f t : ℕ} {T : Finset (Γ p)} {π : Γ p → Qp p}
    (rep : ∀ δ, ∃! δ', δ' ∈ T ∧ Classicality.SameFixedFieldEmbedding H δ δ') (hRD : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (hRD' : EichlerShimuraIwahori.ResidueFieldDegreeDivides H (f * t)) {g₀ : Γ p}
    (hg₀ : g₀ ∈ H) (hd : Deg g₀ 0 (f * t)) {M₀ J : ℕ} {ψ : Γ p → Γ p → (OE E)ˣ} {x : Γ p → Qp p}
    (chr : ∀ δ, CharacterGroupOperations.IsCrystallineCharacter₂ H f (ψ δ) (x δ) (fun δ' => if Classicality.SameFixedFieldEmbedding H δ' δ then (M₀ : ℤ) else 0))
    (rpψ : ∀ δ, Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((ψ δ h : (OE E)ˣ) : OE E)))
    (nψ : ∀ δ, ∀ h ∈ H, ‖unitValue (ψ δ h) - 1‖ ≤ ‖(p : Qp p)‖ ^ 2) (xE : ∀ δ, x δ ∈ E) (πE : ∀ δ ∈ T, π δ ∈ E)
    (πne : ∀ δ ∈ T, π δ ≠ 0) {a k : ℕ} (hk : a + 1 ≤ k)
    (hv : ∀ δ ∈ T, ‖((x δ / π δ ^ M₀) ^ J) ^ p ^ k - 1‖ ≤ ‖(p : Qp p)‖ ^ (a + 1))
    {d : Γ p → ℤ} (hs : ∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → d δ = d δ') :
    ∃ Θ : Γ p → (OE E)ˣ,
      Classicality.IsCrystallineCharacter H f Θ (∏ δ ∈ T, π δ ^ (((M₀ * (J * (f * t) * p ^ k) : ℕ) : ℤ) * d δ))
        (fun δ => ((M₀ * (J * (f * t) * p ^ k) : ℕ) : ℤ) * d δ) ∧
      ∀ h ∈ H, (p : OE E) ^ a ∣ ((Θ h : (OE E)ˣ) : OE E) - 1 := by
  set r := ‖(p : Qp p)‖ ^ (a + 1) with hr_def
  have r0 : 0 ≤ r := pow_nonneg (norm_nonneg _) _
  have r1 : r < 1 := pow_lt_one₀ (norm_nonneg _) norm_p_lt_one₃ (Nat.succ_ne_zero a)
  set n : Γ p → ℤ := fun δ => ((J * (f * t) * p ^ k : ℕ) : ℤ) * d δ with hn
  set u : Γ p → Qp p := fun δ => x δ / π δ ^ M₀ with hu
  set w : Γ p → Qp p := fun δ => u δ ^ (((J * p ^ k : ℕ) : ℤ) * d δ) with hw
  set V := ∏ δ ∈ T, w δ with hV
  have nV : ‖V - 1‖ ≤ r := prod_near T _ (fun δ hδ => by
    simp only [hw, zpow_natCast_mul_mul]
    exact (zpow_near ((hv δ hδ).trans_lt r1) _).trans (hv δ hδ)) r0 r1
  have V1 : ‖V‖ = 1 := nrm_eq (nV.trans_lt r1)
  have V0 : V ≠ 0 := norm_ne_zero_iff.1 (by rw [V1]; exact one_ne_zero)
  have VE : V ∈ E := prod_mem fun δ hδ => zpow_mem (div_mem (xE δ) (pow_mem (πE δ hδ) _)) _
  have hc₁ : ‖V - 1‖ ≤ ‖(p : Qp p)‖ := nV.trans (pow_le_of_le_one (norm_nonneg _) norm_p_lt_one₃.le (Nat.succ_ne_zero a))
  obtain ⟨χ, hχ, rpχ, nχ⟩ := UnramifiedIntegralCharacter.exists_unramified_crystalline_character hL hH hRD hRD' hg₀ hd VE hc₁
  have hΨ := CharacterGroupOperations.isCrystallineCharacter_prod H f hH (fun δ => ψ δ ^ n δ) (fun δ => x δ ^ n δ)
    (fun δ δ' => n δ * (if Classicality.SameFixedFieldEmbedding H δ' δ then (M₀ : ℤ) else 0)) (fun δ => isCrystallineCharacter_zpow hH (chr δ) (n δ)) T
  beta_reduce at hΨ
  have tot := CharacterGroupOperations.isCrystallineCharacter_mul hΨ hχ
  have ex : ∀ δ ∈ T, x δ ^ n δ = w δ ^ (f * t) * π δ ^ (((M₀ * (J * (f * t) * p ^ k) : ℕ) : ℤ) * d δ) := fun δ hδ => by
    have : x δ = u δ * π δ ^ M₀ := (div_mul_cancel₀ _ (pow_ne_zero _ (πne δ hδ))).symm
    rw [this, mul_zpow, ← zpow_natCast (π δ) M₀, ← zpow_mul, hw, ← zpow_natCast, ← zpow_mul]
    congr 2
    · simp only [hn]; push_cast; ring
    · simp only [hn]; push_cast; ring
  have ev : (∏ δ ∈ T, x δ ^ n δ) * (V ^ (f * t))⁻¹ =
      ∏ δ ∈ T, π δ ^ (((M₀ * (J * (f * t) * p ^ k) : ℕ) : ℤ) * d δ) := by
    rw [Finset.prod_congr rfl ex, Finset.prod_mul_distrib, Finset.prod_pow, ← hV]
    have : V ^ (f * t) * (V ^ (f * t))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ V0)
    linear_combination (∏ δ ∈ T, π δ ^ (((M₀ * (J * (f * t) * p ^ k) : ℕ) : ℤ) * d δ)) * this
  have wt : (∑ δ ∈ T, fun δ' => n δ * (if Classicality.SameFixedFieldEmbedding H δ' δ then (M₀ : ℤ) else 0)) + 0 =
      fun δ => ((M₀ * (J * (f * t) * p ^ k) : ℕ) : ℤ) * d δ := by
    funext δ'
    obtain ⟨r', ⟨hr', hsr⟩, huq⟩ := rep δ'
    rw [Pi.add_apply, Pi.zero_apply, add_zero, Finset.sum_apply,
      Finset.sum_eq_single_of_mem r' hr' (fun b hb hne => by rw [if_neg (fun h => hne (huq b ⟨hb, h⟩)), mul_zero]),
      if_pos hsr, hs δ' r' hsr]
    simp only [hn]; push_cast; ring
  rw [ev, wt] at tot
  refine ⟨(∏ δ ∈ T, ψ δ ^ n δ) * χ, ⟨isContinuousRep_char_mul hH (isContinuousRep_char_prod hH T n rpψ) rpχ, tot.1, tot.2.1, tot.2.2⟩, fun h hh => ?_⟩
  refine (p_pow_dvd_integers_iff_norm_le E a _).2 ?_
  rw [← npQ]
  push_cast
  change ‖unitValue (((∏ δ ∈ T, ψ δ ^ n δ) * χ) h) - 1‖ ≤ _
  change ‖unitValue ((∏ δ ∈ T, ψ δ ^ n δ) h * χ h) - 1‖ ≤ _
  rw [unitValue_mul, uval_prod_zpow]
  have bΨ : ‖∏ δ ∈ T, unitValue (ψ δ h) ^ n δ - 1‖ ≤ r :=
    prod_near T _ (fun δ _ => by
      simp only [hn, zpow_natCast_mul_mul]
      exact (norm_pow_pow_zpow_sub_one_le (nψ δ h hh) (J * (f * t)) k (d δ)).trans (pow_le_pow_of_le_one (norm_nonneg _) norm_p_lt_one₃.le hk))
      r0 r1
  exact (mul_near bΨ ((nχ h hh).trans nV) r1).trans (pow_le_pow_of_le_one (norm_nonneg _) norm_p_lt_one₃.le a.le_succ)

end
end CrystallineCharacterStep
end PeriodModule
end
section

open PadicHodge Filter Topology

namespace PeriodModule

theorem chrDir (p : ℕ) [Fact p.Prime] : ChrDir p := by
  intro E _ H f a T π hB hD hπE
  have hL := EichlerShimuraIwahori.laws_holds p
  have hS := EichlerShimuraIwahori.slope1T p
  have hH := hD.op
  have hRD := hD.rd.1
  obtain ⟨M₀, J, ψ, x, M₀pos, J0, chr, rpψ, nψ, xE, hT⟩ := CrystallineCharacterField.setupE hL hS E H f T π hB hD
  obtain ⟨g₀, hg₀, f', f'0, hd⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open hH
  have hRD' := UnitValueMap.residueDegree_of_frobenius hg₀ f'0 hd
  obtain ⟨t, rfl⟩ := hD.rd.2 f' hRD'
  have hk : ∀ δ ∈ T, ∃ k₀, ∀ k ≥ k₀,
      ‖((x δ / π δ ^ M₀) ^ J) ^ p ^ k - 1‖ ≤ ‖(p : Qp p)‖ ^ (a + 1) :=
    fun δ hδ => PrincipalUnitRoots.eventually_norm_pow_p_pow_sub_one_le (hT δ hδ).2 _
  choose! kk hkk using hk
  set k := max (a + 1) (T.sup kk) with hk_def
  have ft0 : 0 < f * t := hRD'.1
  refine ⟨M₀ * (J * (f * t) * p ^ k), Nat.mul_pos M₀pos (Nat.mul_pos (Nat.mul_pos J0 ft0)
    (pow_pos (Fact.out : p.Prime).pos _)), fun d hs => ?_⟩
  exact CrystallineCharacterStep.stepE hL hH hD.rep hRD hRD' hg₀ hd chr rpψ nψ xE hπE (fun δ hδ => (hT δ hδ).1)
    (le_max_left _ _) (fun δ hδ => hkk δ hδ k ((Finset.le_sup hδ).trans (le_max_right _ _))) hs

end PeriodModule
end
section

open PadicHodge

namespace PeriodModule
namespace UnramifiedCharacterCrystalline
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open UnitValueMap

theorem crys_mul {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ} {η η' : Γ p → (OE E)ˣ} {A A' : Qp p}
    {e e' : Γ p → ℤ} (h : Classicality.IsCrystallineCharacter H f η A e) (h' : Classicality.IsCrystallineCharacter H f η' A' e') :
    Classicality.IsCrystallineCharacter H f (η * η') (A * A') (e + e') :=
  ⟨isContinuousRep_char_mul h.1.op h.1 h'.1, CharacterGroupOperations.isCrystallineCharacter_mul (h.2 : CharacterGroupOperations.IsCrystallineCharacter₂ H f η A e) (h'.2 : CharacterGroupOperations.IsCrystallineCharacter₂ H f η' A' e')⟩

theorem crys_zpow {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ} {η : Γ p → (OE E)ˣ} {A : Qp p} {e : Γ p → ℤ}
    (h : Classicality.IsCrystallineCharacter H f η A e) (n : ℤ) : Classicality.IsCrystallineCharacter H f (η ^ n) (A ^ n) (n • e) := by
  have c := isCrystallineCharacter_zpow h.1.op (h.2 : CharacterGroupOperations.IsCrystallineCharacter₂ H f η A e) n
  refine ⟨isContinuousRep_char_zpow h.1.op h.1 n, ?_⟩
  have e1 : (n • e) = fun δ => n * e δ := funext fun δ => by simp
  rw [e1]; exact c

theorem character_rep_eq_of_uval_eq {E E' : PadicCoeffField p} {η : Γ p → (OE E)ˣ} {η' : Γ p → (OE E')ˣ} {g : Γ p}
    (h : unitValue (η' g) = unitValue (η g)) : chL η' g = chL η g :=
  Units.ext (by rw [CharacterGroupOperations.charRep_val, CharacterGroupOperations.charRep_val]; exact congrArg _ (funext fun _ => h))

theorem crys_fld {E E' : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ} {η : Γ p → (OE E)ˣ} {η' : Γ p → (OE E')ˣ}
    {A : Qp p} {e : Γ p → ℤ} (hv : ∀ h ∈ H, unitValue (η' h) = unitValue (η h)) (h : Classicality.IsCrystallineCharacter H f η A e) :
    Classicality.IsCrystallineCharacter H f η' A e := by
  obtain ⟨hr, ⟨⟨-, hm, hc⟩, W, hW⟩, ⟨W', hW1, hW2⟩, hd⟩ := h
  have he : ∀ g ∈ H, chL η' g = chL η g := fun g hg => character_rep_eq_of_uval_eq (hv g hg)
  refine ⟨isContinuousRep_of_norm_sub_one_le hr.op ?_ (fun a ha b hb => ?_) fun k => ?_,
    ⟨⟨hr.op, fun a ha b hb => ?_, hc.congr fun g hg => ?_⟩, W, fun g hg => ?_⟩,
    ⟨W', fun g hg => ?_, hW2⟩, fun δ => ?_⟩
  · rw [hv 1 H.one_mem]; exact unitValue_char_one hr
  · rw [hv _ (H.mul_mem ha hb), hv a ha, hv b hb]; exact unitValue_char_mul hr ha hb
  · obtain ⟨U, hU, h⟩ := exists_open_norm_unitValue_sub_one_le hr k
    exact ⟨U, hU, fun g hg gH => by rw [hv g gH]; exact h g hg gH⟩
  · rw [he _ (H.mul_mem ha hb), he a ha, he b hb]; exact hm a ha b hb
  · simp only [he g hg]
  · rw [act, he g hg]; exact hW g hg
  · rw [act, he g hg]; exact hW1 g hg
  · obtain ⟨U, M, hU, hM⟩ := hd δ
    exact ⟨U ⊓ H, M, hU.inter hr.op, fun g hg => by rw [he g hg.2]; exact hM g hg.1⟩

theorem rep_of {E : PadicCoeffField p} {H : Subgroup (Γ p)} {u : Γ p → (OE E)ˣ}
    (hr : Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((u h : (OE E)ˣ) : OE E))) : IsRepL H (chL u) := by
  refine isLocalRep_diagonal_iff.2 ⟨hr.op, fun _ => ⟨fun a ha b hb => Units.ext ?_, ?_⟩⟩
  · simp only [Units.coe_map, Units.val_mul]
    change unitValue (u (a * b)) = unitValue (u a) * unitValue (u b)
    exact unitValue_char_mul hr ha hb
  · refine (NearTrivialCharacterContinuity.continuousOn_of_close_to_one (fun a ha b hb => unitValue_char_mul hr ha hb) (fun g _ => (norm_uval_eq_one (u g)).le)
      fun k => exists_open_norm_unitValue_sub_one_le hr k).congr fun g _ => ?_
    rfl

theorem crys_unr {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ} {u : Γ p → (OE E)ˣ} {z : Qp p}
    (hf : RDx H f) (hu : IsUnramifiedCharWithValue₂ H f u z) : Classicality.IsCrystallineCharacter H f u z 0 := by
  obtain ⟨hr, hi, hz⟩ := hu
  have hr : Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((u h : (OE E)ˣ) : OE E)) := hr
  have rep := rep_of hr
  have unr : ∀ g ∈ H, Deg g 0 0 → chL u g = 1 := fun g hg hd =>
    Units.ext (by rw [CharacterGroupOperations.charRep_val, hi g hg hd]; ext i j; fin_cases i; fin_cases j; simp)
  have cr := PadicHodge.crystalline_weight_zero_of_unramified p 1 H _ rep unr
  obtain ⟨F, hF, hdF⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hr.op hf
  have hU := (EichlerShimuraIwahori.laws_holds p).unr 1 H _ f F hf.1 rep unr hF hdF
  rw [UnramifiedPowerCharacter.m1_scal (chL u F).val, CharacterGroupOperations.charRep_val] at hU
  simp only [Matrix.diagonal_apply_eq] at hU
  rw [hz F hF hdF] at hU
  exact ⟨hr, cr.1, hU, fun δ => NearTrivialCharacterContinuity.dbs_weight_zero_of_unramified cr.1 cr.2 δ⟩

end
end UnramifiedCharacterCrystalline
end PeriodModule
end
section

open PadicHodge PadicHodge.V

namespace PeriodModule
namespace FrobeniusPowerValues
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem frob_pow (f₁ : ℕ) (g : Γ p) :
    ∃ m : ℕ, ∀ β : Fl p, β ^ p ^ f₁.factorial = β → σF g β = β ^ p ^ m := by
  classical
  let _ : Fintype (AdditiveHomProportionality.Kq p f₁) := Fintype.ofFinite _
  let _ : Field (AdditiveHomProportionality.Kq p f₁) := Fintype.fieldOfDomain _
  let _ : Algebra (ZMod p) (AdditiveHomProportionality.Kq p f₁) := ZMod.algebra _ p
  let e : AdditiveHomProportionality.Kq p f₁ ≃+* AdditiveHomProportionality.Kq p f₁ := RingEquiv.ofRingHom (AdditiveHomProportionality.σK f₁ g) (AdditiveHomProportionality.σK f₁ g⁻¹)
    (RingHom.ext fun x => by rw [RingHom.comp_apply, ← AdditiveHomProportionality.σK_mul, mul_inv_cancel, AdditiveHomProportionality.σK_one]; rfl)
    (RingHom.ext fun x => by rw [RingHom.comp_apply, ← AdditiveHomProportionality.σK_mul, inv_mul_cancel, AdditiveHomProportionality.σK_one]; rfl)
  let ψ : AdditiveHomProportionality.Kq p f₁ ≃ₐ[ZMod p] AdditiveHomProportionality.Kq p f₁ := AlgEquiv.ofRingEquiv (f := e) fun x =>
    RingHom.congr_fun (RingHom.ext_zmod ((e : AdditiveHomProportionality.Kq p f₁ →+* AdditiveHomProportionality.Kq p f₁).comp (algebraMap _ _))
      (algebraMap (ZMod p) (AdditiveHomProportionality.Kq p f₁))) x
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p) (AdditiveHomProportionality.Kq p f₁)).2 ψ
  refine ⟨n.1, fun β hβ => ?_⟩
  have h1 := congrArg (fun a : AdditiveHomProportionality.Kq p f₁ ≃ₐ[ZMod p] AdditiveHomProportionality.Kq p f₁ => ((a ⟨β, hβ⟩ : AdditiveHomProportionality.Kq p f₁) : Fl p)) hn
  simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card] at h1
  rw [show σF g β = ((ψ ⟨β, hβ⟩ : AdditiveHomProportionality.Kq p f₁) : Fl p) from rfl, ← h1]
  rfl

theorem frob_iter {F : Γ p} {f : ℕ} (hd : Deg F 0 f) (s : ℕ) :
    ∀ β : Fl p, IsFrobeniusPeriodic β → σF (F ^ s) β ^ p ^ (f * s) = β := by
  induction s with
  | zero => intro β _; simp [σF_one]
  | succ s ih =>
    intro β hβ
    rw [pow_succ F s, σF_mul, mul_add, mul_one, pow_add, pow_mul (σF (F ^ s) (σF F β)), ih _ (hβ.σ F)]
    exact UnramifiedPowerFrobenius.fix_f hd hβ

theorem val_pow {E : PadicCoeffField p} {H : Subgroup (Γ p)} {u : Γ p → (OE E)ˣ}
    (hr : Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((u h : (OE E)ˣ) : OE E))) {F : Γ p} (hF : F ∈ H)
    (h1 : UnitValueMap.unitValue (u F) = 1) (s : ℕ) : UnitValueMap.unitValue (u (F ^ s)) = 1 := by
  induction s with
  | zero => rw [pow_zero]; exact UnitValueMap.unitValue_char_one hr
  | succ s ih => rw [pow_succ, UnitValueMap.unitValue_char_mul hr (pow_mem hF s) hF, ih, h1, one_mul]

theorem unr_one {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ} {u : Γ p → (OE E)ˣ}
    (hf : RDx H f) (hu : IsUnramifiedCharWithValue₂ H f u 1) : ∀ h ∈ H, u h = 1 := by
  obtain ⟨hr, hi, hz⟩ := hu
  have hr : Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((u h : (OE E)ˣ) : OE E)) := hr
  have hH := hr.op
  have rep := UnramifiedCharacterCrystalline.rep_of hr
  have f0 := hf.1.1
  obtain ⟨F, hF, hdF⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hH hf
  have hF1 : UnitValueMap.unitValue (u F) = 1 := hz F hF hdF
  obtain ⟨r, hrF, hrH, hdist⟩ := TiltResidueGenerator.ex_gen hH hf
  have hrf : r ^ p ^ f = r := TiltResidueGenerator.pow_f hH hf.1 hrF hrH
  intro g hg
  have key : ∀ k : ℕ, ‖UnitValueMap.unitValue (u g) - 1‖ ≤ ‖(p : Qp p)‖ ^ k := by
    intro k
    obtain ⟨f₀, hf₀⟩ := exists_Zf_inter_subset_of_isOpen hH (CharacterMatrixEntry.isOpen_characterCongruenceSubgroup rep k) fun x hx hd =>
      show x ∈ H ∧ _ from ⟨hx, by rw [hi x hx hd]; simp [(CharacterMatrixEntry.p_pos (p := p) k).le]⟩
    obtain ⟨m, hm⟩ := frob_pow (f₀ + f) g
    obtain ⟨c, hc⟩ : f ∣ (f₀ + f).factorial := Nat.dvd_factorial f0 (by omega)
    have hrq : r ^ p ^ (f₀ + f).factorial = r := by rw [hc]; exact pow_fix hrf c
    have hrm : r ^ p ^ m = r := (hm r hrq).symm.trans (hrH g hg)
    have ht : m % f = 0 := by
      by_contra h0
      have e0 : m = f * (m / f) + m % f := (Nat.div_add_mod m f).symm
      rw [e0, pow_add, pow_mul r, pow_fix hrf] at hrm
      exact hdist 0 (m % f) (Nat.pos_of_ne_zero h0) (Nat.mod_lt m f0) (by rw [pow_zero, pow_one, hrm])
    have hs : m = f * (m / f) := by
      have := Nat.div_add_mod m f
      rw [ht, add_zero] at this
      exact this.symm
    obtain ⟨s, rfl⟩ : ∃ s, m = f * s := ⟨_, hs⟩
    have hZ : F ^ s * g ∈ FiniteFieldFixingSubgroup p (f₀ + f) := fun β hβ => by
      rw [σF_mul, hm β hβ, map_pow]
      exact frob_iter hdF _ β ⟨_, Nat.factorial_pos _, hβ⟩
    have hmem := hf₀ _ (H.mul_mem (pow_mem hF _) hg) (Zf_antitone (by omega : f₀ ≤ f₀ + f) hZ)
    have hv : _ ∧ _ := hmem
    have hv2 : ‖UnitValueMap.unitValue (u (F ^ s * g)) - 1‖ ≤ _ := hv.2
    rw [UnitValueMap.unitValue_char_mul hr (pow_mem hF _) hg, val_pow hr hF hF1, one_mul] at hv2
    exact hv2
  have e : UnitValueMap.unitValue (u g) = 1 := by
    by_contra hne
    have hpos : 0 < ‖UnitValueMap.unitValue (u g) - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (PrincipalUnitRoots.norm_p_lt_one₃ (p := p))
    exact absurd (key k) (not_le.2 hk)
  exact Units.ext (Subtype.ext (by rw [Units.val_one, OneMemClass.coe_one]; exact e))

end
end FrobeniusPowerValues
end PeriodModule
end
section

namespace PeriodModule

theorem chrLw (p : ℕ) [Fact p.Prime] : CrystallineCharacterLaws p where
  mul _ _ _ _ _ _ _ _ _ h h' := UnramifiedCharacterCrystalline.crys_mul h h'
  zpow _ _ _ _ _ _ n h := UnramifiedCharacterCrystalline.crys_zpow h n
  unr _ _ _ _ _ _ hf hu := UnramifiedCharacterCrystalline.crys_unr hf hu
  one _ _ _ _ _ hf hu := FrobeniusPowerValues.unr_one hf hu
  fld _ _ _ _ _ _ _ _ _ _ hv h := UnramifiedCharacterCrystalline.crys_fld hv h

end PeriodModule
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT PadicHodge Filter Topology
set_option linter.unusedSectionVars false

noncomputable section
namespace PeriodModule
namespace WeightZeroCharacterProduct
variable {p : ℕ} [Fact p.Prime]

theorem crystalline_mul_prod_zpow {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ} {θE : Γ p → (OE E)ˣ} {A0 : Qp p} {d0 : Γ p → ℤ}
    {χ : Γ p → Γ p → (OE E)ˣ} {A : Γ p → Qp p} {wt : Γ p → Γ p → ℤ} (d : Γ p → ℤ) (h0 : Classicality.IsCrystallineCharacter H f θE A0 d0)
    (hχ : ∀ δ, Classicality.IsCrystallineCharacter H f (χ δ) (A δ) (wt δ)) (s : Finset (Γ p)) :
    Classicality.IsCrystallineCharacter H f (θE * ∏ δ ∈ s, χ δ ^ d δ) (A0 * ∏ δ ∈ s, A δ ^ d δ) (d0 + ∑ δ ∈ s, d δ • wt δ) := by
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have := (chrLw p).mul E H f _ _ _ _ _ _ ih ((chrLw p).zpow E H f (χ a) (A a) (wt a) (d a) (hχ a))
    convert this using 1
    · simp only [mul_comm, mul_left_comm, mul_assoc]
    · ring
    · abel

theorem wt_zero {H : Subgroup (Γ p)} {T : Finset (Γ p)} (hT : ∀ δ, ∃! δ', δ' ∈ T ∧ Classicality.SameFixedFieldEmbedding H δ δ')
    {d : Γ p → ℤ} (hd : ∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → d δ = d δ') :
    (d + ∑ δ ∈ T, d δ • fun δ' => if Classicality.SameFixedFieldEmbedding H δ' δ then (-1 : ℤ) else 0) = 0 := by
  funext δ'
  obtain ⟨r, ⟨hr, hs⟩, hu⟩ := hT δ'
  rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single r]
  · simp only [Pi.smul_apply, if_pos hs, smul_eq_mul, mul_neg, mul_one, Pi.zero_apply]
    rw [hd δ' r hs, add_neg_cancel]
  · intro b hb hbr
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [if_neg (fun k => hbr (hu b ⟨hb, k⟩)), mul_zero]
  · intro hr'; exact absurd hr hr'

section chi
variable {l : ℕ} [Fact l.Prime] {x : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l}
  (h : T.Emb x j e) {ψ : Γ l → x.K} (c : ClassFieldsTheory.LA.Ch (localGaloisComap j x.k x.P) fun γ => e (ψ γ)) {E : PadicCoeffField l}
  (hB : Big (localGaloisComap j x.k x.P) E)
include h c hB

theorem crystalline_conjugate_weight_neg_one (w : (LocalCoefficients.Gal.TT l)ˣ) (w2 : ∀ g ∈ localGaloisComap j x.k x.P, LocalCoefficients.Gal.sg g w.val = e (ψ g) • w.val)
    (rc : ∀ γ (w : x.W), (w : G) = res j γ → (w : G) ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → ψ γ = weilReciprocityMap x w) {f : ℕ}
    (hf : RDx (localGaloisComap j x.k x.P) f) (δ₀ : Γ l) : ∃ A : Qp l, Classicality.IsCrystallineCharacter (localGaloisComap j x.k x.P) f (CrystallineCharacterPower.chi h c hB δ₀) A
      (fun δ => if Classicality.SameFixedFieldEmbedding (localGaloisComap j x.k x.P) δ δ₀ then (-1 : ℤ) else 0) := by
  have o := ClassFieldsTheory.LA.opH h
  have cr := CrystallineCharacterPower.chi_crys h c hB δ₀ w w2
  obtain ⟨A, hA⟩ := (EichlerShimuraIwahori.laws_holds l).ex 1 _ _ f hf.1 cr
  refine ⟨A 0 0, ?_, cr, UnramifiedPowerCharacter.m1_scal A ▸ hA, fun δ => ?_⟩
  · refine IntegralUnitCharacter.isContinuousRep_of_continuous_char _ o _ (CrystallineCharacterPower.chi_one h c hB δ₀) (fun a ha b hb => CrystallineCharacterPower.chi_mul h c hB δ₀ ha hb)
      fun k => ?_
    obtain ⟨U, uo, hu⟩ := CrystallineCharacterPower.near o c (pow_pos (norm_p_padicComplex_pos (p := l)) k)
    refine ⟨U, uo, fun g hg gH => ?_⟩
    rw [CrystallineCharacterPower.chi_val h c hB δ₀ gH, PrescribedWeightCharacter.gal_sub]
    exact (hu g hg).2.le
  · have := CrystallineCharacterPower.dbs_chi_weight_ite h c hB (PhiModuleTheory.T.deRhamBasis_laws l) δ₀ w w2 rc δ
    convert this using 3
    exact PrescribedWeightCharacter.cond_iff h δ₀ δ

end chi

end WeightZeroCharacterProduct
end PeriodModule

end
end
