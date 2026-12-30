import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeepSubgroups
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeRhamRestriction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.CharacterLimits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.ExtensionContainingConjugates
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.CrystallineCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.FiniteFieldOfDefinition
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.UnramifiedPowers
import Gln.Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.CharacterPeriods
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineCharacterSlope
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.UnramifiedWeilDeligne
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Conjugation
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilGroupDegrees
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.SemistablePoints
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.DeRhamEigenbasis
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.InvariantTransfer
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.TorsionFreeQuotient
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
section

open PadicHodge

namespace PeriodModule
namespace ResidueDegreeRestriction
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem residueDegree_of_le {H H' : Subgroup (Γ p)} (hl : H' ≤ H) {f : ℕ} (h : EichlerShimuraIwahori.ResidueFieldDegreeDivides H' f) : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f :=
  ⟨h.1, fun x hx hn => h.2 x (fun g hg => hx g (hl hg)) hn⟩

theorem residueDegree_sub {H : Subgroup (Γ p)} {a b : ℕ} (ha : EichlerShimuraIwahori.ResidueFieldDegreeDivides H a) (hb : EichlerShimuraIwahori.ResidueFieldDegreeDivides H b) (hlt : b < a) :
    EichlerShimuraIwahori.ResidueFieldDegreeDivides H (a - b) := by
  refine ⟨by omega, fun x hx hn => ?_⟩
  set y := x ^ p ^ (a - b) with hy
  have hyf : ∀ g ∈ H, g y = y := fun g hg => by rw [hy, map_pow, hx g hg]
  have hyn : ‖y‖ ≤ 1 := by rw [hy, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hn
  have e1 := hb.2 y hyf hyn
  have e2 := ha.2 x hx hn
  have ey : y ^ p ^ b = x ^ p ^ a := by
    rw [hy, ← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le]
  have : y - x = -(y ^ p ^ b - y) + (x ^ p ^ a - x) := by rw [ey]; ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rw [norm_neg]; exact e1) e2)

theorem exists_residueDegree_multiple {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) : ∃ f, EichlerShimuraIwahori.ResidueFieldDegreeDivides H f := by
  obtain ⟨g, hg, f, f0, hd⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open hH
  exact ⟨f, UnitValueMap.residueDegree_of_frobenius hg f0 hd⟩

open scoped Classical in
theorem exists_least_residueDegree {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) : ∃ f, RDx H f := by
  have ex := exists_residueDegree_multiple hH
  refine ⟨Nat.find ex, Nat.find_spec ex, fun f' hf' => ?_⟩
  induction f' using Nat.strong_induction_on with
  | _ f' ih =>
    have hmin := Nat.find_min' ex hf'
    rcases hmin.lt_or_eq with hlt | heq
    · have hs := residueDegree_sub hf' (Nat.find_spec ex) hlt
      have := ih (f' - Nat.find ex) (by have := (Nat.find_spec ex).1; omega) hs
      have e : f' = (f' - Nat.find ex) + Nat.find ex := by omega
      rw [e]; exact Nat.dvd_add this dvd_rfl
    · rw [heq]

theorem least_residueDegree_dvd {H H' : Subgroup (Γ p)} (hl : H' ≤ H) {f f' : ℕ} (hf : RDx H f) (hf' : RDx H' f') : f ∣ f' :=
  hf.2 f' (residueDegree_of_le hl hf'.1)

open scoped Classical in
theorem t_ex {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) :
    ∃ T : Finset (Γ p), ∀ δ, ∃! δ', δ' ∈ T ∧ Classicality.SameFixedFieldEmbedding H δ δ' := by
  have := PadicHodge.fin_fixed H hH
  choose γ hγ using FrobeniusSlopePoint.fixedFieldEmbedding_surjective H
  refine ⟨Finset.univ.image γ, fun δ => ⟨γ (FrobeniusSlopePoint.fixedFieldEmbedding H δ), ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩,
    (FrobeniusSlopePoint.sameEmbedding_iff_fixedFieldEmbedding_eq H _ _).2 (hγ _).symm⟩, fun δ' ⟨h1, h2⟩ => ?_⟩⟩
  obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 h1
  rw [(FrobeniusSlopePoint.sameEmbedding_iff_fixedFieldEmbedding_eq H _ _).1 h2, hγ]

theorem inv_mul_mem_of_sameEmbedding₂ {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {δ δ' : Γ p} (h : Classicality.SameFixedFieldEmbedding H δ δ') :
    δ⁻¹ * δ' ∈ H := by
  rw [← FrobeniusSlopePoint.fix_eq hH]
  intro a
  have := h a.1 fun g hg => (IntermediateField.mem_fixedField_iff _ _).1 a.2 g hg
  change (δ⁻¹ * δ') a.1 = a.1
  rw [AlgEquiv.mul_apply, ← this, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]

theorem d_same {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {d : Γ p → ℤ}
    (hd : ∀ δ, ∀ s ∈ H, d (δ * s) = d δ) {δ δ' : Γ p} (h : Classicality.SameFixedFieldEmbedding H δ δ') : d δ = d δ' := by
  have := hd δ _ (inv_mul_mem_of_sameEmbedding₂ hH h)
  rw [mul_inv_cancel_left] at this
  exact this.symm

theorem n4 (c : ℕ) : ‖(p : Qp p)‖ ^ (c + 2) ≤ ‖(4 * (p : Qp p) ^ c)‖ := by
  have h2 : ‖(p : Qp p)‖ ≤ ‖(2 : Qp p)‖ := by
    rcases eq_or_ne p 2 with rfl | hp
    · norm_num
    · have hn : ‖(2 : ℚ_[p])‖ = 1 := by
        have h := Padic.norm_natCast_eq_one_iff (p := p) (n := 2) |>.mpr
          ((Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).mpr hp)
        simpa using h
      have e : (2 : Qp p) = algebraMap ℚ_[p] (Qp p) 2 := (map_ofNat _ 2).symm
      rw [e, PadicAlgCl.norm_extends, hn]
      exact IsUltrametricDist.norm_natCast_le_one _ _
  have e : (4 : Qp p) = 2 ^ 2 := by norm_num
  have h4 : ‖(p : Qp p)‖ ^ 2 ≤ ‖(4 : Qp p)‖ := by
    rw [e, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [norm_mul, norm_pow, pow_add, mul_comm (‖(4 : Qp p)‖)]
  exact mul_le_mul_of_nonneg_left h4 (pow_nonneg (norm_nonneg (p : Qp p)) _)

end
end ResidueDegreeRestriction
end PeriodModule
end
section

open PadicHodge Topology

namespace PeriodModule
namespace CrystallineCharacterValues
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open UnitValueMap

theorem fin_vals {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} (h : IsRepL H (SemistableCompatibility.ch1 ψ)) :
    ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∀ g ∈ H, (ψ g : Qp p) ∈ E := by
  obtain ⟨hH, hl⟩ := isLocalRep_diagonal_iff.1 h
  obtain ⟨hm, hc⟩ := hl 0
  have hm' : ∀ a ∈ H, ∀ b ∈ H, (fun g => Matrix.diagonal fun _ : Fin 1 => (ψ g : Qp p)) (a * b) =
      (fun g => Matrix.diagonal fun _ : Fin 1 => (ψ g : Qp p)) a *
        (fun g => Matrix.diagonal fun _ : Fin 1 => (ψ g : Qp p)) b := by
    intro a ha b hb
    simp [Matrix.diagonal_mul_diagonal, hm a ha b hb]
  have hc' : ContinuousOn (fun g => Matrix.diagonal fun _ : Fin 1 => (ψ g : Qp p)) H :=
    continuous_id.matrix_diagonal.comp_continuousOn (continuousOn_pi.2 fun _ => hc)
  obtain ⟨E, hE, hv⟩ := SemistableCompatibility.FiniteFieldOfDefinition.fld_of hH hm' hc'
  exact ⟨E, hE, fun g hg => by simpa using hv g hg 0 0⟩

theorem chr_one {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} (hm : ∀ a ∈ H, ∀ b ∈ H, ψ (a * b) = ψ a * ψ b) :
    ψ 1 = 1 := by
  have := hm 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm

theorem nrm_one {H : Subgroup (Γ p)} {ψ : Γ p → (Qp p)ˣ} (hm : ∀ a ∈ H, ∀ b ∈ H, ψ (a * b) = ψ a * ψ b)
    (hi : ∀ g ∈ H, ‖(ψ g : Qp p)‖ ≤ 1) {g : Γ p} (hg : g ∈ H) : ‖(ψ g : Qp p)‖ = 1 := by
  have h1 : ψ 1 = 1 := chr_one hm
  have e : (ψ g⁻¹ : Qp p) * ψ g = 1 := by
    rw [← Units.val_mul, ← hm _ (H.inv_mem hg) _ hg, inv_mul_cancel, h1, Units.val_one]
  have e2 : ‖(ψ g⁻¹ : Qp p)‖ * ‖(ψ g : Qp p)‖ = 1 := by rw [← norm_mul, e]; simp
  have a := hi g hg
  have b := hi _ (H.inv_mem hg)
  nlinarith [norm_nonneg (ψ g : Qp p), norm_nonneg (ψ g⁻¹ : Qp p)]

theorem near {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {φ : Γ p → Qp p} (hc : ContinuousOn φ H)
    (h1 : φ 1 = 1) (k : ℕ) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H → ‖φ g - 1‖ ≤ ‖(p : Qp p)‖ ^ k := by
  have t := (hc.continuousAt (hH.mem_nhds H.one_mem)).tendsto
  rw [h1] at t
  have ev : ∀ᶠ g in 𝓝 (1 : Γ p), φ g ∈ Metric.closedBall (1 : Qp p) (‖(p : Qp p)‖ ^ k) :=
    t.eventually (Metric.closedBall_mem_nhds _ (pow_pos (norm_pos_iff.2 (by
      exact_mod_cast (Fact.out : p.Prime).ne_zero)) k))
  obtain ⟨U, hU, hu⟩ := ClassFieldsTheory.LA.ex_open ev
  exact ⟨U, hU, fun g hg _ => by simpa [dist_eq_norm] using hu g hg⟩

theorem exists_integral_crystalline_character {H : Subgroup (Γ p)} {f : ℕ} {ψ : Γ p → (Qp p)ˣ} {b : Qp p} {w : Γ p → ℤ} {E : PadicCoeffField p}
    (hH : IsOpen (H : Set (Γ p))) (hf : RDx H f) (hB : SemistableCompatibility.IsIntegralCrystallineCharacter H ψ b w) (hE : ∀ g ∈ H, (ψ g : Qp p) ∈ E) :
    ∃ ψE : Γ p → (OE E)ˣ, Classicality.IsCrystallineCharacter H f ψE (b ^ f) w ∧
      ∀ h ∈ H, (((ψE h : (OE E)ˣ) : OE E) : Qp p) = ψ h := by
  obtain ⟨hc, hi, -, hd, hF⟩ := hB
  obtain ⟨-, hl⟩ := isLocalRep_diagonal_iff.1 hc.1
  obtain ⟨hm, hct⟩ := hl 0
  have hi' : ∀ g ∈ H, ‖(ψ g : Qp p)‖ ≤ 1 := fun g hg => by simpa [dgL] using hi g hg 0 0
  have hv : ∀ g ∈ H, (ψ g : Qp p) ∈ E ∧ ‖(ψ g : Qp p)‖ = 1 := fun g hg => ⟨hE g hg, nrm_one hm hi' hg⟩
  have h1 : ψ 1 = 1 := chr_one hm
  have hval : ∀ g ∈ H, unitValue (IntegralUnitCharacter.mkU H (fun g => (ψ g : Qp p)) hv g) = ψ g :=
    fun g hg => IntegralUnitCharacter.mkUnit_val₂ hv hg
  have he : ∀ g ∈ H, chL (IntegralUnitCharacter.mkU H (fun g => (ψ g : Qp p)) hv) g = SemistableCompatibility.ch1 ψ g :=
    fun g hg => Units.ext (by rw [CharacterGroupOperations.charRep_val]; exact congrArg Matrix.diagonal (funext fun _ => hval g hg))
  have hr : Rp H (fun h => Matrix.diagonal fun _ : Fin 1 =>
      ((IntegralUnitCharacter.mkU H (fun g => (ψ g : Qp p)) hv h : (OE E)ˣ) : OE E)) := by
    refine isContinuousRep_of_norm_sub_one_le hH (by rw [hval 1 H.one_mem, h1, Units.val_one])
      (fun a ha b hb => by rw [hval _ (H.mul_mem ha hb), hval a ha, hval b hb, hm a ha b hb, Units.val_mul])
      fun k => ?_
    obtain ⟨U, hU, h⟩ := near hH hct (by simp [h1]) k
    exact ⟨U, hU, fun g hg gH => by rw [hval g gH]; exact h g hg gH⟩
  obtain ⟨-, W, hW⟩ := hc
  obtain ⟨W', hW1, hW2⟩ := hF H le_rfl hH f hf
  refine ⟨IntegralUnitCharacter.mkU H (fun g => (ψ g : Qp p)) hv,
    ⟨hr, ⟨UnramifiedCharacterCrystalline.rep_of hr, W, fun g hg => ?_⟩, ⟨W', fun g hg => ?_, hW2⟩, fun δ => ?_⟩, hval⟩
  · rw [act, he g hg]; exact hW g hg
  · rw [act, he g hg]; exact hW1 g hg
  · obtain ⟨U, M, hU, hM⟩ := hd δ
    exact ⟨U ⊓ H, M, hU.inter hH, fun g hg => by rw [he g hg.2]; exact hM g hg.1⟩

end
end CrystallineCharacterValues
end PeriodModule

namespace PeriodModule
theorem crystallineFormsOverFiniteExtension_holds (p : ℕ) [Fact p.Prime] : CrystallineFormsOverFiniteExtension p := by
  intro N H f E₀ _ ψ b w hH hf hB
  have hx : ∀ x, ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∀ g ∈ H, (ψ x g : Qp p) ∈ E :=
    fun x => CrystallineCharacterValues.fin_vals (hB x).1.1
  choose Ex hEx hvx using hx
  obtain ⟨E₁, hE₁, hB₁⟩ := SemistableCompatibility.FiniteExtContainingConjugates.exists_big hH
  have : ∀ x, FiniteDimensional ℚ_[p] (Ex x) := hEx
  have hfd : FiniteDimensional ℚ_[p] (E₁ ⊔ (E₀ ⊔ ⨆ x, Ex x) : PadicCoeffField p) := inferInstance
  have hle : ∀ x, Ex x ≤ (E₁ ⊔ (E₀ ⊔ ⨆ x, Ex x) : PadicCoeffField p) :=
    fun x => le_sup_of_le_right (le_sup_of_le_right (le_iSup Ex x))
  have h0 : E₀ ≤ (E₁ ⊔ (E₀ ⊔ ⨆ x, Ex x) : PadicCoeffField p) := le_sup_of_le_right le_sup_left
  have hc := fun x => CrystallineCharacterValues.exists_integral_crystalline_character (E := E₁ ⊔ (E₀ ⊔ ⨆ x, Ex x)) hH hf (hB x) fun g hg => hle x (hvx x g hg)
  choose ψE hψE using hc
  exact ⟨_, hfd, ψE, h0, fun a ha γ => le_sup_left (a := E₁) (hB₁ a ha γ), hψE⟩
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace CharacterTupleUnits
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n₀ m : ℕ}

theorem sumCharTensor_apply₂ (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : Fin n₀ → LRep p m) (g : Γ p) (l l' : Fin (n₀ * m)) :
    (SemistableCompatibility.sumCharTensor χ C g).val l l' =
      if (finProdFinEquiv.symm l).1 = (finProdFinEquiv.symm l').1 then
        (χ (finProdFinEquiv.symm l).1 g : Qp p) *
          (C (finProdFinEquiv.symm l).1 g).val (finProdFinEquiv.symm l).2 (finProdFinEquiv.symm l').2
      else 0 := by
  simp [SemistableCompatibility.sumCharTensor, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]

theorem sumCharTensor_mul₂ {H : Subgroup (Γ p)} (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : Fin n₀ → LRep p m)
    (hχ : ∀ j, ∀ a ∈ H, ∀ b ∈ H, χ j (a * b) = χ j a * χ j b)
    (hC : ∀ j, ∀ a ∈ H, ∀ b ∈ H, C j (a * b) = C j a * C j b) :
    ∀ a ∈ H, ∀ b ∈ H, SemistableCompatibility.sumCharTensor χ C (a * b) = SemistableCompatibility.sumCharTensor χ C a * SemistableCompatibility.sumCharTensor χ C b := by
  intro a ha b hb
  unfold SemistableCompatibility.sumCharTensor
  rw [← map_mul, ← map_mul]
  congr 1
  congr 1
  funext j
  simp only [Pi.mul_apply]
  rw [hχ j a ha b hb, hC j a ha b hb, map_mul]
  have hc : Commute (Units.map (Matrix.scalar (Fin m) : Qp p →+* Matrix (Fin m) (Fin m) (Qp p)).toMonoidHom (χ j b))
      (C j a) := by
    refine Units.ext ?_
    simp only [Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    exact Matrix.scalar_commute _ (fun _ => Commute.all _ _) _
  generalize Units.map (Matrix.scalar (Fin m) : Qp p →+* Matrix (Fin m) (Fin m) (Qp p)).toMonoidHom (χ j b) = B at hc ⊢
  generalize C j a = A at hc ⊢
  rw [mul_assoc, mul_assoc, ← mul_assoc B, hc.eq, mul_assoc]

theorem sumCharTensor_cont {H : Subgroup (Γ p)} (χ : Fin n₀ → Γ p → (Qp p)ˣ) (C : Fin n₀ → LRep p m)
    (hχ : ∀ j, ContinuousOn (fun g => (χ j g : Qp p)) H)
    (hC : ∀ j, ContinuousOn (fun g => (C j g).val) H) :
    ContinuousOn (fun g => (SemistableCompatibility.sumCharTensor χ C g).val) H := by
  refine continuousOn_pi.2 fun l => continuousOn_pi.2 fun l' => ?_
  simp only [sumCharTensor_apply₂]
  split_ifs
  · refine (hχ _).mul ?_
    exact (continuous_apply _ |>.comp (continuous_apply _)).comp_continuousOn (hC _)
  · exact continuousOn_const

theorem units_one {M : Type} [Monoid M] {H : Subgroup (Γ p)} {ρ : Γ p → Mˣ}
    (hm : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) : ρ 1 = 1 := by
  have := hm 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm

theorem isOpen_iInf {ι : Type} [Finite ι] (U : ι → Subgroup (Γ p)) (hU : ∀ i, IsOpen (U i : Set (Γ p))) :
    IsOpen ((⨅ i, U i : Subgroup (Γ p)) : Set (Γ p)) := by
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite hU

end
end CharacterTupleUnits
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace CharacterPointCyclotomicData
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_p_pow_le_of_le₂ {d D : ℕ} (h : d ≤ D) : ‖(p : Qp p)‖ ^ D ≤ ‖(p : Qp p)‖ ^ d :=
  pow_le_pow_of_le_one (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _) h

theorem chr_data {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {ψ : Γ p → (Qp p)ˣ}
    (h : IsRepL H (SemistableCompatibility.ch1 ψ)) (k : ℕ) : ∃ (E : PadicCoeffField p) (U : Subgroup (Γ p)), FiniteDimensional ℚ_[p] E ∧
      IsOpen (U : Set (Γ p)) ∧ (∀ g ∈ H, (ψ g : Qp p) ∈ E) ∧
      ∀ g ∈ U, g ∈ H → ‖(ψ g : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ ^ k := by
  obtain ⟨E, hE, hv⟩ := CrystallineCharacterValues.fin_vals h
  obtain ⟨-, hl⟩ := isLocalRep_diagonal_iff.1 h
  obtain ⟨hm, hc⟩ := hl 0
  obtain ⟨U, hU, hb⟩ := CrystallineCharacterValues.near hH hc (by rw [CrystallineCharacterValues.chr_one hm, Units.val_one]) k
  exact ⟨E, U, hE, hU, hv, hb⟩

theorem pt_data {n₀ m : ℕ} (S : SemistableCompatibility.WeightChangeStepData p n₀ m) {H : Subgroup (Γ p)} {C : Fin n₀ → LRep p m} {c : ℕ}
    (hS : S.Ok H C c) (k : ℕ) :
    (∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∀ g ∈ H, ∀ s t, (S.pt C 0 g).val s t ∈ E) ∧
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
      ∀ g ∈ U, g ∈ H → ∀ s t, ‖((S.pt C 0 g).val - 1) s t‖ ≤ ‖(p : Qp p)‖ ^ k := by
  have hH := hS.op
  have hχ : ∀ j, (∀ a ∈ H, ∀ b ∈ H, S.chi 0 j (a * b) = S.chi 0 j a * S.chi 0 j b) ∧
      ContinuousOn (fun g => (S.chi 0 j g : Qp p)) H := by
    intro j
    obtain ⟨-, hl⟩ := isLocalRep_diagonal_iff.1 (hS.repχ j).1
    obtain ⟨hm, hc⟩ := hl 0
    simp only [SemistableCompatibility.WeightChangeStepData.chi, pow_zero, mul_one]
    exact ⟨hm, hc⟩
  have hm := CharacterTupleUnits.sumCharTensor_mul₂ (S.chi 0) C (fun j => (hχ j).1) (fun j => (hS.repC j).1.2.1)
  have hc := CharacterTupleUnits.sumCharTensor_cont (H := H) (S.chi 0) C (fun j => (hχ j).2) (fun j => (hS.repC j).1.2.2)
  have hm' : ∀ a ∈ H, ∀ b ∈ H, (S.pt C 0 (a * b)).val = (S.pt C 0 a).val * (S.pt C 0 b).val :=
    fun a ha b hb => by rw [SemistableCompatibility.WeightChangeStepData.pt, hm a ha b hb, Units.val_mul]
  refine ⟨SemistableCompatibility.FiniteFieldOfDefinition.fld_of hH hm' hc, ?_⟩
  have h1 : S.pt C 0 1 = 1 := CharacterTupleUnits.units_one (H := H) fun a ha b hb => hm a ha b hb
  have hU : ∀ s t : Fin (n₀ * m), ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
      ∀ g ∈ U, g ∈ H → ‖((S.pt C 0 g).val - 1) s t‖ ≤ ‖(p : Qp p)‖ ^ k := by
    intro s t
    have hφ : ContinuousOn (fun g => ((S.pt C 0 g).val - 1) s t + 1) H :=
      (((continuous_apply t).comp (continuous_apply s)).comp_continuousOn
        ((show ContinuousOn (fun g => (S.pt C 0 g).val) H from hc).sub continuousOn_const)).add continuousOn_const
    obtain ⟨U, hU, h⟩ := CrystallineCharacterValues.near hH hφ (by simp [h1]) k
    exact ⟨U, hU, fun g hg gH => by simpa using h g hg gH⟩
  choose U hUo hUb using hU
  exact ⟨⨅ s, ⨅ t, U s t, CharacterTupleUnits.isOpen_iInf _ fun s => CharacterTupleUnits.isOpen_iInf _ (hUo s), fun g hg gH s t =>
    hUb s t g (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hg s) t) gH⟩

theorem cyc_data {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧ ∀ g ∈ U, (p : ℤ_[p]) ∣ PadicHodge.chi g - 1 := by
  obtain ⟨U, hU, hle, h⟩ := SemistableCompatibility.OpenSubgroupContinuity.cont_sub (E := ⊥) (σ := Fin 0) hH (fun _ => 0) continuousOn_const 1
  exact ⟨U, hU, hle, fun g hg => by simpa using (h g hg).1⟩

end
end CharacterPointCyclotomicData
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule

theorem rdyEx (p : ℕ) [Fact p.Prime] : StepCongruentOnDeepGroups p := by
  intro n₀ m S H C c d hS
  have hH := hS.op
  have hdD : ‖(p : Qp p)‖ ^ max d 1 ≤ ‖(p : Qp p)‖ ^ d := CharacterPointCyclotomicData.norm_p_pow_le_of_le₂ (le_max_left _ _)
  have h1D : ‖(p : Qp p)‖ ^ max d 1 ≤ ‖(p : Qp p)‖ := by
    simpa using CharacterPointCyclotomicData.norm_p_pow_le_of_le₂ (p := p) (le_max_right d 1)
  obtain ⟨⟨Ep, hEp, hvp⟩, Up, hUp, hbp⟩ := CharacterPointCyclotomicData.pt_data S hS (max d 1)
  obtain ⟨Uc, hUc, -, hc⟩ := CharacterPointCyclotomicData.cyc_data hH
  choose Eθ Uθ hEθ hUθ hvθ hbθ using fun a => CharacterPointCyclotomicData.chr_data hH (hS.th a).1.1.1 (max d 1)
  choose Eη Uη hEη hUη hvη hbη using fun i : Fin (n₀ * m + 1) =>
    CharacterPointCyclotomicData.chr_data hH (hS.et i.val (Nat.lt_succ_iff.1 i.2)).1.1 (max d 1)
  choose Nθ hNθle hNθo hNθ using fun a => SemistableCompatibility.frobeniusValueCongruenceDeepField_holds p H (S.θ a) (S.bθ a) (S.dθ a) (max d 1) hH (hS.th a).1
    fun δ s hs => (hS.inv δ s hs).2.2.1 a
  choose Nη hNηle hNηo hNη using fun i : Fin (n₀ * m + 1) => SemistableCompatibility.frobeniusValueCongruenceDeepField_holds p H (S.η i.val)
    (∏ l : Fin (n₀ * m), if l.val < i.val then S.β l else 1) (S.ew i.val) (max d 1) hH
    (hS.et i.val (Nat.lt_succ_iff.1 i.2)) fun δ s hs => ((hS.inv δ s hs).2.2.2.1 i.val).1
  obtain ⟨Eb, hEb, hb⟩ := hS.base
  obtain ⟨Ecr, hEcr, hcr⟩ := hS.curveCondition
  have : ∀ a, FiniteDimensional ℚ_[p] (Eθ a) := hEθ
  have : ∀ i, FiniteDimensional ℚ_[p] (Eη i) := hEη
  refine ⟨H ⊓ Up ⊓ Uc ⊓ (⨅ a, Uθ a ⊓ Nθ a) ⊓ (⨅ i, Uη i ⊓ Nη i),
    fun h hh => hh.1.1.1.1, ?_, Eb ⊔ Ecr ⊔ Ep ⊔ (⨆ a, Eθ a) ⊔ (⨆ i, Eη i), inferInstance, ?_⟩
  · refine (((hH.inter hUp).inter hUc).inter ?_).inter ?_
    · exact CharacterTupleUnits.isOpen_iInf _ fun a => (hUθ a).inter (hNθo a)
    · exact CharacterTupleUnits.isOpen_iInf _ fun i => (hUη i).inter (hNηo i)
  intro H' hH' oH' E hE hE₀
  simp only [sup_le_iff, iSup_le_iff] at hE₀
  obtain ⟨⟨⟨⟨hbE, hcE⟩, hpE⟩, hθE⟩, hηE⟩ := hE₀
  have mem : ∀ h ∈ H', h ∈ H ∧ h ∈ Up ∧ h ∈ Uc ∧ (∀ a, h ∈ Uθ a ∧ h ∈ Nθ a) ∧ ∀ i, h ∈ Uη i ∧ h ∈ Nη i := by
    intro h hh
    have h2 := hH' hh
    simp only [Subgroup.mem_inf, Subgroup.mem_iInf] at h2
    exact ⟨h2.1.1.1.1, h2.1.1.1.2, h2.1.1.2, h2.1.2, h2.2⟩
  have leH : H' ≤ H := fun h hh => (mem h hh).1
  have cyc : ∀ h ∈ H', (p : ℤ_[p]) ∣ PadicHodge.chi h - 1 := fun h hh => hc h (mem h hh).2.2.1
  have ptb : ∀ h ∈ H', ∀ s t, ‖((S.pt C 0 h).val - 1) s t‖ ≤ ‖(p : Qp p)‖ ^ max d 1 :=
    fun h hh => hbp h (mem h hh).2.1 (mem h hh).1
  refine ⟨hE, oH', fun h hh s t => ⟨hpE (hvp h (mem h hh).1 s t), (ptb h hh s t).trans hdD⟩,
    fun a h hh => ⟨hθE a (hvθ a h (mem h hh).1), (hbθ a h ((mem h hh).2.2.2.1 a).1 (mem h hh).1).trans hdD⟩,
    fun i hi h hh => ⟨hηE ⟨i, Nat.lt_succ_of_le hi⟩ (hvη ⟨i, Nat.lt_succ_of_le hi⟩ h (mem h hh).1),
      (hbη ⟨i, Nat.lt_succ_of_le hi⟩ h ((mem h hh).2.2.2.2 ⟨i, Nat.lt_succ_of_le hi⟩).1 (mem h hh).1).trans hdD⟩,
    cyc, ?_, ?_, ?_⟩
  · intro f T ϖ hf hT hϖ
    refine ⟨fun a => (hNθ a H' (fun h hh => ((mem h hh).2.2.2.1 a).2) oH' f T ϖ hf hT hϖ).trans hdD,
      fun i hi => (hNη ⟨i, Nat.lt_succ_of_le hi⟩ H'
        (fun h hh => ((mem h hh).2.2.2.2 ⟨i, Nat.lt_succ_of_le hi⟩).2) oH' f T ϖ hf hT hϖ).trans hdD⟩
  · intro _ k hk ρ η hB h1 h2 h3 h4
    exact hb k hk H' leH oH' E ρ η hbE hB h1 h2 h3 h4 cyc
  · intro _ k ρ η hB h1 h2
    exact hcr k H' leH oH' E ρ η hcE hB h1 h2 (fun h hh a b => (ptb h hh a b).trans h1D) cyc

end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.V PadicHodge.W

namespace PeriodModule
namespace FrobeniusDegreeDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PeriodEmbeddingFrobenius FrobeniusAveraging

theorem deg_frobenius_pow {F : Γ p} {f : ℕ} (h : Deg F 0 f) (n : ℕ) : Deg (F ^ n) 0 (f * n) := by
  induction n with
  | zero => simpa using SemistableCompatibility.WeilGroupFrobeniusDegree.deg_one
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one]
    simpa using SemistableCompatibility.WeilGroupFrobeniusDegree.deg_mul ih h

theorem deg_cancel {g : Γ p} {a b : ℕ} (k : ℕ) (h : Deg g (a + k) (b + k)) : Deg g a b := by
  induction k with
  | zero => simpa using h
  | succ k ih => exact ih (SemistableCompatibility.WeilGroupFrobeniusDegree.deg_down (by simpa [add_assoc] using h))

theorem genFrob {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : RDx H f) {F : Γ p}
    (hdF : Deg F 0 f) (f₀ : ℕ) : ∀ g ∈ H, ∃ s : ℕ, F ^ s * g ∈ FiniteFieldFixingSubgroup p f₀ := by
  have f0 := hf.1.1
  obtain ⟨r, hrF, hrH, hdist⟩ := TiltResidueGenerator.ex_gen hH hf
  have hrf : r ^ p ^ f = r := TiltResidueGenerator.pow_f hH hf.1 hrF hrH
  intro g hg
  obtain ⟨m, hm⟩ := FrobeniusPowerValues.frob_pow (f₀ + f) g
  obtain ⟨c, hc⟩ : f ∣ (f₀ + f).factorial := Nat.dvd_factorial f0 (by omega)
  have hrq : r ^ p ^ (f₀ + f).factorial = r := by rw [hc]; exact pow_fix hrf c
  have hrm : r ^ p ^ m = r := (hm r hrq).symm.trans (hrH g hg)
  have ht : m % f = 0 := by
    by_contra h0
    have e0 : m = f * (m / f) + m % f := (Nat.div_add_mod m f).symm
    rw [e0, pow_add, pow_mul r, pow_fix hrf] at hrm
    exact hdist 0 (m % f) (Nat.pos_of_ne_zero h0) (Nat.mod_lt m f0) (by rw [pow_zero, pow_one, hrm])
  obtain ⟨s, hs⟩ : ∃ s, m = f * s := ⟨m / f, by have := Nat.div_add_mod m f; rw [ht, add_zero] at this; exact this.symm⟩
  subst hs
  refine ⟨s, Zf_antitone (by omega : f₀ ≤ f₀ + f) fun β hβ => ?_⟩
  rw [σF_mul, hm β hβ, map_pow]
  exact FrobeniusPowerValues.frob_iter hdF _ β ⟨_, Nat.factorial_pos _, hβ⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Γ p → Matrix ι ι (Qp p)}

omit [DecidableEq ι] in
theorem fix_open {H H' : Subgroup (Γ p)} (hV : ∀ a ∈ H, ∀ b ∈ H, V (a * b) = V a * V b)
    (hH'o : IsOpen (H' : Set (Γ p))) (hle : H' ≤ H) {v : ι → EichlerShimuraIwahori.BQ p} (hinv : ∀ g ∈ H', actV V g v = v) :
    IsOpen {g | g ∈ H ∧ actV V g v = v} := by
  rw [isOpen_iff_mem_nhds]
  rintro g ⟨hg, hgv⟩
  have ho : IsOpen ((fun y => g⁻¹ * y) ⁻¹' (H' : Set (Γ p))) := hH'o.preimage (continuous_const.mul continuous_id)
  refine Filter.mem_of_superset (ho.mem_nhds (by simp [H'.one_mem])) fun y hy => ?_
  have hy' : g⁻¹ * y ∈ H' := hy
  have e : y = g * (g⁻¹ * y) := by group
  have hyH : y ∈ H := by rw [e]; exact H.mul_mem hg (hle hy')
  refine ⟨hyH, ?_⟩
  rw [e, vectorAction_mul hV hg (hle hy'), hinv _ hy', hgv]

theorem desc {H : Subgroup (Γ p)} {f : ℕ} (hH : IsOpen (H : Set (Γ p))) (hf : RDx H f)
    (hV : ∀ a ∈ H, ∀ b ∈ H, V (a * b) = V a * V b) (h1 : V 1 = 1)
    {H' : Subgroup (Γ p)} (hH'o : IsOpen (H' : Set (Γ p))) (hle : H' ≤ H) {v : ι → EichlerShimuraIwahori.BQ p} (hv0 : v ≠ 0)
    (hinv : ∀ g, (g ∈ H' ∨ (g ∈ H ∧ Deg g 0 0)) → actV V g v = v)
    (hfr : ∀ g ∈ H, Deg g 0 f → frobeniusPowVec f (actV V g v) = v) :
    ∃ x : ι → EichlerShimuraIwahori.BQ p, x ≠ 0 ∧ (∀ g ∈ H, actV V g x = x) ∧ frobeniusPowVec f x = x := by
  have f0 := hf.1.1
  obtain ⟨f₀, hf₀⟩ := exists_Zf_inter_subset_of_isOpen hH (fix_open hV hH'o hle fun g hg => hinv g (.inl hg))
    fun g hg hd => ⟨hg, hinv g (.inr ⟨hg, hd⟩)⟩
  set H₂ := H ⊓ FiniteFieldFixingSubgroup p f₀ with hH₂
  have hH₂o : IsOpen (H₂ : Set (Γ p)) := by
    rw [hH₂, Subgroup.coe_inf]; exact hH.inter (isOpen_Zf f₀)
  have fixU : ∀ g ∈ H₂, actV V g v = v := fun g hg => (hf₀ g hg.1 hg.2).2
  obtain ⟨M, hM⟩ := ResidueDegreeRestriction.exists_least_residueDegree hH₂o
  obtain ⟨n, rfl⟩ : f ∣ M := hf.2 M ⟨hM.1.1, fun x hx hn => hM.1.2 x (fun g hg => hx g hg.1) hn⟩
  have n0 : 0 < n := Nat.pos_of_ne_zero fun h => by
    have := hM.1.1; rw [h, mul_zero] at this; exact lt_irrefl 0 this
  obtain ⟨F, hF, hdF⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hH hf
  obtain ⟨F₁, hF₁, hdF₁⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hH₂o hM
  have hFn : F ^ n ∈ H := pow_mem hF n
  have hi : Deg ((F ^ n)⁻¹ * F₁) 0 0 :=
    deg_cancel (f * n) (by simpa using SemistableCompatibility.WeilGroupFrobeniusDegree.deg_mul (SemistableCompatibility.WeilGroupFrobeniusDegree.deg_inv (deg_frobenius_pow hdF n)) hdF₁)
  have hiH : (F ^ n)⁻¹ * F₁ ∈ H := H.mul_mem (H.inv_mem hFn) hF₁.1
  have hvFn : actV V (F ^ n) v = v := by
    have e : F₁ = F ^ n * ((F ^ n)⁻¹ * F₁) := by group
    have := fixU F₁ hF₁
    rw [e, vectorAction_mul hV hFn hiH, hinv _ (.inr ⟨hiH, hi⟩)] at this
    exact this
  have hT : ∀ k, frobeniusPowVec (f * k) (actV V (F ^ k) v) = v := by
    intro k
    induction k with
    | zero => funext s; simp [frobeniusPowVec, vectorAction_one h1]
    | succ k ih =>
      rw [pow_succ, vectorAction_mul hV (pow_mem hF k) hF, mul_add, mul_one, frobeniusPowVec_add, ← vectorAction_frobeniusPowVec, hfr F hF hdF, ih]
  have hvn : frobeniusPowVec (f * n) v = v := by have := hT n; rwa [hvFn] at this
  obtain ⟨r, hr, hrH, hd⟩ := TiltResidueGenerator.ex_gen hH₂o hM
  have hrM : r ^ p ^ (f * n) = r := TiltResidueGenerator.pow_f hH₂o hM.1 hr hrH
  set c : ℕ → EichlerShimuraIwahori.BQ p := fun k => iAinf (tm r) ^ k with hc
  have hcφ : ∀ k j, (coeffTensorMap (Qp p) (φB (p := p)) ^ j) (c k) = iAinf (tm (r ^ p ^ j)) ^ k := fun k j => by
    simp only [hc, map_pow, frobenius_pow_iAinf, TeichmullerIterateVanishing.iterate_frobenius_teichmuller]
  have hcn : ∀ k, frobeniusPowVec (f * n) (c k • v) = c k • v := fun k => by rw [frobeniusPowVec_smul, hvn, hcφ, hrM]
  have hcH : ∀ k, ∀ g ∈ H₂, algClosureTensorMap (σB g) (c k) = c k := fun k g hg => by
    rw [hc, map_pow, galoisAction_iAinf, show σA g (tm r) = tm r from
      (WittVector.map_teichmuller _ _ _).trans (congrArg tm (hrH g hg))]
  have hσF : σF F r = r ^ p ^ (f * (n - 1)) := by
    have h1 := UnramifiedPowerFrobenius.fix_f hdF hr
    have h2 : (σF F r) ^ p ^ (f * n) = σF F r := by rw [← map_pow, hrM]
    have h3 : f * n = f + f * (n - 1) := by
      rw [add_comm, ← Nat.mul_succ]; congr 1; omega
    calc σF F r = (σF F r) ^ p ^ (f * n) := h2.symm
      _ = ((σF F r) ^ p ^ f) ^ p ^ (f * (n - 1)) := by rw [← pow_mul, ← pow_add, ← h3]
      _ = _ := by rw [h1]
  have hcF : ∀ k, algClosureTensorMap (σB F) (c k) = (coeffTensorMap (Qp p) (φB (p := p)) ^ (f * (n - 1))) (c k) := fun k => by
    rw [hcφ, hc, map_pow, galoisAction_iAinf, show σA F (tm r) = tm (σF F r) from WittVector.map_teichmuller _ _ _, hσF]
  have hvF : actV V F v = frobeniusPowVec (f * (n - 1)) v := by
    have e1 : frobeniusPowVec (f * n) (actV V F v) = actV V F v := by rw [← vectorAction_frobeniusPowVec, hvn]
    have e2 : frobeniusPowVec (f * n) (actV V F v) = frobeniusPowVec (f * (n - 1)) v := by
      rw [show f * n = f * (n - 1) + f by rw [← Nat.mul_succ]; congr 1; omega,
        frobeniusPowVec_add, hfr F hF hdF]
    rw [← e1, e2]
  by_cases hk : ∃ k < n, frobeniusOrbitSum f n (c k) v ≠ 0
  swap
  · push Not at hk
    refine absurd (kill n0 hr (fun a b hab hbn => hd (f * a) (f * b) ?_ ?_) hk) hv0
    · exact Nat.mul_lt_mul_of_pos_left hab f0
    · exact Nat.mul_lt_mul_of_pos_left hbn f0
  obtain ⟨k, -, hx0⟩ := hk
  have hxφ : frobeniusPowVec f (frobeniusOrbitSum f n (c k) v) = frobeniusOrbitSum f n (c k) v := phi_avg (hcn k)
  have hxH₂ : ∀ g ∈ H₂, actV V g (frobeniusOrbitSum f n (c k) v) = frobeniusOrbitSum f n (c k) v := fun g hg => by
    have e := act_avg (V := V) g f n 0 (c k) v (by
      rw [vectorAction_smul₂, hcH k g hg, fixU g hg, mul_zero]; funext s; simp [frobeniusPowVec])
    rw [e, mul_zero]; funext s; simp [frobeniusPowVec]
  have hxF : actV V F (frobeniusOrbitSum f n (c k) v) = frobeniusOrbitSum f n (c k) v := by
    rw [act_avg F f n (n - 1) (c k) v (by rw [vectorAction_smul₂, hcF, hvF, ← frobeniusPowVec_smul]), iter_avg (hcn k)]
  have hxFs : ∀ s, actV V (F ^ s) (frobeniusOrbitSum f n (c k) v) = frobeniusOrbitSum f n (c k) v := by
    intro s
    induction s with
    | zero => rw [pow_zero, vectorAction_one h1]
    | succ s ih => rw [pow_succ, vectorAction_mul hV (pow_mem hF s) hF, hxF, ih]
  have hback : ∀ s w, actV V (F ^ s)⁻¹ (actV V (F ^ s) w) = w := fun s w => by
    rw [← vectorAction_mul hV (H.inv_mem (pow_mem hF s)) (pow_mem hF s), inv_mul_cancel, vectorAction_one h1]
  refine ⟨_, hx0, fun g hg => ?_, hxφ⟩
  obtain ⟨s, hs⟩ := genFrob hH hf hdF f₀ g hg
  have e := hxH₂ _ ⟨H.mul_mem (pow_mem hF s) hg, hs⟩
  rw [vectorAction_mul hV (pow_mem hF s) hg] at e
  calc actV V g (frobeniusOrbitSum f n (c k) v) = actV V (F ^ s)⁻¹ (actV V (F ^ s) (actV V g (frobeniusOrbitSum f n (c k) v))) := (hback s _).symm
    _ = actV V (F ^ s)⁻¹ (actV V (F ^ s) (frobeniusOrbitSum f n (c k) v)) := by rw [e, hxFs]
    _ = _ := hback s _

end
end FrobeniusDegreeDescent
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin.LimitsOfData

namespace PeriodModule
namespace PeriodCoefficientTransfer
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem perTr' (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (n f : ℕ) (ρ : Γ p → GL (Fin n) (OE E))
    (v : Fin n → EichlerShimuraIwahori.BQ p) (hv : v ≠ 0)
    (hi : ∀ h ∈ H, (toL ρ h).val.map (algebraMap _ (EichlerShimuraIwahori.BQ p)) *ᵥ (fun l => algClosureTensorMap (σB h) (v l)) = v)
    (hf : EichlerShimuraIwahori.phi f v = v) :
    ∃ (N : ℕ) (y : Fin n → BmaxPlusWithCoefficients p (OE E)), y ≠ 0 ∧ IsTwistedInvariant H (fun h => (ρ h).val) N y ∧
      ∀ l, (BreuilKisin.fB (p := p) (OE E))^[f] (y l) = (p : BmaxPlusWithCoefficients p (OE E)) ^ (f * N) * y l := by
  obtain ⟨d, e⟩ : ∃ d, Nonempty (Module.Basis (Fin d) ℤ_[p] (OE E)) :=
    ⟨_, ⟨Module.finBasis ℤ_[p] (OE E)⟩⟩
  obtain ⟨e⟩ := e
  obtain ⟨u, hu, hui, huf⟩ := PeriodBasisRepresentation.exists_padicInt_period_transfer E H n f ρ e v hv hi hf
  obtain ⟨N, x, hx, hxi, hxf⟩ := PeriodCoefficientTransfer₂.toB0 H (fun g => rM e (ρ g).val) f u hu hui huf
  obtain ⟨y, hy, hyi, hyf⟩ := PeriodTransferToIntegers.period_integers_of_restrictScalars E H n f ρ e N x hx hxi hxf
  exact ⟨N, y, hy, hyi, hyf⟩

theorem wedge_eq_map_integral {E : PadicCoeffField p} {m : ℕ} (i : ℕ) (ρ : Γ p → GL (Fin m) (OE E)) (η : Γ p → (OE E)ˣ) (g : Γ p) :
    WedgeCrystallineVector.VqW i ρ η g = (twistedExteriorPower₂ i (fun h => (ρ h).val) η g).map (OE E).val.toRingHom := by
  rw [WedgeDualCongruence.wedgeTwist_map_ringHom]
  rfl

end
end PeriodCoefficientTransfer

theorem wSt (p : ℕ) [Fact p.Prime] : WSt p := by
  intro E _ H m g f i ρ η a wt ew k hB hρ hRD hFl ha0 hη hwt hk
  obtain ⟨r, J, hWD⟩ := (SemistableCompatibility.A.weilDeligneLaws_holds p).ex m H H (toL ρ) hFl.1.1 le_rfl hFl.1
  obtain ⟨H', v, hH'o, hle, hv0, hinv, hfr⟩ := WedgeCrystallineVector.crV i hWD hFl ha0 hη
  have hRp := WedgeTwistCrystalline.isContinuousRep_wedgeTwist_of_crystalline i.val ρ η hρ hη.2.1
  have hV : ∀ a ∈ H, ∀ b ∈ H, WedgeCrystallineVector.VqW i.val ρ η (a * b) = WedgeCrystallineVector.VqW i.val ρ η a * WedgeCrystallineVector.VqW i.val ρ η b :=
    fun a ha b hb => by rw [PeriodCoefficientTransfer.wedge_eq_map_integral, PeriodCoefficientTransfer.wedge_eq_map_integral, PeriodCoefficientTransfer.wedge_eq_map_integral, hRp.mul a ha b hb, Matrix.map_mul]
  have h1 : WedgeCrystallineVector.VqW i.val ρ η 1 = 1 := by
    rw [PeriodCoefficientTransfer.wedge_eq_map_integral, hRp.one, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨x, hx0, hxH, hxφ⟩ := FrobeniusDegreeDescent.desc hρ.op hRD hV h1 hH'o hle hv0 hinv hfr
  obtain ⟨N, y, hy0, hyI, hyφ⟩ := PeriodCoefficientTransfer.perTr' E H (WedgeTwistCrystalline.nSub m i.val) f (WedgeTwistCrystalline.wedgeTwistRep i.val ρ η) (x ∘ (WedgeTwistCrystalline.eqSub m i.val).symm)
    (fun h0 => hx0 (funext fun s => by simpa using congrFun h0 (WedgeTwistCrystalline.eqSub m i.val s))) (fun h hh => by
      rw [WedgeTwistCrystalline.coe_wedgeTwistRep_val, Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.submatrix_mulVec_equiv]
      funext l
      simp only [Function.comp_def, Equiv.symm_symm, Equiv.symm_apply_apply]
      exact congrFun (hxH h hh) _) (by
      funext l
      have := congrFun hxφ ((WedgeTwistCrystalline.eqSub m i.val).symm l)
      simp only [PeriodEmbeddingFrobenius.frobeniusPowVec] at this
      simp only [EichlerShimuraIwahori.phi, Function.comp_apply, ← AlgHom.coe_pow]
      exact this)
  have hyI' := WedgeTwistInvariantVector.isTwistedInvariant_of_reindex (V := twistedExteriorPower₂ i.val (fun h => (ρ h).val) η) (WedgeTwistCrystalline.eqSub m i.val) hyI
  have hy0' : y ∘ WedgeTwistCrystalline.eqSub m i.val ≠ 0 := fun h => hy0 (funext fun l => by simpa using congrFun h ((WedgeTwistCrystalline.eqSub m i.val).symm l))
  obtain ⟨x', hx0', hxI', hxφ'⟩ := phiF p E (Sub m i.val) H _ f N (y ∘ WedgeTwistCrystalline.eqSub m i.val) hB hRp hRD hy0' hyI'
    (fun s => hyφ (WedgeTwistCrystalline.eqSub m i.val s))
  obtain ⟨hx0'', hxI'', hxφ''⟩ := WedgeTwistInvariantVector.raiseN g hx0' hxI' hxφ'
  refine ordP p E (Sub m i.val) H _ g (N + g) k (fun δ s => ∑ l ∈ s.1, wt δ l - ew δ) _ hB hRp
    (fun δ => WedgeTwistInvariantVector.bdRPlusEigenbasis_wedge_twist compound_laws i.val ρ η δ (wt δ) (ew δ) (hwt δ) (hη.2.2.2 δ)) (fun δ s => ?_)
    (fun δ σ s hσ => ?_) (by omega) hx0'' hxI'' hxφ''
  · have := hk δ ((δ⁻¹ : Γ p).toAlgHom.comp E.val) s (fun a => rfl)
    have h0 : (0 : ℤ) ≤ (k ((δ⁻¹ : Γ p).toAlgHom.comp E.val) : ℤ) := Nat.cast_nonneg _
    linarith
  · have := hk δ σ s hσ
    linarith

end PeriodModule
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT PadicHodge Filter Topology
set_option linter.unusedSectionVars false

namespace PeriodModule
namespace CharacterWeightSlope
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem wt1 (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p))
    (hH : IsOpen (H : Set (Γ p))) (hB : Big H E) (δ₀ : Γ p) : ∃ ψ : Γ p → (PadicHodge.OE E)ˣ,
    Crys H (chL ψ) ∧ Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((ψ h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E)) ∧
    ∀ δ, PhiModuleTheory.T.DBs (chL ψ) δ ![if (∀ a : Qp p, (∀ h ∈ H, h a = a) → δ a = δ₀ a) then (1 : ℤ) else 0] := by
  obtain ⟨x, j, e, h, rfl⟩ := OpenSubgroupDecompositionGroup.setup H hH
  obtain ⟨π, ψ, f, w, c, rc, -, -, w2⟩ := LocalCoefficients.Gal.lt_char h
  have rc' := OpenSubgroupDecompositionGroup.lubinTate_eq_reciprocity_on_inertia rc
  have o := ClassFieldsTheory.LA.opH h
  refine ⟨(CrystallineCharacterPower.chi h c hB δ₀)⁻¹ ^ 1, ?_, ?_, fun δ => ?_⟩
  · exact IntegralUnitCharacter.crys_pow _ o _
      ⟨CharacterGroupOperations.isRepL_inv _ _ (CrystallineCharacterPower.chi_rep h c hB δ₀), CrystallineCharacterPower.chi_adm h c hB δ₀ w w2⟩ 1
  · refine IntegralUnitCharacter.isContinuousRep_of_continuous_char _ o _ (by simp [CrystallineCharacterPower.chi_one h c hB δ₀]) (fun a ha b hb => by
      simp only [Pi.pow_apply, Pi.inv_apply, CrystallineCharacterPower.chi_mul h c hB δ₀ ha hb, mul_inv, mul_pow]) fun k => ?_
    obtain ⟨U, uo, hu⟩ := CrystallineCharacterPower.near o c (pow_pos (norm_p_padicComplex_pos (p := p)) k)
    refine ⟨U, uo, fun g hg gH => ?_⟩
    have y1 := (CrystallineCharacterPower.chi_hf h c hB δ₀ g gH).2
    rw [PrescribedWeightCharacter.character_inv_pow_val h c hB δ₀ 1 gH]
    refine (IntegralUnitCharacter.nrm_pow (by rw [norm_inv, y1, inv_one]) 1).trans ?_
    rw [IntegralUnitCharacter.nrm_inv y1, PrescribedWeightCharacter.gal_sub]
    exact (hu g hg).2.le
  · have := IntegralUnitCharacter.deRhamBasis_char_pow _ δ _ (CharacterGroupOperations.deRhamBasis_char_inv _ δ _ (CrystallineCharacterPower.dbs_chi_weight_ite h c hB (PhiModuleTheory.T.deRhamBasis_laws p) δ₀ w w2 rc' δ)) 1
    convert this using 3
    by_cases k : ∀ u, (δ⁻¹ * δ₀) (e u) = e u
    · rw [if_pos ((PrescribedWeightCharacter.cond_iff h δ₀ δ).2 k), if_pos k]; ring
    · rw [if_neg (fun a => k ((PrescribedWeightCharacter.cond_iff h δ₀ δ).1 a)), if_neg k]; ring

theorem slope_w (hS : EichlerShimuraIwahori.Slope1 p) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f)
    {ρ : LRep p 1} (hc : Crys H ρ) {x : Qp p} (hx : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f (Matrix.scalar (Fin 1) x)) {T : Finset (Γ p)}
    (rep : ∀ δ, ∃! δ', δ' ∈ T ∧ Classicality.SameFixedFieldEmbedding H δ δ') (w : Γ p → ℤ) (hw : ∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → w δ = w δ')
    (hd : ∀ δ, PhiModuleTheory.T.DBs ρ δ ![w δ]) :
    ‖x‖ ^ T.card = ‖(p : Qp p)‖ ^ ((f : ℤ) * ∑ δ ∈ T, w δ) := by
  have := PadicHodge.fin_fixed H hH
  have hK := FrobeniusSlopePoint.fix_eq hH
  have hc' := hc
  rw [← hK] at hf hc' hx
  choose γ hγ using FrobeniusSlopePoint.fixedFieldEmbedding_surjective H
  have key := hS (IntermediateField.fixedField H) ρ f x (fun τ => w (γ τ)) hf hc' hx fun δ => ?_
  · have inj : Set.InjOn (FrobeniusSlopePoint.fixedFieldEmbedding H) T := fun a ha b hb e =>
      (rep a).unique ⟨ha, (FrobeniusSlopePoint.sameEmbedding_iff_fixedFieldEmbedding_eq H a a).2 rfl⟩ ⟨hb, (FrobeniusSlopePoint.sameEmbedding_iff_fixedFieldEmbedding_eq H a b).2 e⟩
    have surj : T.image (FrobeniusSlopePoint.fixedFieldEmbedding H) = Finset.univ := by
      refine Finset.eq_univ_of_forall fun τ => ?_
      obtain ⟨g, rfl⟩ := FrobeniusSlopePoint.fixedFieldEmbedding_surjective H τ
      obtain ⟨δ', ⟨hδ', hs⟩, -⟩ := rep g
      exact Finset.mem_image.2 ⟨δ', hδ', ((FrobeniusSlopePoint.sameEmbedding_iff_fixedFieldEmbedding_eq H g δ').1 hs).symm⟩
    have hsum : ∑ τ, w (γ τ) = ∑ δ ∈ T, w δ := by
      rw [← surj, Finset.sum_image inj]
      refine Finset.sum_congr rfl fun δ _ => hw _ _ ((FrobeniusSlopePoint.sameEmbedding_iff_fixedFieldEmbedding_eq H _ _).2 (hγ _))
    rw [FrobeniusSlopePoint.card_T hH rep, key, hsum]
  · have hh := ((PhiModuleTheory.T.deRhamBasis_laws p).hb 1 ρ δ _ (hd δ)).has hc'.1
    have e : w (γ (δ.toAlgHom.comp (IntermediateField.fixedField H).val)) = w δ :=
      hw _ _ ((FrobeniusSlopePoint.sameEmbedding_iff_fixedFieldEmbedding_eq H _ _).2 (hγ _))
    rw [e]
    convert hh using 1
    simp

end
end CharacterWeightSlope
end PeriodModule
end
