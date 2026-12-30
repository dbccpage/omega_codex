import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineCase
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.FiniteFieldOfDefinition
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.BlockDiagonalBasis
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.MainTheorems
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineCharacterSlope
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.CharacterLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.ResidueDegreeElements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.LefschetzShift
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.DegreeCharacter
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.TorsionFreeQuotient
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.PadicPowersOfUnits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalData.CrystallineCharacters
section

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility.IntegralCrystallineCharacter
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem chrB_restrict {κ : Γ p → (Qp p)ˣ} {u : Qp p} {e : Γ p → ℤ} {H : Subgroup (Γ p)} (hκ : IsIntegralCrystallineCharacter ⊤ κ u e)
    (ho : IsOpen (H : Set (Γ p))) : IsIntegralCrystallineCharacter H κ u e :=
  ⟨((local_admissibility_laws p).res 1 ⊤ H _ _ 1 1 ho (by simp) (by simp)).1 hκ.1, fun g _ => hκ.2.1 g trivial, hκ.2.2.1, hκ.2.2.2.1,
    fun H' _ => hκ.2.2.2.2 H' le_top⟩

theorem ch1_mul (ψ κ : Γ p → (Qp p)ˣ) (g : Γ p) :
    (ch1 (fun h => ψ h * κ h) g).val = ((κ g : (Qp p)ˣ) : Qp p) • (ch1 ψ g).val :=
  TupleTwistSwap.dgL_mul_val (fun _ : Fin 1 => ψ) κ g

theorem chrB_mul_weight_zero {ψ κ : Γ p → (Qp p)ˣ} {c u : Qp p} {e : Γ p → ℤ} {H : Subgroup (Γ p)} (hψ : IsIntegralCrystallineCharacter H ψ c e)
    (hκ : IsIntegralCrystallineCharacter H κ u fun _ => 0) : IsIntegralCrystallineCharacter H (fun h => ψ h * κ h) (c * u) e := by
  have T := (local_admissibility_laws p).tens 1 1 H (ch1 ψ) (ch1 κ) (ch1 fun g => ψ g * κ g) fun g _ => by
    ext i j
    fin_cases i; fin_cases j
    simp [dgL, Matrix.reindex_apply, Matrix.kroneckerMap_apply]
  refine ⟨T.1 hψ.1 hκ.1, fun g hg i j => ?_, mul_ne_zero hψ.2.2.1 hκ.2.2.1, fun δ => ?_, fun H' hle ho f hf => ?_⟩
  · have a := hψ.2.1 g hg i j
    have b := hκ.2.1 g hg i j
    rw [ch1_mul, Matrix.smul_apply, smul_eq_mul, norm_mul]
    have b' : ‖((κ g : (Qp p)ˣ) : Qp p)‖ ≤ 1 := by
      have : i = j := Subsingleton.elim _ _
      subst this; simpa [dgL] using b
    exact mul_le_one₀ b' (norm_nonneg _) a
  · exact ScalarTwistIntegral.dBs_of_character_twist (hκ.2.2.2.1 δ) (ch1_mul ψ κ) (hψ.2.2.2.1 δ)
  · have := (EichlerShimuraIwahori.laws_holds p).tw 1 H' (ch1 ψ) (ch1 fun h => ψ h * κ h) (ch1 κ) f _ (u ^ f)
      (fun g _ => by rw [ch1_mul]; simp [dgL]) (hψ.2.2.2.2 H' hle ho f hf) (hκ.2.2.2.2 H' hle ho f hf)
    convert this using 1
    ext i j
    fin_cases i; fin_cases j
    simp [mul_pow, mul_comm]

theorem chrB_mul_pow_weight_zero {ψ κ : Γ p → (Qp p)ˣ} {c u : Qp p} {e : Γ p → ℤ} {H : Subgroup (Γ p)} (hψ : IsIntegralCrystallineCharacter H ψ c e)
    (hκ : IsIntegralCrystallineCharacter H κ u fun _ => 0) (j : ℕ) : IsIntegralCrystallineCharacter H (fun h => ψ h * κ h ^ j) (c * u ^ j) e := by
  induction j with
  | zero => simpa using hψ
  | succ j ih =>
    have := chrB_mul_weight_zero ih hκ
    convert this using 1
    · funext h; rw [pow_succ, mul_assoc]
    · rw [pow_succ, mul_assoc]

theorem fm_char_inv {κ : Γ p → (Qp p)ˣ} {H : Subgroup (Γ p)} {f : ℕ} {u : Qp p} (hu : u ≠ 0)
    (h : EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 κ) f (Matrix.scalar (Fin 1) (u ^ f))) :
    EichlerShimuraIwahori.HasFrobeniusMatrix H (ch1 fun g => (κ g)⁻¹) f (Matrix.scalar (Fin 1) (u⁻¹ ^ f)) := by
  obtain ⟨W, hW, hF⟩ := h
  refine ⟨W⁻¹, fun g hg => ?_, ?_⟩
  · have h1 := congrFun (congrFun (hW g hg) 0) 0
    have hw := congrFun (congrFun (Units.mul_inv W) 0) 0
    simp [act, Matrix.mul_apply, dgL] at h1 hw
    ext i j
    fin_cases i; fin_cases j
    simp [act, Matrix.mul_apply, dgL]
    have ha : ((κ g : (Qp p)ˣ) : Qp p) ⊗ₜ[ℤ_[p]] (1 : Bcris p) * (((κ g)⁻¹ : (Qp p)ˣ) : Qp p) ⊗ₜ[ℤ_[p]] (1 : Bcris p) = 1 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv, one_mul, Algebra.TensorProduct.one_def]
    have ht : algClosureTensorMap (σB g) (W.val 0 0) * algClosureTensorMap (σB g) (Ring.inverse (W.val 0 0)) = 1 := by
      rw [← map_mul, hw, map_one]
    simp only [Units.val_inv_eq_inv_val] at ha
    linear_combination (-(((κ g : Qp p))⁻¹ ⊗ₜ[ℤ_[p]] (1 : Bcris p)) * algClosureTensorMap (σB g) (Ring.inverse (W.val 0 0))) * hw +
      (-(Ring.inverse (W.val 0 0)) * (((κ g : Qp p))⁻¹ ⊗ₜ[ℤ_[p]] (1 : Bcris p)) * algClosureTensorMap (σB g) (Ring.inverse (W.val 0 0))) * h1 +
      (Ring.inverse (W.val 0 0) * algClosureTensorMap (σB g) (W.val 0 0) * algClosureTensorMap (σB g) (Ring.inverse (W.val 0 0))) * ha +
      Ring.inverse (W.val 0 0) * ht
  · have h3 := congrFun (congrFun hF 0) 0
    have hw := congrFun (congrFun (Units.mul_inv W) 0) 0
    simp [Matrix.mul_apply] at h3 hw
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
    set T := coeffTensorMap (Qp p) (φB (p := p))
    have hΦ : (⇑T)^[f] (W.val 0 0) * (⇑T)^[f] (Ring.inverse (W.val 0 0)) = 1 := by
      rw [← AlgHom.coe_pow, ← map_mul, hw, map_one]
    have hU : (u ^ f) ⊗ₜ[ℤ_[p]] (1 : Bcris p) * (u ^ f)⁻¹ ⊗ₜ[ℤ_[p]] (1 : Bcris p) = 1 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ (pow_ne_zero f hu), one_mul,
        Algebra.TensorProduct.one_def]
    linear_combination (-(⇑T)^[f] (Ring.inverse (W.val 0 0))) * hw +
      (-(⇑T)^[f] (Ring.inverse (W.val 0 0)) * Ring.inverse (W.val 0 0) * (u ^ f)⁻¹ ⊗ₜ[ℤ_[p]] (1 : Bcris p)) * h3 +
      (-(⇑T)^[f] (Ring.inverse (W.val 0 0)) * W.val 0 0 * Ring.inverse (W.val 0 0)) * hU +
      (Ring.inverse (W.val 0 0) * (u ^ f)⁻¹ ⊗ₜ[ℤ_[p]] (1 : Bcris p)) * hΦ

theorem chrB_inv_weight_zero {κ : Γ p → (Qp p)ˣ} {u : Qp p} (hκ : IsIntegralCrystallineCharacter ⊤ κ u fun _ => 0) (hn : ∀ g, ‖((κ g : (Qp p)ˣ) : Qp p)‖ = 1) :
    IsIntegralCrystallineCharacter ⊤ (fun g => (κ g)⁻¹) u⁻¹ fun _ => 0 := by
  refine ⟨((local_admissibility_laws p).dual 1 ⊤ (ch1 κ) (ch1 fun g => (κ g)⁻¹) fun g _ => ?_).1 hκ.1, fun g _ i j => ?_,
    inv_ne_zero hκ.2.2.1, fun δ => ?_, fun H' hle ho f hf => fm_char_inv hκ.2.2.1 (hκ.2.2.2.2 H' hle ho f hf)⟩
  · ext i j; fin_cases i; fin_cases j; simp [dgL]
  · fin_cases i; fin_cases j; simp [dgL, hn]
  · have := (PhiModuleTheory.T.deRhamBasis_laws p).dual 1 ⊤ (ch1 κ) (ch1 fun g => (κ g)⁻¹) δ _ isOpen_univ
      (fun g _ => by ext i j; fin_cases i; fin_cases j; simp [dgL]) (hκ.2.2.2.1 δ)
    convert this using 2 with l
    fin_cases l; simp

theorem fld_chr {κ : Γ p → (Qp p)ˣ} (h : IsRepL ⊤ (ch1 κ)) :
    ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∀ g, ((κ g : (Qp p)ˣ) : Qp p) ∈ E := by
  obtain ⟨E, fd, hE⟩ := SemistableCompatibility.FiniteFieldOfDefinition.fld_of (σ := Fin 1) h.1 (ρ := fun g => (ch1 κ g).val)
    (fun a _ b _ => by rw [h.2.1 a trivial b trivial, Units.val_mul]) h.2.2
  exact ⟨E, fd, fun g => by simpa [dgL] using hE g trivial 0 0⟩

end
end SemistableCompatibility.IntegralCrystallineCharacter
end
section

open scoped Matrix Classical
open PadicHodge

namespace SemistableCompatibility.AdmissibleOrderTwist
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem residueFrobenius_sub_of_lt {H : Subgroup (Γ p)} {a b : ℕ} (ha : EichlerShimuraIwahori.ResidueFieldDegreeDivides H a) (hb : EichlerShimuraIwahori.ResidueFieldDegreeDivides H b) (hab : a < b) : EichlerShimuraIwahori.ResidueFieldDegreeDivides H (b - a) := by
  refine ⟨by omega, fun x hx hn => ?_⟩
  set y := x ^ p ^ (b - a) with hy_def
  have hy : ∀ g ∈ H, g y = y := fun g hg => by rw [hy_def, map_pow, hx g hg]
  have hyn : ‖y‖ ≤ 1 := by rw [hy_def, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hn
  have h1 := ha.2 y hy hyn
  have h2 := hb.2 x hx hn
  have e : y ^ p ^ a = x ^ p ^ b := by
    rw [hy_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel hab.le]
  have e2 : y - x = -(y ^ p ^ a - y) + (x ^ p ^ b - x) := by rw [e]; ring
  rw [e2]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ h2)
  rw [norm_neg]; exact h1

theorem exists_residueDegree_of_isOpen₂ {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) : ∃ f, PeriodModule.RDx H f := by
  obtain ⟨g₀, hg₀, f₀, hf₀, hd⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open ho
  have hex : ∃ f, EichlerShimuraIwahori.ResidueFieldDegreeDivides H f := ⟨f₀, hf₀, fun x hx hn => by
    have := hd x hn
    rwa [hx g₀ hg₀, pow_zero, pow_one] at this⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun f' hf' => ?_⟩
  induction f' using Nat.strong_induction_on with
  | _ f' ih =>
    have hle := Nat.find_min' hex hf'
    have hpos := (Nat.find_spec hex).1
    rcases hle.eq_or_lt with h | h
    · rw [h]
    · have := ih (f' - Nat.find hex) (by omega) (residueFrobenius_sub_of_lt (Nat.find_spec hex) hf' h)
      have e : f' = (f' - Nat.find hex) + Nat.find hex := by omega
      rw [e]; exact dvd_add this dvd_rfl

def E1 (n : ℕ) : (Σ _ : Fin 1, Fin n) ≃ Fin n := Equiv.uniqueSigma fun _ : Fin 1 => Fin n

theorem bd1 {R : Type} [Zero R] (A : Matrix (Fin n) (Fin n) R) : OrderedBlockDiagonal.bd (E1 n) (fun _ => A) = A := by
  ext i j
  simp [OrderedBlockDiagonal.bd, E1, Matrix.blockDiagonal'_apply]

theorem wd_tw {H : Subgroup (Γ p)} {f : ℕ} {κ : Γ p → (Qp p)ˣ} {u : Qp p} {x x' : LRep p n}
    {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)} {N : Matrix (Fin n) (Fin n) (Qp p)} (ho : IsOpen (H : Set (Γ p)))
    (hf : PeriodModule.RDx H f) (hκ : IsIntegralCrystallineCharacter ⊤ κ u fun _ => 0) (hW : IsWeilDeligneRepOf H x r N)
    (e : ∀ g, (x' g).val = ((κ g : (Qp p)ˣ) : Qp p) • (x g).val) :
    IsWeilDeligneRepOf H x' (fun g => u ^ LocalCharacterContinuity.dz g • r g) N := by
  have := BlockDiagonalWeilDeligne.wd_bd (n₀ := 1) (χ := fun _ => κ) (b := fun _ => u) (e := fun _ _ => 0) (C := fun _ => x)
    (r := fun _ => r) (N := fun _ => N) (E1 n) (ρ := x') le_top ho hf (fun _ => hκ) (fun _ => hW)
    (fun g _ => by rw [bd1]; exact e g)
  simpa only [bd1] using this

theorem semistable_twist_weight_zero {H : Subgroup (Γ p)} {κ : Γ p → (Qp p)ˣ} {u : Qp p} {x x' : LRep p n}
    (hκ : IsIntegralCrystallineCharacter ⊤ κ u fun _ => 0) (e : ∀ g, (x' g).val = ((κ g : (Qp p)ˣ) : Qp p) • (x g).val) (h : SSt H x) :
    SSt H x' := by
  have ho : IsOpen (H : Set (Γ p)) := h.1.1
  obtain ⟨f, hf⟩ := exists_residueDegree_of_isOpen₂ ho
  obtain ⟨r, J, hW⟩ := (SemistableCompatibility.A.weilDeligneLaws_holds p).ex n H H x h.1 le_rfl h
  have h1 := ((PadicHodge.weilDeligneProperties_holds p).cris n H x r _ hW).2.1 h
  exact (SemistableCompatibility.A.weilDeligneLaws_holds p).sst n H x' _ _ (wd_tw ho hf hκ hW e) fun g hg hd => by
    simp [h1 g hg hd, LocalCharacterContinuity.degree_eq_sub_of_deg hd]

theorem tyL_twist_weight_zero {H : Subgroup (Γ p)} {κ : Γ p → (Qp p)ˣ} {u : Qp p} {x x' : LRep p n} {J : Matrix (Fin n) (Fin n) ℤ}
    (hκ : IsIntegralCrystallineCharacter ⊤ κ u fun _ => 0) (e : ∀ g, (x' g).val = ((κ g : (Qp p)ˣ) : Qp p) • (x g).val) (h : TyL J H x) :
    TyL J H x' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨f, hf⟩ := exists_residueDegree_of_isOpen₂ hr.1.1
  exact ⟨_, wd_tw hr.1.1 hf hκ hr e⟩

theorem genL_twist_weight_zero {H : Subgroup (Γ p)} {κ : Γ p → (Qp p)ˣ} {u : Qp p} {x x' : LRep p n}
    (ho : IsOpen (H : Set (Γ p))) (hκ' : IsIntegralCrystallineCharacter ⊤ (fun g => (κ g)⁻¹) u⁻¹ fun _ => 0)
    (e' : ∀ g, (x g).val = (((κ g)⁻¹ : (Qp p)ˣ) : Qp p) • (x' g).val) (h : IsWeilDeligneGeneric H x) : IsWeilDeligneGeneric H x' := by
  intro r N hW Y hY hN
  obtain ⟨f, hf⟩ := exists_residueDegree_of_isOpen₂ ho
  refine h _ N (wd_tw ho hf hκ' hW e') Y (fun g hg a b hd => ?_) hN
  have := hY g hg a b hd
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_comm, this, smul_comm]

theorem admO_twist {H : Subgroup (Γ p)} {f : ℕ} {κ : Γ p → (Qp p)ˣ} {u : Qp p} {x x' : LRep p n} {α : Fin n → Qp p}
    (hf : PeriodModule.RDx H f) (hκ : IsIntegralCrystallineCharacter ⊤ κ u fun _ => 0) (hκ' : IsIntegralCrystallineCharacter ⊤ (fun g => (κ g)⁻¹) u⁻¹ fun _ => 0)
    (e : ∀ g, (x' g).val = ((κ g : (Qp p)ˣ) : Qp p) • (x g).val)
    (e' : ∀ g, (x g).val = (((κ g)⁻¹ : (Qp p)ˣ) : Qp p) • (x' g).val) (h : IsStableFlagFrobeniusEigenvalues H f x α) :
    IsStableFlagFrobeniusEigenvalues H f x' fun l => α l * u ^ f := by
  have ho : IsOpen (H : Set (Γ p)) := h.1.1.1
  have hu : u ≠ 0 := hκ.2.2.1
  refine ⟨semistable_twist_weight_zero hκ e h.1, fun r N hW => ?_⟩
  obtain ⟨h1, Y, h2, h3⟩ := h.2 _ _ (wd_tw ho hf hκ' hW e')
  have inr : ∀ g ∈ H, Deg g 0 0 → r g = 1 := fun g hg hd => by
    have := h1 g hg hd
    simpa [LocalCharacterContinuity.degree_eq_sub_of_deg hd] using this
  refine ⟨inr, Y, fun g hg hd => ?_, h3⟩
  obtain ⟨hT, hD⟩ := h2 g hg hd
  have er : Y⁻¹.val * r g * Y.val = u ^ f • (Y⁻¹.val * (u⁻¹ ^ LocalCharacterContinuity.dz g • r g) * Y.val) := by
    rw [LocalCharacterContinuity.degree_eq_sub_of_deg hd, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    simp [hu]
  rw [er]
  refine ⟨fun i j hij => by rw [Matrix.smul_apply, hT hij, smul_zero], fun j => ?_⟩
  have hj := hD j
  simp only at hj ⊢
  rw [Matrix.smul_apply, smul_eq_mul, TupleTwistSwap.prod_tw _ _ (by simp), TupleTwistSwap.prod_tw _ _ (by simp), ← hj]
  simp only [Fin.val_castSucc, Fin.val_succ]
  ring

end
end SemistableCompatibility.AdmissibleOrderTwist
end
section

open PadicHodge

namespace SemistableCompatibility
namespace UnramifiedCharacterNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PeriodModule PeriodModule.PrincipalUnitRoots PeriodModule.PadicExponentPower PeriodModule.UnramifiedPowerCharacter

theorem inv_near {c : Qp p} (hc : ‖c - 1‖ ≤ ‖(p : Qp p)‖) : ‖c⁻¹ - 1‖ ≤ ‖(p : Qp p)‖ := by
  rw [IntegralUnitCharacter.nrm_inv (nrm_eq (hc.trans_lt norm_p_lt_one₃))]; exact hc

def unramifiedCharOfFrobenius (c : Qp p) (g : Γ p) : (Qp p)ˣ :=
  if hc : ‖c - 1‖ ≤ ‖(p : Qp p)‖ then
    Units.map (OE (adjoinSingleField c⁻¹)).val.toMonoidHom (unramifiedCharUnit (inv_near hc) g)
  else 1

section
variable {c : Qp p} (hc : ‖c - 1‖ ≤ ‖(p : Qp p)‖)
include hc

theorem unramifiedCharOfFrobenius_eq_map : unramifiedCharOfFrobenius c = fun g => Units.map (OE (adjoinSingleField c⁻¹)).val.toMonoidHom (unramifiedCharUnit (inv_near hc) g) := by
  funext g; simp only [unramifiedCharOfFrobenius, dif_pos hc]

theorem ch1_unramifiedCharOfFrobenius : ch1 (unramifiedCharOfFrobenius c) = chL (unramifiedCharUnit (inv_near hc)) := by
  rw [unramifiedCharOfFrobenius_eq_map hc]; rfl

theorem unramifiedCharOfFrobenius_val_inv (g : Γ p) : ((unramifiedCharOfFrobenius c g : (Qp p)ˣ) : Qp p) = padicPower c⁻¹ (UnramifiedAdditiveCharacter.nu g) := by
  rw [unramifiedCharOfFrobenius_eq_map hc]
  exact unramifiedCharUnit_val (inv_near hc) g

theorem zpwr_inv (z : ℤ_[p]) : padicPower c⁻¹ z = padicPower c (-z) := by
  have hc' := inv_near hc
  have c1 : ‖c‖ = 1 := nrm_eq (hc.trans_lt norm_p_lt_one₃)
  refine eq_of_near (c := c⁻¹) fun n => ⟨z.appr n, norm_padicPower_sub_pow_le hc' z (appr_zmod z le_rfl), ?_⟩
  have h := norm_padicPower_sub_pow_le hc z (appr_zmod z (le_refl n))
  have n1 : ‖padicPower c z‖ = 1 := norm_padicPower hc z
  have n2 : ‖c ^ z.appr n‖ = 1 := by rw [norm_pow, c1, one_pow]
  have z0 : padicPower c z ≠ 0 := norm_ne_zero_iff.1 (by rw [n1]; exact one_ne_zero)
  have a0 : c ^ z.appr n ≠ 0 := norm_ne_zero_iff.1 (by rw [n2]; exact one_ne_zero)
  rw [padicPower_neg hc, inv_pow, show (padicPower c z)⁻¹ - (c ^ z.appr n)⁻¹ = (c ^ z.appr n - padicPower c z) / (padicPower c z * c ^ z.appr n) by
    field_simp, norm_div, norm_mul, n1, n2, mul_one, div_one, norm_sub_rev]
  exact h

theorem unramifiedCharOfFrobenius_val (g : Γ p) : ((unramifiedCharOfFrobenius c g : (Qp p)ˣ) : Qp p) = padicPower c (-UnramifiedAdditiveCharacter.nu g) := by
  rw [unramifiedCharOfFrobenius_val_inv hc, zpwr_inv hc]

theorem norm_unramifiedCharOfFrobenius_sub_one_le (g : Γ p) : ‖((unramifiedCharOfFrobenius c g : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖c - 1‖ := by
  rw [unramifiedCharOfFrobenius_val_inv hc]
  have := norm_unramifiedCharValue_sub_one_le (inv_near hc) g
  rwa [IntegralUnitCharacter.nrm_inv (nrm_eq (hc.trans_lt norm_p_lt_one₃))] at this

theorem norm_unramifiedCharOfFrobenius (g : Γ p) : ‖((unramifiedCharOfFrobenius c g : (Qp p)ˣ) : Qp p)‖ = 1 := by
  rw [unramifiedCharOfFrobenius_val_inv hc]; exact norm_unramifiedCharValue (inv_near hc) g

theorem chrB_unramifiedCharOfFrobenius : IsIntegralCrystallineCharacter ⊤ (unramifiedCharOfFrobenius c) c (fun _ => 0) := by
  have hc' := inv_near hc
  have c1 : ‖c‖ = 1 := nrm_eq (hc.trans_lt norm_p_lt_one₃)
  have cr := PadicHodge.crystalline_weight_zero_of_unramified p 1 ⊤ _ (isRep_unramifiedCharUnit hc' isOpen_univ) (unramifiedCharUnit_unramified hc' ⊤)
  unfold IsIntegralCrystallineCharacter
  rw [ch1_unramifiedCharOfFrobenius hc]
  refine ⟨cr.1, fun g _ i j => ?_, norm_ne_zero_iff.1 (by rw [c1]; exact one_ne_zero), fun δ => ?_,
    fun H' _ hH' f hf => ?_⟩
  · fin_cases i; fin_cases j
    simp only [CharacterGroupOperations.charRep_val, Matrix.diagonal_apply_eq]
    rw [unramifiedCharUnit_val]; exact (norm_unramifiedCharValue hc' g).le
  · simpa using NearTrivialCharacterContinuity.dbs_weight_zero_of_unramified cr.1 cr.2 δ
  · obtain ⟨h₀, h₀H, hd⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hH' hf
    have hU := (EichlerShimuraIwahori.laws_holds p).unr 1 H' _ f h₀ hf.1 (isRep_unramifiedCharUnit hc' hH') (unramifiedCharUnit_unramified hc' H') h₀H hd
    convert hU using 1
    refine CharacterGroupOperations.m1_ext ?_
    rw [CharacterGroupOperations.charRep_val, Matrix.diagonal_apply_eq, unramifiedCharUnit_val, unramifiedCharValue_frobenius hc' hd, inv_pow, inv_inv]
    simp

end
end
end UnramifiedCharacterNorm
end SemistableCompatibility
end
section

open PadicHodge Polynomial IntermediateField

noncomputable section
namespace SemistableCompatibility
namespace PadicPowerClosure
variable {p : ℕ} [Fact p.Prime]

theorem zpwr_mem_closure_range_pow {c : Qp p} (hc : ‖c - 1‖ ≤ ‖(p : Qp p)‖) (z : ℤ_[p]) :
    PeriodModule.PadicExponentPower.padicPower c z ∈ closure (Set.range fun a : ℕ => c ^ a) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (PadicRootOfUnityTorsion.nrm_p_lt (p := p))
  refine ⟨c ^ z.appr n, ⟨_, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  exact (PeriodModule.PadicExponentPower.norm_padicPower_sub_pow_le hc z (PeriodModule.PadicExponentPower.appr_zmod z le_rfl)).trans_lt hn

theorem eps_rat (g : Γ p) (e : ℤ) : ((epsL g ^ e : (Qp p)ˣ) : Qp p) ∈ Set.range (algebraMap ℚ_[p] (Qp p)) := by
  unfold epsL
  rw [← map_zpow, Units.coe_map]
  exact ⟨_, (IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p) _).symm⟩
end PadicPowerClosure
end SemistableCompatibility

namespace SemistableCompatibility
namespace PadicPowerClosure
variable {p : ℕ} [Fact p.Prime]

theorem unramifiedCharLargePrimeDegree_holds : T.UnramifiedCharLargePrimeDegree p := by
  intro D
  obtain ⟨r, hrD, hr⟩ := Nat.exists_infinite_primes (D + 3)
  have hr2 : 2 < r := by omega
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qp p) hr.pos
  obtain ⟨w, N, hwE, hw1, hwn, hNc, hNm, hNw, hNq⟩ := NormOneUnitNearOne.ex_w hr hr2 hπ
  have hwp : ‖w - 1‖ ≤ ‖(p : Qp p)‖ :=
    hwn.trans (pow_le_of_le_one (norm_nonneg _) PadicRootOfUnityTorsion.nrm_p_lt.le (by norm_num))
  have hN1 : N 1 = 1 := by have := hNq 1; rwa [map_one, one_pow] at this
  have hNp : ∀ z (a : ℕ), N (z ^ a) = N z ^ a := fun z a => by
    induction a with
    | zero => simpa using hN1
    | succ a ih => rw [pow_succ, hNm, ih, pow_succ]
  set S : Set (Qp p) := {z | z ∈ ℚ_[p]⟮π⟯ ∧ N z = 1 ∧ ‖z - 1‖ ≤ ‖(p : Qp p)‖ ^ 3} with hS
  have hSc : IsClosed S := (IrreducibleRadicalDegree.closed_E π).inter ((isClosed_eq hNc continuous_const).inter
    (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const))
  have hpow : ∀ a : ℕ, w ^ a ∈ S := fun a =>
    ⟨pow_mem hwE a, by rw [hNp, hNw, one_pow], PadicRootOfUnityTorsion.pow_close NormOneUnitNearOne.p3_lt.le (by positivity) hwn a⟩
  have hT : ∀ g, ((UnramifiedCharacterNorm.unramifiedCharOfFrobenius w g : (Qp p)ˣ) : Qp p) ∈ S := fun g => by
    rw [UnramifiedCharacterNorm.unramifiedCharOfFrobenius_val hwp]
    exact closure_minimal (by rintro _ ⟨a, rfl⟩; exact hpow a) hSc (zpwr_mem_closure_range_pow hwp _)
  have key : ∀ z ∈ S, z ∈ Set.range (algebraMap ℚ_[p] (Qp p)) → z = 1 := by
    rintro z hz ⟨c, rfl⟩
    have h := hNq c
    rw [hz.2.1] at h
    exact PadicRootOfUnityTorsion.tors (hz.2.2.trans NormOneUnitNearOne.p3_le) r hr.pos h.symm
  refine ⟨UnramifiedCharacterNorm.unramifiedCharOfFrobenius w, w, UnramifiedCharacterNorm.chrB_unramifiedCharOfFrobenius hwp, fun g => (hT g).2.2.trans NormOneUnitNearOne.p3_le, ?_, ?_⟩
  · intro e U hU
    obtain ⟨g, hgU, f, hf, hdeg⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open hU
    refine ⟨g, hgU, fun he => ?_⟩
    have hv : ((UnramifiedCharacterNorm.unramifiedCharOfFrobenius w g : (Qp p)ˣ) : Qp p) = w ^ f := by
      rw [UnramifiedCharacterNorm.unramifiedCharOfFrobenius_val hwp, PeriodModule.UnramifiedPowerFrobenius.nu_frob hdeg, neg_neg, PeriodModule.PadicExponentPower.padicPower_natCast hwp]
    have hq := key _ (hT g) (by rw [he]; exact eps_rat g e)
    rw [hv] at hq
    exact hw1 (PadicRootOfUnityTorsion.tors (hwn.trans NormOneUnitNearOne.p3_le) f hf hq)
  · intro g hg x hx hdeg hmem
    set z := ((UnramifiedCharacterNorm.unramifiedCharOfFrobenius w g : (Qp p)ˣ) : Qp p) with hz_def
    have hz := hT g
    have hz0 : z ≠ 0 := (UnramifiedCharacterNorm.unramifiedCharOfFrobenius w g).ne_zero
    have hz2 : z ^ 2 ∈ S := ⟨pow_mem hz.1 2, by rw [hNp, hz.2.1, one_pow],
      PadicRootOfUnityTorsion.pow_close NormOneUnitNearOne.p3_lt.le (by positivity) hz.2.2 2⟩
    have hz2q : z ^ 2 ∉ Set.range (algebraMap ℚ_[p] (Qp p)) := fun h =>
      hg (Units.ext (PadicRootOfUnityTorsion.tors (hz.2.2.trans NormOneUnitNearOne.p3_le) 2 two_pos (key _ hz2 h)))
    obtain ⟨a, ha⟩ := hmem
    have hx' : x = (z ^ 2)⁻¹ * algebraMap ℚ_[p] (Qp p) a := by
      rw [ha, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hz0), one_mul]
    have hxE : x ∈ ℚ_[p]⟮π⟯ := by
      rw [hx']; exact mul_mem (inv_mem hz2.1) (IntermediateField.algebraMap_mem _ a)
    have hxq : x ∉ Set.range (algebraMap ℚ_[p] (Qp p)) := by
      rintro ⟨b, hb⟩
      apply hz2q
      refine ⟨a / b, ?_⟩
      rw [map_div₀, hb, ha, mul_div_assoc, div_self hx, mul_one]
    have := IrreducibleRadicalDegree.deg_eq hr hπ hxE hxq
    omega
end PadicPowerClosure

theorem farK {p : ℕ} [Fact p.Prime] : T.UnramifiedCharLargePrimeDegree p := PadicPowerClosure.unramifiedCharLargePrimeDegree_holds
end SemistableCompatibility
end
end
section

open PadicHodge

namespace SemistableCompatibility
namespace CrystallineFrobeniusCharacter
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem chrB_of_crystalline_char {E : PadicCoeffField p} {H : Subgroup (Γ p)} {f : ℕ} (hf : PeriodModule.RDx H f) {η : Γ p → (OE E)ˣ} {x : Qp p}
    (hx : x ≠ 0) {e : Γ p → ℤ} (h : Classicality.IsCrystallineCharacter H f η (x ^ f) e) :
    IsIntegralCrystallineCharacter H (fun g => Units.map (OE E).val.toMonoidHom (η g)) x e := by
  refine ⟨h.2.1, fun g _ i j => ?_, hx, h.2.2.2, fun H' hl _ f' hf' => ?_⟩
  · fin_cases i; fin_cases j
    change ‖(PeriodModule.chL η g).val 0 0‖ ≤ 1
    rw [PeriodModule.CharacterGroupOperations.charRep_val, Matrix.diagonal_apply_eq]
    exact (η g : OE E).2.2
  · obtain ⟨t, rfl⟩ := hf.2 f' (ResidueDegreeFrobenius.residueFrobenius_mono hl hf'.1)
    have := PeriodModule.NearTrivialCharacterContinuity.frobeniusMatrix_scalar_pow h.2.2.1 t
    rw [← pow_mul] at this
    exact ResidueDegreeFrobenius.frobeniusMatrix_mono_subgroup hl this

theorem exists_crystallineChar_with_frobenius (hR : PeriodModule.RamChr p) (H : Subgroup (Γ p)) (x : Qp p) (hH : IsOpen (H : Set (Γ p))) (hx : x ≠ 0) :
    ∃ H' ≤ H, IsOpen (H' : Set (Γ p)) ∧
      ∃ (ψ : Γ p → (Qp p)ˣ) (e : Γ p → ℤ), IsIntegralCrystallineCharacter H' ψ x e ∧ ∀ δ δ', Classicality.SameFixedFieldEmbedding H' δ δ' → e δ = e δ' := by
  obtain ⟨f, hf⟩ := ResidueDegreeFrobenius.exists_residueDegree hH
  obtain ⟨H', E', η, e, hl, ho, hf', -, -, -, hc, hs⟩ :=
    hR H f (x ^ f) (⊥ : PadicCoeffField p) hH hf (pow_ne_zero _ hx) inferInstance
  exact ⟨H', hl, ho, _, e, chrB_of_crystalline_char hf' hx hc, hs⟩

end
end CrystallineFrobeniusCharacter
end SemistableCompatibility
end
section

open PadicHodge
open scoped Classical

namespace SemistableCompatibility
namespace CrystallineCharacterNormalisation
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_chrB_frobenius_congr_prod (H : Subgroup (Γ p)) (k c : ℕ) (ψ : Fin k → Γ p → (Qp p)ˣ) (b : Fin k → Qp p) (e : Fin k → Γ p → ℤ)
    (hH : IsOpen (H : Set (Γ p))) (hχ : ∀ i, IsIntegralCrystallineCharacter H (ψ i) (b i) (e i)) (he : ∀ i δ, ∀ s ∈ H, e i (δ * s) = e i δ) :
    ∃ H' ≤ H, ∃ (f : ℕ) (T : Finset (Γ p)) (π : Γ p → Qp p), Classicality.EmbeddingRepresentatives H' f T π ∧ ∀ i,
      (∀ h ∈ H', ‖((ψ i h : (Qp p)ˣ) : Qp p) - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖) ∧
      ‖b i ^ f / ∏ δ ∈ T, π δ ^ e i δ - 1‖ ≤ ‖(4 * (p : Qp p) ^ c)‖ := by
  set r := ‖(4 * (p : Qp p) ^ c)‖ with hr
  have r0 : 0 < r := by
    have := UnitPowerCongruence.norm_prime_pow_add_two_le_norm_four_mul (p := p) c
    exact (pow_pos (PeriodModule.PrincipalUnitRoots.norm_p_pos₃ (p := p)) _).trans_le this
  obtain ⟨θ, bθ, hθ⟩ := CharacterNearOne.exists_chrB_indicator_weight hH
  obtain ⟨T₀, hT₀⟩ := CrystallineCharacterWeights.t_ex hH
  obtain ⟨f₀, hf₀⟩ := ResidueDegreeFrobenius.exists_residueDegree hH
  have hd := PeriodModule.FrobeniusSlopePoint.card_T hH hT₀
  set B : Fin k → Qp p := fun i => ∏ τ ∈ T₀, bθ τ ^ e i τ with hBdef
  have hB : ∀ i, IsIntegralCrystallineCharacter H (∏ τ ∈ T₀, θ τ ^ e i τ) (B i) (fun δ => e i δ) := fun i =>
    CharacterNearOne.chrB_congr_weight (EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_prod T₀ hH fun τ _ => CharacterNearOne.chrB_zpow hH (hθ τ) (e i τ)) fun δ => by
      rw [Finset.sum_apply]; exact CrystallineCharacterWeights.sum_cls hH hT₀ (he i) δ
  set u : Fin k → Qp p := fun i => b i * (B i)⁻¹ with hudef
  have hz : ∀ i, IsIntegralCrystallineCharacter H (ψ i * (∏ τ ∈ T₀, θ τ ^ e i τ)⁻¹) (u i) (fun _ => 0) := fun i =>
    CharacterNearOne.chrB_congr_weight (EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_mul (hχ i) (EichlerShimuraIwahori.CrystallineCharacterProducts.crystallineChar_inv (hB i))) fun δ => by simp
  have hu : ∀ i, ‖u i‖ = 1 := fun i => CharacterNearOne.nrm_zero hH hf₀ (hz i)
  have hbθ : ∀ τ, ‖bθ τ‖ ^ T₀.card = ‖(p : Qp p)‖ := fun τ => hd ▸ CharacterNearOne.nrm_one hH hf₀ (hθ τ)
  have B0 : ∀ i, B i ≠ 0 := fun i => Finset.prod_ne_zero_iff.2 fun τ _ => zpow_ne_zero _ (hθ τ).2.2.1
  choose n n0 hn using fun i => UnitPowerCongruence.unit_N (hu i) c
  set N := ∏ i, n i with hNdef
  have N0 : 0 < N := Finset.prod_pos fun i _ => n0 i
  have hN : ∀ i t, N ∣ t → ‖u i ^ t - 1‖ ≤ r := fun i t ht => by
    obtain ⟨m, rfl⟩ := (Finset.dvd_prod_of_mem n (Finset.mem_univ i)).trans ht
    exact hn i m
  choose U Uo hUi using fun i => CharacterNearOne.exists_open_norm_sub_one_le_of_chrB (hχ i) r0
  set H₂ := H ⊓ ⨅ i, U i with hH₂
  have H₂o : IsOpen (H₂ : Set (Γ p)) := by
    rw [hH₂, Subgroup.coe_inf, Subgroup.coe_iInf]; exact hH.inter (isOpen_iInter_of_finite fun i => Uo i)
  obtain ⟨H₃, h32, H₃o, hdiv⟩ := ResidueRootDegree.deg_ext H₂o N0
  have h3 : H₃ ≤ H := h32.trans inf_le_left
  obtain ⟨f', hf'⟩ := ResidueDegreeFrobenius.exists_residueDegree H₃o
  obtain ⟨S, S0, SH, hrep, inj⟩ := EmbeddingClassRepresentatives.reps hH H₃o h3 hT₀
  choose x hx using fun τ => IsAlgClosed.exists_pow_nat_eq (bθ τ ^ f') S0
  choose rep hrep0 using fun δ => (hT₀ δ).exists
  set π : Γ p → Qp p := fun δ => x (rep δ) with hπdef
  have hπ : ∀ τ ∈ T₀, ∀ s ∈ S, π (τ * s) = x τ := fun τ hτ s hs => by
    simp only [hπdef]
    congr 1
    exact (hT₀ (τ * s)).unique (hrep0 _) ⟨hτ, EmbeddingClassRepresentatives.sameK_of_inv_mul_mem (by simpa using H.inv_mem (SH s hs))⟩
  set T' := (T₀ ×ˢ S).image (fun y : Γ p × Γ p => y.1 * y.2) with hT'
  have cardT : T'.card = T₀.card * S.card := by rw [hT', Finset.card_image_of_injOn inj, Finset.card_product]
  have prodT : ∀ F : Γ p → Qp p, ∏ δ ∈ T', F δ = ∏ τ ∈ T₀, ∏ s ∈ S, F (τ * s) := fun F => by
    rw [hT', Finset.prod_image inj, Finset.prod_product]
  refine ⟨H₃, h3, f', T', π, ⟨H₃o, hf', hrep, fun δ hδ => ?_⟩, fun i => ⟨fun h hh => ?_, ?_⟩⟩
  · obtain ⟨⟨τ, s⟩, hm, rfl⟩ := Finset.mem_image.1 hδ
    obtain ⟨hτ, hs⟩ := Finset.mem_product.1 hm
    rw [hπ τ hτ s hs, cardT, Nat.mul_comm T₀.card S.card, pow_mul, ← norm_pow, hx, norm_pow, ← pow_mul,
      Nat.mul_comm f' T₀.card, pow_mul, hbθ]
  · have hh3 := h32 hh
    exact hUi i h ((Subgroup.mem_iInf.1 hh3.2) i) hh3.1
  · have e1 : ∏ δ ∈ T', π δ ^ e i δ = B i ^ f' := by
      rw [prodT, hBdef, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun τ hτ => ?_
      rw [Finset.prod_congr rfl (fun s hs => by rw [hπ τ hτ s hs, he i τ s (SH s hs)]), Finset.prod_const,
        ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx, ← zpow_natCast (bθ τ) f', ← zpow_mul,
        mul_comm, zpow_mul, zpow_natCast]
    have eb : b i = u i * B i := by rw [hudef]; simp only; rw [mul_assoc, inv_mul_cancel₀ (B0 i), mul_one]
    rw [e1, eb, mul_pow, mul_div_assoc, div_self (pow_ne_zero _ (B0 i)), mul_one]
    exact hN i f' (hdiv f' hf'.1)

end
end CrystallineCharacterNormalisation
end SemistableCompatibility
end
section

open PadicHodge PadicHodge.V

namespace SemistableCompatibility
namespace UnramifiedCharacterFrobeniusValue
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem iter {h₀ : Γ p} {f : ℕ} (hd : Deg h₀ 0 f) (j : ℕ) {x : Fl p} (hx : IsFrobeniusPeriodic x) : σF (h₀ ^ j) x ^ p ^ (f * j) = x := by
  induction j generalizing x with
  | zero => simp [σF_one]
  | succ j ih =>
    rw [pow_succ, σF_mul, Nat.mul_succ, pow_add, pow_mul]
    rw [ih (IsFrobeniusPeriodic.σ hx h₀), PeriodModule.UnramifiedPowerFrobenius.fix_f hd hx]

theorem frob_inj {x y : Fl p} {k : ℕ} (h : x ^ p ^ k = y ^ p ^ k) : x = y := by
  have : (x - y) ^ p ^ k = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.1 this)

theorem period {r : Fl p} {f₁ : ℕ} (hr : r ^ p ^ f₁ = r) (hd : ∀ a b, a < b → b < f₁ → r ^ p ^ a ≠ r ^ p ^ b)
    {t : ℕ} (ht : r ^ p ^ t = r) (f0 : 0 < f₁) : f₁ ∣ t := by
  have e : t = f₁ * (t / f₁) + t % f₁ := (Nat.div_add_mod t f₁).symm
  have h2 : r ^ p ^ (t % f₁) = r := by
    have := ht
    rw [e, pow_add, pow_mul, pow_fix hr (t / f₁)] at this
    exact this
  by_contra hn
  have s0 : 0 < t % f₁ := Nat.pos_of_ne_zero fun h => hn (Nat.dvd_of_mod_eq_zero h)
  exact hd 0 (t % f₁) s0 (Nat.mod_lt t f0) (by rw [pow_zero, pow_one, h2])

end
end UnramifiedCharacterFrobeniusValue
end SemistableCompatibility

namespace SemistableCompatibility
namespace UnramifiedCharacterFrobeniusValue
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_dvd_of_zpow_mem_Zf {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : PeriodModule.RDx H f) {h₀ : Γ p}
    (hd : Deg h₀ 0 f) {m : ℕ} (m0 : 0 < m) : ∃ N', ∀ k : ℤ, h₀ ^ k ∈ FiniteFieldFixingSubgroup p N' → (m : ℤ) ∣ k := by
  obtain ⟨H₁, -, H₁o, hdiv⟩ := ResidueRootDegree.deg_ext hH (Nat.mul_pos m0 hf.1.1)
  obtain ⟨f₁, hf₁⟩ := ResidueDegreeFrobenius.exists_residueDegree H₁o
  have mf : m * f ∣ f₁ := hdiv f₁ hf₁.1
  obtain ⟨r, rFb, rfix, rdist⟩ := PeriodModule.TiltResidueGenerator.ex_gen H₁o hf₁
  have rp : r ^ p ^ f₁ = r := PeriodModule.TiltResidueGenerator.pow_f H₁o hf₁.1 rFb rfix
  refine ⟨f₁, fun k hk => ?_⟩
  have rK : r ^ p ^ f₁.factorial = r := by
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hf₁.1.1 le_rfl
    rw [hc]; exact pow_fix rp c
  have hj : h₀ ^ k.natAbs ∈ FiniteFieldFixingSubgroup p f₁ := by
    rcases Int.natAbs_eq k with h | h
    · rw [h, zpow_natCast] at hk; exact hk
    · rw [h, zpow_neg, zpow_natCast] at hk; simpa using (FiniteFieldFixingSubgroup p f₁).inv_mem hk
  have e2 := iter hd k.natAbs rFb
  rw [hj r rK] at e2
  have d1 : m * f ∣ f * k.natAbs := mf.trans (period rp rdist e2 hf₁.1.1)
  rw [mul_comm m f] at d1
  exact Int.natCast_dvd.2 (Nat.dvd_of_mul_dvd_mul_left hf.1.1 d1)

theorem fin_chr {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ} (hf : PeriodModule.RDx H f) {h₀ : Γ p}
    (hd : Deg h₀ 0 f) {m : ℕ} (m0 : 0 < m) {Ω : Qp p} (hΩ : Ω ^ m = 1) :
    ∃ χ : Γ p → Qp p, (∀ a ∈ H, ∀ b ∈ H, χ (a * b) = χ a * χ b) ∧ (∀ g, ‖χ g‖ = 1) ∧
      (∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H → χ g = 1) ∧
      (∀ g ∈ H, Deg g 0 0 → χ g = 1) ∧ (∀ g ∈ H, ∀ t : ℕ, Deg g 0 (f * t) → χ g = Ω ^ t) := by
  obtain ⟨N', hN'⟩ := exists_dvd_of_zpow_mem_Zf hH hf hd m0
  have gen := PeriodModule.UnramifiedDegreeDivisibility.gen_h0 hH hf hd N'
  have Ω0 : Ω ≠ 0 := by rintro rfl; simp [zero_pow m0.ne'] at hΩ
  have wd : ∀ g (n n' : ℤ), (h₀ ^ n)⁻¹ * g ∈ FiniteFieldFixingSubgroup p N' → (h₀ ^ n')⁻¹ * g ∈ FiniteFieldFixingSubgroup p N' → Ω ^ n = Ω ^ n' := by
    intro g n n' h1 h2
    have h3 : h₀ ^ (n' - n) ∈ FiniteFieldFixingSubgroup p N' := by
      have := (FiniteFieldFixingSubgroup p N').mul_mem h1 ((FiniteFieldFixingSubgroup p N').inv_mem h2)
      have e : (h₀ ^ n)⁻¹ * g * ((h₀ ^ n')⁻¹ * g)⁻¹ = h₀ ^ (n' - n) := by group
      rwa [e] at this
    obtain ⟨c, hc⟩ := hN' _ h3
    have : Ω ^ (n' - n) = 1 := by rw [hc, zpow_mul, zpow_natCast, hΩ, one_zpow]
    rw [zpow_sub₀ Ω0, div_eq_one_iff_eq (zpow_ne_zero _ Ω0)] at this
    exact this.symm
  choose! n hn using gen
  have n1 : ‖Ω‖ = 1 := by
    have := congrArg norm hΩ
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) m0.ne').1 this
  have triv : ∀ g ∈ H, g ∈ FiniteFieldFixingSubgroup p N' → Ω ^ n g = 1 := fun g hg hz => by
    rw [wd g (n g) 0 (hn g hg) (by simpa using hz), zpow_zero]
  refine ⟨fun g => Ω ^ n g, fun a ha b hb => ?_, fun g => by rw [norm_zpow, n1, one_zpow],
    ⟨FiniteFieldFixingSubgroup p N', isOpen_Zf N', fun g hz hg => triv g hg hz⟩, fun g hg h0 => triv g hg fun β hβ =>
      PeriodModule.UnramifiedAdditiveCharacter.fix_in h0 ⟨N'.factorial, N'.factorial_pos, hβ⟩, fun g hg t ht => ?_⟩
  · have v : (h₀ ^ (n a + n b))⁻¹ * (a * b) ∈ FiniteFieldFixingSubgroup p N' := by
      have c1 : h₀ ^ (-(n b)) * ((h₀ ^ n a)⁻¹ * a) * (h₀ ^ (-(n b)))⁻¹ ∈ FiniteFieldFixingSubgroup p N' :=
        (inferInstance : (FiniteFieldFixingSubgroup p N').Normal).conj_mem _ (hn a ha) _
      have := (FiniteFieldFixingSubgroup p N').mul_mem c1 (hn b hb)
      have e : h₀ ^ (-(n b)) * ((h₀ ^ n a)⁻¹ * a) * (h₀ ^ (-(n b)))⁻¹ * ((h₀ ^ n b)⁻¹ * b) =
          (h₀ ^ (n a + n b))⁻¹ * (a * b) := by group
      rwa [e] at this
    show Ω ^ n (a * b) = Ω ^ n a * Ω ^ n b
    rw [← zpow_add₀ Ω0]
    exact wd _ _ _ (hn _ (H.mul_mem ha hb)) v
  · have v : (h₀ ^ (t : ℤ))⁻¹ * g ∈ FiniteFieldFixingSubgroup p N' := fun β hβ => by
      have hF : IsFrobeniusPeriodic β := ⟨N'.factorial, N'.factorial_pos, hβ⟩
      have e : σF g β = σF (h₀ ^ t) β :=
        frob_inj ((PeriodModule.UnramifiedPowerFrobenius.fix_f ht hF).trans (iter hd t hF).symm)
      rw [zpow_natCast, σF_mul, e, ← σF_mul, inv_mul_cancel, σF_one]
    show Ω ^ n g = Ω ^ t
    rw [wd g (n g) t (hn g hg) v, zpow_natCast]

end
end UnramifiedCharacterFrobeniusValue
end SemistableCompatibility
end
section

open PadicHodge

namespace SemistableCompatibility
namespace UnitDecompositionUnramified
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PeriodModule.PrincipalUnitRoots PadicUnitPowers

theorem decomp_unit {u : Qp p} (hu : ‖u‖ = 1) :
    ∃ (ξ w : Qp p) (m : ℕ), 0 < m ∧ ξ ^ m = 1 ∧ u = ξ * w ∧ ‖w - 1‖ < 1 := by
  obtain ⟨n, n0, hn⟩ := PeriodModule.FrobeniusSlopePoint.frob_near hu.le
  have hp1 : 1 < p ^ n := Nat.one_lt_pow n0.ne' (Fact.out : p.Prime).one_lt
  set m := p ^ n - 1 with hm
  have m0 : 0 < m := by omega
  have e : u ^ p ^ n = u ^ m * u := by rw [← pow_succ, hm, Nat.sub_add_cancel hp1.le]
  have hm1 : ‖u ^ m - 1‖ < 1 := by
    have : u ^ p ^ n - u = u * (u ^ m - 1) := by rw [e]; ring
    rw [this, norm_mul, hu, one_mul] at hn; exact hn
  obtain ⟨y, hy, hy1⟩ := root_near (u ^ m) m0
  have y1 : ‖y - 1‖ < 1 := by
    by_contra h
    have := one_le_pow₀ (n := m) (not_lt.1 h)
    linarith
  have y0 : y ≠ 0 := by
    rintro rfl
    simp at y1
  have u0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  refine ⟨u / y, y, m, m0, ?_, by field_simp, y1⟩
  rw [div_pow, hy, div_self (pow_ne_zero _ u0)]

theorem exists_unramified_char_of_one_unit {w : Qp p} (hw : ‖w - 1‖ < 1) : ∃ φ : Γ p → Qp p, (∀ a b, φ (a * b) = φ a * φ b) ∧
    (∀ g, ‖φ g‖ = 1) ∧ (∀ k, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, ‖φ g - 1‖ ≤ ‖(p : Qp p)‖ ^ k) ∧
    (∀ g, Deg g 0 0 → φ g = 1) ∧ (∀ g f, Deg g 0 f → φ g = w ^ f) := by
  obtain ⟨K, hK⟩ := eventually_norm_pow_p_pow_sub_one_le hw 1
  have hV : ‖w ^ p ^ K - 1‖ ≤ ‖(p : Qp p)‖ := by simpa using hK K le_rfl
  have hw1 : ‖w‖ = 1 := nrm_eq hw
  refine ⟨fun g => unitPadicPow w K (-PeriodModule.UnramifiedAdditiveCharacter.nu g), fun a b => ?_, fun g => unitPadicPow_norm hw1 hV _, fun k => ?_,
    fun g hg => ?_, fun g f hg => ?_⟩
  · simp only; rw [PeriodModule.UnramifiedAdditiveCharacter.nu_mul, neg_add, unitPadicPow_add hw1 hV]
  · obtain ⟨U, hU, h⟩ := PeriodModule.UnramifiedAdditiveCharacter.exists_open_subgroup_pow_dvd_nu (p := p) (k + K)
    refine ⟨U, hU, fun g hg => norm_unitPadicPow_sub_one_le hw1 hV ?_⟩
    obtain ⟨z, hz⟩ := h g hg
    rw [hz, map_neg, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, neg_zero]
  · simp only; rw [PeriodModule.UnramifiedAdditiveCharacter.nu_in hg, neg_zero]; exact unitPadicPow_zero hw1 hV
  · simp only; rw [PeriodModule.UnramifiedPowerFrobenius.nu_frob hg, neg_neg]; exact unitPadicPow_nat hw1 hV f

theorem exists_chrB_weight_zero_of_norm_eq_one (H : Subgroup (Γ p)) (u : Qp p) (hH : IsOpen (H : Set (Γ p))) (hu : ‖u‖ = 1) :
    ∃ ψ, IsIntegralCrystallineCharacter H ψ u fun _ => 0 := by
  have u0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  obtain ⟨ξ, w, m, m0, hξ, rfl, hw⟩ := decomp_unit hu
  obtain ⟨f, hf⟩ := ResidueDegreeFrobenius.exists_residueDegree hH
  obtain ⟨h₀, -, hd⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hH hf
  obtain ⟨χ, χm, χn, ⟨U, Uo, hU⟩, χi, χd⟩ := UnramifiedCharacterFrobeniusValue.fin_chr hH hf hd m0 (Ω := ξ ^ f)
    (by rw [← pow_mul, mul_comm, pow_mul, hξ, one_pow])
  obtain ⟨φ, φm, φn, φc, φi, φd⟩ := exists_unramified_char_of_one_unit hw
  set F : Γ p → Qp p := fun g => χ g * φ g with hF
  have Fn : ∀ g, ‖F g‖ = 1 := fun g => by rw [hF, norm_mul, χn, φn, one_mul]
  have F0 : ∀ g, F g ≠ 0 := fun g => norm_ne_zero_iff.1 (by rw [Fn]; exact one_ne_zero)
  set ψ : Γ p → (Qp p)ˣ := fun g => Units.mk0 (F g) (F0 g) with hψ
  have Fm : ∀ a ∈ H, ∀ b ∈ H, F (a * b) = F a * F b := fun a ha b hb => by
    rw [hF]; simp only; rw [χm a ha b hb, φm]; ring
  have Fc : ContinuousOn F H := PeriodModule.NearTrivialCharacterContinuity.continuousOn_of_close_to_one Fm (fun g _ => (Fn g).le) fun k => by
    obtain ⟨U', U'o, h⟩ := φc k
    refine ⟨U ⊓ U', by rw [Subgroup.coe_inf]; exact Uo.inter U'o, fun g hg gH => ?_⟩
    rw [hF]; simp only; rw [hU g hg.1 gH, one_mul]; exact h g hg.2
  have rep : ∀ H' ≤ H, IsOpen (H' : Set (Γ p)) → IsRepL H' (ch1 ψ) := fun H' hl ho =>
    isLocalRep_diagonal_iff.2 ⟨ho, fun _ => ⟨fun a ha b hb => Units.ext (by simp [hψ, Fm a (hl ha) b (hl hb)]), Fc.mono hl⟩⟩
  have un : ∀ H' ≤ H, ∀ g ∈ H', Deg g 0 0 → ch1 ψ g = 1 := fun H' hl g hg h0 => by
    refine Units.ext ?_
    rw [EichlerShimuraIwahori.CharacterRankOneMatrices.c1_val]
    ext i j; fin_cases i; fin_cases j
    simp [hψ, hF, χi g (hl hg) h0, φi g h0]
  have cr := PadicHodge.crystalline_weight_zero_of_unramified p 1 H _ (rep H le_rfl hH) (un H le_rfl)
  refine ⟨ψ, cr.1, fun g _ i j => ?_, u0, fun δ => by simpa using PeriodModule.NearTrivialCharacterContinuity.dbs_weight_zero_of_unramified cr.1 cr.2 δ,
    fun H' hl hH' f' hf' => ?_⟩
  · fin_cases i; fin_cases j
    simp [EichlerShimuraIwahori.CharacterRankOneMatrices.c1_val, hψ, Fn]
  · obtain ⟨g₀, g₀H, hd'⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hH' hf'
    obtain ⟨t, rfl⟩ := hf.2 f' (ResidueDegreeFrobenius.residueFrobenius_mono hl hf'.1)
    have hU' := (EichlerShimuraIwahori.laws_holds p).unr 1 H' _ (f * t) g₀ hf'.1 (rep H' hl hH') (un H' hl) g₀H hd'
    convert hU' using 1
    refine EichlerShimuraIwahori.CharacterRankOneMatrices.m1_ext ?_
    rw [PeriodModule.CharacterGroupOperations.scalar_fin_one_apply, EichlerShimuraIwahori.CharacterRankOneMatrices.c1_val, Matrix.diagonal_apply_eq]
    simp only [hψ, Units.val_mk0, hF]
    rw [χd g₀ (hl g₀H) t hd', φd g₀ _ hd', mul_pow, pow_mul ξ f t]

end
end UnitDecompositionUnramified
end SemistableCompatibility
end
