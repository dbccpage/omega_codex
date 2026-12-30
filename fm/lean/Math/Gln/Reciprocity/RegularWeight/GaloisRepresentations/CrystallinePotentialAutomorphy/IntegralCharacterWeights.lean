import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.StrongIrreducibilityReduction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.LocalConditionsCongruence
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.FreePermutationCycles
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.TruncatedExpLog
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.ShapeCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.UnitaryHalfTwist
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace IntegralLineCharacter
namespace IntegralLineCharacterProof
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open LineCharacterDeRham LineCharacterProperties LineCharacterProperties.EigenvalueNormBound LineCharacterProperties.EigenvalueUnit

theorem conditionalIntegralLineCharacter_main : ConditionalIntegralLineCharacter := by
  intro hX p _ M _ U W e ρ v χ hl
  have hR : IsRep (Gal M) (EllipticTateModule.du ρ) := (((hX M W hl.curveCondition.ovr).2.2.2.2 p).2 e ρ hl.tate).2.1
  have hI : ∀ g ∈ Gal M, ‖(χ g : Ql p)‖ ≤ 1 ∧ ‖(((χ g)⁻¹ : (Ql p)ˣ) : Ql p)‖ ≤ 1 := fun g hg =>
    ⟨norm_eig (fun i j => by rw [gen_ent]; exact norm_coe_integer_le_one₅ _) hl.nz (hl.eig g hg),
     norm_eig (B := ((gen (EllipticTateModule.du ρ) g)⁻¹).val) (fun i j => by rw [gen_inv_ent]; exact norm_coe_integer_le_one₅ _) hl.nz
      (eig_inv (hl.eig g hg))⟩
  have hM : ∀ a ∈ Gal M, ∀ b ∈ Gal M, χ (a * b) = χ a * χ b := by
    intro a ha b hb
    apply Units.ext
    refine eig_eq hl.nz (hl.eig _ (mul_mem ha hb)) ?_
    have : gen (EllipticTateModule.du ρ) (a * b) = gen (EllipticTateModule.du ρ) a * gen (EllipticTateModule.du ρ) b := by
      simp only [gen, hR.1 a ha b hb, map_mul]
    rw [this, Units.val_mul, ← Matrix.mulVec_mulVec, hl.eig b hb, Matrix.mulVec_smul, hl.eig a ha, smul_smul,
      Units.val_mul, mul_comm]
  have hc : ContinuousOn (fun g => (χ g : Ql p)) (Gal M) := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hl.nz (funext h)
    have h1 : ContinuousOn (fun g => ((gen (EllipticTateModule.du ρ) g).val *ᵥ v) i / v i) (Gal M) :=
      (((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)).comp_continuousOn hR.2).div_const _
    refine h1.congr fun g hg => ?_
    simp only [hl.eig g hg, Pi.smul_apply, smul_eq_mul]
    field_simp
  have h2 : ContinuousOn (fun g => (RegularReciprocity.chRep χ g).val) (Gal M) := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    simpa [RegularReciprocity.chRep, Subsingleton.elim i j] using hc
  refine ⟨intModel χ, ⟨fun a ha b hb => ?_, h2.congr fun g hg => by rw [generic_intModel_eq (hI g hg)]⟩, fun g hg => generic_intModel_eq (hI g hg)⟩
  simp only [intModel, ← map_mul]
  congr 1
  apply Units.ext
  apply Subtype.ext
  show ((unitOf χ (a * b) : Ol p) : Ql p) = ((unitOf χ a : Ol p) : Ql p) * ((unitOf χ b : Ol p) : Ql p)
  rw [coe_unitOf₂ (hI _ (mul_mem ha hb)), coe_unitOf₂ (hI a ha), coe_unitOf₂ (hI b hb), hM a ha b hb, Units.val_mul]

end IntegralLineCharacterProof
end IntegralLineCharacter
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace LineCharacterProperties
namespace LineCharacterCyclotomicDet
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open LineCharacterDeRham

variable {p : ℕ} [Fact p.Prime]

theorem gen_mul {D : Rep 2 (Ol p)} {M : Fld} (hD : IsRep (Gal M) D) {a b : G} (ha : a ∈ Gal M) (hb : b ∈ Gal M) :
    gen D (a * b) = gen D a * gen D b := by
  simp only [gen, hD.1 a ha b hb, map_mul]

theorem det_dual_tateModule_eq_inv_cyclotomic (hT : EllipticTateModule.T.TateDeterminantCyclotomic) {M : Fld} {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → EllipticTateModule.Pt W} {ρ : Rep 2 ℤ_[p]}
    (hW : EllipticTateModule.IsEllipticCurveOver M W) (hρ : EllipticTateModule.Tate M W e ρ) {g : G} (hg : g ∈ Gal M) :
    (gen (EllipticTateModule.du ρ) g).val.det = DworkFamily.St.eps p g ^ (-1 : ℤ) := by
  set f : ℤ_[p] →+* Ql p := (algebraMap (Ol p) (Ql p)).comp (EllipticTateModule.zO p) with hf
  have e1 : (gen (EllipticTateModule.du ρ) g).val.det = f ((ρ g)⁻¹).val.det := by
    rw [RingHom.map_det, ← Matrix.det_transpose]; rfl
  have e2 : f (ρ g).val.det * f ((ρ g)⁻¹).val.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, map_one]
  have e3 : f (ρ g).val.det = DworkFamily.St.eps p g := by
    rw [hT p M W e ρ hW hρ g hg]; rfl
  rw [e1, zpow_neg_one, ← e3]
  exact eq_inv_of_mul_eq_one_right e2

theorem trivialAndDetCharacterDeRham_aux : TrivialAndDetCharacterDeRham := by
  intro H hX hT p _ M _ U W e ρ v χ hl hc
  have hR : IsRep (Gal M) (EllipticTateModule.du ρ) := (((hX M W hl.curveCondition.ovr).2.2.2.2 p).2 e ρ hl.tate).2.1
  have fd : FiniteDimensional ℚ M := hl.curveCondition.ovr.fd
  obtain ⟨a, hm, ha⟩ : ∃ a : ℤ, (∀ g ∈ Gal M, ∀ h ∈ Gal M, χ (g * h) = χ g * χ h) ∧
      ∀ g ∈ Gal M, (χ g : Ql p) = DworkFamily.St.eps p g ^ a := by
    rcases hc with h1 | h2
    · refine ⟨0, fun g hg h hh => Units.ext ?_, fun g hg => by rw [h1 g hg, zpow_zero]⟩
      rw [Units.val_mul, h1 _ (mul_mem hg hh), h1 g hg, h1 h hh, one_mul]
    · refine ⟨-1, fun g hg h hh => Units.ext ?_, fun g hg => by rw [h2 g hg, det_dual_tateModule_eq_inv_cyclotomic hT hl.curveCondition.ovr hl.tate hg]⟩
      rw [Units.val_mul, h2 _ (mul_mem hg hh), h2 g hg, h2 h hh, gen_mul hR hg hh, Units.val_mul, Matrix.det_mul]
  have hp : RegularReciprocity.Geo .pcr M (fun _ => {-a}) (RegularReciprocity.chRep χ) := (H.twist p).2 M M a χ fd le_rfl hm ha
  exact ⟨_, (H.kind p 1 .dR M _ _ fd).1 hp⟩

end LineCharacterCyclotomicDet
end LineCharacterProperties
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace DeRhamReciprocity.N
namespace LineCharacterProperties
namespace LineCharacterGeometric
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open LineCharacterDeRham LocalConditionCongr

variable {p : ℕ} [Fact p.Prime]

def WtAt (M : Fld) (r : Rep 1 (Ol p)) (j : Qb →+* Ql p) (m : Multiset ℤ) : Prop :=
  ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P ∧ PadicHodge.Ind j P ∧ PadicHodge.HasHT (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j r) 1 m ∧ m.card = 1

def muOf (M : Fld) (r : Rep 1 (Ol p)) : RegularReciprocity.HTw p := fun j => if h : ∃ m, WtAt M r j m then Classical.choose h else {0}

theorem muOf_card (M : Fld) (r : Rep 1 (Ol p)) (j : Qb →+* Ql p) : (muOf M r j).card = 1 := by
  by_cases hq : ∃ m, WtAt M r j m
  · rw [muOf, dif_pos hq]
    obtain ⟨_, -, -, -, -, h⟩ := Classical.choose_spec hq
    exact h
  · rw [muOf, dif_neg hq]
    rfl

theorem muOf_spec {M : Fld} {r : Rep 1 (Ol p)} {j : Qb →+* Ql p} (hq : ∃ m, WtAt M r j m) : WtAt M r j (muOf M r j) := by
  rw [muOf, dif_pos hq]
  exact Classical.choose_spec hq

theorem deRhamCharacterOfCrystalline_aux : DeRhamCharacterOfCrystalline := by
  intro hX hT hG p _ M _ U W e ρ v χ hl r hr hre hcb
  obtain ⟨B, hB⟩ := (DualTateModuleGoodPlaces.isRep_and_unramified_ae_dual_tateModule hX hT hG hl.curveCondition.ovr hl.tate).2
  have hloc : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ j, PadicHodge.Ind j P →
      PadicHodge.DeR (PadicHodge.localGaloisComap j M P) (PadicHodge.localPullbackRep j r) ∧ ∃ m, WtAt M r j m := by
    intro P hP hp j hj
    obtain ⟨Mw, hd, -⟩ := (hcb P hP hp).2
    have h2 := hd.2 j hj
    exact ⟨h2.1, Mw j, P, hP, hp, hj, h2.2, PadicHodge.HasHT.card h2.2 ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ h2.1)⟩
  have heq : ∀ (P : Ideal Zb) (j : Qb →+* Ql p), ∀ γ ∈ PadicHodge.localGaloisComap j M P,
      PadicHodge.localPullbackRep j r γ = DworkFamily.St.pullbackToLocalGalois j (RegularReciprocity.chRep χ) γ := fun P j γ hγ => hre _ hγ.2
  refine ⟨muOf M r, ⟨fun a ha b hb => ?_, ?_⟩, ⟨B, fun P hP hoff g hg => ?_⟩,
    fun P hP hp => ⟨trivial, fun j hj => ?_⟩, fun j => muOf_card M r j⟩
  · rw [← hre _ (mul_mem ha hb), ← hre a ha, ← hre b hb]
    simp only [gen, hr.1 a ha b hb, map_mul]
  · exact hr.2.congr fun g hg => by simp only [hre g hg]
  · have h1 := hB P hP hoff g hg
    have h3 := hl.eig g hg.2
    have h4 : (gen (EllipticTateModule.du ρ) g).val = 1 := by simp [gen, h1]
    rw [h4, Matrix.one_mulVec] at h3
    have h5 : (χ g : Ql p) = 1 := (smul_left_injective (Ql p) hl.nz (h3.symm.trans (one_smul _ v).symm))
    ext i j
    simp [RegularReciprocity.chRep, h5]
  · obtain ⟨hd, hq⟩ := hloc P hP hp j hj
    obtain ⟨P', -, -, hj', hht, -⟩ := muOf_spec hq
    have : P' = P := Ideal.ext fun x => (hj' x).trans (hj x).symm
    subst this
    exact ⟨deRham_congr₂ (heq _ _) hd, hasHodgeTateWeights_congr (heq _ _) hht⟩

end LineCharacterGeometric
end LineCharacterProperties
end DeRhamReciprocity.N
end
end
section

noncomputable section
namespace DeRhamReciprocity.N

theorem IntegralLineCharacter.conditionalIntegralLineCharacter_holds : IntegralLineCharacter.ConditionalIntegralLineCharacter := IntegralLineCharacter.IntegralLineCharacterProof.conditionalIntegralLineCharacter_main

theorem LineCharacterProperties.deRhamCharacterOfCrystalline_holds : LineCharacterProperties.DeRhamCharacterOfCrystalline := LineCharacterProperties.LineCharacterGeometric.deRhamCharacterOfCrystalline_aux

theorem LineCharacterProperties.trivialAndDetCharacterDeRham_holds : LineCharacterProperties.TrivialAndDetCharacterDeRham := LineCharacterProperties.LineCharacterCyclotomicDet.trivialAndDetCharacterDeRham_aux

end DeRhamReciprocity.N

end
end
section

open scoped Matrix Kronecker
open AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.N
namespace UnipotentLogKronecker
open DeRhamReciprocity.F.GaloisPurity
variable {p : ℕ} [Fact p.Prime] {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem truncatedLog_eq_logUnipotent (U : Matrix n n (Ql p)) : lgT U = AutomorphyLifting.Q.unipotentLog₃ U := by
  unfold lgT AutomorphyLifting.Q.unipotentLog₃
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; rfl

theorem logUnipotent_pow {U : Matrix n n (Ql p)} (hU : IsNilpotent (U - 1)) (q : ℕ) :
    AutomorphyLifting.Q.unipotentLog₃ (U ^ q) = (q : Ql p) • AutomorphyLifting.Q.unipotentLog₃ U := by
  have hL := AutomorphyLifting.Q.TruncatedExpLog.isNilpotent_truncated_log (u := U) hU
  have e : U ^ q = AutomorphyLifting.Q.expN ((q : Ql p) • AutomorphyLifting.Q.unipotentLog₃ U) := by
    rw [AutomorphyLifting.Q.TruncatedExpLog.truncated_exp_nsmul hL, AutomorphyLifting.Q.TruncatedExpLog.truncated_exp_truncated_log hU]
  rw [e, AutomorphyLifting.Q.TruncatedExpLog.truncated_log_truncated_exp (hL.smul _)]

theorem mul_log_eq_smul_log_mul_of_relation {Φ U : Matrix n n (Ql p)} (hΦ : IsUnit Φ) (hU : IsNilpotent (U - 1)) {q : ℕ}
    (h : Φ * U = U ^ q * Φ) : Φ * lgT U = (q : Ql p) • (lgT U * Φ) := by
  obtain ⟨g, rfl⟩ := hΦ
  have e1 : (g : Matrix n n (Ql p)) * U * (↑g⁻¹ : Matrix n n (Ql p)) = U ^ q := by
    rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have e2 := AutomorphyLifting.Q.TruncatedExpLog.truncated_log_conj U g
  rw [e1, logUnipotent_pow hU] at e2
  rw [truncatedLog_eq_logUnipotent]
  calc (g : Matrix n n (Ql p)) * AutomorphyLifting.Q.unipotentLog₃ U = ((g : Matrix n n (Ql p)) * AutomorphyLifting.Q.unipotentLog₃ U * ↑g⁻¹) * g := by
        rw [Matrix.mul_assoc _ (↑g⁻¹ : Matrix n n (Ql p)), Units.inv_mul, Matrix.mul_one]
    _ = _ := by rw [← e2, Matrix.smul_mul]

theorem pow_kron_one (L : Matrix n n (Ql p)) (j : ℕ) :
    (L ⊗ₖ (1 : Matrix n' n' (Ql p))) ^ j = (L ^ j) ⊗ₖ (1 : Matrix n' n' (Ql p)) := by
  induction j with
  | zero => simp [Matrix.one_kronecker_one]
  | succ j ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one, pow_succ]

theorem pow_one_kron (L : Matrix n' n' (Ql p)) (j : ℕ) :
    ((1 : Matrix n n (Ql p)) ⊗ₖ L) ^ j = (1 : Matrix n n (Ql p)) ⊗ₖ (L ^ j) := by
  induction j with
  | zero => simp [Matrix.one_kronecker_one]
  | succ j ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, Matrix.mul_one, pow_succ]

theorem exp_kron_one {L : Matrix n n (Ql p)} (hL : IsNilpotent L) :
    IsNilpotent.exp (L ⊗ₖ (1 : Matrix n' n' (Ql p))) = IsNilpotent.exp L ⊗ₖ (1 : Matrix n' n' (Ql p)) := by
  have h0 := AutomorphyLifting.Q.TruncatedExpLog.pow_card_zero hL
  have h1 : (L ⊗ₖ (1 : Matrix n' n' (Ql p))) ^ Fintype.card n = 0 := by
    rw [pow_kron_one, h0, Matrix.zero_kronecker]
  rw [AutomorphyLifting.Q.TruncatedExpLog.nilpotent_exp_eq_sum_range h1, AutomorphyLifting.Q.TruncatedExpLog.nilpotent_exp_eq_sum_range h0]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, pow_kron_one, Finset.sum_mul,
    smul_eq_mul, mul_assoc]

theorem exp_one_kron {L : Matrix n' n' (Ql p)} (hL : IsNilpotent L) :
    IsNilpotent.exp ((1 : Matrix n n (Ql p)) ⊗ₖ L) = (1 : Matrix n n (Ql p)) ⊗ₖ IsNilpotent.exp L := by
  have h0 := AutomorphyLifting.Q.TruncatedExpLog.pow_card_zero hL
  have h1 : ((1 : Matrix n n (Ql p)) ⊗ₖ L) ^ Fintype.card n' = 0 := by
    rw [pow_one_kron, h0, Matrix.kronecker_zero]
  rw [AutomorphyLifting.Q.TruncatedExpLog.nilpotent_exp_eq_sum_range h1, AutomorphyLifting.Q.TruncatedExpLog.nilpotent_exp_eq_sum_range h0]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, pow_one_kron, Finset.mul_sum,
    smul_eq_mul, mul_left_comm]

theorem log_kronecker_of_unipotent {U : Matrix n n (Ql p)} {U' : Matrix n' n' (Ql p)} (hU : IsNilpotent (U - 1))
    (hU' : IsNilpotent (U' - 1)) :
    lgT (U ⊗ₖ U') = lgT U ⊗ₖ (1 : Matrix n' n' (Ql p)) + (1 : Matrix n n (Ql p)) ⊗ₖ lgT U' := by
  have hL := AutomorphyLifting.Q.TruncatedExpLog.isNilpotent_truncated_log (u := U) hU
  have hL' := AutomorphyLifting.Q.TruncatedExpLog.isNilpotent_truncated_log (u := U') hU'
  have hn1 : IsNilpotent (AutomorphyLifting.Q.unipotentLog₃ U ⊗ₖ (1 : Matrix n' n' (Ql p))) :=
    ⟨Fintype.card n, by rw [pow_kron_one, AutomorphyLifting.Q.TruncatedExpLog.pow_card_zero hL, Matrix.zero_kronecker]⟩
  have hn2 : IsNilpotent ((1 : Matrix n n (Ql p)) ⊗ₖ AutomorphyLifting.Q.unipotentLog₃ U') :=
    ⟨Fintype.card n', by rw [pow_one_kron, AutomorphyLifting.Q.TruncatedExpLog.pow_card_zero hL', Matrix.kronecker_zero]⟩
  have hc : Commute (AutomorphyLifting.Q.unipotentLog₃ U ⊗ₖ (1 : Matrix n' n' (Ql p))) ((1 : Matrix n n (Ql p)) ⊗ₖ AutomorphyLifting.Q.unipotentLog₃ U') := by
    unfold Commute SemiconjBy
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
  have e : U ⊗ₖ U' = AutomorphyLifting.Q.expN (AutomorphyLifting.Q.unipotentLog₃ U ⊗ₖ (1 : Matrix n' n' (Ql p)) + (1 : Matrix n n (Ql p)) ⊗ₖ AutomorphyLifting.Q.unipotentLog₃ U') := by
    rw [AutomorphyLifting.Q.TruncatedExpLog.truncated_exp_add hc hn1 hn2, AutomorphyLifting.Q.TruncatedExpLog.truncated_exp_eq_exp hn1, AutomorphyLifting.Q.TruncatedExpLog.truncated_exp_eq_exp hn2,
      exp_kron_one hL, exp_one_kron hL', ← AutomorphyLifting.Q.TruncatedExpLog.truncated_exp_eq_exp hL, ← AutomorphyLifting.Q.TruncatedExpLog.truncated_exp_eq_exp hL',
      AutomorphyLifting.Q.TruncatedExpLog.truncated_exp_truncated_log hU, AutomorphyLifting.Q.TruncatedExpLog.truncated_exp_truncated_log hU', ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul]
  rw [truncatedLog_eq_logUnipotent, e, AutomorphyLifting.Q.TruncatedExpLog.truncated_log_truncated_exp (hc.isNilpotent_add hn1 hn2), truncatedLog_eq_logUnipotent, truncatedLog_eq_logUnipotent]

end UnipotentLogKronecker
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace CharacterPowerConstruction
namespace TrivialCharacterRep
variable {p : ℕ} [Fact p.Prime]

theorem c1_one : c1 (fun _ : G => (1 : (Ol p)ˣ)) = fun _ => 1 := by
  funext g
  apply Units.ext
  ext i j
  fin_cases i; fin_cases j
  simp [c1, TensorProductLifting.dg]

theorem gen_c1_one : gen (c1 (fun _ : G => (1 : (Ol p)ˣ))) = fun _ => 1 := by
  rw [c1_one]
  funext g
  simp [gen]

end TrivialCharacterRep

theorem trivialCharacterAutomorphic_holds : TrivialCharacterAutomorphic := by
  intro H p _ ι K _ hK
  haveI hFD : FiniteDimensional ℚ K := hK.1.fd
  obtain ⟨⟨i, hc⟩, -, -⟩ := (H.2.2.2.2.2.2.2.2.1 p 0 K hFD).2.2.1 hK
  have hnice : RegularReciprocity.Nice K := ⟨i, Or.inr hc⟩
  have hw := H.2.2.2.2.2.2.2.1
  obtain ⟨χ, hrk, hinf, hsp⟩ := hw.laws.fin K hnice (fun _ => 1) K hFD le_rfl (fun _ _ _ _ => by simp)
    (fun _ _ => rfl)
  have hA := H.2.2.2.2.2.2.2.2.2 hw.laws p 1 ι K hnice
  obtain ⟨π, hn, u, rfl⟩ := hA.1 χ hrk
  obtain ⟨-, hsph, hinf', hcsd, hatt⟩ := hA.2 π hn u
  have hsat : ∀ P : Ideal Zb, P.IsMaximal → RegularReciprocity.W0.sat (RegularReciprocity.ofUnitaryCuspForm π hn u) P = {1} := fun P hP => by
    obtain ⟨f, hf⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob (M := K) P hP
    have := (hsp P hP (fun _ _ => rfl)).2 f hf
    simpa using this
  refine ⟨π, ⟨(hcsd hK).2 ?_, (hatt 0 _).2 ⟨?_, ?_, ?_⟩, fun j => ⟨Multiset.nodup_singleton _, rfl⟩, fun j => ?_⟩,
    fun P hP _ => (hsph P).2 (hsp P hP (fun _ _ => rfl)).1⟩
  · intro c _
    refine ⟨∅, fun P hP _ f _ => ?_⟩
    simp [RegularReciprocity.World.satI, hsat P hP, hsat _ (LocalLiftingRing.smul_max c hP)]
  · refine ⟨fun _ _ _ _ => by rw [TrivialCharacterRep.c1_one]; simp, ?_⟩
    rw [TrivialCharacterRep.gen_c1_one]
    exact continuousOn_const
  · exact ⟨∅, fun P _ _ g _ => by rw [TrivialCharacterRep.c1_one]⟩
  · refine ⟨∅, fun P hP _ f _ => ?_⟩
    rw [TrivialCharacterRep.gen_c1_one]
    simp [RegularReciprocity.World.satI, hsat P hP, Matrix.charpoly_one]
  · rw [hinf', hinf]
    simp

end CharacterPowerConstruction
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace CharacterPowerConstruction
namespace EmbeddingClassNumbering
variable {p : ℕ} [Fact p.Prime]

def rs (K : Fld) (τ : Qb →+* Ql p) : K →+* Ql p := τ.comp (algebraMap K Qb)

def AreLocallyConjugateEmbeddings (K : Fld) (ψ ψ' : K →+* Ql p) : Prop := ∃ γ : PadicHodge.Γ p, ∀ x, ψ' x = γ (ψ x)

theorem cl_refl (K : Fld) (ψ : K →+* Ql p) : AreLocallyConjugateEmbeddings K ψ ψ := ⟨1, fun _ => rfl⟩

theorem cl_symm {K : Fld} {ψ ψ' : K →+* Ql p} (h : AreLocallyConjugateEmbeddings K ψ ψ') : AreLocallyConjugateEmbeddings K ψ' ψ := by
  obtain ⟨γ, hγ⟩ := h
  refine ⟨γ⁻¹, fun x => ?_⟩
  rw [hγ, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]

theorem cl_trans {K : Fld} {ψ ψ' ψ'' : K →+* Ql p} (h : AreLocallyConjugateEmbeddings K ψ ψ') (h' : AreLocallyConjugateEmbeddings K ψ' ψ'') : AreLocallyConjugateEmbeddings K ψ ψ'' := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨δ, hδ⟩ := h'
  exact ⟨δ * γ, fun x => by rw [hδ, hγ, AlgEquiv.mul_apply]⟩

theorem fin_hom (K : Fld) [FiniteDimensional ℚ K] : Finite (K →+* Ql p) :=
  Finite.of_equiv _ (RingHom.equivRatAlgHom (R := K) (S := Ql p)).symm

def eqv (K : Fld) [FiniteDimensional ℚ K] : (K →+* Ql p) ≃ Fin (@Finite.exists_equiv_fin _ (fin_hom (p := p) K)).choose :=
  (@Finite.exists_equiv_fin _ (fin_hom (p := p) K)).choose_spec.some

theorem ex_num (K : Fld) [FiniteDimensional ℚ K] (ψ : K →+* Ql p) :
    ∃ k : ℕ, ∃ ψ' : K →+* Ql p, (eqv K ψ').val = k ∧ AreLocallyConjugateEmbeddings K ψ ψ' := ⟨_, ψ, rfl, cl_refl K ψ⟩

def num (K : Fld) [FiniteDimensional ℚ K] (ψ : K →+* Ql p) : ℕ := Nat.find (ex_num K ψ)

theorem num_le {K : Fld} [FiniteDimensional ℚ K] {ψ ψ' : K →+* Ql p} (h : AreLocallyConjugateEmbeddings K ψ ψ') : num K ψ ≤ num K ψ' := by
  obtain ⟨ψ₂, e2, c2⟩ := Nat.find_spec (ex_num K ψ')
  exact Nat.find_min' _ ⟨ψ₂, e2, cl_trans h c2⟩

theorem num_eq {K : Fld} [FiniteDimensional ℚ K] {ψ ψ' : K →+* Ql p} (h : AreLocallyConjugateEmbeddings K ψ ψ') : num K ψ = num K ψ' :=
  le_antisymm (num_le h) (num_le (cl_symm h))

theorem cl_of_num {K : Fld} [FiniteDimensional ℚ K] {ψ ψ' : K →+* Ql p} (h : num K ψ = num K ψ') : AreLocallyConjugateEmbeddings K ψ ψ' := by
  obtain ⟨ψ₁, e1, c1'⟩ := Nat.find_spec (ex_num K ψ)
  obtain ⟨ψ₂, e2, c2⟩ := Nat.find_spec (ex_num K ψ')
  have : ψ₁ = ψ₂ := (eqv K).injective (Fin.ext (by rw [e1, e2]; exact h))
  subst this
  exact cl_trans c1' (cl_symm c2)

theorem plusSubfield_le_self (K : Fld) : kp K ≤ K := by
  unfold kp
  exact inf_le_left

end EmbeddingClassNumbering

theorem num_holds : Num := by
  intro H p _ L M I _ σ B₀ hF hLM
  have leLM : L ≤ M := PolarisedDeformation.hu.le_of_fieldTower₂ hLM
  haveI : FiniteDimensional ℚ M := hF.fdM.1.fd
  have : FiniteDimensional ℚ (kp M) := hF.fdM.1.tr.1
  have T := PadicHodge.trans p
  refine ⟨fun τ => EmbeddingClassNumbering.num (kp M) (EmbeddingClassNumbering.rs (kp M) τ), fun τ s hs => ?_, fun j i i' e => ?_,
    fun P j₁ j₂ hP hp h1 h2 i => ?_⟩
  · have e : EmbeddingClassNumbering.rs (kp M) (τ.comp (s : Qb →+* Qb)) = EmbeddingClassNumbering.rs (kp M) τ := by
      apply RingHom.ext
      intro x
      simp only [EmbeddingClassNumbering.rs, RingHom.comp_apply]
      congr 1
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs x x.2
    simp only [e]
  · obtain ⟨γ, hγ⟩ := EmbeddingClassNumbering.cl_of_num e
    obtain ⟨P, hP, hp, hj⟩ := T.ind j
    have hd : PadicHodge.res j γ ∈ Dec P := by rw [← T.range P j hj]; exact ⟨γ, rfl⟩
    have key : ∀ x ∈ kp M, σ i' x = PadicHodge.res j γ (σ i x) := fun x hx => by
      apply j.injective
      have := hγ ⟨x, hx⟩
      simp only [EmbeddingClassNumbering.rs, RingHom.comp_apply] at this
      rw [PadicHodge.res_spec]
      exact this
    set d := PadicHodge.res j γ
    have hs : (σ i)⁻¹ * d⁻¹ * σ i' ∈ Gal (kp M) := by
      rw [CharactersWithLocalConditions.Gal, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      simp only [AlgEquiv.mul_apply, key x hx, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    have hkpL : ∀ g ∈ Gal L, g ∈ Gal (kp L) := fun g hg => Gal_anti (EmbeddingClassNumbering.plusSubfield_le_self L) hg
    have hkM : Gal (kp M) ≤ Gal (kp L) := Gal_anti (PolarisedDeformation.hu.totally_real_subfield_mono leLM)
    have σL : ∀ k, σ k ∈ Gal L := hF.cosetRepresentatives.1
    have hdinv : d⁻¹ ∈ Gal (kp L) := by
      have e' : d⁻¹ = σ i * ((σ i)⁻¹ * d⁻¹ * σ i') * (σ i')⁻¹ := by group
      rw [e']
      exact mul_mem (mul_mem (hkpL _ (σL i)) (hkM hs)) (inv_mem (hkpL _ (σL i')))
    have hsp := hF.spl P hP (Or.inr hp)
    have hdL : d⁻¹ ∈ Gal L := hsp.1 (Subgroup.mem_inf.2 ⟨inv_mem hd, hdinv⟩)
    have hdM : d⁻¹ ∈ Gal M := hsp.2 (Subgroup.mem_inf.2 ⟨inv_mem hd, hdL⟩)
    have hsL : (σ i)⁻¹ * d⁻¹ * σ i' ∈ Gal L := mul_mem (mul_mem (inv_mem (σL i)) hdL) (σL i')
    have hsM : (σ i)⁻¹ * d⁻¹ * σ i' ∈ Gal M :=
      PolarisedDeformation.hu.cm_key hF.fdL hF.fdM leLM (Subgroup.mem_inf.2 ⟨hs, hsL⟩)
    have h1 : (σ i)⁻¹ * d * σ i ∈ Gal M := by
      have := hF.gal.2 (σ i)⁻¹ (inv_mem (σL i)) d (by simpa using inv_mem hdM)
      simpa using this
    have hn : (σ i)⁻¹ * σ i' ∈ Gal M := by
      have e' : (σ i)⁻¹ * σ i' = ((σ i)⁻¹ * d * σ i) * ((σ i)⁻¹ * d⁻¹ * σ i') := by group
      rw [e']
      exact mul_mem h1 hsM
    obtain ⟨k, -, hk⟩ := hF.cosetRepresentatives.2 (σ i') (σL i')
    exact (hk i hn).trans (hk i' (by simp)).symm
  · obtain ⟨γ, hγ⟩ := T.conj P j₁ j₂ h1 h2
    exact EmbeddingClassNumbering.num_eq ⟨γ, fun x => by simp only [EmbeddingClassNumbering.rs, RingHom.comp_apply]; exact hγ _⟩

end CharacterPowerConstruction
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
namespace CharacterPowerConstruction
namespace EmbeddingSign
variable {p : ℕ} [Fact p.Prime]

def sg (L : Fld) (x : G) : ℤ := if x ∈ Gal L then 1 else -1

theorem ind_uniq {τ : Qb →+* Ql p} {P Q : Ideal Zb} (h : PadicHodge.Ind τ P) (h' : PadicHodge.Ind τ Q) : P = Q :=
  Ideal.ext fun x => (h x).trans (h' x).symm

theorem ind_comp {τ : Qb →+* Ql p} {P : Ideal Zb} (h : PadicHodge.Ind τ P) (g : G) :
    PadicHodge.Ind (τ.comp (g : Qb →+* Qb)) (g⁻¹ • P) := fun x => by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
  exact h (g • x)

def orb (L : Fld) (P : Ideal Zb) : Set (Ideal Zb) := {Q | ∃ w ∈ Gal (kp L), Q = w • P}

def rp (L : Fld) (P : Ideal Zb) : Ideal Zb := Classical.epsilon (· ∈ orb L P)

theorem orbitRepresentative_mem_orbit (L : Fld) (P : Ideal Zb) : rp L P ∈ orb L P :=
  Classical.epsilon_spec ⟨P, 1, one_mem _, (one_smul _ _).symm⟩

theorem orb_smul {L : Fld} {w : G} (hw : w ∈ Gal (kp L)) (P : Ideal Zb) : orb L (w • P) = orb L P := by
  ext Q
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v * w, mul_mem hv hw, (mul_smul v w P).symm⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v * w⁻¹, mul_mem hv (inv_mem hw), ?_⟩
    rw [mul_smul, inv_smul_smul]

theorem orbitRepresentative_smul {L : Fld} {w : G} (hw : w ∈ Gal (kp L)) (P : Ideal Zb) : rp L (w • P) = rp L P := by
  unfold rp
  rw [orb_smul hw]

def pI (τ : Qb →+* Ql p) : Ideal Zb := Classical.epsilon (PadicHodge.Ind τ ·)

theorem inducedPrime_eq_of_induces {τ : Qb →+* Ql p} {P : Ideal Zb} (h : PadicHodge.Ind τ P) : pI τ = P :=
  ind_uniq (Classical.epsilon_spec (p := (PadicHodge.Ind τ ·)) ⟨P, h⟩) h

def jR (p : ℕ) [Fact p.Prime] (R : Ideal Zb) : Qb →+* Ql p := Classical.epsilon fun j => PadicHodge.Ind j R

def Gd (L : Fld) (τ : Qb →+* Ql p) (w e : G) : Prop :=
  w ∈ Gal (kp L) ∧ e ∈ Dec (rp L (pI τ)) ∧
    τ.comp (w : Qb →+* Qb) = (jR p (rp L (pI τ))).comp (e : Qb →+* Qb)

def eps (L : Fld) (τ : Qb →+* Ql p) : ℤ :=
  if h : ∃ we : G × G, Gd L τ we.1 we.2 then sg L h.choose.1 * sg L h.choose.2 else 1

theorem comp_mul (τ : Qb →+* Ql p) (g h : G) :
    (τ.comp (g : Qb →+* Qb)).comp (h : Qb →+* Qb) = τ.comp ((g * h : G) : Qb →+* Qb) := by
  ext x; rfl

theorem comp_one (τ : Qb →+* Ql p) : τ.comp ((1 : G) : Qb →+* Qb) = τ := by
  ext x; rfl

theorem sg_mul_right_of_mem_gal {L : Fld} {x z : G} (hz : z ∈ Gal L) : sg L (x * z) = sg L x := by
  unfold sg
  by_cases hx : x ∈ Gal L
  · rw [if_pos (mul_mem hx hz), if_pos hx]
  · rw [if_neg (fun h => hx (by simpa using mul_mem h (inv_mem hz))), if_neg hx]

theorem orbitRepresentative_isMaximal_and_mem {L : Fld} {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) :
    (rp L P).IsMaximal ∧ (p : Zb) ∈ rp L P := by
  obtain ⟨w, -, e⟩ := orbitRepresentative_mem_orbit L P
  rw [e]
  exact ⟨LocalLiftingRing.smul_max w hP, PolarisedDeformation.mh1.nat_mem_smul.2 hp⟩

theorem inducedPrime_isMaximal_and_mem (τ : Qb →+* Ql p) : (pI τ).IsMaximal ∧ (p : Zb) ∈ pI τ ∧ PadicHodge.Ind τ (pI τ) := by
  obtain ⟨P, hPm, hp, hP⟩ := (PadicHodge.trans p).ind τ
  rw [inducedPrime_eq_of_induces hP]
  exact ⟨hPm, hp, hP⟩

theorem exists_isEmbeddingDecomposition (L : Fld) (τ : Qb →+* Ql p) : ∃ w e, Gd L τ w e := by
  have T := PadicHodge.trans p
  obtain ⟨hPm, hp, hP⟩ := inducedPrime_isMaximal_and_mem τ
  obtain ⟨v, hv, hR⟩ := orbitRepresentative_mem_orbit L (pI τ)
  obtain ⟨hRm, hpR⟩ := orbitRepresentative_isMaximal_and_mem (L := L) hPm hp
  have hJ : PadicHodge.Ind (jR p (rp L (pI τ))) (rp L (pI τ)) := Classical.epsilon_spec (T.ex _ hRm hpR)
  have hτ : PadicHodge.Ind (τ.comp ((v⁻¹ : G) : Qb →+* Qb)) (rp L (pI τ)) := by
    have := ind_comp hP v⁻¹
    rwa [inv_inv, ← hR] at this
  obtain ⟨γ, hγ⟩ := T.conj _ _ _ hJ hτ
  refine ⟨v⁻¹, PadicHodge.res (jR p (rp L (pI τ))) γ, inv_mem hv, ?_, ?_⟩
  · rw [← T.range _ _ hJ]; exact ⟨γ, rfl⟩
  · ext x
    rw [hγ x]
    exact (PadicHodge.res_spec _ γ x).symm

theorem sign_eq_of_isEmbeddingDecomposition {L : Fld} (hS : ∀ R : Ideal Zb, R.IsMaximal → (p : Zb) ∈ R → loc (kp L) R ≤ Gal L)
    {τ : Qb →+* Ql p} {w e w' e' : G} (h : Gd L τ w e) (h' : Gd L τ w' e') :
    sg L w = sg L w' ∧ sg L e = sg L e' := by
  obtain ⟨hw, he, h3⟩ := h
  obtain ⟨hw', he', h3'⟩ := h'
  have E : e * w⁻¹ = e' * w'⁻¹ := by
    apply AlgEquiv.ext
    intro x
    apply (jR p (rp L (pI τ))).injective
    have a := RingHom.congr_fun h3 (w⁻¹ x)
    have b := RingHom.congr_fun h3' (w'⁻¹ x)
    change τ (w (w⁻¹ x)) = (jR p (rp L (pI τ))) (e (w⁻¹ x)) at a
    change τ (w' (w'⁻¹ x)) = (jR p (rp L (pI τ))) (e' (w'⁻¹ x)) at b
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← a, ← b]
    simp only [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  have Z : e'⁻¹ * e = w'⁻¹ * w := by
    have : e = e' * w'⁻¹ * w := by rw [← E]; group
    rw [this]; group
  obtain ⟨hPm, hp, -⟩ := inducedPrime_isMaximal_and_mem τ
  obtain ⟨hRm, hpR⟩ := orbitRepresentative_isMaximal_and_mem (L := L) hPm hp
  have hz : w'⁻¹ * w ∈ Gal L := hS _ hRm hpR
    (Subgroup.mem_inf.2 ⟨by rw [← Z]; exact mul_mem (inv_mem he') he, mul_mem (inv_mem hw') hw⟩)
  have hz' : e'⁻¹ * e ∈ Gal L := by rw [Z]; exact hz
  constructor
  · have : w = w' * (w'⁻¹ * w) := by group
    rw [this, sg_mul_right_of_mem_gal hz]
  · have : e = e' * (e'⁻¹ * e) := by group
    rw [this, sg_mul_right_of_mem_gal hz']

theorem eps_eq {L : Fld} (hS : ∀ R : Ideal Zb, R.IsMaximal → (p : Zb) ∈ R → loc (kp L) R ≤ Gal L)
    {τ : Qb →+* Ql p} {w e : G} (h : Gd L τ w e) : eps L τ = sg L w * sg L e := by
  have ex : ∃ we : G × G, Gd L τ we.1 we.2 := ⟨(w, e), h⟩
  unfold eps
  rw [dif_pos ex]
  obtain ⟨a, b⟩ := sign_eq_of_isEmbeddingDecomposition hS ex.choose_spec h
  rw [a, b]

theorem isEmbeddingDecomposition_comp {L : Fld} {τ : Qb →+* Ql p} {w e g : G} (h : Gd L τ w e) (hg : g ∈ Gal (kp L)) :
    Gd L (τ.comp (g : Qb →+* Qb)) (g⁻¹ * w) e := by
  obtain ⟨hw, he, h3⟩ := h
  have e1 : pI (τ.comp (g : Qb →+* Qb)) = g⁻¹ • pI τ := inducedPrime_eq_of_induces (ind_comp (inducedPrime_isMaximal_and_mem τ).2.2 g)
  have e2 : rp L (pI (τ.comp (g : Qb →+* Qb))) = rp L (pI τ) := by rw [e1, orbitRepresentative_smul (inv_mem hg)]
  refine ⟨mul_mem (inv_mem hg) hw, by rw [e2]; exact he, ?_⟩
  rw [e2, comp_mul, mul_inv_cancel_left]
  exact h3

theorem sg_mul_left_of_mem_gal {L : Fld} {x z : G} (hz : z ∈ Gal L) : sg L (z * x) = sg L x := by
  unfold sg
  by_cases hx : x ∈ Gal L
  · rw [if_pos (mul_mem hz hx), if_pos hx]
  · rw [if_neg (fun h => hx (by simpa using mul_mem (inv_mem hz) h)), if_neg hx]

theorem sg_inv_mul_eq_neg {L : Fld} (hL : Fd L) {s w : G} (hs : s ∈ Gal (kp L)) (hn : s ∉ Gal L) (hw : w ∈ Gal (kp L)) :
    sg L (s⁻¹ * w) = -sg L w := by
  unfold sg
  by_cases hx : w ∈ Gal L
  · rw [if_neg (fun h => hn (by simpa using inv_mem (mul_mem h (inv_mem hx)))), if_pos hx]
  · rw [if_pos (hL.1.two _ (inv_mem hs) _ hw (fun h => hn (by simpa using inv_mem h)) hx), if_neg hx]
    norm_num

theorem totallyRealSubfield_le_self (K : Fld) : kp K ≤ K := by
  unfold kp
  exact inf_le_left

theorem eps_of (hD : DecMu) : Eps := by
  intro H p _ L M I _ σ B₀ hF hLM
  have T := PadicHodge.trans p
  have leLM : L ≤ M := PolarisedDeformation.hu.le_of_fieldTower₂ hLM
  have hS : ∀ R : Ideal Zb, R.IsMaximal → (p : Zb) ∈ R → loc (kp L) R ≤ Gal L :=
    fun R hR hp => (hF.spl R hR (Or.inr hp)).1
  have hkpL : Gal L ≤ Gal (kp L) := Gal_anti (EmbeddingSign.totallyRealSubfield_le_self L)
  refine ⟨EmbeddingSign.eps L, fun τ => ?_, fun τ g hg => ?_, fun τ s hs hn => ?_, fun P hP hp => ?_⟩
  · obtain ⟨w, e, h⟩ := EmbeddingSign.exists_isEmbeddingDecomposition L τ
    rw [EmbeddingSign.eps_eq hS h]
    unfold EmbeddingSign.sg
    split_ifs <;> simp
  · obtain ⟨w, e, h⟩ := EmbeddingSign.exists_isEmbeddingDecomposition L τ
    rw [EmbeddingSign.eps_eq hS h, EmbeddingSign.eps_eq hS (EmbeddingSign.isEmbeddingDecomposition_comp h (hkpL hg)), EmbeddingSign.sg_mul_left_of_mem_gal (inv_mem hg)]
  · obtain ⟨w, e, h⟩ := EmbeddingSign.exists_isEmbeddingDecomposition L τ
    have hsW : s ∈ Gal (kp L) := Gal_anti (PolarisedDeformation.hu.totally_real_subfield_mono leLM) hs
    have hsL : s ∉ Gal L := fun h' => hn (PolarisedDeformation.hu.cm_key hF.fdL hF.fdM leLM (Subgroup.mem_inf.2 ⟨hs, h'⟩))
    rw [EmbeddingSign.eps_eq hS h, EmbeddingSign.eps_eq hS (EmbeddingSign.isEmbeddingDecomposition_comp h hsW), EmbeddingSign.sg_inv_mul_eq_neg hF.fdL hsW hsL h.1]
    ring
  · obtain ⟨w₀, hw₀, hR⟩ := EmbeddingSign.orbitRepresentative_mem_orbit L P
    obtain ⟨hRm, hpR⟩ := EmbeddingSign.orbitRepresentative_isMaximal_and_mem (L := L) hP hp
    have hJ : PadicHodge.Ind (EmbeddingSign.jR p (EmbeddingSign.rp L P)) (EmbeddingSign.rp L P) := Classical.epsilon_spec (T.ex _ hRm hpR)
    obtain ⟨d, hd, hdn⟩ := hD p L hF.fdL hF.mu _ hRm hpR
    have e1 : w₀⁻¹ • EmbeddingSign.rp L P = P := by rw [hR, inv_smul_smul]
    have i1 : PadicHodge.Ind ((EmbeddingSign.jR p (EmbeddingSign.rp L P)).comp (w₀ : Qb →+* Qb)) P := by
      have := EmbeddingSign.ind_comp hJ w₀
      rwa [e1] at this
    have e2 : w₀⁻¹ • (d⁻¹ • EmbeddingSign.rp L P) = P := by
      rw [show d⁻¹ • EmbeddingSign.rp L P = EmbeddingSign.rp L P from inv_mem hd, e1]
    have i2 : PadicHodge.Ind (((EmbeddingSign.jR p (EmbeddingSign.rp L P)).comp (d : Qb →+* Qb)).comp (w₀ : Qb →+* Qb)) P :=
      by have := EmbeddingSign.ind_comp (EmbeddingSign.ind_comp hJ d) w₀; rwa [e2] at this
    have g1 : EmbeddingSign.Gd L ((EmbeddingSign.jR p (EmbeddingSign.rp L P)).comp (w₀ : Qb →+* Qb)) w₀⁻¹ 1 := by
      refine ⟨inv_mem hw₀, ?_, ?_⟩
      · rw [EmbeddingSign.inducedPrime_eq_of_induces i1]; exact one_mem _
      · rw [EmbeddingSign.inducedPrime_eq_of_induces i1, EmbeddingSign.comp_mul, mul_inv_cancel, EmbeddingSign.comp_one]
    have g2 : EmbeddingSign.Gd L (((EmbeddingSign.jR p (EmbeddingSign.rp L P)).comp (d : Qb →+* Qb)).comp (w₀ : Qb →+* Qb)) w₀⁻¹ d := by
      refine ⟨inv_mem hw₀, ?_, ?_⟩
      · rw [EmbeddingSign.inducedPrime_eq_of_induces i2]; exact hd
      · rw [EmbeddingSign.inducedPrime_eq_of_induces i2, EmbeddingSign.comp_mul, mul_inv_cancel, EmbeddingSign.comp_one]
    have v1 := EmbeddingSign.eps_eq hS g1
    have v2 := EmbeddingSign.eps_eq hS g2
    by_cases hs : w₀⁻¹ ∈ Gal L
    · exact ⟨_, _, i1, i2, by rw [v1]; simp [EmbeddingSign.sg, hs], by rw [v2]; simp [EmbeddingSign.sg, hs, hdn]⟩
    · exact ⟨_, _, i2, i1, by rw [v2]; simp [EmbeddingSign.sg, hs, hdn], by rw [v1]; simp [EmbeddingSign.sg, hs]⟩

end EmbeddingSign
end CharacterPowerConstruction
end DeRhamReciprocity.N
end
end
