import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.DeepLevelOperators
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.UnramifiedPlaces
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.LocalComponents
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.ProductFormula
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.InductionCases
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.IdeleCharacterExtension
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ThetaSurjectivity
open scoped Classical Pointwise
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
theorem surj (L : Fld) [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] (M : Fld) (c : G) (hc : AutomorphicRepresentationsGL.IsCx c)
    (l₂ : ℕ) (Q₂ : Ideal Zb) (θ : G → (Ol l)ˣ) (hl : l₂.Prime) (hov : Q₂.IsMaximal)
    (hmul : ∀ g ∈ Gal L, ∀ h ∈ Gal L, θ (g * h) = θ g * θ h) (hord : ∀ g ∈ Gal L, θ g ^ l₂ = 1)
    (hun : ∀ P : Ideal Zb, P.IsMaximal → ¬ AutomorphyLiftingStatement.Same L Q₂ P → ∀ g ∈ Ine P ⊓ Gal L, θ g = 1)
    (hτ : ∃ τ ∈ Ine Q₂ ⊓ Gal L, θ τ ≠ 1)
    (hI1 : Ine Q₂ ⊓ Gal L ≤ Gal M ⊓ ⨅ n : ℕ, Gal (cyc (l ^ n)))
    (hI2 : Ine (c⁻¹ • Q₂) ⊓ Gal L ≤ Gal M ⊓ ⨅ n : ℕ, Gal (cyc (l ^ n)))
    (hs1 : ¬ AutomorphyLiftingStatement.Same L Q₂ (c • Q₂)) (hs2 : ¬ AutomorphyLiftingStatement.Same L Q₂ (c⁻¹ • Q₂)) :
    ∀ z₁ z₂ : (Ol l)ˣ, z₁ ^ l₂ = 1 → z₂ ^ l₂ = 1 →
      ∃ g ∈ Gal M ⊓ FramedDeformation.CyclotomicTowerGroup l L, θ g = z₁ ∧ θ (c * g * c⁻¹) = z₂ := by
  have hin : ∀ g ∈ Ine Q₂ ⊓ Gal L, g ∈ Gal M ⊓ (Gal L ⊓ ⨅ n : ℕ, Gal (cyc (l ^ n))) ∧
      c⁻¹ * g * c ∈ Gal M ⊓ (Gal L ⊓ ⨅ n : ℕ, Gal (cyc (l ^ n))) ∧ c * g * c⁻¹ ∈ Gal L ∧
      θ (c * g * c⁻¹) = 1 ∧ θ (c⁻¹ * g * c) = 1 := by
    intro g hg
    have h1 : c * g * c⁻¹ ∈ Ine (c • Q₂) := CyclotomicUnramifiedStatement.conj_mem_inertia_smul₅ Q₂ c g hg.1
    have h2 : c⁻¹ * g * c ∈ Ine (c⁻¹ • Q₂) := by
      have := CyclotomicUnramifiedStatement.conj_mem_inertia_smul₅ Q₂ c⁻¹ g hg.1; rwa [inv_inv] at this
    have hL1 := (CyclotomicUnramifiedStatement.complexConj_conj_mem_galoisGroup L c hc g hg.2).1
    have hL2 := (CyclotomicUnramifiedStatement.complexConj_conj_mem_galoisGroup L c hc g hg.2).2
    have hg1 := hI1 hg
    have hg2 := hI2 ⟨h2, hL2⟩
    refine ⟨⟨hg1.1, hg.2, hg1.2⟩, ⟨hg2.1, hL2, hg2.2⟩, hL1, ?_, ?_⟩
    · exact hun _ (CyclotomicUnramifiedStatement.max_smul Q₂ hov c) hs1 _ ⟨h1, hL1⟩
    · exact hun _ (CyclotomicUnramifiedStatement.max_smul Q₂ hov c⁻¹) hs2 _ ⟨h2, hL2⟩
  obtain ⟨τ, hτ, hτ1⟩ := hτ
  intro z₁ z₂ h₁ h₂
  have hτL : τ ∈ Gal L := hτ.2
  obtain ⟨a, ha⟩ := AuxiliaryCharacterPower.pow_gen hl (θ τ) z₁ (hord τ hτL) hτ1 h₁
  obtain ⟨b, hb⟩ := AuxiliaryCharacterPower.pow_gen hl (θ τ) z₂ (hord τ hτL) hτ1 h₂
  have hta : τ ^ a ∈ Ine Q₂ ⊓ Gal L := Subgroup.pow_mem _ hτ a
  have htb : τ ^ b ∈ Ine Q₂ ⊓ Gal L := Subgroup.pow_mem _ hτ b
  obtain ⟨ha1, -, ha3, ha4, -⟩ := hin _ hta
  obtain ⟨-, hb2, -, -, hb5⟩ := hin _ htb
  refine ⟨τ ^ a * (c⁻¹ * τ ^ b * c), (Subgroup.mul_mem _ ha1 hb2 : _ ∈ Gal M ⊓ (Gal L ⊓ ⨅ n : ℕ, Gal (cyc (l ^ n)))), ?_, ?_⟩
  · rw [hmul _ hta.2 _ hb2.2.1, hb5, mul_one, AuxiliaryCharacterPower.thPow L θ hmul τ hτL, ha]
  · have e : c * (τ ^ a * (c⁻¹ * τ ^ b * c)) * c⁻¹ = (c * τ ^ a * c⁻¹) * τ ^ b := by group
    rw [e, hmul _ ha3 _ htb.2, ha4, one_mul, AuxiliaryCharacterPower.thPow L θ hmul τ hτL, hb]
end ThetaSurjectivity
end WeightedShifting
end
end
section
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace RayClassTwistCongruence
open AdelicOrderCharacter NormCharacterStatements RayClassLocalComponents
variable {L : Fld} [NumberField L] [IsCMField L] {A : Type} [CommRing A] {l : ℕ} [Fact l.Prime]
def cvF (η : LocalGlobalTorsion.RC L A) (ψ : Aˣ →* (Ol l)ˣ) (q₂ : Pl L) (w : Pl L) : (Ol l)ˣ :=
  if w = q₂ then 1 else ψ (localComponentHom η w (SymplecticTransfer.unif w))
theorem coprime_of (q : Pl L) (l₂ : ℕ) (hl : l₂.Prime) (hd : l₂ ∣ Ideal.absNorm q.asIdeal - 1) :
    Nat.Coprime l₂ (Ideal.absNorm q.asIdeal) := by
  have h0 : Ideal.absNorm q.asIdeal ≠ 0 := fun e => q.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  rw [Nat.Prime.coprime_iff_not_dvd hl]
  intro h
  have e : Ideal.absNorm q.asIdeal = (Ideal.absNorm q.asIdeal - 1) + 1 := by omega
  rw [e] at h
  exact hl.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right hd).1 h))
theorem chi_q (hH : RayClassStatements.HenselU) (η : LocalGlobalTorsion.RC L A) (ψ : Aˣ →* (Ol l)ˣ) (q₂ : Pl L) (l₂ : ℕ) (hl : l₂.Prime)
    (hd : l₂ ∣ Ideal.absNorm q₂.asIdeal - 1) (hψ : ∀ a, ψ a ^ l₂ = 1) (u : Fv L q₂) (hu : ‖u - 1‖ < 1) :
    ψ (η.loc q₂ u) = 1 := by
  obtain ⟨v, hv⟩ := hH L q₂ l₂ (coprime_of q₂ l₂ hl hd) u hu
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne_zero] at hv
    subst hv; simp at hu
  rw [← hv, ← Units.val_mk0 hv0, ← Units.val_pow_eq_pow_val, loc_eq, map_pow, map_pow, hψ]
theorem factor (hH : RayClassStatements.HenselU) (η : LocalGlobalTorsion.RC L A) (ψ : Aˣ →* (Ol l)ˣ) (q₂ : Pl L) (l₂ : ℕ) (hl : l₂.Prime)
    (hd : l₂ ∣ Ideal.absNorm q₂.asIdeal - 1) (hψ : ∀ a, ψ a ^ l₂ = 1)
    (hun : ∀ w : Pl L, w ≠ q₂ → ∀ y : Fv L w, Valued.v y = 1 → ψ (η.loc w y) = 1)
    (n : ℕ) (S₂ : Finset (Pl L)) (m : Pl L → ℕ) (hq : q₂ ∈ S₂) (hm : 1 ≤ m q₂) (γ : GLq L n) (hγ : γ ∈ cong n S₂ m)
    (w : Pl L) : cvF η ψ q₂ w ^ (if w ∈ S₂ then 0 else valuationExponent w (Matrix.GeneralLinearGroup.det γ)) =
      (ψ (η.loc w (algebraMap L (Fv L w) (Matrix.GeneralLinearGroup.det γ : L))))⁻¹ := by
  split_ifs with hw
  · obtain ⟨h1, h2⟩ := LocalDeterminantCongruence.detLoc L n S₂ m γ hγ w hw
    rw [zpow_zero, eq_comm, inv_eq_one]
    by_cases e : w = q₂
    · subst e
      refine chi_q hH η ψ w l₂ hl hd hψ _ (lt_of_le_of_lt h2 ?_)
      exact pow_lt_one₀ (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)) (by omega)
    · exact hun w e _ (LocalDeterminantOrder.val_one_of_norm h1)
  · have e : w ≠ q₂ := fun e => hw (e ▸ hq)
    have hx : algebraMap L (Fv L w) (Matrix.GeneralLinearGroup.det γ : L) =
        ((Units.map (algebraMap L (Fv L w)).toMonoidHom (Matrix.GeneralLinearGroup.det γ) : (Fv L w)ˣ) : Fv L w) := rfl
    rw [hx, loc_eq, unr_pow η ψ w (hun w e), cvF, if_neg e, zpow_neg, inv_inv]
    rfl
theorem nu_cong (hR : RayClassStatements.RcProd) (hH : RayClassStatements.HenselU) (η : LocalGlobalTorsion.RC L A) (hA : Finite A) (ψ : Aˣ →* (Ol l)ˣ)
    (q₂ : Pl L) (l₂ : ℕ) (hl : l₂.Prime)
    (hd : l₂ ∣ Ideal.absNorm q₂.asIdeal - 1) (hψ : ∀ a, ψ a ^ l₂ = 1)
    (hun : ∀ w : Pl L, w ≠ q₂ → ∀ y : Fv L w, Valued.v y = 1 → ψ (η.loc w y) = 1)
    (n : ℕ) (S₂ : Finset (Pl L)) (m : Pl L → ℕ) (hq : q₂ ∈ S₂) (hm : 1 ≤ m q₂) (γ : GLq L n) (hγ : γ ∈ cong n S₂ m) :
    UnramifiedDeterminantCharacter.nuC (cvF η ψ q₂) n S₂ (rationalToAdelicGL₅ L n γ) = 1 := by
  rw [UnramifiedDeterminantCharacter.unramifiedDetCharacter_rational]
  simp_rw [factor hH η ψ q₂ l₂ hl hd hψ hun n S₂ m hq hm γ hγ]
  rw [finprod_inv_distrib, inv_eq_one]
  obtain ⟨hf, hp⟩ := hR L A η hA (Matrix.GeneralLinearGroup.det γ)
  rw [← MonoidHom.map_finprod ψ hf, hp, map_one]
theorem twC (hR : RayClassStatements.RcProd) (hH : RayClassStatements.HenselU) (η : LocalGlobalTorsion.RC L A) (hA : Finite A) (ψ : Aˣ →* (Ol l)ˣ)
    (q₂ : Pl L) (l₂ : ℕ) (hl : l₂.Prime)
    (hd : l₂ ∣ Ideal.absNorm q₂.asIdeal - 1) (hψ : ∀ a, ψ a ^ l₂ = 1)
    (hun : ∀ w : Pl L, w ≠ q₂ → ∀ y : Fv L w, Valued.v y = 1 → ψ (η.loc w y) = 1)
    (n k : ℕ) (S₂ : Finset (Pl L)) (m : Pl L → ℕ) (hq : q₂ ∈ S₂) (hm : 1 ≤ m q₂) :
    ExistsTwistingCharacter l n S₂ m k (cvF η ψ q₂) := by
  refine ⟨UnramifiedDeterminantCharacter.nuC (cvF η ψ q₂) n S₂, fun u hu => UnramifiedDeterminantCharacter.unramifiedDetCharacter_eq_one_of_mem_level _ u hu,
    fun w _ h hh => UnramifiedDeterminantCharacter.nuC_integralGLSubgroup _ w h hh, fun γ hγ x => ?_, UnramifiedDeterminantCharacter.unramifiedDetCharacter_minusculeDiagonal _⟩
  rw [nu_cong hR hH η hA ψ q₂ l₂ hl hd hψ hun n S₂ m hq hm γ hγ, Units.val_one, one_smul]
end RayClassTwistCongruence
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace ThetaFrobeniusValue
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
theorem cvF_eq_of_isFrobenius {L : Fld} [NumberField L] [IsCMField L] {A : Type} [CommRing A] {l : ℕ} [Fact l.Prime]
    (η : LocalGlobalTorsion.RC L A) (ψ : Aˣ →* (Ol l)ˣ) (Θ : G → Aˣ) (q₂ : Pl L) (hloc : ∀ w P g, TameTaylorWilesSystems.Ov w P → g ∈ loc L P →
      TameTaylorWilesSystems.rc w P g ≠ 0 → Θ g = η.loc w (TameTaylorWilesSystems.rc w P g))
    (hun : ∀ w : Pl L, w ≠ q₂ → ∀ y : Fv L w, Valued.v y = 1 → ψ (η.loc w y) = 1)
    (w : Pl L) (P : Ideal Zb) (φ : G) (hw : w ≠ q₂) (hP : TameTaylorWilesSystems.Ov w P) (hφ : IsFrob L P φ) :
    RayClassTwistCongruence.cvF η ψ q₂ w = ψ (Θ φ⁻¹) := by
  have hv := (TameTaylorWilesSystems.T.rc L w P hP).2.2.2 φ hφ
  have hne0 : TameTaylorWilesSystems.rc w P φ⁻¹ ≠ 0 := fun e => by rw [e, map_zero] at hv; exact WithZero.exp_ne_zero hv.symm
  have hl : φ⁻¹ ∈ loc L P := by
    have := hP.1
    exact inv_mem (⟨CharactersWithLocalConditions.frob_Dec hφ, hφ.1⟩ : φ ∈ loc L P)
  rw [hloc w P _ hP hl hne0, ← Units.val_mk0 hne0, RayClassLocalComponents.loc_eq, RayClassLocalComponents.unr_pow η ψ w (hun w hw),
    LocalDeterminantOrder.unitsValuationHom_eq_ofAdd _ (by rw [Units.val_mk0]; exact hv), RayClassTwistCongruence.cvF, if_neg hw]
  simp
end ThetaFrobeniusValue
open scoped Classical Pointwise
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
theorem thetaH_of' (hE : RayClassExistenceStatements.ExtEx) (hR : RayClassStatements.RcProd) (hH : RayClassStatements.HenselU) : WeightedShifting.ThetaH := by
  intro L _ _ l _ M S N₀ c hM hc
  obtain ⟨l₂, q₂, hl, hN, hne, hh, hd, hu, hS, hcS, hcq, hI⟩ := place_existence_holds L l M S N₀ hM
  obtain ⟨A, _, η, ψ, hA, hψ, hun, ⟨y, hy1, hy⟩⟩ := hE L l q₂ l₂ hl hh hd hu
  obtain ⟨Θ, hH', ⟨N, hNf, hNc⟩, hloc⟩ := LocalGlobalTorsion.T.cft_holds L A η hA
  obtain ⟨Q₂, hQ⟩ := TameTaylorWilesSystems.A2.exists_prime_over_place₂ (K := L) q₂
  have hrc := TameTaylorWilesSystems.T.rc L q₂ Q₂ hQ
  have h1 : Θ 1 = 1 := by
    have e := hH' 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at e
    have e2 := congrArg (fun z => (Θ 1)⁻¹ * z) e
    simpa using e2.symm
  have hmul : ∀ g ∈ Gal L, ∀ h ∈ Gal L, ψ (Θ (g * h)) = ψ (Θ g) * ψ (Θ h) := by
    intro g hg h hh
    simp only [hH' g hg h hh, map_mul]
  have hord : ∀ g ∈ Gal L, ψ (Θ g) ^ l₂ = 1 := fun g _ => hψ _
  have hunr : ∀ P : Ideal Zb, P.IsMaximal → ¬ AutomorphyLiftingStatement.Same L Q₂ P → ∀ g ∈ Ine P ⊓ Gal L, ψ (Θ g) = 1 := by
    intro P hP hs g hg
    obtain ⟨w, hw⟩ := CyclotomicUnramifiedProof.ovW L P hP
    have hwq : w ≠ q₂ := by
      rintro rfl
      exact hs (TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver hQ hw)
    have hv := (TameTaylorWilesSystems.T.rc L w P hw).1 g hg
    have hne0 : TameTaylorWilesSystems.rc w P g ≠ 0 := fun e => by rw [e] at hv; simp at hv
    have hgl : g ∈ AutomorphyLiftingStatement.loc L P := ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩
    rw [hloc w P g hw hgl hne0]
    exact hun w hwq _ hv
  have hτ : ∃ τ ∈ Ine Q₂ ⊓ Gal L, ψ (Θ τ) ≠ 1 := by
    have hy0 : y ≠ 0 := fun e => by rw [e] at hy1; simp at hy1
    obtain ⟨g, hgl, hgr, hgi, -⟩ := hrc.2.1 (Units.mk0 y hy0)
    rw [Units.val_mk0] at hgr
    refine ⟨g, ⟨hgi hy1, hgl.2⟩, ?_⟩
    rw [hloc q₂ Q₂ g hQ hgl (by rw [hgr]; exact hy0), hgr]
    exact hy
  have hI1 : Ine Q₂ ⊓ Gal L ≤ Gal M ⊓ ⨅ n : ℕ, Gal (cyc (l ^ n)) := inf_le_left.trans (hI Q₂ (Or.inl hQ))
  have hI2 : Ine (c⁻¹ • Q₂) ⊓ Gal L ≤ Gal M ⊓ ⨅ n : ℕ, Gal (cyc (l ^ n)) := by
    rw [CyclotomicUnramifiedStatement.complexConj_inv_eq_self c hc]
    exact inf_le_left.trans (hI _ (Or.inr (LocalGlobalTorsion.T.HeckeDataPlaces.liesOver_conjugatePlace hQ (CyclotomicUnramifiedStatement.complexConj_induces_cmConj L c hc))))
  have hs1 := CyclotomicUnramifiedStatement.not_same L c hc q₂ Q₂ hcq hQ
  have hs2 : ¬ AutomorphyLiftingStatement.Same L Q₂ (c⁻¹ • Q₂) := by
    rw [CyclotomicUnramifiedStatement.complexConj_inv_eq_self c hc]
    exact CyclotomicUnramifiedStatement.not_same L c hc q₂ Q₂ hcq hQ
  refine ⟨l₂, q₂, Q₂, fun g => ψ (Θ g), RayClassTwistCongruence.cvF η ψ q₂, hl, hN, hne, hS, hcS, hcq, hQ, hmul, hord,
    ⟨N, hNf, fun g hg => ?_⟩, hunr,
    ThetaSurjectivity.surj L M c hc l₂ Q₂ (fun g => ψ (Θ g)) hl hQ.1 hmul hord hunr hτ hI1 hI2 hs1 hs2,
    fun w => ?_, fun w P φ hw hP hφ => ThetaFrobeniusValue.cvF_eq_of_isFrobenius η ψ Θ q₂ hloc hun w P φ hw hP hφ,
    fun n k S₂ m hq hm => RayClassTwistCongruence.twC hR hH η hA ψ q₂ l₂ hl hd hψ hun n k S₂ m hq hm⟩
  · have e := hNc 1 (one_mem _) g hg.1 hg.2
    simp only [one_mul] at e
    simp only [e, h1, map_one]
  · unfold RayClassTwistCongruence.cvF
    split_ifs
    · exact one_pow _
    · exact hψ _
theorem thetaH_of (hE : RayClassExistenceStatements.ExtEx) : WeightedShifting.ThetaH :=
  thetaH_of' hE (RayClassProductFormula.rcProd_of KernelNeighbourhood.kerNbhd) HenselUnits.henselU
theorem thetaH_holds : WeightedShifting.ThetaH := thetaH_of extEx_holds
end WeightedShifting
end
end
