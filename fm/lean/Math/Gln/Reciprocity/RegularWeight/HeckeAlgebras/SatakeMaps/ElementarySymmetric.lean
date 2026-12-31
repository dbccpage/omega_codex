import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.InductionCases
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.CyclotomicCharacterReduction
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
section
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace UnitNormTrivial
open AdelicOrderCharacter NormCharacterStatements
theorem unit_int {p : ℕ} [Fact p.Prime] {b : ℤ} (hb : ¬ (p : ℤ) ∣ b) : IsUnit ((b : ℤ) : Ol p) := by
  have h : ¬ p ∣ b.natAbs := fun h => hb (Int.ofNat_dvd_left.2 h)
  have hu := TameTaylorWilesSystems.A2.isUnit_natCast_of_not_dvd₂ (l := p) h
  rcases Int.natAbs_eq b with e | e
  · rw [e]; simpa using hu
  · rw [e]; simpa using hu.neg
theorem normTr_of (h1 : ProductFormulaAwayFromS) (h2 : NormCg) : NormTr := by
  intro F _ _ p _ S m k x hS hm hx y
  set P := ∏ᶠ w, qu p w ^ (if w ∈ S then 0 else valuationExponent w x) with hP
  have hpq := h1 F p S x hS (fun w hw => (hx w hw).1)
  obtain ⟨a, b, hb, hab, hN⟩ := h2 F p k x x.ne_zero (fun w hw => (hx w (hS hw)).2.trans
    (pow_le_pow_of_le_one (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le) (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le) (hm w hw)))
  have hpos := ArithmeticGroupCohomology.DegreeOneReductionModPower.norm_pos' (F := F) x.ne_zero
  rw [abs_of_pos hpos, hN] at hpq
  have hb0 : (b : Ql p) ≠ 0 := by
    have : b ≠ 0 := by rintro rfl; exact hb (dvd_zero _)
    exact_mod_cast this
  have key : ((P : Ol p) : Ol p) * (a : Ol p) = (b : Ol p) := by
    apply Subtype.ext
    push_cast
    rw [map_div₀, map_intCast, map_intCast] at hpq
    field_simp at hpq
    exact hpq
  obtain ⟨c, hc⟩ := hab
  have hc' : (a : Ol p) - b = (p : Ol p) ^ k * c := by exact_mod_cast congrArg (Int.cast : ℤ → Ol p) hc
  obtain ⟨u, hu⟩ := unit_int (p := p) hb
  have hbinv : (b : Ol p) * ((u⁻¹ : (Ol p)ˣ) : Ol p) = 1 := by rw [← hu]; simp
  have hmem : (P : Ol p) - 1 ∈ Ideal.span {(p : Ol p) ^ k} := Ideal.mem_span_singleton.2
    ⟨-(P : Ol p) * c * ((u⁻¹ : (Ol p)ˣ) : Ol p), by
      linear_combination (-(P : Ol p) * ((u⁻¹ : (Ol p)ˣ) : Ol p)) * hc' + ((u⁻¹ : (Ol p)ˣ) : Ol p) * key +
        (1 - (P : Ol p)) * hbinv⟩
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
  refine Ideal.Quotient.eq.2 ?_
  simpa [sub_mul] using Ideal.mul_mem_right z _ hmem
end UnitNormTrivial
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
noncomputable section
namespace WeightedShifting
namespace NormCharacterExistence
theorem nuEx_holds (h2 : NormCharacterStatements.NormCg) : TwistCharacterExistence.NuEx :=
  NormCharacterRational.nuEx_of LocalDeterminantCongruence.detLoc (UnitNormTrivial.normTr_of OrderProductFormula.productFormulaAwayFromS_holds h2)
end NormCharacterExistence
theorem twK_closed (h2 : NormCharacterStatements.NormCg) : TwK := twK_holds (NormCharacterExistence.nuEx_holds h2)
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting
namespace EsymmResidueUnit

theorem esymm_zero_left {R : Type} [CommSemiring R] (s : Multiset R) : s.esymm 0 = 1 := by
  simp [Multiset.esymm]

theorem esymm_empty_succ {R : Type} [CommSemiring R] (k : ℕ) : (0 : Multiset R).esymm (k + 1) = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty (k + 1) (s := (0 : Multiset R)) (by simp)]

theorem esymm_cons_succ {R : Type} [CommSemiring R] (a : R) (s : Multiset R) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = a * s.esymm k + s.esymm (k + 1) := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
    Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]
  ring

theorem esymm_add {R : Type} [CommSemiring R] (s t : Multiset R) (k : ℕ) :
    (s + t).esymm k = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, s.esymm x.1 * t.esymm x.2 := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [esymm_zero_left]
    | succ k =>
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp [esymm_zero_left, esymm_empty_succ]
  | cons a s ih =>
    cases k with
    | zero => simp [esymm_zero_left]
    | succ k =>
      rw [Multiset.cons_add, esymm_cons_succ, ih, ih, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.sum_antidiagonal_succ]
      simp only [esymm_cons_succ, esymm_zero_left, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      ring

theorem esymm_map_mul {R : Type} [CommSemiring R] (s : Multiset R) (c : R) (a : ℕ) :
    (s.map (· * c)).esymm a = c ^ a * s.esymm a := by
  have e : s.map (· * c) = s.map (c • ·) := Multiset.map_congr rfl fun x _ => by simp [mul_comm]
  rw [e, ← Multiset.pow_smul_esymm, smul_eq_mul]

theorem esymm_eq_zero {R : Type} [CommSemiring R] (s : Multiset R) {a : ℕ} (h : Multiset.card s < a) :
    s.esymm a = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ h]

theorem isUnit_norm {F : Fld} [NumberField F] (p : ℕ) [Fact p.Prime] (w : Pl F) (hw : (p : 𝓞 F) ∉ w.asIdeal) :
    IsUnit ((Ideal.absNorm w.asIdeal : ℕ) : Ol p) := by
  have hc : Nat.Coprime (Ideal.absNorm w.asIdeal) p := ArithmeticGroupCohomology.DegreeOneReductionModPower.coprime_q (Fact.out) hw
  have hn : ‖((Ideal.absNorm w.asIdeal : ℕ) : Ql p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
      Padic.norm_natCast_eq_one_iff]
    exact hc.symm
  have hv : Valued.v ((Ideal.absNorm w.asIdeal : ℕ) : Ql p) = 1 := by
    ext; rw [PadicAlgCl.valuation_coe, hn]; rfl
  have h0 : ((Ideal.absNorm w.asIdeal : ℕ) : Ql p) ≠ 0 := by
    intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
  have hm : ((Ideal.absNorm w.asIdeal : ℕ) : Ql p)⁻¹ ∈ Ol p := by
    refine (Valuation.mem_valuationSubring_iff _ _).2 ?_
    rw [map_inv₀, hv, inv_one]
  exact ⟨⟨_, ⟨_, hm⟩, Subtype.ext (by simp [h0]), Subtype.ext (by simp [h0])⟩, rfl⟩

theorem residueCardUnit_val_of_not_mem {F : Fld} [NumberField F] (p : ℕ) [Fact p.Prime] (w : Pl F) (hw : (p : 𝓞 F) ∉ w.asIdeal) :
    ((qu p w : (Ol p)ˣ) : Ol p) = ((Ideal.absNorm w.asIdeal : ℕ) : Ol p) := by
  unfold qu
  rw [dif_pos (isUnit_norm p w hw)]
  rfl

end EsymmResidueUnit
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace UnitPowerTwist
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ)

theorem unitPow (w : Pl F) (hp : (p : 𝓞 F) ∉ w.asIdeal) (m : ℤ) :
    ι (algebraMap (Ol p) (Ql p) (((qu p w ^ m : (Ol p)ˣ)) : Ol p)) = ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ m := by
  have e : algebraMap (Ol p) (Ql p) (((qu p w ^ m : (Ol p)ˣ)) : Ol p) =
      ((Units.map (algebraMap (Ol p) (Ql p) : Ol p →* Ql p) (qu p w) ^ m : (Ql p)ˣ) : Ql p) := by
    rw [← map_zpow]; rfl
  rw [e, Units.val_zpow_eq_zpow_val, map_zpow₀, Units.coe_map]
  simp only [MonoidHom.coe_coe, EsymmResidueUnit.residueCardUnit_val_of_not_mem p w hp, map_natCast, SymplecticTransfer.qv]
  simp

theorem thTw (n : ℕ) (S : Finset (Pl F)) (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) (j : ℤ) (w : Pl F) (hS : w ∉ S ∧ cP w ≠ w)
    (hp : (p : 𝓞 F) ∉ w.asIdeal) (a : ℕ) (ha : a ≤ n) (b : Bool) :
    ι (thP p ι n S P (tw p n S j (tv p n S w a b))) = ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (if b then j * (a : ℤ) else -(j * a)) *
      UnitaryTraceFormula.ev w n a (if b then AutomorphicTensorProduct.sat (P.loc w) else (AutomorphicTensorProduct.sat (P.loc w)).map (·⁻¹)) := by
  by_cases h0 : a = 0
  · subst h0
    simp [tv, UnitaryTraceFormula.ev, EsymmResidueUnit.esymm_zero_left]
  · rw [tv, if_neg h0, dif_pos ⟨hS.1, hS.2, ha⟩, tw, aeval_X]
    simp only [map_mul, thP, aeval_X, aeval_C, RingEquiv.apply_symm_apply]
    rw [unitPow p ι w hp]

end UnitPowerTwist
end WeightedShifting
end
end
