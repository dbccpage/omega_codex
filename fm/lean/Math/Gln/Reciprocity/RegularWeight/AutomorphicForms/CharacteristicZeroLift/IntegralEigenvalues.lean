import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
open scoped NumberField Classical
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql Rep)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace HeckeEigenvalueIntegrality
theorem isUnit_qw_of_not_mem_ovP {E : Fld} [NumberField E] {p : ℕ} [Fact p.Prime] {w : Pl E} (hw : w ∉ UnitaryTraceFormula.ovP E p) :
    IsUnit ((UnitarySimilitudeShimura.qw w : ℕ) : Ol p) := by
  obtain ⟨ℓ, a, hℓ, -, hqv, hmem⟩ := SymplecticTransfer.qv_eq_residueChar_pow w
  have e : UnitarySimilitudeShimura.qw w = ℓ ^ a := by
    have : (UnitarySimilitudeShimura.qw w : ℝ) = SymplecticTransfer.qv w := by simp [UnitarySimilitudeShimura.qw, SymplecticTransfer.qv, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact_mod_cast this.trans hqv
  have hpl : ¬ p ∣ UnitarySimilitudeShimura.qw w := by
    rw [e]; intro h
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out) hℓ).1 ((Fact.out : p.Prime).dvd_of_dvd_pow h)
    subst this; exact hw hmem
  refine (IsLocalRing.residue_ne_zero_iff_isUnit _).1 ?_
  rw [map_natCast]; intro h0
  have := AutomorphicRepresentationsGL.LB.char_kl (l := p)
  exact hpl ((CharP.cast_eq_zero_iff (AutomorphyLiftingStatement.kl p) p _).1 h0)
theorem ldpInt : EigenvalueIntegralityStatement.FrobeniusCharpolyIntegrality := by
  intro E _ _ p _ ι N r w s hw hs hF k hk
  obtain ⟨v⟩ := UnitaryTraceFormula.HeckePolynomialLimits.ex_v (k := E) w
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob E v.P
  have e := (hF v).2 φ hφ
  rw [UnitaryTraceFormula.HeckePolynomialLimits.HP_eq w hs (t := fun i => UnitaryTraceFormula.ev w N i s) (fun i _ => rfl)] at e
  have hg : (AutomorphyLiftingStatement.gen r φ⁻¹).val = (r φ⁻¹).val.map (algebraMap (Ol p) (Ql p)) := rfl
  rw [hg, Matrix.charpoly_map, Polynomial.map_map] at e
  have e2 := congrArg (fun P : ℂ[X] => P.coeff (N - k)) e
  simp only [Polynomial.coeff_map, UnitarySimilitudeShimura.Cg.hpoly_coeff _ _ _ hk] at e2
  change toC ι _ = _ at e2
  set c := (r φ⁻¹).val.charpoly.coeff (N - k)
  set u : Ol p := (-1) ^ k * ((UnitarySimilitudeShimura.qw w : ℕ) : Ol p) ^ (k * (k - 1) / 2) with hu_def
  have hu : IsUnit u := (isUnit_neg_one.pow k).mul ((isUnit_qw_of_not_mem_ovP hw).pow _)
  have hc : toC ι c = toC ι u * UnitaryTraceFormula.ev w N k s := by
    rw [e2, hu_def]; simp [map_mul, map_pow, map_neg, map_one, map_natCast]
  have hinv : toC ι u * toC ι (↑hu.unit⁻¹ : Ol p) = 1 := by rw [← map_mul, IsUnit.mul_val_inv, map_one]
  refine ⟨c * ↑hu.unit⁻¹, ?_⟩
  show toC ι (c * ↑hu.unit⁻¹) = _
  rw [map_mul, hc, mul_comm (toC ι u), mul_assoc, hinv, mul_one]
end HeckeEigenvalueIntegrality
end AutomorphicCohomology
