import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.Steps
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Complex IsDedekindDomain
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Dict
open GeneralLinearForms.MainStatements₂ (psiAt radius)

namespace StandardAdditiveCharacter
variable {K : Type} [Field K] [NumberField K] {v : RamanujanSelberg.Pl K}

theorem trace_mixedEmbedding (a : K) : Algebra.trace ℝ (mixedEmbedding.mixedSpace K) (mixedEmbedding K a) = (Algebra.trace ℚ K a : ℚ) := by
  rw [Algebra.trace_eq_matrix_trace (mixedEmbedding.latticeBasis K), Algebra.trace_eq_matrix_trace (integralBasis K), Matrix.trace, Matrix.trace, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, mixedEmbedding.latticeBasis_apply, ← map_mul,
    mixedEmbedding.latticeBasis_repr_apply]

theorem norm_le_iff (y : v.adicCompletion K) (m : ℤ) : ‖y‖ ≤ RamanujanSelberg.q v ^ m ↔ Valued.v y ≤ WithZero.exp m := by
  rcases eq_or_ne y 0 with rfl | ne
  · exact iff_of_true (norm_zero.trans_le (zpow_pos (SymplecticTransfer.residueCard_pos₃ v) m).le) ((map_zero _).trans_le zero_le')
  · have e := (WithZero.exp_log ((Valuation.ne_zero_iff Valued.v).2 ne)).symm
    rw [SymplecticTransfer.norm_of_val v e, e, WithZero.exp_le_exp, WithZero.log_exp]
    exact zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ v)

theorem norm_le_one (y : v.adicCompletion K) : ‖y‖ ≤ 1 ↔ Valued.v y ≤ 1 := by simpa using norm_le_iff y 0

noncomputable def adele (x : v.adicCompletion K) : RamanujanSelberg.Ad K := (0, RestrictedProduct.single (fun w : RamanujanSelberg.Pl K => w.adicCompletionIntegers K) v x)

theorem integral_iff (x : v.adicCompletion K) (ξ : K) : (∀ w : RamanujanSelberg.Pl K, ‖(adele x - algebraMap K (RamanujanSelberg.Ad K) ξ).2 w‖ ≤ 1) ↔ WeilDeligneTheory.F.IsPolarPartApprox x ξ := by
  have e (w : RamanujanSelberg.Pl K) : (adele x - algebraMap K (RamanujanSelberg.Ad K) ξ).2 w =
    RestrictedProduct.single (fun w : RamanujanSelberg.Pl K => w.adicCompletionIntegers K) v x w - (ξ : w.adicCompletion K) := rfl
  have same : ‖(adele x - algebraMap K (RamanujanSelberg.Ad K) ξ).2 v‖ ≤ 1 ↔ Valued.v (x - algebraMap K _ ξ) ≤ 1 := by
    rw [e, RestrictedProduct.single_eq_same, norm_le_one]
    rfl
  have other (w : RamanujanSelberg.Pl K) (ne : w ≠ v) : ‖(adele x - algebraMap K (RamanujanSelberg.Ad K) ξ).2 w‖ ≤ 1 ↔ w.valuation K ξ ≤ 1 := by
    rw [e, RestrictedProduct.single_eq_of_ne _ _ ne, zero_sub, norm_neg, norm_le_one, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  refine ⟨fun h => ⟨same.1 (h v), fun w ne => (other w ne).1 (h w)⟩, fun h w => ?_⟩
  rcases eq_or_ne w v with rfl | ne
  exacts [same.2 h.1, (other w ne).2 (h.2 w ne)]

theorem psiAt_eq {ψ : AddChar (v.adicCompletion K) Circle} (std : WeilDeligneTheory.F.Std ψ) (x : v.adicCompletion K) : psiAt v x = ψ x := by
  have h : ∃ ξ : K, ∀ w : RamanujanSelberg.Pl K, ‖(adele x - algebraMap K (RamanujanSelberg.Ad K) ξ).2 w‖ ≤ 1 := (WeilDeligneTheory.F.exists_ap x).imp fun ξ => (integral_iff x ξ).2
  have e (ξ : K) : (adele x - algebraMap K (RamanujanSelberg.Ad K) ξ).1 = -algebraMap K (InfiniteAdeleRing K) ξ := zero_sub _
  refine (dif_pos h : GeneralLinearForms.MainStatements₂.standardAdelicAdditiveCharacter (adele x) = _).trans ?_
  rw [std.eq ((integral_iff x _).1 h.choose_spec), e, map_neg, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, map_neg, trace_mixedEmbedding]
  refine .trans (congrArg exp ?_) (Circle.coe_exp _).symm
  push_cast
  ring

theorem radius_eq {ψ : AddChar (v.adicCompletion K) Circle} (same : ∀ x, psiAt v x = ψ x) {n : ℤ}
    (h : ∀ m : ℤ, (∀ y, Valued.v y ≤ WithZero.exp m → ψ y = 1) ↔ m ≤ n) : radius v = RamanujanSelberg.q v ^ n := by
  have u : ‖(SymplecticTransfer.unif v ^ (-n)).val‖ = RamanujanSelberg.q v ^ n := by rw [SymplecticTransfer.norm_unif_zpow, neg_neg]; rfl
  refine IsGreatest.csSup_eq ⟨⟨_, fun x hx => ?_, u⟩, ?_⟩
  · rw [same, Circle.coe_eq_one]
    exact (h n).2 le_rfl _ ((norm_le_iff _ n).1 ((norm_mul _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) hx).trans u.le)))
  · rintro _ ⟨y, hy, rfl⟩
    rcases eq_or_ne y 0 with rfl | ne
    · exact norm_zero.trans_le (zpow_pos (SymplecticTransfer.residueCard_pos₃ v) n).le
    · obtain ⟨m, hm⟩ := SymplecticTransfer.exists_norm_zpow (v := v) ne
      refine hm.trans_le ((zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ v)).2 ((h m).1 fun z hz => ?_))
      have := hy (z / y) (by rw [norm_div]; exact div_le_one_of_le₀ (((norm_le_iff z m).2 hz).trans hm.ge) (norm_nonneg _))
      rwa [mul_div_cancel₀ _ ne, same, Circle.coe_eq_one] at this

end StandardAdditiveCharacter

theorem s_characters : St_characters := fun k _ v =>
  have same := StandardAdditiveCharacter.psiAt_eq (v := v) (WeilDeligneTheory.F.psi_std (WeilDeligneTheory.ptV k v))
  ⟨same, StandardAdditiveCharacter.radius_eq same (WeilDeligneTheory.F.trivial_iff_le_conductor (WeilDeligneTheory.ptV k v) (WeilDeligneTheory.F.psi_good _))⟩

end MainClauses.ArithmeticGeometry.Dict
