import Gln.Reciprocity.LocalLanglands.LocalFactors.Propositions
import Gln.Functoriality.SmallRank.LFunctions.HeckeCharacters.EpsilonStability
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.WeilGroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.SymmetricPowerTerm

set_option autoImplicit false

open NumberField Complex

namespace LocalLanglandsTheory.LocalFactorsConductors
open WeilDeligneTheory (Pt Par nrm parameterOfCharacter)
open SymmetricPowerDeduction.Loc (shift)
open GeneralLinearForms.SatakeSystemBackground (qs)
open GeneralLinearForms.Cuspidal (Eff)
open GeneralLinearForms.Deligne (monodromy normPow)
open GeneralLinearForms.LocalBijection
open GeneralLinearForms.LocalBijection.LocalConstantContinuity (up down continuous_down)
open GeneralLinearForms.LocalLanglandsComparisonSteps (Induces emb character DualOf)

namespace Constants
variable {x : Pt} {φ : Par x}
theorem exponent {p : Nat.Primes} {i : Qb →+* PadicAlgCl p} (T : Parameters x i) (hi : Induces x i) {θ} (e : Eff θ) (u : DualOf i θ φ) : ∀ c ∈ φ, c.2 = 0 := fun c m => by
  have := GeneralLinearForms.Main.Top.s_Ra_adelesLocallyCompact x.k
  have S := s_slopes (GeneralLinearForms.LocalLanglandsComparisonSteps.s_weil x p i hi).1
  obtain ⟨ψ, rfl⟩ := Multiset.exists_cons_of_mem m
  obtain ⟨θ₁, e₁, ne, u₁⟩ := (GeneralLinearForms.LocalLanglandsComparisonSteps.s_term GeneralLinearForms.LocalLanglandsComparisonSteps.s_weil x).2 p i hi c.1
  obtain ⟨θ₂, u₂, -⟩ := (T.left ψ).1
  have h : c ::ₘ ψ = shift c.2 ({(c.1, 0)} : Par x) + ψ := congrArg (fun r => (c.1, r) ::ₘ ψ) (zero_add c.2).symm
  rw [h] at u
  obtain rfl := (T.left _).1.unique u (T.operations _ _ _ _ ((T.operations _ _ _ _ u₁ u₁).2.2.2 c.2) u₂).1
  have z : Slopes _ {0} := ParameterSlopeDecomposition.slopes_single rfl e
  rw [ofReal_zero, BoundedParameterInverseRoots.nu_zero, one_mul] at z
  obtain ⟨_, rfl, j⟩ := ParameterBijection.slopes_meet S (ParameterSlopeDecomposition.slopes_single (S := {c.2}) rfl e₁) ((S.1 _ _).1 ((T.left ψ).2 _ u₂)).2 z
    fun k => ne (by rw [← BoundedParameterInverseRoots.nu_neg_mul c.2 θ₁, k, mul_zero])
  exact j
theorem restriction (φ : Par x) : WeilDeligneTheory.E.Ch x fun g => character x φ g 1 := by
  induction φ using Multiset.induction_on with
  | empty => exact .zero
  | cons c φ ih =>
    convert (WeilDeligneTheory.E.Ch.sum (Finset.range (c.1.2 + 1)) fun _ _ => (WeilDeligneTheory.E.ch_of_irreducible c.1.1).tw c.2).add ih using 2 with g
    rw [character, Multiset.map_cons, Multiset.sum_cons]
    refine congrArg (· + _) ((congrArg (_ * ·) (GeneralLinearForms.LocalLanglandsComparisonSteps.Term.trace_one _)).trans ?_)
    simp [mul_comm]
theorem character_parameter_eq_self {n η} (h : WeilDeligneTheory.IsCh x.k x.P n η) (g c) : character x (parameterOfCharacter x η) g c = η g := by
  conv_rhs => rw [← (WeilDeligneTheory.isWeilCharacter_iff.1 h).dec WeilDeligneTheory.weil]
  refine .trans ?_ (map_multiset_sum (Pi.evalAddMonoidHom (fun _ => ℂ) g) _).symm
  have one : (TotallyRealAndCMFunctoriality.symPowerMatrix 0 c.val).trace = 1 := by simp [TotallyRealAndCMFunctoriality.symPowerMatrix, Matrix.trace]
  refine congrArg Multiset.sum ((Multiset.map_map ..).trans (.trans (Multiset.map_congr rfl fun a _ => ?_) (Multiset.map_map ..).symm))
  exact (congrArg (a.1.1 g * nrm x.k x.P a.2 g * ·) one).trans (mul_one _)
theorem norm_root (W : Words x) {β P} (k : AreFactors φ β P) (h : ∀ c ∈ φ, c.1.2 = 0 ∧ c.2 = 0) : ∀ z ∈ β, ‖z‖ = 1 := fun z m => by
  have z0 : z ≠ 0 := fun o => k.1 (o ▸ m)
  have q : 1 < RamanujanSelberg.q x.v := W.norm ▸ Nat.one_lt_cast.2 (WeilDeligneTheory.weil.phi x).2.2.1
  obtain ⟨s, hs⟩ : ∃ s, z * qs x.v s = 1 := ⟨log z / Real.log (RamanujanSelberg.q x.v), by
    rw [qs, cpow_def_of_ne_zero (ofReal_ne_zero.2 (by positivity)), ← ofReal_log (by positivity), mul_neg, mul_div_cancel₀ _ (ofReal_ne_zero.2 (Real.log_pos q).ne'), exp_neg, exp_log z0, mul_inv_cancel₀ z0]⟩
  obtain ⟨c, mc, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 ((k.2 s).1.symm.trans (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨z, m, sub_eq_zero.2 hs.symm⟩))))
  by_cases u : WeilDeligneTheory.IsUnramifiedIrreducible c.1.1
  · replace e := congrArg norm ((sub_eq_zero.1 ((ite_eq_left u).symm.trans e)).symm.trans hs.symm)
    rw [(h c mc).1, (h c mc).2, qs, W.norm, norm_mul, norm_mul, u.norm WeilDeligneTheory.weil x] at e
    rw [Nat.cast_zero, zero_div, ofReal_zero, add_zero, add_zero, ofReal_natCast] at e
    exact (mul_right_cancel₀ (norm_ne_zero_iff.2 (cpow_ne_zero_iff.2 (.inl (WeilDeligneTheory.q_ne WeilDeligneTheory.weil x)))) e).symm
  · exact (one_ne_zero ((ite_eq_right u).symm.trans e)).elim
end Constants
open Constants

theorem s_constants : St_constants := fun x p i a ε par W T K S d σ h => by
  have c := h.comp down continuous_down
  obtain ⟨φ, u, uq⟩ := T.right d _ (ParameterSlopeDecomposition.param_of_isChar c)
  obtain ⟨n, ch⟩ := restriction φ
  have val (w : GeneralLinearForms.Deligne.Weil (emb x i)) g (o : GeneralLinearForms.LocalLanglandsComparisonSteps.Over i w g) : σ w⁻¹ = character x φ g 1 := (u (up w) g o).trans (congrArg _ (map_one _))
  have eq := uq _ fun g s o => (val (down g) s o).trans (character_parameter_eq_self ch s _).symm
  obtain rfl : n = d := by
    obtain ⟨ρ, -, e⟩ := ch
    have := (val 1 1 fun _ => (one_smul ..).symm).trans (congrFun e 1)
    rw [inv_one, h.map_one, WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero₃, dite_eq_left (one_mem _)] at this
    exact Nat.cast_injective (this.trans ((congrArg _ ρ.map_one).trans (by simp))).symm
  refine ⟨_, ch, val, ?_⟩
  obtain ⟨β, P, f⟩ := (S _ _ u).1
  have k := ((S _ _ u).2 _ _).1 f
  have one := norm_root W k fun b m => ⟨by rw [← eq] at m; obtain ⟨_, -, rfl⟩ := Multiset.mem_map.1 m; rfl, exponent T K.induces ⟨_, c⟩ u b m⟩
  have b := ((K.factors.bounded _ β P ⟨_, c⟩).1 f).2.2 0
  have e : normPow (emb x i) 0 = 1 := funext fun w => by simp [normPow]
  have m : monodromy (RamanujanSelberg.q x.v) (β.map (· * qs x.v ((0 : ℝ) * I))) = 1 := Multiset.prod_eq_one fun z m => by
    simp only [Multiset.map_map, Multiset.mem_map] at m
    obtain ⟨z, m, rfl⟩ := m
    simp [qs, one z m]
  rw [GeneralLinearForms.Deligne.factor, EpsilonFactorSign.onWeil_extend, e, m, mul_one, mul_one, ofReal_zero, zero_mul, add_zero, (k.2 _).2, ← eq, LocalCoefficients.Stab.epsilon_parameter_eq_epsilon_mul_norm W.choices.2.1 ch] at b
  exact b.symm

end LocalLanglandsTheory.LocalFactorsConductors
