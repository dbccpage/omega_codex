import Gln.Reciprocity.LocalLanglands.LocalFactors.Propositions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.WeilGroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.SymmetricPowerTerm
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.IrreducibleCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition

set_option autoImplicit false

open Polynomial Matrix

namespace LocalLanglandsTheory.LocalFactorsConductors
open WeilDeligneTheory (Pt Par sg Z)
open TotallyRealAndCMFunctoriality (symPowerMatrix)
open SymmetricPowerDeduction.Loc (parameterDim shift)
open GeneralLinearForms.LocalBijection (IsParameter nu toWeil)
open GeneralLinearForms.LocalBijection.ParameterSlopeDecomposition
open GeneralLinearForms.LocalLanglandsComparisonSteps (DualOf Over character)

namespace Sym
theorem symmetricPowerCharacter_inv (j : ℕ) (t : ℂˣ) : sg j t⁻¹ = sg j t := by
  rw [sg, sg, inv_inv, ← Finset.sum_flip]
  exact Finset.sum_congr rfl fun i m => by rw [Nat.sub_sub_self (Finset.mem_range_succ_iff.1 m), mul_comm]

theorem triangular (j : ℕ) {g : WeilDeligneTheory.Mat 2 ℂ} {t : ℂˣ} (a : g 0 0 = t) (d : g 1 1 = (t⁻¹ : ℂˣ)) (h : g 1 0 = 0 ∨ g 0 1 = 0) : (symPowerMatrix j g).trace = sg j t := by
  rw [sg, Finset.sum_range, ← a, ← d]
  refine Finset.sum_congr rfl fun i _ => ?_
  show coeff _ _ = _
  obtain h | h := h
  · have := coeff_pow_of_natDegree_le (m := i) (natDegree_linear_le (a := g 1 1) (b := g 0 1))
    rw [mul_one] at this
    rw [h, C_0, zero_mul, add_zero, ← C_pow, coeff_C_mul, add_comm (C _), this]
    simp
  · rw [h, C_0, zero_add, mul_pow, ← mul_assoc, coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
    simp

theorem trace_eq (j : ℕ) {g : WeilDeligneTheory.Mat 2 ℂ} {t : ℂˣ} (d : g.det = 1) (h : g.trace = t + (t⁻¹ : ℂˣ)) : (symPowerMatrix j g).trace = sg j t := by
  rw [det_fin_two] at d
  rw [trace_fin_two] at h
  have u := t.mul_inv
  by_cases b : g 0 1 = 0
  · have : (g 0 0 - t) * (g 0 0 - (t⁻¹ : ℂˣ)) = 0 := by linear_combination g 0 0 * h - d + u - g 1 0 * b
    obtain e | e := mul_eq_zero.1 this
    · exact triangular j (sub_eq_zero.1 e) (by linear_combination h - e) (.inr b)
    · exact (triangular j (sub_eq_zero.1 e) (by rw [inv_inv]; linear_combination h - e) (.inr b)).trans (symmetricPowerCharacter_inv j t)
  · obtain ⟨y, e⟩ : ∃ y, g 0 1 * y = t - g 0 0 := ⟨_, mul_div_cancel₀ _ b⟩
    have c : g 1 0 = y * t - (t⁻¹ : ℂˣ) * y - y * g 0 1 * y := mul_left_cancel₀ b (by linear_combination u - d + g 0 0 * h + ((t⁻¹ : ℂˣ) - g 0 0 + g 0 1 * y) * e)
    have k : g = !![1, 0; y, 1] * !![(t : ℂ), g 0 1; 0, (t⁻¹ : ℂˣ)] * !![1, 0; -y, 1] := by
      rw [mul_fin_two, mul_fin_two]
      refine (eta_fin_two g).trans ?_
      congr 3
      · linear_combination e
      · congr 1; ring
      · congr 1
        · linear_combination c
        · congr 1; linear_combination h - e
    have l : !![1, 0; -y, 1] * !![1, 0; y, 1] = 1 := by rw [mul_fin_two, one_fin_two]; simp
    show (GeneralLinearForms.LocalLanglandsComparisonSteps.Term.sym j g).trace = _
    rw [k, map_mul, trace_mul_comm, ← map_mul, ← mul_assoc, l, one_mul]
    exact triangular j rfl rfl (.inl rfl)

theorem exists_eigenvalue (z : ℂ) : ∃ t : ℂˣ, z = t + (t⁻¹ : ℂˣ) := by
  obtain ⟨s, e⟩ := IsAlgClosed.exists_eq_mul_self (z ^ 2 - 4)
  exact ⟨⟨(z + s) / 2, (z - s) / 2, by linear_combination e / 4, by linear_combination e / 4⟩, by rw [Units.inv_mk]; ring⟩

theorem trace_inv (c : SU2) : (c⁻¹).val.trace = c.val.trace := by
  have e : c.val * (c⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel c)
  have := congrArg (c.val.adjugate * ·) e
  simp only [← mul_assoc, adjugate_mul, (mem_specialUnitaryGroup_iff.1 c.2).2, one_smul, one_mul, mul_one] at this
  rw [this, adjugate_fin_two, trace_fin_two_of, trace_fin_two, add_comm]

theorem character_eq {x : Pt} (φ : Par x) (σ : GQ) {c : SU2} {t : ℂˣ} (h : c.val.trace = t + (t⁻¹ : ℂˣ)) : character x φ σ c = Z x φ t σ :=
  (congrArg _ (Multiset.map_congr rfl fun a _ => congrArg _ (trace_eq a.1.2 (mem_specialUnitaryGroup_iff.1 c.2).2 h))).trans (WeilDeligneTheory.Z_apply x φ t σ).symm

theorem character_shift {x : Pt} (r : ℝ) (φ : Par x) (σ : GQ) (c : SU2) : character x (shift r φ) σ c = WeilDeligneTheory.nrm x.k x.P r σ * character x φ σ c := by
  refine (congrArg _ ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ => ?_))).trans Multiset.sum_map_mul_left
  show a.1.1.1 σ * WeilDeligneTheory.nrm x.k x.P (a.2 + r : ℝ) σ * (symPowerMatrix a.1.2 c.val).trace = _
  rw [Complex.ofReal_add, WeilDeligneTheory.nrm_add LocalCoefficients.wlf.weil, Pi.mul_apply]
  ring
end Sym
open LocalLanglandsTheory.LocalFactorsConductors.Sym

theorem s_parameters : St_parameters := fun x p i a ε par K => by
  have hW := LocalCoefficients.wlf.weil
  obtain ⟨-, e, ov, hn, -⟩ := GeneralLinearForms.LocalLanglandsComparisonSteps.s_weil x p i K.induces
  obtain ⟨dim, term⟩ := GeneralLinearForms.LocalLanglandsComparisonSteps.s_term GeneralLinearForms.LocalLanglandsComparisonSteps.s_weil x
  have twist {θ} {φ : Par x} (h : DualOf i θ φ) (r : ℝ) : DualOf i (nu r * θ) (shift r φ) := fun g σ o => by
    rw [Pi.mul_apply, h g σ o, hn, ← (ov (toWeil g) σ).1 o, character_shift]
  have same {θ θ'} {φ : Par x} (h : DualOf i θ φ) (h' : DualOf i θ' φ) : θ = θ' := funext fun g => by
    have o := (ov (toWeil g⁻¹) _).2 rfl
    simpa only [inv_inv] using (h g⁻¹ _ o).trans (h' g⁻¹ _ o).symm
  have all (φ : Par x) : ∃ θ n, DualOf i θ φ ∧ IsParameter n θ ∧ (n = 0 → φ = 0) := by
    induction φ using Multiset.induction_on with
    | empty => exact ⟨0, _, fun _ _ _ => rfl, param_of_isChar GeneralLinearForms.Cuspidal.eff_zero.choose_spec, fun _ => rfl⟩
    | cons c φ ih =>
      obtain ⟨θ, ⟨d, k⟩, ne, u⟩ := term p i K.induces c.1
      obtain ⟨θ', n, u', k', -⟩ := ih
      have s : c ::ₘ φ = shift c.2 ({(c.1, 0)} : Par x) + φ := congrArg (fun r => (c.1, r) ::ₘ φ) (zero_add c.2).symm
      refine ⟨_, _, s ▸ GeneralLinearForms.LocalLanglandsComparisonSteps.Single.add (twist u c.2) u', param_add (param_twist _ (param_of_isChar k)) k', fun z => (ne ?_).elim⟩
      obtain rfl := Nat.eq_zero_of_add_eq_zero_right z
      exact GeneralLinearForms.Cuspidal.eq_zero_of_isChar k
  refine ⟨fun φ => ?_, fun n θ k => ?_, fun θ θ' φ φ' h h' => ⟨GeneralLinearForms.LocalLanglandsComparisonSteps.Single.add h h', fun g σ o => ?_, fun g σ o => ?_, twist h⟩⟩
  · obtain ⟨θ, n, u, k, -⟩ := all φ
    refine ⟨⟨θ, u, fun θ' u' => same u' u⟩, fun θ' u' => ?_⟩
    have := (u 1 1 fun _ => (one_smul ..).symm).trans ((congrArg _ (map_one GaussianFoundations.Lie.S3.equivSU2)).trans (dim φ))
    rw [inv_one, param_one k] at this
    rwa [same u' u, ← Nat.cast_injective this]
  · obtain rfl | pos := n.eq_zero_or_pos
    · refine ⟨0, fun g _ _ => (k.choose_spec.2 _).symm, fun φ u => ?_⟩
      obtain ⟨θ', m, u', k', z⟩ := all φ
      obtain rfl := same u u'
      exact z (Nat.cast_injective ((param_one k').symm.trans (param_one k)))
    · obtain ⟨π, rfl⟩ := K.loc.correspondence.toIsBijection.surjective θ pos k
      exact ⟨_, (K.dualOfIffEq n π _).2 rfl, fun φ u => (K.dualOfIffEq n π φ).1 u⟩
  · obtain ⟨t, c⟩ := exists_eigenvalue (GaussianFoundations.Lie.S3.equivSU2 g.1.2).val.trace
    rw [Pi.mul_apply, h g σ o, h' g σ o, character_eq _ _ c, character_eq _ _ c, character_eq _ _ c, WeilDeligneTheory.z_tenP hW]
  · obtain ⟨t, c⟩ := exists_eigenvalue (GaussianFoundations.Lie.S3.equivSU2 g.1.2).val.trace
    have o' := (ov (toWeil g)⁻¹ σ⁻¹).2 (by rw [(ov (toWeil g) σ).1 o, map_inv]; rfl)
    rw [character_eq _ _ c, WeilDeligneTheory.Z_dual hW, ← character_eq _ _ ((trace_inv _).trans c), ← map_inv]
    exact h g⁻¹ _ o'

end LocalLanglandsTheory.LocalFactorsConductors
