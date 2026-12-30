import Gln.Results.Clauses.LFunctions.GrandRiemannHypothesis.Steps
import Gln.Reciprocity.LocalLanglands.EulerFactors.RankinSelbergFactors

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Grand
open WeilDeligneTheory
open SymmetricPowerDeduction.Loc (ParameterLFactorInv parameterDim)

theorem norm_inv_le {z : ℂ} {r : ℝ} (h : ‖z‖ ≤ r) (hr : r ≤ 1 / 2) : ‖(1 - z)⁻¹‖ ≤ Real.exp (2 * r) := by
  have h0 : 0 ≤ r := (norm_nonneg z).trans h
  have h1 : 1 - r ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at this
    linarith
  have h2 := Real.add_one_le_exp (2 * r)
  rw [norm_inv]
  refine inv_le_of_inv_le₀ (Real.exp_pos _) (le_trans ?_ h1)
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - r)
  nlinarith

theorem norm_factor (x : Pt) (a : IrrF x) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖((locOf x).Linv a s)⁻¹‖ ≤ Real.exp (2 * (x.q : ℝ) ^ (-2 : ℝ)) := by
  have q2 : 2 ≤ x.q := by
    have := (LocalCoefficients.wlf.weil.phi x).2.2.1
    omega
  have q2' : (2 : ℝ) ≤ x.q := by exact_mod_cast q2
  show ‖(if IsUnramifiedIrreducible a.1 then 1 - a.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + (a.2 : ℂ) / 2)) else 1)⁻¹‖ ≤ _
  split_ifs with u
  · refine norm_inv_le ?_ ?_
    · rw [norm_mul, u.norm LocalCoefficients.wlf.weil x, one_mul, norm_natCast_cpow_of_pos (by omega)]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have : (0 : ℝ) ≤ a.2 := Nat.cast_nonneg _
      simp only [neg_re, add_re, div_ofNat_re, natCast_re]
      linarith
    · rw [Real.rpow_neg (by linarith), Real.rpow_two, one_div]
      exact inv_anti₀ two_pos (by nlinarith)
  · rw [inv_one, norm_one]
    exact Real.one_le_exp (by positivity)

theorem norm_parameterLFactorInv (x : Pt) (φ : WeilDeligneTheory.Par x) (h0 : ∀ a ∈ φ, a.2 = 0) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖(ParameterLFactorInv φ s)⁻¹‖ ≤ Real.exp (parameterDim φ * (2 * (x.q : ℝ) ^ (-2 : ℝ))) := by
  induction φ using Multiset.induction_on with
  | empty => simp [ParameterLFactorInv, parameterDim]
  | cons a φ ih =>
    have e : ParameterLFactorInv (a ::ₘ φ) s = (locOf x).Linv a.1 (s + a.2) * ParameterLFactorInv φ s := by
      rw [ParameterLFactorInv, ParameterLFactorInv, Multiset.map_cons, Multiset.prod_cons]
    have d : parameterDim (a ::ₘ φ) = (locOf x).dim a.1 + parameterDim φ := by
      rw [parameterDim, parameterDim, Multiset.map_cons, Multiset.sum_cons]
    have p : (1 : ℝ) ≤ (locOf x).dim a.1 := by
      exact_mod_cast (LocalCoefficients.wlf.laws x).dim_pos a.1
    rw [e, d, h0 a (Multiset.mem_cons_self _ _), ofReal_zero, add_zero, mul_inv, norm_mul, Nat.cast_add, add_mul, Real.exp_add]
    refine mul_le_mul ((norm_factor x a.1 hs).trans (Real.exp_le_exp.2 (le_mul_of_one_le_left (by positivity) p)))
      (ih fun b m => h0 b (Multiset.mem_cons_of_mem m)) (norm_nonneg _) (Real.exp_pos _).le

theorem euler : St_euler := fun _ k _ A h => by
  have S : Summable fun v : AutomorphicTensorProduct.Pl k => (AutomorphicTensorProduct.rank A : ℝ) * (2 * SymplecticTransfer.qv v ^ (-2 : ℝ)) :=
    ((SymplecticTransfer.summable_residueCard_rpow_neg₂ (F := k) one_lt_two).mul_left 2).mul_left _
  refine ⟨Real.exp (∑' v : AutomorphicTensorProduct.Pl k, (AutomorphicTensorProduct.rank A : ℝ) * (2 * SymplecticTransfer.qv v ^ (-2 : ℝ))), fun s a hs ha => ?_⟩
  refine le_of_tendsto' (Tendsto.norm ha) fun T => ?_
  rw [norm_prod]
  refine le_trans ?_ (Real.exp_le_exp.2 (S.sum_le_tsum T fun v _ => by have := SymplecticTransfer.residueCard_pos₃ v; positivity))
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
  have hq : SymplecticTransfer.qv v = (ptV k v).q := AutomorphicRepresentationsGL.Lc.q_eq (ptV k v)
  rw [hq, ← (h v).1]
  exact norm_parameterLFactorInv _ _ (h v).2 hs

end MainClauses.ArithmeticGeometry.Grand
