import Gln.GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.PlaneLattices.HeckeOperator
import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.HeckeOperators

noncomputable section
namespace Automorphic.Plain.Eigen
open UpperHalfPlane MeasureTheory Finset
open Maass.Automorphic.Lift (Invariant heckeSum upper_smul sum_periodic mem_Gamma0)
open Maass.Automorphic.Series (pt coe_pt vadd_pt)
open scoped MatrixGroups
variable {E : Type} {f : ℍ → E} {p : ℕ}

def point (Λ : Lat) : ℍ := (basis Λ)⁻¹ • I

def lift (f : ℍ → E) (Λ : Lat) : E := f (point Λ)

theorem measurable_point : Measurable point := (by fun_prop : Continuous fun g : G => g⁻¹ • I).measurable.comp measurable_basis

theorem ofInt_smul (γ) (z : ℍ) : ofInt γ • z = γ • z := rfl

theorem invariant_iff : Invariant 1 f ↔ ∀ (γ : SL(2, ℤ)) z, f (γ • z) = f z := by simp only [Invariant, mem_Gamma0]; simp

theorem lift_mk (h : Invariant 1 f) (g : G) : lift f g = f (g⁻¹ • I) := by
  conv_rhs => rw [← basis_mul_coord g, mul_inv_rev, mul_smul, ← map_inv, ofInt_smul, invariant_iff.1 h]
  rfl

theorem exists_point (z : ℍ) : ∃ g : G, g⁻¹ • I = z := ⟨z.toSL2R⁻¹, by simp⟩

theorem invariant_of_lift {φ : Lat → E} (e : ∀ g : G, φ g = f (g⁻¹ • I)) : Invariant 1 f ∧ lift f = φ := by
  have h : Invariant 1 f := fun γ _ z => by
    obtain ⟨g, rfl⟩ := exists_point z
    rw [← e, ← mk_mul_ofInt g γ⁻¹, e, mul_inv_rev, map_inv, inv_inv, mul_smul, ofInt_smul]
  exact ⟨h, funext fun Λ => by rw [lift, point, ← e, mk_basis]⟩

theorem eq_zero_of_lift [Zero E] (h : Invariant 1 f) (e : lift f = 0) : f = 0 := funext fun z => by
  obtain ⟨g, rfl⟩ := exists_point z
  rw [← lift_mk h, e]; rfl

theorem continuous_lift [TopologicalSpace E] (h : Invariant 1 f) (c : Continuous f) : Continuous (lift f) :=
  QuotientGroup.isOpenQuotientMap_mk.continuous_comp_iff.1 (by simp only [Function.comp_def, lift_mk h]; fun_prop)

theorem rot_smul (θ) : rot θ • I = I := by
  have n : (θ.sin * Complex.I + θ.cos : ℂ) ≠ 0 := by simpa [Complex.exp_mul_I, add_comm] using Complex.exp_ne_zero (θ * .I)
  ext
  rw [coe_specialLinearGroup_apply]
  refine (div_eq_iff n).2 ?_
  simp
  linear_combination -Complex.sin θ * Complex.I_sq

theorem lift_rot (h : Invariant 1 f) (θ Λ) : lift f (rot θ • Λ) = lift f Λ := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective Λ
  refine (lift_mk h (_ * g)).trans ?_
  rw [lift_mk h, mul_inv_rev, mul_smul, inv_smul_eq_iff.2 (rot_smul θ).symm]

theorem lift_lower (h : Invariant 1 f) (g : G) (θ) : lift f (g * lower θ : G) = f (θ +ᵥ (g * quarter)⁻¹ • I) := by
  rw [← mk_mul_quarter, mul_assoc, show lower θ * quarter = quarter * (upper θ)⁻¹ by entries [], ← mul_assoc, lift_mk h, mul_inv_rev, inv_inv, mul_smul, upper_smul]

theorem dil_smul {r : ℝ} (h : 0 < r) (z : ℍ) : dil r • z = pt (r * z.re) (r * z.im) := by
  ext
  rw [coe_specialLinearGroup_apply, coe_pt (by positivity), ← re_add_im]
  obtain ⟨t, a, rfl, e⟩ := exists_dil h
  simp [e]; ring

theorem heckeSum_eq [AddCommGroup E] (P : p.Prime) (f : ℍ → E) (z) :
    heckeSum p f z = f (dil p • z) + ∑ b ∈ range p, f (((dil p)⁻¹ * upper (b : ℝ)) • z) := by
  have q : (0 : ℝ) < p := mod_cast P.pos
  simp only [heckeSum, mul_smul, ← dil_inv q, dil_smul q, dil_smul (inv_pos.2 q), upper_smul, vadd_re, vadd_im, inv_mul_eq_div, add_comm]

theorem sum_neg [AddCommGroup E] (h : Invariant 1 f) (P : p.Prime) (x y : ℝ) :
    ∑ b ∈ range p, f (pt ((x - b) / p) y) = ∑ b ∈ range p, f (pt ((x + b) / p) y) := by
  simpa [sub_eq_add_neg] using sum_periodic (p := p) (F := fun b => f (pt ((x + b) / p) y)) (c := -1)
    (fun b => .trans (by simp [vadd_pt, add_div, P.ne_zero]; ring_nf) (h.shift _)) isCoprime_one_left.neg_left

theorem hecke_lift [AddCommGroup E] (h : Invariant 1 f) (P : p.Prime) : Invariant 1 (heckeSum p f) ∧ lift (heckeSum p f) = hecke p (lift f) := by
  have q : (0 : ℝ) < p := mod_cast P.pos
  refine invariant_of_lift fun g => ?_
  simp only [hecke_upper P, lift_mk h, mul_inv_rev, inv_inv, mul_smul, heckeSum, ← sum_neg h P]
  simp only [← dil_inv q, dil_smul q, dil_smul (inv_pos.2 q), upper_inv, upper_smul, vadd_re, vadd_im, inv_mul_eq_div, neg_add_eq_sub]

structure Modular (f : ℍ → ℝ) : Prop where
  invariant : Invariant 1 f
  continuous : Continuous f
  bounded : ∃ C, ∀ z, ‖f z‖ ≤ C

namespace Modular
variable {f g : ℍ → ℝ} (h : Modular f)
include h

theorem lifted : Continuous (lift f) := continuous_lift h.1 h.2

theorem memLp (q) : MemLp (lift f) q := h.3.elim fun C b => .of_bound h.lifted.aestronglyMeasurable C (.of_forall fun _ => b _)

theorem smul (c : ℝ) : Modular (c • f) := ⟨h.1.map (c * ·), h.2.const_smul c, h.3.elim fun C b => ⟨‖c‖ * C, fun z => by grw [← b z]; simp⟩⟩

theorem integral_pos (n : f ≠ 0) : 0 < ∫ Λ, lift f Λ * lift f Λ := by
  obtain ⟨Λ, z⟩ := Function.ne_iff.1 (mt (eq_zero_of_lift h.1) n)
  exact integral_pos_of_integrable_nonneg_nonzero (h.lifted.mul h.lifted) ((h.memLp 2).integrable_mul (h.memLp 2)) (fun _ => mul_self_nonneg _) (mul_ne_zero z z)

theorem hecke (P : p.Prime) : Modular (heckeSum p f) :=
  ⟨(hecke_lift h.1 P).1, by have := h.2; rw [funext (heckeSum_eq P f)]; fun_prop,
    h.3.elim fun C b => ⟨C + ∑ _ ∈ range p, C, fun _ => norm_add_le_of_le (b _) (norm_sum_le_of_le _ fun _ _ => b _)⟩⟩

theorem hecke_symm (k : Modular g) (P : p.Prime) : ∫ Λ, lift (heckeSum p f) Λ * lift g Λ = ∫ Λ, lift f Λ * lift (heckeSum p g) Λ := by
  rw [(hecke_lift h.1 P).2, (hecke_lift k.1 P).2, integral_hecke_mul P (h.memLp 2) (k.memLp 2)]

end Modular
end Automorphic.Plain.Eigen
