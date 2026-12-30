import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.ArchimedeanWeights.LieDerivatives
import Gln.Results.AllFields.ArchimedeanComponents.Steps

set_option autoImplicit false

open Matrix Complex
open scoped InnerProductSpace

noncomputable section
namespace MainClauses.ArithmeticGeometry.Congruence.Place
open RamanujanSelberg (lie SmoothAt blockScalarDiagonal)
open AutomorphicRepresentation (rt UnitaryMatrices)
open Infinity (Unitarised)

theorem rot_val (θ : ℝ) : (rot θ).val = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := rfl
theorem rot_inv (θ : ℝ) : (rot θ)⁻¹.val = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := Units.inv_eq_of_mul_eq_one_right (by
  have := Real.cos_sq_add_sin_sq θ
  rw [rot_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> nlinarith)
theorem mem_maximalCompact_iff₉ {n : ℕ} {o : GL (Fin n) ℝ} : o ∈ UnitaryMatrices n ℝ ↔ o.val * o.valᵀ = 1 :=
  mem_unitaryGroup_iff.trans (by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial])
theorem rot_mem (θ : ℝ) : rot θ ∈ UnitaryMatrices 2 ℝ := mem_maximalCompact_iff₉.2 (by
  rw [← (rot θ).mul_inv, rot_inv, rot_val]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp)
theorem rot_pi : rot Real.pi = -1 := Units.ext (by
  rw [rot_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp)
theorem exists_rot {o : GL (Fin 2) ℝ} (h : o.val * o.valᵀ = 1) (d : o.val.det = 1) : ∃ θ, o = rot θ := by
  have p := congrFun₂ h 0 0
  have q := congrFun₂ h 1 1
  simp only [mul_apply, Fin.sum_univ_two, transpose_apply, one_apply_eq] at p q
  rw [det_fin_two] at d
  have x : o.val 1 1 = o.val 0 0 := by nlinarith [sq_nonneg (o.val 0 0 - o.val 1 1), sq_nonneg (o.val 0 1 + o.val 1 0)]
  have y : o.val 1 0 = -o.val 0 1 := by nlinarith [sq_nonneg (o.val 0 0 - o.val 1 1), sq_nonneg (o.val 0 1 + o.val 1 0)]
  have z : ‖(⟨o.val 0 0, o.val 0 1⟩ : ℂ)‖ = 1 := by rw [norm_def, normSq_mk, p, Real.sqrt_one]
  refine ⟨arg ⟨o.val 0 0, o.val 0 1⟩, Units.ext ?_⟩
  rw [rot_val, cos_arg (norm_ne_zero_iff.1 (z.trans_ne one_ne_zero)), sin_arg, z, div_one, div_one, ← y]
  exact (eta_fin_two _).trans (by rw [x])
theorem reflection_val : (blockScalarDiagonal 1 (-1) : GL (Fin 2) ℝ).val = !![-1, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockScalarDiagonal]
theorem reflection_mem : blockScalarDiagonal 1 (-1) ∈ UnitaryMatrices 2 ℝ := mem_maximalCompact_iff₉.2 (by
  rw [reflection_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two])
theorem rot_reflection (θ : ℝ) : rot θ * blockScalarDiagonal 1 (-1) = blockScalarDiagonal 1 (-1) * rot (-θ) := Units.ext (by
  rw [Units.val_mul, Units.val_mul, reflection_val, rot_val, rot_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two])

variable {H : Type} [Group H] {j : GL (Fin 2) ℝ →* H} {ψ : H → ℂ} {m : ℤ} {μ : ℂ}

theorem skew {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {j : GL (Fin n) 𝕜 →* H} {V R i} (U : Unitarised j V R i) {φ} (a : φ ∈ V) (b : ψ ∈ V) (X) :
    ⟪i (lie j X φ), i ψ⟫_ℂ = -⟪i φ, i (lie j X ψ)⟫_ℂ := by
  have p : HasDerivAt (fun t : ℝ => ⟪i φ, R.ρ (AutomorphicRepresentationsGL.matrixExpGL X t) (i ψ)⟫_ℂ) ⟪i φ, i (lie j X ψ)⟫_ℂ (-0) := neg_zero (G := ℝ).symm ▸ U.der ψ b X (i φ)
  have q := (U.der φ a X (i ψ)).star
  rw [← inner_conj_symm]
  refine (q.unique ((p.scomp (0 : ℝ) (hasDerivAt_neg 0)).congr_of_eventuallyEq (.of_forall fun t => ?_))).trans (neg_one_smul ..)
  show starRingEnd ℂ ⟪i ψ, R.ρ (AutomorphicRepresentationsGL.matrixExpGL X t) (i φ)⟫_ℂ = ⟪i φ, R.ρ (AutomorphicRepresentationsGL.matrixExpGL X (-t)) (i ψ)⟫_ℂ
  rw [inner_conj_symm, ← (R.ρ (AutomorphicRepresentationsGL.matrixExpGL X t)).inner_map_map (i φ), ← R.mul, AutomorphicRepresentationsGL.Loc.expG_neg, mul_inv_cancel, R.one]

variable (j ψ m) in
def Weight : Prop := ∀ θ : ℝ, rt (j (rot θ)) ψ = exp (m * θ * I) • ψ
variable (j ψ) in
def low : H → ℂ := lie j !![1, 0; 0, -1] ψ - I • lie j !![0, 1; 1, 0] ψ

theorem Weight.reflect (h : Weight j ψ m) : Weight j (rt (j (blockScalarDiagonal 1 (-1))) ψ) (-m) := fun θ => funext fun g => by
  show ψ (g * j (rot θ) * j (blockScalarDiagonal 1 (-1))) = exp (((-m : ℤ) : ℂ) * θ * I) * ψ (g * j (blockScalarDiagonal 1 (-1)))
  rw [mul_assoc, ← map_mul, rot_reflection, map_mul, ← mul_assoc]
  refine (congrFun (h (-θ)) _).trans ?_
  simp

theorem Weight.lie (h : Weight j ψ m) : lie j !![0, 1; -1, 0] ψ = (m * I) • ψ := lie_of_exp j fun t => by
  rw [show AutomorphicRepresentationsGL.matrixExpGL !![0, 1; -1, 0] t = rot t from Units.ext (AutomorphicRepresentationsGL.CM.exp_W t), h]
  congr 2
  ring

theorem Weight.low (s : SmoothAt j ψ) (h : Weight j ψ m) : Weight j (low j ψ) (m - 2) := fun θ => by
  have p : (rot θ).val * !![1, 0; 0, -1] * (rot θ)⁻¹.val = Real.cos (2 * θ) • !![1, 0; 0, -1] + (-Real.sin (2 * θ)) • !![0, 1; 1, 0] := by
    rw [rot_val, rot_inv, Real.cos_two_mul', Real.sin_two_mul]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [mul_apply, Fin.sum_univ_two] <;> ring
  have q : (rot θ).val * !![0, 1; 1, 0] * (rot θ)⁻¹.val = Real.sin (2 * θ) • !![1, 0; 0, -1] + Real.cos (2 * θ) • !![0, 1; 1, 0] := by
    rw [rot_val, rot_inv, Real.cos_two_mul', Real.sin_two_mul]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [mul_apply, Fin.sum_univ_two] <;> ring
  have e : exp (((m - 2 : ℤ) : ℂ) * θ * I) = exp (m * θ * I) * (Real.cos (2 * θ) - Real.sin (2 * θ) * I) := by
    rw [ofReal_cos, ofReal_sin, sub_eq_add_neg (cos _), ← neg_mul, ← cos_neg, ← sin_neg, ← exp_mul_I, ← exp_add]
    congr 1
    push_cast
    ring
  show rt (j (rot θ)) (RamanujanSelberg.lie j _ ψ) - I • rt (j (rot θ)) (RamanujanSelberg.lie j _ ψ) = _
  rw [rightTranslation_lieDerivative, rightTranslation_lieDerivative, h, p, q, e]
  refine congrArg Subtype.val (?_ : D j _ (exp (m * θ * I) • ⟨ψ, s⟩) - I • D j _ (exp (m * θ * I) • ⟨ψ, s⟩) = (_ : ℂ) • (D j _ ⟨ψ, s⟩ - I • D j _ ⟨ψ, s⟩))
  simp only [D_add, D_real, map_smul, ofReal_neg]
  generalize (Real.cos (2 * θ) : ℂ) = x, (Real.sin (2 * θ) : ℂ) = y, exp (m * θ * I) = z
  match_scalars
  · ring
  · linear_combination (-z * y) * I_sq

theorem centre_low (s : SmoothAt j ψ) (z : lie j 1 ψ = 0) : lie j 1 (low j ψ) = 0 := by
  have z : D j 1 ⟨ψ, s⟩ = 0 := Subtype.ext z
  have c (X) : D j 1 (D j X ⟨ψ, s⟩) = 0 := by
    have := D_bracket j 1 X ⟨ψ, s⟩
    rw [z, map_zero, sub_zero, mul_one, one_mul, sub_self] at this
    exact this.trans (Subtype.ext (lie_zero j ψ))
  refine congrArg Subtype.val (?_ : D j 1 (D j _ ⟨ψ, s⟩ - I • D j _ ⟨ψ, s⟩) = 0)
  rw [map_sub, map_smul, c, c, smul_zero, sub_zero]

theorem raise_low (s : SmoothAt j ψ) (h : Weight j ψ m) (z : lie j 1 ψ = 0) (e : laplacian j ψ = μ • ψ) :
    lie j !![1, 0; 0, -1] (low j ψ) + I • lie j !![0, 1; 1, 0] (low j ψ) = (-(4 * μ + m ^ 2 - 2 * m)) • ψ := by
  have z : D j 1 ⟨ψ, s⟩ = 0 := Subtype.ext z
  have w : D j !![0, 1; -1, 0] ⟨ψ, s⟩ = (m * I) • ⟨ψ, s⟩ := Subtype.ext h.lie
  have o (a b : Fin 2) : single a b (RCLike.I : ℝ) = 0 := single_zero a b
  have e : (-(1 / 2) : ℂ) • ∑ a, ∑ b, D j (single a b 1) (D j (single b a 1) ⟨ψ, s⟩) = μ • ⟨ψ, s⟩ := Subtype.ext (funext fun g => by
    have := congrFun e g
    simp only [laplacian, o, lie_zero, Pi.zero_apply, sub_zero, Fin.sum_univ_two] at this ⊢
    exact this)
  have e0 : single 0 0 (1 : ℝ) = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 2 : ℝ) • !![1, 0; 0, -1] := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num
  have e1 : single 1 1 (1 : ℝ) = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (-1 / 2 : ℝ) • !![1, 0; 0, -1] := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num
  have e2 : single 0 1 (1 : ℝ) = (1 / 2 : ℝ) • !![(0 : ℝ), 1; 1, 0] + (1 / 2 : ℝ) • !![0, 1; -1, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num
  have e3 : single 1 0 (1 : ℝ) = (1 / 2 : ℝ) • !![(0 : ℝ), 1; 1, 0] + (-1 / 2 : ℝ) • !![0, 1; -1, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num
  have br : !![(1 : ℝ), 0; 0, -1] * !![0, 1; 1, 0] - !![0, 1; 1, 0] * !![1, 0; 0, -1] = (2 : ℝ) • !![0, 1; -1, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [mul_apply, Fin.sum_univ_two]
  have c := D_bracket j !![1, 0; 0, -1] !![0, 1; 1, 0] ⟨ψ, s⟩
  rw [br, D_real, w] at c
  simp only [Fin.sum_univ_two, e0, e1, e2, e3, D_add, D_real, map_add, map_smul, z, w, map_zero] at e
  refine congrArg Subtype.val (?_ : D j _ (D j _ ⟨ψ, s⟩ - I • D j _ ⟨ψ, s⟩) + I • D j _ (D j _ ⟨ψ, s⟩ - I • D j _ ⟨ψ, s⟩) = (_ : ℂ) • ⟨ψ, s⟩)
  simp only [map_sub, map_smul]
  push_cast at c e
  have k : (I ^ 2 + 1) • (D j !![0, 1; 1, 0] (D j !![0, 1; 1, 0] ⟨ψ, s⟩) + (2 * m - m ^ 2 : ℂ) • ⟨ψ, s⟩) = 0 := by rw [I_sq, neg_add_cancel, zero_smul]
  linear_combination (norm := module) (-4 : ℂ) • e - I • c - k

variable {V : Submodule ℂ (H → ℂ)} {R : LocalHarmonicAnalysis.UnitaryContinuousRep (GL (Fin 2) ℝ)} {i : (H → ℂ) →ₗ[ℂ] R.E} (U : Unitarised j V R i)
  (hV : ∀ ψ ∈ V, SmoothAt j ψ ∧ (∀ X, lie j X ψ ∈ V) ∧ (∀ κ ∈ UnitaryMatrices 2 ℝ, rt (j κ) ψ ∈ V) ∧ laplacian j ψ = μ • ψ)
include hV

theorem low_mem (a : ψ ∈ V) : low j ψ ∈ V := V.sub_mem ((hV ψ a).2.1 _) (V.smul_mem _ ((hV ψ a).2.1 _))

include U

theorem norm_low (a : ψ ∈ V) (h : Weight j ψ m) (z : lie j 1 ψ = 0) : (‖i (low j ψ)‖ ^ 2 : ℝ) = (4 * μ + m ^ 2 - 2 * m) * (‖i ψ‖ ^ 2 : ℝ) := by
  have e := congrArg (fun x => ⟪i ψ, i x⟫_ℂ) (raise_low (hV ψ a).1 h z (hV ψ a).2.2.2)
  have p : ⟪i (low j ψ), i (low j ψ)⟫_ℂ = -⟪i ψ, i (lie j !![1, 0; 0, -1] (low j ψ))⟫_ℂ - I * ⟪i ψ, i (lie j !![0, 1; 1, 0] (low j ψ))⟫_ℂ := by
    conv_lhs => enter [2]; rw [low]
    rw [map_sub, map_smul, inner_sub_left, inner_smul_left, skew U a (low_mem hV a), skew U a (low_mem hV a), conj_I]
    ring
  simp only [map_add, map_smul, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, coe_algebraMap] at e p
  push_cast
  linear_combination p - e

theorem low_eq_zero (a : ψ ∈ V) (ne : ψ ≠ 0) (h : Weight j ψ m) (z : lie j 1 ψ = 0) : low j ψ = 0 ↔ μ = m / 2 * (1 - m / 2) := by
  have e := norm_low U hV a h z
  have p : ((‖i ψ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (pow_ne_zero _ (norm_ne_zero_iff.2 (mt (U.inj ψ a) ne)))
  refine ⟨fun o => ?_, fun o => U.inj _ (low_mem hV a) (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (ofReal_eq_zero.1 ?_)))⟩
  · rw [o, map_zero, norm_zero, zero_pow two_ne_zero, ofReal_zero, zero_eq_mul] at e
    linear_combination (1 / 4 : ℂ) * e.resolve_right p
  · rw [e, o]
    ring

theorem spectrum (zero : ∀ ψ ∈ V, ψ ≠ 0 → GeneralLinearForms.SatakeSystemBackground.IsSpecialOrthogonalInvariant j ψ → AtLeast (1 / 4) μ) (a : ψ ∈ V) (ne : ψ ≠ 0) (h : Weight j ψ m) (z : lie j 1 ψ = 0) :
    AtLeast (1 / 4) μ ∨ ∃ l : ℤ, 2 ≤ l ∧ l ≤ |m| ∧ Even (m - l) ∧ μ = l / 2 * (1 - l / 2) := by
  have k (N : ℕ) : ∀ ψ ∈ V, ψ ≠ 0 → Weight j ψ N → lie j 1 ψ = 0 → AtLeast (1 / 4) μ ∨ ∃ l : ℤ, 2 ≤ l ∧ l ≤ N ∧ Even (N - l) ∧ μ = l / 2 * (1 - l / 2) := by
    induction N using Nat.twoStepInduction with
    | zero =>
      refine fun ψ a ne h _ => .inl (zero ψ a ne fun o p d g => ?_)
      obtain ⟨θ, rfl⟩ := exists_rot p d
      exact (congrFun (h θ) g).trans (by simp)
    | one =>
      intro ψ a ne h z
      have e := norm_low U hV a h z
      have p : 0 < ‖i ψ‖ ^ 2 := pow_pos (norm_pos_iff.2 (mt (U.inj ψ a) ne)) _
      have q : 0 ≤ ‖i (low j ψ)‖ ^ 2 / ‖i ψ‖ ^ 2 := div_nonneg (sq_nonneg _) p.le
      have r : μ = ((‖i (low j ψ)‖ ^ 2 / ‖i ψ‖ ^ 2 + 1) / 4 : ℝ) := by
        rw [ofReal_div, ofReal_add, ofReal_div, e, mul_div_cancel_right₀ _ (ofReal_ne_zero.2 p.ne')]
        push_cast
        ring
      exact .inl ⟨by rw [r, ofReal_im], by rw [r, ofReal_re]; linarith⟩
    | more N ih _ =>
      intro ψ a ne h z
      by_cases o : low j ψ = 0
      · exact .inr ⟨_, by omega, le_rfl, by simp, (low_eq_zero U hV a ne h z).1 o⟩
      · have w := h.low (hV ψ a).1
        rw [show ((N + 2 : ℕ) : ℤ) - 2 = N by omega] at w
        exact (ih _ (low_mem hV a) o w (centre_low (hV ψ a).1 z)).imp_right fun ⟨l, p, q, ⟨r, s⟩, t⟩ => ⟨l, p, by omega, ⟨r + 1, by omega⟩, t⟩
  obtain ⟨N, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [Nat.abs_cast]
    exact k N ψ a ne h z
  · rw [abs_neg, Nat.abs_cast]
    have c := rightTranslation_lieDerivative j 1 (blockScalarDiagonal 1 (-1)) ψ
    rw [z, mul_one, Units.mul_inv] at c
    refine (k N _ ((hV ψ a).2.2.1 _ reflection_mem) (fun o => ne (funext fun g => ?_)) (neg_neg (N : ℤ) ▸ h.reflect) c.symm).imp_right
      fun ⟨l, p, q, ⟨r, s⟩, t⟩ => ⟨l, p, q, ⟨r - N, by omega⟩, t⟩
    exact (congrArg ψ (inv_mul_cancel_right g _).symm).trans (congrFun o (g * (j (blockScalarDiagonal 1 (-1)))⁻¹))

end MainClauses.ArithmeticGeometry.Congruence.Place
