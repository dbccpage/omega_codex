import Gln.Results.AllFields.ClassicalForms.Steps

set_option autoImplicit false

open Filter Matrix Complex
open scoped Classical Topology Matrix.Norms.Operator

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Casimir
open RamanujanSelberg (lie)

scoped instance addGroupC : IsTopologicalAddGroup ℂ := SeminormedAddCommGroup.toIsTopologicalAddGroup
scoped instance addC : ContinuousAdd ℂ := addGroupC.toContinuousAdd
scoped instance ringC : IsTopologicalRing ℂ := NonUnitalSeminormedRing.toIsTopologicalRing

section algebra
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {Φ : A → ℂ}
def IsSmoothFunction (Φ : A → ℂ) : Prop := ContDiffOn ℝ (⊤ : ℕ∞) Φ {x | IsUnit x}
def D (X : A) (Φ : A → ℂ) (x : A) : ℂ := fderiv ℝ Φ x (x * X)
theorem IsSmoothFunction.at_unit (h : IsSmoothFunction Φ) {x : A} (u : IsUnit x) : ContDiffAt ℝ (⊤ : ℕ∞) Φ x := h.contDiffAt (Units.isOpen.mem_nhds u)
theorem IsSmoothFunction.dif (h : IsSmoothFunction Φ) {x : A} (u : IsUnit x) : DifferentiableAt ℝ Φ x := (h.at_unit u).differentiableAt (by simp)
theorem IsSmoothFunction.fd (h : IsSmoothFunction Φ) {x : A} (u : IsUnit x) : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ Φ) x := (h.at_unit u).fderiv_right (by simp)
theorem IsSmoothFunction.D (h : IsSmoothFunction Φ) (X : A) : IsSmoothFunction (D X Φ) := fun _ u =>
  ((h.fd u).clm_apply (contDiffAt_id.mul contDiffAt_const)).contDiffWithinAt
theorem IsSmoothFunction.second (h : IsSmoothFunction Φ) {x : A} (u : IsUnit x) (X Y : A) :
    Casimir.D X (Casimir.D Y Φ) x = fderiv ℝ (fderiv ℝ Φ) x (x * X) (x * Y) + fderiv ℝ Φ x (x * (X * Y)) := by
  have := (((h.fd u).differentiableAt (by simp)).hasFDerivAt.clm_apply ((hasFDerivAt_id x).mul_const' Y)).fderiv
  simp only [id] at this
  show fderiv ℝ (fun x => fderiv ℝ Φ x (x * Y)) x (x * X) = _
  rw [this]; simp [add_comm, mul_assoc]
end algebra

variable {𝕜 H A : Type} [RCLike 𝕜] [Group H] [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] {n : ℕ}

theorem lie_smul (j : GL (Fin n) 𝕜 →* H) (X : Matrix (Fin n) (Fin n) 𝕜) (c : ℂ) (φ : H → ℂ) : lie j X (c • φ) = c • lie j X φ :=
  funext fun _ => deriv_const_mul_field c
theorem lie_zero (j : GL (Fin n) 𝕜 →* H) (φ : H → ℂ) (g : H) : lie j 0 φ g = 0 := by simp [lie]
theorem laplacian_smul (j : GL (Fin n) 𝕜 →* H) (c : ℂ) (φ : H → ℂ) : laplacian j (c • φ) = c • laplacian j φ := by
  funext g
  simp only [laplacian, lie_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, ← Finset.mul_sum]
  ring
theorem lie_skew (j : GL (Fin n) ℂ →* H) {φ : H → ℂ} (h : ∀ κ ∈ AutomorphicRepresentation.UnitaryMatrices n ℂ, ∀ g, φ (g * j κ) = φ g) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : star X = -X) : lie j X φ = (0 : ℂ) • φ := by
  funext g
  have e : ∀ t : ℝ, φ (g * j (Matrix.isUnit_exp (((t : ℝ) : ℂ) • X)).unit) = φ g := fun t => h _ (by
    show NormedSpace.exp (((t : ℝ) : ℂ) • X) ∈ unitaryGroup _ _
    have s : star (((t : ℝ) : ℂ) • X) = -(((t : ℝ) : ℂ) • X) := by rw [star_smul, hX]; simp
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← Matrix.exp_conjTranspose, ← star_eq_conjTranspose, s, Matrix.exp_neg]
    exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp _))) g
  show deriv (fun t : ℝ => φ (g * j (Matrix.isUnit_exp (((t : ℝ) : ℂ) • X)).unit)) 0 = _
  simp [e]

structure Chart (j : GL (Fin n) 𝕜 →* H) (π : H →* Aˣ) (μ : Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] A) : Prop where
  val (h) : (π (j h)).val = 1 + μ (h.val - 1)
  mul (X Y) : μ (X * Y) = μ X * μ Y
structure Reads (π : H →* Aˣ) (φ : H → ℂ) (Φ : A → ℂ) : Prop where
  sm : IsSmoothFunction Φ
  eq (g) : φ g = Φ (π g).val

variable {j : GL (Fin n) 𝕜 →* H} {π : H →* Aˣ} {μ : Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] A} {φ : H → ℂ} {Φ : A → ℂ}
theorem curve (c : Chart j π μ) (r : Reads π φ Φ) (γ : ℝ → GL (Fin n) 𝕜) {X : Matrix (Fin n) (Fin n) 𝕜}
    (d : HasDerivAt (fun t => (γ t).val) X 0) (o : (γ 0).val = 1) (g : H) :
    HasDerivAt (fun t => φ (g * j (γ t))) (D (μ X) Φ (π g).val) 0 := by
  have a : HasDerivAt (fun t : ℝ => (π g).val * (1 + μ ((γ t).val - 1))) ((π g).val * μ X) 0 :=
    ((μ.hasFDerivAt.comp_hasDerivAt 0 (d.sub_const 1)).const_add 1).const_mul _
  have b := (r.sm.dif (π g).isUnit).hasFDerivAt.comp_hasDerivAt_of_eq 0 a (by simp [o])
  refine b.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [r.eq, map_mul, Units.val_mul, c.val, Function.comp]
theorem Reads.lie (c : Chart j π μ) (r : Reads π φ Φ) (X : Matrix (Fin n) (Fin n) 𝕜) : Reads π (lie j X φ) (D (μ X) Φ) := by
  refine ⟨r.sm.D _, fun g => (curve c r (fun t => (Matrix.isUnit_exp ((t : 𝕜) • X)).unit) ?_ (by simp) g).deriv⟩
  have e : ∀ t : ℝ, (t : 𝕜) • X = t • X := fun t => (RCLike.real_smul_eq_coe_smul t X).symm
  have d := hasDerivAt_exp_smul_const X (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at d
  simp only [IsUnit.unit_spec, e]
  exact d
theorem lie_of_curve (c : Chart j π μ) (r : Reads π φ Φ) (γ : ℝ → GL (Fin n) 𝕜) {X : Matrix (Fin n) (Fin n) 𝕜}
    (d : HasDerivAt (fun t => (γ t).val) X 0) (o : (γ 0).val = 1) {e : ℝ → ℂ} {a : ℂ} (de : HasDerivAt e a 0)
    (h : ∀ t g, φ (g * j (γ t)) = e t * φ g) : lie j X φ = a • φ := by
  funext g
  have b := curve c r γ d o g
  simp only [h] at b
  rw [(r.lie c X).eq]
  exact b.unique (de.mul_const _)

section
variable (c : Chart j π μ) (r : Reads π φ Φ) (X Y Z : Matrix (Fin n) (Fin n) 𝕜) (g : H)
include c r
theorem lie_add : lie j (X + Y) φ g = lie j X φ g + lie j Y φ g := by
  simp only [(r.lie c _).eq, D, map_add, mul_add]
theorem lie_sub : lie j (X - Y) φ g = lie j X φ g - lie j Y φ g := by
  simp only [(r.lie c _).eq, D, map_sub, mul_sub]
theorem lie_lie_add : lie j X (lie j (Y + Z) φ) g = lie j X (lie j Y φ) g + lie j X (lie j Z φ) g := by
  simp only [((r.lie c _).lie c X).eq, r.sm.second (π g).isUnit, map_add, mul_add]; ring
theorem lie_lie_sub : lie j X (lie j (Y - Z) φ) g = lie j X (lie j Y φ) g - lie j X (lie j Z φ) g := by
  simp only [((r.lie c _).lie c X).eq, r.sm.second (π g).isUnit, map_sub, mul_sub]; ring
theorem bracket : lie j X (lie j Y φ) g - lie j Y (lie j X φ) g = lie j (X * Y) φ g - lie j (Y * X) φ g := by
  rw [((r.lie c _).lie c X).eq, ((r.lie c _).lie c Y).eq, r.sm.second (π g).isUnit, r.sm.second (π g).isUnit,
    ((r.sm.at_unit (π g).isUnit).isSymmSndFDerivAt (by simp)).eq, (r.lie c _).eq, (r.lie c _).eq, c.mul, c.mul, D, D]
  ring
end

section two
variable {j : GL (Fin 2) 𝕜 →* H} {μ : Matrix (Fin 2) (Fin 2) 𝕜 →L[ℝ] A} (c : Chart j π μ) (r : Reads π φ Φ) {a : ℂ}
  (hZ : lie j (single 0 0 1 + single 1 1 1) φ = (0 : ℂ) • φ) (hW : lie j (single 0 1 1 - single 1 0 1) φ = a • φ) (g : H)
include c r hZ
theorem corner : lie j (single 1 1 1) φ g = -lie j (single 0 0 1) φ g := by
  have := lie_add c r (single 0 0 1) (single 1 1 1) g
  rw [hZ] at this
  simp only [Pi.smul_apply, smul_eq_mul] at this
  linear_combination -this
include hW
theorem real_sum : ∑ a, ∑ b, lie j (single a b 1) (lie j (single b a 1) φ) g = 2 * lie j (single 0 0 1) (lie j (single 0 0 1) φ) g +
    2 * lie j (single 0 1 1) (lie j (single 0 1 1) φ) g - 2 * a * lie j (single 0 1 1) φ g - 2 * lie j (single 0 0 1) φ g := by
  have h1 := lie_lie_add c r (single 0 0 1) (single 0 0 1) (single 1 1 1) g
  have h2 := lie_lie_add c r (single 1 1 1) (single 0 0 1) (single 1 1 1) g
  have h3 := bracket c r (single 0 0 1) (single 1 1 1) g
  have h4 := lie_lie_sub c r (single 0 1 1) (single 0 1 1) (single 1 0 1) g
  have h5 := bracket c r (single 1 0 1) (single 0 1 1) g
  have h6 := corner c r hZ g
  rw [hZ, lie_smul] at h1 h2
  rw [hW, lie_smul] at h4
  rw [single_mul_single_of_ne _ _ _ _ (by decide), single_mul_single_of_ne _ _ _ _ (by decide)] at h3
  rw [single_mul_single_same, single_mul_single_same, mul_one] at h5
  simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 h4
  simp only [Fin.sum_univ_two]
  linear_combination h1 - h2 + h3 + 2 * h4 + h5 + h6
theorem lower_eq : lie j !![1, 0; 0, -1] φ g - I * lie j !![0, 1; 1, 0] φ g =
    2 * lie j (single 0 0 1) φ g - 2 * I * lie j (single 0 1 1) φ g + I * a * φ g := by
  have e1 : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) 𝕜) = single 0 0 1 - single 1 1 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  have e2 : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) 𝕜) = single 0 1 1 + single 1 0 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  have h4 := lie_sub c r (single 0 1 1) (single 1 0 1) g
  rw [hW] at h4
  simp only [Pi.smul_apply, smul_eq_mul] at h4
  rw [e1, e2, lie_sub c r, lie_add c r, corner c r hZ]
  linear_combination -I * h4
end two

theorem laplacian_real {j : GL (Fin 2) ℝ →* H} {μ : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] A} (c : Chart j π μ) (r : Reads π φ Φ) {a : ℂ}
    (hZ : lie j (single 0 0 1 + single 1 1 1) φ = (0 : ℂ) • φ) (hW : lie j (single 0 1 1 - single 1 0 1) φ = a • φ) (g : H) :
    laplacian j φ g = -lie j (single 0 0 1) (lie j (single 0 0 1) φ) g - lie j (single 0 1 1) (lie j (single 0 1 1) φ) g +
      a * lie j (single 0 1 1) φ g + lie j (single 0 0 1) φ g := by
  have e : (RCLike.I : ℝ) = 0 := rfl
  simp only [laplacian, e, single_zero, lie_zero, sub_zero, real_sum c r hZ hW]
  ring
theorem laplacian_complex {j : GL (Fin 2) ℂ →* H} {μ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] A} (c : Chart j π μ) (r : Reads π φ Φ)
    (hZ : lie j (single 0 0 1 + single 1 1 1) φ = (0 : ℂ) • φ) (hK : ∀ κ ∈ AutomorphicRepresentation.UnitaryMatrices 2 ℂ, ∀ g, φ (g * j κ) = φ g) (g : H) :
    laplacian j φ g = -lie j (single 0 0 1) (lie j (single 0 0 1) φ) g - lie j (single 0 1 1) (lie j (single 0 1 1) φ) g -
      lie j (single 0 1 I) (lie j (single 0 1 I) φ) g + 2 * lie j (single 0 0 1) φ g := by
  have e : (RCLike.I : ℂ) = I := rfl
  have hW := lie_skew j hK (X := single 0 1 1 - single 1 0 1) (by ext a b; fin_cases a <;> fin_cases b <;> simp)
  have hV := lie_skew j hK (X := single 0 1 I + single 1 0 I) (by ext a b; fin_cases a <;> fin_cases b <;> simp)
  have h0 := lie_skew j hK (X := single 0 0 I) (by ext a b; fin_cases a <;> fin_cases b <;> simp)
  have h1 := lie_skew j hK (X := single 1 1 I) (by ext a b; fin_cases a <;> fin_cases b <;> simp)
  have h4 := lie_lie_add c r (single 0 1 I) (single 0 1 I) (single 1 0 I) g
  have h5 := bracket c r (single 1 0 I) (single 0 1 I) g
  have h6 := corner c r hZ g
  have h7 := real_sum c r hZ hW g
  have n : ∀ a : Fin 2, (single a a (-1) : Matrix (Fin 2) (Fin 2) ℂ) = 0 - single a a 1 := fun a => by rw [zero_sub, single_neg]
  rw [hV, lie_smul] at h4
  rw [single_mul_single_same, single_mul_single_same, I_mul_I, n, n, lie_sub c r, lie_sub c r] at h5
  simp only [Fin.sum_univ_two] at h7
  simp only [Pi.smul_apply, smul_eq_mul] at h4
  simp only [laplacian, e, Fin.sum_univ_two, h0, h1, lie_smul, Pi.smul_apply, smul_eq_mul]
  linear_combination -(1 / 2) * h7 - h4 + (1 / 2) * h5 - (1 / 2) * h6

end MainClauses.ArithmeticGeometry.Congruence.Casimir
