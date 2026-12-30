import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.CountableConjugates

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries Matrix Module
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

namespace Galois
open Torus

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] {σ : ℂ ≃+* ℂ} {A : Torus V ι} {Λ : Submodule ℤ V}
  {H H' : Matrix ι ι ℂ} {f g : (ι → ℂ) → ℂ}

variable {φ : (ι → ℂ) →L[ℂ] ℂ}

variable (A Λ H) in
def valued : Set ((ι → ℂ) → ℂ) := {f | f ∈ A.theta Λ H ∧ ∀ a, shift H (A.emb a) f 0 ∈ toC.fieldRange}

variable (A) in
def IsForm (φ : (ι → ℂ) →L[ℂ] ℂ) : Prop := ∃ (Λ : Submodule ℤ V) (_ : Λ.IsLattice ℚ) (H : _), A.Ample Λ H ∧ ∃ f ∈ valued A Λ H, f 0 = 0 ∧ HasFDerivAt f φ 0

theorem exists_points [Λ.IsLattice ℚ] (a : A.Ample Λ H) :
    ∃ (r : ℕ) (b : Basis (Fin r) ℂ (A.theta Λ H)) (x : Fin r → V), (∀ f i, b.repr f i = shift H (A.emb (x i)) f 0) ∧
      ∀ f ∈ A.theta Λ H, (∀ i, shift H (A.emb (x i)) f 0 ∈ toC.fieldRange) → ∀ y, shift H (A.emb y) f ∈ translates A := by
  have := finite_theta a.1 a.even
  obtain ⟨r, b, x, h⟩ := exists_dual_points (fun a => .proj 0 ∘ₗ shift H (A.emb a) ∘ₗ (A.theta Λ H).subtype) fun f h =>
    Subtype.ext (eq_of_values (A := A) (H := H) f.2.1 (differentiable_const 0) fun a => (h a).trans (by simp))
  exact ⟨r, b, x, h, fun f m v y => ⟨(H, f), ⟨Λ, ‹_›, r, x, a, m, v, fun g n z =>
    congrArg Subtype.val (b.forall_coord_eq_zero_iff.1 fun i => (h ⟨g, n⟩ i).trans (z i))⟩, 1, y, by simp⟩⟩

theorem shift_mem_translates [Λ.IsLattice ℚ] (a : A.Ample Λ H) (m : f ∈ valued A Λ H) : ∀ y, shift H (A.emb y) f ∈ translates A :=
  let ⟨_, _, _, _, h⟩ := exists_points a; h f m.1 fun _ => m.2 _

theorem IsForm.mem [DecidableEq ι] [A.Algebraic] (h : IsForm A φ) (i) : φ (Pi.single i 1) ∈ toC.fieldRange := by
  obtain ⟨Λ, _, H, a, f, m, -, d⟩ := h
  obtain ⟨F, j⟩ := exists_hasJet_of_values a.1 a.rational m.1 m.2
  exact ⟨_, d.fderiv ▸ j.origin.coeff_single i⟩

theorem isForm_proj (A : Torus V ι) [A.Algebraic] (i) : IsForm A (.proj i) := by
  classical
  obtain ⟨Λ, _⟩ := A.exists_isLattice
  obtain ⟨H, a⟩ := A.exists_ample Λ
  obtain ⟨F, m, z, d⟩ := a.exists_linear i
  obtain ⟨f, m, j⟩ := exists_hasJet m
  refine ⟨Λ, ‹_›, _, a.nsmul two_pos, f, ⟨m, fun a => ⟨_, j.value a⟩⟩, by simp [← j.origin.constantCoeff_eq, z],
    (m.1 0).hasFDerivAt.congr_fderiv (ContinuousLinearMap.coe_injective ((Pi.basisFun ℂ ι).ext fun k => ?_))⟩
  simp [← j.origin.coeff_single, d, Pi.single_apply]

variable [A.HasCM]

theorem le_span_valued [Λ.IsLattice ℚ] (a : A.Ample Λ H) : A.theta Λ H ≤ .span ℂ (valued A Λ H) := fun f m => by
  obtain ⟨r, b, x, e, h⟩ := exists_points a
  obtain ⟨c, rfl⟩ := b.mem_submodule_iff'.1 m
  refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b i).2, fun y => ?_⟩)
  have k := h _ (b i).2 (fun j => ⟨if i = j then 1 else 0, by rw [← e]; simp [Finsupp.single_apply]⟩) y
  simpa [constantCoeff_taylor (differentiable_shift (b i).2.1 _)] using ratio_mem k (fun _ => k) 0

theorem exists_valued [Λ.IsLattice ℚ] (a : A.Ample Λ H) : ∃ f ∈ valued A Λ H, f 0 = 1 := by
  obtain ⟨f, m, n⟩ : ∃ f ∈ valued A Λ H, f 0 ≠ 0 := by
    obtain ⟨f, m, n⟩ := exists_theta_ne a.1 a.even 0
    contrapose! n; exact (Submodule.span_le (p := LinearMap.ker (.proj 0 : ((ι → ℂ) → ℂ) →ₗ[ℂ] ℂ))).2 n (le_span_valued a m)
  exact ⟨(f 0)⁻¹ • f, ⟨Submodule.smul_mem _ _ m.1, fun a => by rw [map_smul]; exact mul_mem (inv_mem (by simpa using m.2 0)) (m.2 a)⟩, inv_mul_cancel₀ n⟩

theorem IsForm.pull {B : Torus W κ} {φ} (h : IsForm B φ) {M : Matrix κ ι ℂ} (u : V →ₗ[ℚ] W) (e : ∀ a, B.emb (u a) = M *ᵥ A.emb a) :
    IsForm A (φ ∘L M.mulVecLin.toContinuousLinearMap) := by
  obtain ⟨L, _, K, b, g, n, z, d⟩ := h
  obtain ⟨Λ, _⟩ := A.exists_isLattice
  have := isLattice_inf_comap Λ L u
  obtain ⟨H, a⟩ := A.exists_ample (Λ ⊓ L.comap (u.restrictScalars ℤ))
  obtain ⟨f, m, o⟩ := exists_valued a
  refine ⟨_, this, _, a.add_pull b e fun _ m => m.2, _, ⟨mul_mem_theta m.1 (linear_mem_theta (by exact fun a h => ⟨_, h.2, e a⟩) n.1), fun a => ?_⟩, by simp [z], ?_⟩
  · simp only [shift_mul, shift_linear, ← e, Pi.mul_apply, mulVec_zero]; exact mul_mem (m.2 a) (n.2 _)
  · rw [← mulVec_zero M] at d
    exact ((m.1.1 0).hasFDerivAt.mul (d.comp 0 M.mulVecLin.toContinuousLinearMap.hasFDerivAt)).congr_fderiv (by ext; simp [z, o])

theorem exists_isForm [DecidableEq ι] (A : Torus V ι) [A.HasCM] (i) : ∃ φ, IsForm A φ ∧ φ (Pi.single i 1) ≠ 0 := by
  obtain ⟨Λ, _⟩ := A.exists_isLattice
  obtain ⟨H, a⟩ := A.exists_ample Λ
  obtain ⟨f, m, z, d⟩ := a.exists_tangent (v := Pi.single i 1) (by simp)
  replace a := a.nsmul two_pos
  obtain ⟨g, n, o⟩ := exists_valued a
  contrapose! d
  suffices fderiv ℂ f 0 (Pi.single i 1) = f 0 * fderiv ℂ g 0 (Pi.single i 1) by simpa [z]
  replace m := le_span_valued a m; clear z
  have l : .span ℂ (valued A Λ (2 • H)) ≤ A.theta Λ (2 • H) := Submodule.span_le.2 fun _ m => m.1
  induction m using Submodule.span_induction with
  | zero => simp
  | add _ _ m n u v => simp [fderiv_add ((l m).1 0) ((l n).1 0), u, v, add_mul]
  | smul _ _ m u => simp [fderiv_const_smul ((l m).1 0), u, mul_assoc]
  | mem f m =>
    refine sub_eq_zero.1 (d _ ⟨Λ, ‹_›, _, a, f - f 0 • g, ⟨sub_mem m.1 (Submodule.smul_mem _ _ n.1), fun a => ?_⟩, by simp [o],
      (m.1.1 0).hasFDerivAt.sub ((n.1.1 0).hasFDerivAt.const_smul _)⟩)
    rw [map_sub, map_smul]; exact sub_mem (m.2 a) (mul_mem (by simpa using m.2 0) (n.2 a))

theorem algebraic_of_forms [DecidableEq ι] (h : ∀ i, ∃ φ, IsForm A φ ∧ ∃ q ≠ 0, φ (Pi.single i 1) = toC q) : A.Algebraic := by
  choose φ h q n e using h
  have k (i) : ∃ g ∈ translates A, coeff (.single i 1) (taylor g) = toC (q i) := by
    obtain ⟨Λ, _, H, a, f, m, -, d⟩ := h i
    exact ⟨f, by simpa using shift_mem_translates a m 0, by rw [(hasTaylor_taylor m.1.1).coeff_single, d.fderiv, e]⟩
  choose g k e using k
  refine ⟨fun Λ _ H a => (le_span_valued a).trans (Submodule.span_mono fun f m => ⟨m.1, ?_⟩)⟩
  choose c h using fun b => ratio_mem (shift_mem_translates a m b) k
  refine ⟨fun b d => c b d * ∏ i, q i ^ d i, fun b => MvPowerSeries.ext fun d => (map_mul toC _ _).trans ?_⟩
  simp [h, e, Finset.prod_eq_zero_iff, n, jet]

theorem algebraic_scale [DecidableEq ι] {Ω : ι → ℂˣ} (h : ∀ i, ∃ φ, IsForm A φ ∧ ∃ q ≠ 0, φ (Pi.single i 1) = Ω i * toC q) : (A.scale Ω).Algebraic :=
  algebraic_of_forms fun i => by
    obtain ⟨φ, h, q, n, e⟩ := h i
    refine ⟨_, h.pull (M := diagonal fun i => (Ω i : ℂ)⁻¹) .id fun a => by ext; simp [mulVec_diagonal], q, n, ?_⟩
    simpa [e, ← Pi.single_smul, -mulVec_single, diagonal_mulVec_single] using φ.map_smul (Ω i : ℂ)⁻¹ (Pi.single i 1)

end Galois

namespace Torus
open Galois

variable {V W ι κ M : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] [Field M] [NumberField M] {A : Torus V ι}

instance (A : Torus V ι) (B : Torus W κ) [A.Algebraic] [B.Algebraic] : (A.prod B).Algebraic := by
  classical
  refine algebraic_of_forms (Sum.rec (fun i => ⟨_, (isForm_proj A i).pull _ (Hom.fst A B).emb_map, 1, ?_⟩) fun i => ⟨_, (isForm_proj B i).pull _ (Hom.snd A B).emb_map, 1, ?_⟩) <;>
    simp

def Action.Pure (α : A.Action M) : Prop := ∀ i j, toC.comp (α.type i) ≠ NumberField.ComplexEmbedding.conjugate (toC.comp (α.type j))

theorem exists_scale (A : Torus V ι) [A.HasCM] : ∃ Ω, (A.scale Ω).Algebraic := by
  classical
  choose φ h n using exists_isForm A
  exact ⟨fun i => .mk0 _ (n i), algebraic_scale fun i => ⟨_, h i, 1, by simp⟩⟩

theorem exists_hom {B : Torus W κ} [A.Algebraic] [B.Algebraic] (u : V →ₗ[ℚ] W) (P : Matrix κ ι ℂ) (h : ∀ a, B.emb (u a) = P *ᵥ A.emb a) :
    ∃ φ : A.Hom B, φ.map = u ∧ φ.mat.map toC = P := by
  classical
  choose Q e using fun k => ((isForm_proj B k).pull u h).mem
  obtain rfl : (of Q).map toC = P := by ext; simp [e]
  exact ⟨⟨u, _, h⟩, rfl, rfl⟩

theorem Action.Pure.exists_row {α : A.Action M} (p : α.Pure) (i) (φ : V →ₗ[ℚ] ℂ) (h : ∀ x a, φ (α.act x a) = toC (α.type i x) * φ a) :
    ∃ c : ι → ℂ, ∀ a, φ a = c ⬝ᵥ A.emb a := by
  classical
  obtain ⟨ψ, e⟩ := exists_real_linear A φ
  have c := ψ.continuous_of_finiteDimensional
  have k (x z) : ψ (diagonal (fun j => toC (α.type j x)) *ᵥ z) = toC (α.type i x) * ψ z :=
    A.denseRange_emb.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by rw [e, ← h, ← e]; congr 1; ext; simp [mulVec_diagonal, α.emb_act]
  refine ⟨fun j => ψ (Pi.single j 1), fun a => ?_⟩
  conv_lhs => rw [← e, ← Finset.univ_sum_single (A.emb a), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨s, t, l⟩ : ∃ s t, ∀ z, ψ (Pi.single j z) = s * z + t * conj z :=
    ⟨(ψ (Pi.single j 1) - .I * ψ (Pi.single j .I)) / 2, (ψ (Pi.single j 1) + .I * ψ (Pi.single j .I)) / 2, fun z => by
      conv_lhs => rw [show z = z.re • 1 + z.im • Complex.I by simp, Pi.single_add, Pi.single_smul, Pi.single_smul]
      simp [Complex.ext_iff]; constructor <;> ring⟩
  suffices t = 0 by simp [l, this]
  refine by_contra fun n => p i j (RingHom.ext fun x => mul_left_cancel₀ (mul_ne_zero n Complex.I_ne_zero) ?_)
  have u := k x (Pi.single j 1); have v := k x (Pi.single j .I)
  simp only [diagonal_mulVec_single, l] at u v
  simp [-mul_eq_mul_left_iff] at u v ⊢; linear_combination (v - .I * u) / 2

theorem Action.exists_hom {B : Torus W κ} [A.Algebraic] [B.Algebraic] (α : A.Action M) (β : B.Action M) (p : α.Pure) (t : Set.range β.type ⊆ Set.range α.type)
    (u : V →ₗ[ℚ] W) (h : ∀ x a, u (α.act x a) = β.act x (u a)) : ∃ φ : A.Hom B, φ.map = u := by
  choose i e using fun k => t ⟨k, rfl⟩
  choose P k using fun k => p.exists_row (i k) (.proj k ∘ₗ B.emb ∘ₗ u) (by simp [h, β.emb_act, e])
  exact (Torus.exists_hom u (of P) fun a => funext (k · a)).imp fun _ => And.left

theorem Action.exists_period [A.HasCM] (α : A.Action M) (p : α.Pure) (h : ∀ a i, A.emb a i ∈ Set.range toC) :
    ∃ Ω : (M →+* Qbar) → ℂˣ, (A.scale (Ω ∘ α.type)).Algebraic := by
  classical
  choose φ f n using exists_isForm A
  let Ω (i) := Units.mk0 _ (n i)
  have := algebraic_scale (Ω := Ω) fun i => ⟨_, f i, 1, by simp [Ω]⟩
  let β : (A.scale Ω).Action M := ⟨α.act, α.type, by simp [α.emb_act, mul_left_comm]⟩
  have k (i j) (e : α.type j = α.type i) : (Ω i / Ω j : ℂ) ∈ toC.fieldRange := by
    let : Module M V := .compHom V α.act
    have : IsScalarTower ℚ M V := .rat
    have := A.finite
    have : Module.Finite M V := .of_restrictScalars_finite ℚ M V
    let b := finBasis M V
    obtain ⟨w, o : A.emb w i ≠ 0⟩ := A.denseRange_emb.exists_mem_open (isOpen_ne_fun (continuous_apply i) (continuous_const (y := 0))) ⟨1, one_ne_zero⟩
    choose ψ u using fun k => β.exists_hom β p subset_rfl (((b.coord k).smulRight w).restrictScalars ℚ) ((b.coord k).smulRight w).map_smul
    have v (z : ι → ℂ) : ∑ k, A.emb (b k) j * ((ψ k).mat.map toC *ᵥ z) i = Ω i / Ω j * A.emb w i * z j :=
      (A.scale Ω).denseRange_emb.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by
        have s (x : M) (a : V) (i) : A.emb (x • a) i = _ := α.emb_act x a i
        conv_rhs => rw [← b.sum_repr a]
        simp [← Hom.emb_map, u, s, e, Finset.mul_sum, -Basis.sum_repr]; congr! 1; field_simp
    rw [← mul_div_cancel_right₀ (_ / _) o, show _ * A.emb w i = ∑ k, A.emb (b k) j * toC ((ψ k).mat i j) by simpa using (v (Pi.single j 1)).symm]
    exact div_mem (sum_mem fun k _ => mul_mem (h ..) ⟨_, rfl⟩) (h ..)
  refine ⟨Function.extend α.type Ω 1, algebraic_scale fun i => ⟨_, f i, ?_⟩⟩
  have e : ∃ j, α.type j = α.type i := ⟨i, rfl⟩
  obtain ⟨q, k⟩ := k i _ e.choose_spec
  exact ⟨q, (map_ne_zero toC).1 (by simp [k]), by simp only [Function.comp, Function.extend, e, dite_true, k]; exact (mul_div_cancel₀ _ (Units.ne_zero _)).symm⟩

end Torus
end SteinbergForms.Abelian
