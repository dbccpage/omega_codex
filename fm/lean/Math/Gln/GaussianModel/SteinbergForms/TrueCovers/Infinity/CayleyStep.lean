import Gln.GaussianModel.SteinbergForms.TrueCovers.Infinity.ComplexFactors
import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Entire

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SteinbergForms.Actual.Infinity
open NumberField GaussianFoundations.Ideles Analysis.Standard Cayley Filter Topology
open MeasureTheory hiding integral
open Automorphic.Tate (psi)
open Statement (HasExponents)
open scoped Classical ContDiff Matrix.Norms.Operator

variable [Datum]

def bump (f : Frame) (N : ℕ) (a : F) (γ : Inf → ℂ) (x : AlgebraAdeles) : ℂ := test f N a 1 x * γ (comp arch (x - 1))

structure IsNarrow (K : Set Inf) (γ : Inf → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ γ
  compact : HasCompactSupport γ
  subset : tsupport γ ⊆ K

variable {σ : F →+* ℂ} {f : Frame} {N : ℕ} {a : F} {γ : Inf → ℂ} {K : Set Inf} {φ : AlgebraAdelesˣ → ℂ}

theorem bump_real (γ : Inf → ℝ) : bump f N a (γ ·) = test f N a γ := by ext x; simp only [bump, test, base]; split <;> simp [mul_comm]

theorem IsNarrow.isBruhat (h : IsNarrow K γ) (z : N ≠ 0) : IsBruhat (bump f N a γ) := by
  have b (l : ℂ →L[ℝ] ℝ) : IsBruhat (test f N a (l ∘ γ)) := isBruhat_test z
    ⟨((h.compact.comp_left l.map_zero).comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (l.contDiff.comp h.smooth)), fun _ => rfl⟩
  refine (congrArg Automorphic.Tate.Bruhat (funext fun y => ?_)).mp (Automorphic.Tate.Bruhat.add (b Complex.reCLM) (.const_mul (b Complex.imCLM) Complex.I))
  rw [← bump_real, ← bump_real]
  simp only [bump, mul_left_comm Complex.I, ← mul_add]
  exact congrArg _ (by apply Complex.ext <;> simp)

theorem isUsual_bump (l : ∀ v ∉ f.S, ‖algebraMap F (v.adicCompletion F) a‖ ≤ 1) : IsUsual f (bump f N a γ) where
  support h := (isUsual_test l).support (left_ne_zero_of_mul h)
  period x o := by rw [bump, (isUsual_test l).period x o, add_sub_right_comm, map_add, comp_emb _ (arch_adeleAt _), add_zero, bump]

variable (f N a K) in
def IsTame (φ : AlgebraAdelesˣ → ℂ) : Prop := ∀ γ, IsNarrow K γ → Integrable fun g : AlgebraAdelesˣ => bump f N a γ g * φ g

namespace Factor
variable (c : Factor σ)

def line : Mat ℂ →L[ℝ] Inf := ((comp arch).comp c.emb.toAddMonoidHom).toRealLinearMap (continuous_comp.comp c.continuous_emb)

theorem bump_add (x A) : bump f N a γ (x + c.emb A) = test f N a 1 x * γ (comp arch (x - 1) + c.line A) := by
  have : complexExtendByZero σ A.trace * withArch 0 (algebraMap F _ a) = 0 := Adele.ext (by simp) (by simp)
  simp only [bump, test, base, add_sub_right_comm x, add_mem_cancel_right (c.emb_mem N A), map_add, add_mul, c.reducedTrace_embedding, this, add_zero]; rfl

theorem cayleyAt_bump : cayleyAt c.emb (bump f N a γ) = bump f N a (cayleyAt c.line γ) := by
  ext x; simp only [cayleyAt, bump_add, cayley_const_mul]; rfl

theorem isNarrow (h : IsNarrow K γ) : IsNarrow K (cayleyAt c.line γ) :=
  ⟨contDiff_cayleyAt _ h.1, h.2.of_isClosed_subset (isClosed_tsupport _) (tsupport_cayleyAt _), (tsupport_cayleyAt _).trans h.3⟩

def Fits (K : Set Inf) : Prop := ∀ ⦃f N a γ⦄, IsNarrow K γ → c.IsBump (bump f N a γ)

theorem eventually_fits : ∀ᶠ K in (𝓝 0).smallSets, c.Fits K := by
  obtain ⟨p, cont, e⟩ := c.exists_mat
  obtain ⟨C, m, u, k⟩ := local_compact_nhds ((Units.isOpen (R := Mat ℂ)).mem_nhds isUnit_one)
  refine eventually_smallSets.2 ⟨_, cont.tendsto' 0 1 (by simpa using (e 1).symm) m, fun K l f N a γ h =>
    ⟨fun x => ?_, C, k, u, fun x z => e x ▸ l (h.3 (subset_tsupport _ (right_ne_zero_of_mul z)))⟩⟩
  simp only [bump_add]; exact contDiff_const.mul (h.1.comp (contDiff_const.add c.line.contDiff))

theorem transform_bump (k : c.Fits K) (z : N ≠ 0) (h : IsNarrow K γ) (ξ) :
    transform (bump f N a (cayleyAt c.line γ)) ξ = (-(2 * Real.pi * Complex.I)) ^ n * value σ (reducedNorm₂ ξ) * transform (bump f N a γ) ξ := by
  have i {γ} (h : IsNarrow K γ) : Integrable fun x => bump f N a γ x * psi (trd (x * ξ)) :=
    (h.isBruhat z).rapid.integrable_add.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (by simp)
  have := c.transform_cayleyAt (k h) (κ := 2 * Real.pi * Complex.I) (M := c.mat ξ) (fun x A => ?_) (i h) (c.cayleyAt_bump ▸ i (c.isNarrow h))
  · rwa [cayleyAt_bump, inc_complex, det_mat] at this
  rw [add_mul, map_add, Automorphic.Tate.coe_psi_add, reducedTrace_mul_comm (c.emb A), c.mul_emb, reducedTrace_embedding, additiveChar_singleAdele, Matrix.trace_mul_comm]; simp

include c in
theorem isTame (t : IsTame f N a K φ) : IsTame f N a K fun g => value σ (reducedNorm₂ g.1) * φ g := fun γ h => by
  obtain ⟨p, cont, e⟩ := c.exists_mat
  obtain ⟨C, l⟩ := h.2.exists_bound_of_continuousOn cont.matrix_det.continuousOn
  simp only [mul_left_comm (bump ..)]
  refine ((t γ h).norm.const_mul C).mono' (.mul (continuous_value.comp (by fun_prop)).aestronglyMeasurable (t γ h).1) (.of_forall fun g => ?_)
  by_cases z : bump f N a γ g = 0; simp [z]
  grw [norm_mul, ← c.det_mat, e, l _ (subset_tsupport _ (right_ne_zero_of_mul z))]

end Factor

variable {c : ∀ σ, Factor σ} {e : (F →+* ℂ) → Fin n → ℂ} (k : ∀ σ, (c σ).Fits K) (z : N ≠ 0) (h : IsNarrow K γ)
include k z h

theorem exists_derivative (T : Finset (F →+* ℂ)) : ∃ δ, IsNarrow K δ ∧
    (∃ κ ≠ 0, ∀ ξ, transform (bump f N a δ) ξ = κ * (∏ σ ∈ T, value σ (reducedNorm₂ ξ)) * transform (bump f N a γ) ξ) ∧
    ∀ φ (e : _ → Fin n → ℂ), IsTame f N a K φ → (∀ σ ∈ T, HasExponents (c σ).emb φ (e σ)) →
      ∫ g : AlgebraAdelesˣ in core f, bump f N a δ g * ((∏ σ ∈ T, value σ (reducedNorm₂ g.1)) * φ g) = (∏ σ ∈ T, ∏ i, ((n - 1) / 2 - e σ i)) * ∫ g : AlgebraAdelesˣ in core f, bump f N a γ g * φ g := by
  induction T using Finset.cons_induction generalizing γ with
  | empty => exact ⟨γ, h, ⟨1, by simp⟩, by simp⟩
  | cons σ T new ih =>
    obtain ⟨δ, d, ⟨κ, ne, p⟩, q⟩ := ih ((c σ).isNarrow h)
    refine ⟨δ, d, ⟨κ * (-(2 * Real.pi * Complex.I)) ^ n, by simp [ne], fun ξ => ?_⟩, fun φ e t x => ?_⟩
    · rw [p, (c σ).transform_bump (k σ) z h, Finset.prod_cons]; ring
    replace q := q _ e ((c σ).isTame t) fun τ m => Factor.twist_value (x τ (by simp [m])) (ne_of_mem_of_not_mem m new).symm
    have := (c σ).integral_cayleyAt (isOpen_core f).measurableSet (c σ).unit_mem (k σ h) (x σ (by simp)) (t γ h).integrableOn
    simp only [Factor.cayleyAt_bump, inc_complex, Factor.det_mat] at this
    simp only [Finset.prod_cons, mul_comm (value σ _) (Finset.prod ..), mul_assoc]
    rw [q, this ((c σ).isTame t _ ((c σ).isNarrow h)).integrableOn, mul_left_comm]

theorem exists_step (cont : Continuous φ) (b : ∃ C, ∀ g, ‖φ g‖ ≤ C) (x : ∀ σ, HasExponents (c σ).emb φ (e σ))
    (near : ∀ g ∈ core f, g.1 - 1 ∈ lattice f N → size g = height g) : ∃ δ, IsNarrow K δ ∧
      (∃ κ ≠ (0 : ℂ), ∀ ξ, transform (bump f N a δ) ξ = κ * height ξ * transform (bump f N a γ) ξ) ∧ ∀ s : ℂ, n + 1 < s.re →
        ∫ g in core f, term (bump f N a δ) φ (s + 1) g = (∏ σ, ∏ i, -(s + e σ i)) * ∫ g in core f, term (bump f N a γ) φ s g := by
  obtain ⟨δ, d, p, q⟩ := exists_derivative (f := f) (a := a) k z h .univ
  simp only [prod_value] at p q
  refine ⟨δ, d, p, fun s l => .trans (setIntegral_congr_fun (isOpen_core f).measurableSet fun g o => ?_)
    ((q _ _ (fun γ h => Converges.integrable ⟨(h.isBruhat z).rapid, cont, b⟩ l) fun σ _ => Factor.twist_size (x σ) (s + m / 2)).trans (congrArg (· * _) ?_))⟩
  · by_cases z : bump f N a δ g = 0; simp [term, z]
    simp only [term, ← near g o (mem_of_test (left_ne_zero_of_mul z))]
    rw [add_right_comm, Complex.cpow_add _ _ (mod_cast (size_pos g).ne'), Complex.cpow_one]; ring
  · congr! 2; simp; ring

end SteinbergForms.Actual.Infinity
