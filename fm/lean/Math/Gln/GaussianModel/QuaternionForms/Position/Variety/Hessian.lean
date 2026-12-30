import Gln.GaussianModel.QuaternionForms.Position.Gradient.Cone
import Gln.GaussianModel.QuaternionForms.Threefold.Results

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Walls
open scoped ENNReal ContDiff Quaternion

section
variable {X : Type} [TopologicalSpace X] {H : Set (X → ℝ≥0∞)} {l m : X → ℝ} {x : X}

theorem partialDeriv_mul_separated {f g : ℝ → ℝ} (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) :
    pd (0 : Fin 2) (fun v => f (v 0) * g (v 1)) = (fun v => deriv f (v 0) * g (v 1)) ∧
      pd (1 : Fin 2) (fun v => f (v 0) * g (v 1)) = fun v => f (v 0) * deriv g (v 1) := by
  have d (v : Fin 2 → ℝ) := (((smooth_hasDerivAt a _).comp_hasFDerivAt v (hasFDerivAt_apply (𝕜 := ℝ) 0 v)).fun_mul
    ((smooth_hasDerivAt b _).comp_hasFDerivAt v (hasFDerivAt_apply (𝕜 := ℝ) 1 v))).fderiv
  simp only [comp] at d
  constructor <;> ext <;> simp only [pd, d] <;> simp [mul_comm]

theorem posAt_hess (a : AffineAt H (fun x => Real.exp (l x)) x) (b : AffineAt H (fun x => Real.exp (m x)) x) (t : Tendsto m (boxes H x) (𝓝 (m x))) :
    (Form.hess fun x => Real.exp (2 * l x - m x)).PosAt H x := by
  obtain ⟨χ, c, s, e⟩ := exists_cutoff_eq (contDiff_const (c := 1)) (Ioi_mem_nhds (Real.exp_pos (m x)))
  obtain ⟨g, k, e⟩ : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 (Real.exp (m x))] (· ^ (-1 : ℤ)) := by
    refine ⟨fun x => χ x / x, contDiff_iff_contDiffAt.2 fun x => ?_, e.mono (by simp +contextual)⟩
    by_cases n : x ∈ tsupport χ
    · exact c.smooth.contDiffAt.div contDiffAt_id (ne_of_gt (s n))
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq.1 n).mono (by simp +contextual))
  have f : ContDiff ℝ ∞ fun x : ℝ => x ^ 2 := by fun_prop
  refine ⟨2, ![fun x => Real.exp (l x), fun x => Real.exp (m x)], fun v => v 0 ^ 2 * g (v 1), by fun_prop, Fin.forall_fin_two.2 ⟨a, b⟩, ?_⟩
  filter_upwards [t.rexp.eventually e, t.rexp.eventually e.deriv, t.rexp.eventually e.deriv.deriv] with y u v w
  refine ⟨by simp [u, Real.exp_sub, two_mul, Real.exp_add, sq, div_eq_mul_inv], ?_⟩
  convert (Matrix.posSemidef_vecMulVec_self_star ![1, -(Real.exp (l y) / Real.exp (m y))]).smul (a := 2 / Real.exp (m y)) (by positivity)
  have two : deriv (fun x : ℝ => x ^ 2) = (2 * ·) := by ext; simp
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.of_apply, partialDeriv_mul_separated f k, partialDeriv_mul_separated (smooth_deriv f) k, partialDeriv_mul_separated f (smooth_deriv k), Matrix.cons_val_zero, Matrix.cons_val_one, u, v, w]
  simp only [two, deriv_zpow', deriv_const_mul_field']
  simp [Matrix.vecMulVec_apply]
  and_intros <;> field_simp

variable [MeasurableSpace X] [BorelSpace X] [T2Space X] [Boxed H] [SigmaCompactSpace X] {φ : X → ℝ} {I : (X → ℝ) → Multiset (Form X) → ℝ}

theorem hess_log (C : IsCurrent H I) (t : IsTest φ) (a : ∀ x ∈ tsupport φ, AffineAt H (fun x => Real.exp (l x)) x) :
    I φ (.hess l ::ₘ 0) = -I φ (.sq l ::ₘ 0) := by
  have u := (tests_zero_iff_isTest (H := H).2 t).mul_smoothOn fun x m => (smoothAt_log (a x m)).neg.exp
  have := (C.hess_comp u (fun x m => smoothAt_log (a x (tsupport_mul_subset_left m))) isOpen_univ Real.contDiff_exp.contDiffOn (by simp)).symm.trans
    (C.hess_affine u fun x m => a x (tsupport_mul_subset_left m))
  simpa [Pi.mul_def, Real.exp_neg, eq_neg_iff_add_eq_zero] using this

theorem hess_ratio (C : IsCurrent H I) (t : IsTest φ) (a : ∀ x ∈ tsupport φ, AffineAt H (fun x => Real.exp (l x)) x)
    (b : ∀ x ∈ tsupport φ, AffineAt H (fun x => Real.exp (m x)) x) :
    I φ (.hess (fun x => Real.exp (2 * l x - m x)) ::ₘ 0) = 2 * I (φ * fun x => Real.exp (2 * l x - m x)) (.sq (l - m) ::ₘ 0) := by
  have s : SmoothOn H (fun x => 2 * l x - m x) (tsupport φ) := fun x k => (smoothAt_const.mul (smoothAt_log (a x k))).sub (smoothAt_log (b x k))
  refine (C.hess_comp (tests_zero_iff_isTest.2 t) s isOpen_univ Real.contDiff_exp.contDiffOn (by simp)).trans ?_
  simp only [Real.deriv_exp, comp_def]
  have t := t.mul_smoothOn fun x k => (s x k).exp
  have sub : tsupport (φ * fun x => Real.exp (2 * l x - m x)) ⊆ tsupport φ := tsupport_mul_subset_left
  generalize (φ * fun x => Real.exp (2 * l x - m x)) = ψ at t sub
  have u := tests_zero_iff_isTest (H := H).2 t
  have p : SmoothOn H l (tsupport ψ) := fun x k => smoothAt_log (a x (sub k))
  have q : SmoothOn H m (tsupport ψ) := fun x k => smoothAt_log (b x (sub k))
  have r : SmoothOn H (l - m) (tsupport ψ) := fun x k => (p x k).sub (q x k)
  have w : SmoothOn H (l + (l - m)) (tsupport ψ) := fun x k => (p x k).add (r x k)
  have comm {f g} (p : SmoothOn H f (tsupport ψ)) (q : SmoothOn H g (tsupport ψ)) := C.mul_comm (f := f) (g := g) (tests_cons_iff.2 ⟨fun x k => ⟨p x k, q x k⟩, u⟩)
  rw [show (fun x => 2 * l x - m x) = l + (l - m) by ext; simp; ring]
  have := C.hess_add u r q
  rw [sub_add_cancel] at this
  linarith [C.hess_add u p r, hess_log C t fun x k => a x (sub k), hess_log C t fun x k => b x (sub k), C.mul_add u p r w, comm p w, comm r w, C.mul_add u p r p,
    C.mul_add u p r r, comm p r, C.mul_sub u p q p, comm p q, C.sq_sub u p q]

end

variable {B R ι : Type} [NRing B] [NRing R] [Fintype ι] {Z : Variety B R ι} {y : Pt B} [y.IsAnchored] {l m φ f h : Z.space y → ℝ} {U : Set (Z.space y)}

theorem weighted_green (o : IsRegion (Z.coords y) U) (a : ∀ x ∈ U, AffineAt (Z.coords y) (fun x => Real.exp (l x)) x)
    (b : ∀ x ∈ U, AffineAt (Z.coords y) (fun x => Real.exp (m x)) x) (t : ∀ x ∈ U, Tendsto m (boxes (Z.coords y) x) (𝓝 (m x)))
    (c : Carries (Z.coords y) φ f) (s : tsupport φ ⊆ U) (k : ∀ x ∈ tsupport φ, AffineAt (Z.coords y) h x) :
    Z.Ω y {.sq (l - m)} (φ * fun x => Real.exp (2 * l x - m x)) f h = 0 := by
  have p : IsCut (Z.coords y) {.hess fun x => Real.exp (2 * l x - m x)} U := fun q e x n => Multiset.mem_singleton.1 e ▸ posAt_hess (a x n) (b x n) (t x n)
  have g := Z.isCurve_cut o p (fun q e x n => by have := (p q e x n).smoothAt; rwa [Multiset.mem_singleton.1 e] at this ⊢) c s fun x n => (k x n).smoothAt
  rw [Cut.Δ_affine _ ⟨c.isTest_right, c.tsupport_subset.trans s⟩ fun x n => k x (c.tsupport_subset n), Z.cut_Ω] at g
  have sub : tsupport ((tsupport φ).indicator (1 : Z.space y → ℝ)) ⊆ tsupport φ := closure_minimal support_indicator_subset isClosed_closure
  have e : φ * (tsupport φ).indicator 1 = φ := by ext x; by_cases n : x ∈ tsupport φ <;> simp [n, image_eq_zero_of_notMem_tsupport]
  have key (q) := hess_ratio (Z.isCurrent_Ω (f := f) (g := h) q (tests_singleton_iff.2 ⟨fun x n => ⟨c.smooth x n, (k x n).smoothAt⟩, c.toIsTest⟩))
    (isTest_indicator (isClosed_tsupport φ).measurableSet le_rfl c.compact) (fun x n => a x (s (sub n))) fun x n => b x (s (sub n))
  simp only [← mul_assoc, e, Multiset.cons_zero, g] at key
  generalize Z.Ω y {.sq (l - m)} _ f h = q at key
  simpa [Quaternion.star_mul_self, -Quaternion.re_mul] using key (star q)

theorem exists_cut {H} [Boxed H] {c} (s : H ⊆ Z.coords y) (o : IsRegion H U) (p : IsCut (Z.coords y) c U) :
    ∃ Y : Cut H U, Y.Ω = Z.Ω y c ∧ (∀ φ f, Y.Δ φ f = Z.inter y φ (.hess f ::ₘ c)) ∧ (AreHessians (Z.coords y) c U → Y.IsCurve) := by
  have r : IsRegion (Z.coords y) U := (Pulls.of_subset s).isRegion o
  obtain ⟨Y, e, a, b⟩ := (Z.cut r p).exists_map (.of_subset s) isProperMap_id o le_rfl
  exact ⟨Y, by ext1; ext1; ext1; simp [a], by simp [b], fun h => e.isCurve (Z.isCurve_cut r p h)⟩

end QuaternionForms.Position
