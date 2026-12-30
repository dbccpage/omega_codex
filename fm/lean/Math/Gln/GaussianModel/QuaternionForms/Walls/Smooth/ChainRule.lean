import Gln.GaussianModel.QuaternionForms.Walls.Smooth.Measures

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff

variable {X X' X'' κ : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X''] {H H₁ : Set (X → ℝ≥0∞)} {H' : Set (X' → ℝ≥0∞)}
  {H'' : Set (X'' → ℝ≥0∞)} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : X} {K U V : Set X} {f g φ ψ : X → ℝ} {u w : X → F} {h : X → ℝ≥0∞} {r : ℝ} {q : Form X} {c c' : Multiset (Form X)} {π : X' → X}

set_option linter.unusedSectionVars false
variable [MeasurableSpace X] [BorelSpace X] [T2Space X] [MeasurableSpace X'] [BorelSpace X'] [T2Space X']
variable [Boxed H]

namespace Elem
variable {I : (X → ℝ) → Multiset (Form X) → ℝ} (C : IsCurrent H I) (t : Tests H φ c)

theorem partialDeriv_unit_eq_deriv (Φ : ℝ → ℝ) (a : Unit) : pd a (fun y => Φ (y ())) = fun y => deriv Φ (y ()) := funext fun y => by
  simpa using! congrArg (· (Pi.single a 1)) ((ContinuousLinearEquiv.funUnique Unit ℝ ℝ).comp_right_fderiv (f := Φ) (x := y))

theorem partialDeriv_proj [Fintype κ] [DecidableEq κ] (a b : κ) : pd a (fun y => y b) = fun _ => if b = a then 1 else 0 := funext fun y => by
  simp [pd, (hasFDerivAt_apply (𝕜 := ℝ) b y).fderiv, Pi.single_apply]

theorem partialDeriv_mul_bool (a : Bool) : pd a (fun y => y true * y false) = fun y => y !a := funext fun y => by
  cases a <;> simp [pd, ((hasFDerivAt_apply (𝕜 := ℝ) true y).fun_mul (hasFDerivAt_apply false y)).fderiv]

include C

theorem current_zero (c) : I (fun _ => 0) c = 0 := (C.measure c).apply_zero

include t

theorem current_measure : IsMeasureOn (I · c) (tsupport φ) := (C.measure c).mono fun x i q m => t.smooth q m x i

theorem current_mul_const : I (fun x => φ x * r) c = r * I φ c := by
  simpa only [mul_comm _ r] using! (current_measure C t).apply_smul (r := r) t.1 le_rfl

theorem chain_linear [Fintype κ] (h : κ → X → ℝ) (w : κ → ℝ) (r : ℝ) (a : ∀ a, SmoothOn H (h a) (tsupport φ))
    (e : ∀ x ∈ tsupport φ, ∀ᶠ y in boxes H x, f y = ∑ a, w a * h a y + r) :
    (∀ g, SmoothOn H g (tsupport φ) → I φ (.mul f g ::ₘ c) = ∑ a, w a * I φ (.mul (h a) g ::ₘ c)) ∧
      I φ (.hess f ::ₘ c) = ∑ a, w a * I φ (.hess (h a) ::ₘ c) := by
  classical
  have d (a : κ) : pd a (fun y => ∑ a, w a * y a + r) = fun _ => w a := funext fun y => by
    simp [pd, (HasFDerivAt.fun_sum fun b _ => (hasFDerivAt_apply (𝕜 := ℝ) b y).const_mul (w b)).fderiv, Pi.single_apply]
  have k := C.chain (Φ := fun y => ∑ a, w a * y a + r) t a (by fun_prop) e
  simp only [d] at k
  refine ⟨fun g b => ?_, ?_⟩
  · exact (k.1 g b).trans (Finset.sum_congr rfl fun i _ => current_mul_const C (tests_cons_iff.2 ⟨fun x m => ⟨a i x m, b x m⟩, t⟩))
  · simp [k.2, pd, current_zero C, fun i => current_mul_const (r := w i) C ((tests_cons_iff (q := .hess _)).2 ⟨a i, t⟩)]

end Elem
open Elem

namespace IsCurrent
variable {I : (X → ℝ) → Multiset (Form X) → ℝ} (C : IsCurrent H I) (t : Tests H φ c) {k : X → ℝ}
include C t

theorem chain_on [Fintype κ] [DecidableEq κ] {h : κ → X → ℝ} {Φ : (κ → ℝ) → ℝ} {O} (a : ∀ a, SmoothOn H (h a) (tsupport φ)) (o : IsOpen O)
    (p : ContDiffOn ℝ ∞ Φ O) (e : ∀ x ∈ tsupport φ, ∀ᶠ y in boxes H x, (h · y) ∈ O ∧ f y = Φ (h · y)) :
    (∀ g, SmoothOn H g (tsupport φ) → I φ (.mul f g ::ₘ c) = ∑ a, I (fun x => φ x * pd a Φ (h · x)) (.mul (h a) g ::ₘ c)) ∧
      I φ (.hess f ::ₘ c) = ∑ a, I (fun x => φ x * pd a Φ (h · x)) (.hess (h a) ::ₘ c) +
        ∑ a, ∑ b, I (fun x => φ x * pd a (pd b Φ) (h · x)) (.mul (h a) (h b) ::ₘ c) := by
  obtain ⟨χ, b, l⟩ := exists_bump (H := H) (U := {y | (h · y) ∈ O ∧ SmoothAt H (fun y => (h · y)) y}) t.compact fun x i =>
    ((e x i).mono fun _ => And.left).and (isRegion_smoothAt x (smoothAt_pi.2 (a · x i)))
  obtain ⟨Ψ, d, g⟩ := exists_global p o (b.isTest.compact.image_of_continuousOn fun y i => (b.tsupport_subset i).2.continuousAt.continuousWithinAt)
    (image_subset_iff.2 fun y i => (b.tsupport_subset i).1)
  replace g (x : X) (i : x ∈ tsupport φ) : ∀ᶠ y in boxes H x, Ψ =ᶠ[𝓝 (h · y)] Φ :=
    (l x i).mono fun y l => g _ ⟨y, subset_tsupport _ (by simp [l]), rfl⟩
  have k := C.chain (f := f) t a d fun x i => ((e x i).and (g x i)).mono fun y e => e.1.2.trans e.2.eq_of_nhds.symm
  have s {Φ Ψ : (κ → ℝ) → ℝ} {y} (e : Ψ =ᶠ[𝓝 y] Φ) (a : κ) : pd a Ψ =ᶠ[𝓝 y] pd a Φ := (e.fderiv (𝕜 := ℝ)).fun_comp (· (Pi.single a 1))
  replace g x i := ((g x i).filter_mono nhds_le_boxes).self_of_nhds
  simpa only [fun a => mul_eq_mul fun x i => (s (g x i) a).eq_of_nhds, fun a b => mul_eq_mul fun x i => (s (s (g x i) b) a).eq_of_nhds] using k

theorem mul_congr (a : SmoothOn H g (tsupport φ)) (b : SmoothOn H k (tsupport φ)) (e : ∀ x ∈ tsupport φ, f =ᶠ[boxes H x] g) :
    I φ (.mul f k ::ₘ c) = I φ (.mul g k ::ₘ c) := by
  simpa using (chain_linear (f := f) C t ![g] 1 0 (by simpa) (by simpa using! e)).1 k b

theorem hess_congr (a : SmoothOn H g (tsupport φ)) (e : ∀ x ∈ tsupport φ, f =ᶠ[boxes H x] g) : I φ (.hess f ::ₘ c) = I φ (.hess g ::ₘ c) := by
  simpa using (chain_linear (f := f) C t ![g] 1 0 (by simpa) (by simpa using! e)).2

theorem mul_const (b : SmoothOn H k (tsupport φ)) : I φ (.mul (fun _ => r) k ::ₘ c) = 0 := by
  simpa using (chain_linear (f := fun _ => r) C t ![] 1 r (by simp) (by simp)).1 k b

theorem mul_add (a : SmoothOn H f (tsupport φ)) (b : SmoothOn H g (tsupport φ)) (d : SmoothOn H k (tsupport φ)) :
    I φ (.mul (f + g) k ::ₘ c) = I φ (.mul f k ::ₘ c) + I φ (.mul g k ::ₘ c) := by
  simpa using (chain_linear (f := f + g) C t ![f, g] 1 0 (by simp [a, b]) (by simp)).1 k d

theorem mul_sub (a : SmoothOn H f (tsupport φ)) (b : SmoothOn H g (tsupport φ)) (d : SmoothOn H k (tsupport φ)) :
    I φ (.mul (f - g) k ::ₘ c) = I φ (.mul f k ::ₘ c) - I φ (.mul g k ::ₘ c) := by
  simpa [sub_eq_add_neg] using (chain_linear (f := f + -g) C t ![f, g] ![1, -1] 0 (by simp [a, b]) (by simp)).1 k d

theorem mul_smul (a : SmoothOn H f (tsupport φ)) (d : SmoothOn H k (tsupport φ)) : I φ (.mul (r • f) k ::ₘ c) = r * I φ (.mul f k ::ₘ c) := by
  simpa using (chain_linear (f := r • f) C t ![f] ![r] 0 (by simpa) (by simp)).1 k d

theorem mul_sum {s : Finset κ} {f : κ → X → ℝ} (a : ∀ i ∈ s, SmoothOn H (f i) (tsupport φ)) (d : SmoothOn H k (tsupport φ)) :
    I φ (.mul (∑ i ∈ s, f i) k ::ₘ c) = ∑ i ∈ s, I φ (.mul (f i) k ::ₘ c) := by
  simpa only [← s.sum_coe_sort, one_mul] using
    (chain_linear (f := ∑ i : s, f i) C t (fun i : s => f i) (fun _ => 1) 0 (fun i => a i i.2) (by simp)).1 k d

theorem mul_mul (a : SmoothOn H f (tsupport φ)) (b : SmoothOn H g (tsupport φ)) (d : SmoothOn H k (tsupport φ)) :
    I φ (.mul (f * g) k ::ₘ c) = I (φ * f) (.mul g k ::ₘ c) + I (φ * g) (.mul f k ::ₘ c) := by
  simpa [partialDeriv_mul_bool, add_comm, Pi.mul_def] using
    (C.chain (h := (cond · f g)) (Φ := fun y => y true * y false) t (Bool.rec b a) (by fun_prop) fun _ _ => .rfl).1 k d

theorem mul_comp {Φ : ℝ → ℝ} {O} (a : SmoothOn H f (tsupport φ)) (d : SmoothOn H k (tsupport φ)) (o : IsOpen O) (p : ContDiffOn ℝ ∞ Φ O)
    (m : ∀ x ∈ tsupport φ, ∀ᶠ y in boxes H x, f y ∈ O) : I φ (.mul (Φ ∘ f) k ::ₘ c) = I (φ * deriv Φ ∘ f) (.mul f k ::ₘ c) := by
  simpa [partialDeriv_unit_eq_deriv] using! (C.chain_on (f := Φ ∘ f) (Φ := fun y => Φ (y ())) t (fun _ => a) (o.preimage (continuous_apply ()))
    (p.comp (by fun_prop) fun _ => id) (by simpa using m)).1 k d

theorem sq_sub (a : SmoothOn H f (tsupport φ)) (b : SmoothOn H g (tsupport φ)) :
    I φ (.sq (f - g) ::ₘ c) = I φ (.sq f ::ₘ c) - 2 * I φ (.mul f g ::ₘ c) + I φ (.sq g ::ₘ c) := by
  have d : SmoothOn H (f - g) (tsupport φ) := fun x i => (a x i).sub (b x i)
  have s {f g} (a : SmoothOn H f (tsupport φ)) (b : SmoothOn H g (tsupport φ)) := C.mul_comm (tests_cons_iff.2 ⟨fun x i => ⟨a x i, b x i⟩, t⟩)
  linarith [C.mul_sub t a b d, s a d, s b d, C.mul_sub t a b a, C.mul_sub t a b b, s a b]

theorem hess_add (a : SmoothOn H f (tsupport φ)) (b : SmoothOn H g (tsupport φ)) :
    I φ (.hess (f + g) ::ₘ c) = I φ (.hess f ::ₘ c) + I φ (.hess g ::ₘ c) := by
  simpa using (chain_linear (f := f + g) C t ![f, g] 1 0 (by simp [a, b]) (by simp)).2

theorem hess_smul (a : SmoothOn H f (tsupport φ)) : I φ (.hess (r • f) ::ₘ c) = r * I φ (.hess f ::ₘ c) := by
  simpa using (chain_linear (f := r • f) C t ![f] ![r] 0 (by simpa) (by simp)).2

theorem hess_sum {s : Finset κ} {f : κ → X → ℝ} (a : ∀ i ∈ s, SmoothOn H (f i) (tsupport φ)) :
    I φ (.hess (∑ i ∈ s, f i) ::ₘ c) = ∑ i ∈ s, I φ (.hess (f i) ::ₘ c) := by
  simpa only [← s.sum_coe_sort, one_mul] using
    (chain_linear (f := ∑ i : s, f i) C t (fun i : s => f i) (fun _ => 1) 0 (fun i => a i i.2) (by simp)).2

theorem hess_mul (a : SmoothOn H f (tsupport φ)) (b : SmoothOn H g (tsupport φ)) :
    I φ (.hess (f * g) ::ₘ c) = I (φ * f) (.hess g ::ₘ c) + I (φ * g) (.hess f ::ₘ c) + 2 * I φ (.mul f g ::ₘ c) := by
  rw [(C.chain (f := f * g) (h := (cond · f g)) (Φ := fun y => y true * y false) t (Bool.rec b a) (by fun_prop) fun _ _ => .rfl).2]
  simp [partialDeriv_mul_bool, partialDeriv_proj, current_zero C, add_comm, two_mul, Pi.mul_def, C.mul_comm (tests_cons_iff.2 ⟨fun x i => ⟨a x i, b x i⟩, t⟩)]

theorem hess_comp {Φ : ℝ → ℝ} {O} (a : SmoothOn H f (tsupport φ)) (o : IsOpen O) (p : ContDiffOn ℝ ∞ Φ O)
    (m : ∀ x ∈ tsupport φ, ∀ᶠ y in boxes H x, f y ∈ O) :
    I φ (.hess (Φ ∘ f) ::ₘ c) = I (φ * deriv Φ ∘ f) (.hess f ::ₘ c) + I (φ * deriv (deriv Φ) ∘ f) (.sq f ::ₘ c) := by
  simpa [partialDeriv_unit_eq_deriv] using! (C.chain_on (f := Φ ∘ f) (Φ := fun y => Φ (y ())) t (fun _ => a) (o.preimage (continuous_apply ()))
    (p.comp (by fun_prop) fun _ => id) (by simpa using m)).2

end IsCurrent

end QuaternionForms.Walls
