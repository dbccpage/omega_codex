import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.Mixture
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane.Limit
open Filter Topology Mixture
open scoped NNReal
variable {X Y : Type*} {P : Mixture X} {f g : X → ℝ}

theorem eval_le_eval (h : ∀ x ∈ P.support, f x ≤ g x) : P.eval f ≤ P.eval g := by simp only [eval_eq]; gcongr with x m; exact h x m

theorem abs_eval_le (h : ∀ x, |f x| ≤ g x) : |P.eval f| ≤ P.eval g :=
  abs_le.2 ⟨P.eval_fun_neg g ▸ P.eval_mono fun x => (abs_le.1 (h x)).1, P.eval_mono fun x => (abs_le.1 (h x)).2⟩

theorem exists_eval_const_le (P : Mixture X) {δ : ℝ} (h : 0 < δ) : ∃ η > 0, P.eval (fun _ => η) ≤ δ :=
  (exists_pos_mul_lt h (P.eval fun _ => 1)).imp fun _ k => ⟨k.1, by simpa [← eval_mul_const] using k.2.le⟩

def bind (P : Mixture X) (Q : X → Mixture Y) : Mixture Y := ∑ x ∈ P.support, P x • Q x

@[simp] theorem eval_bind (Q : X → Mixture Y) (f) : (bind P Q).eval f = P.eval fun x => (Q x).eval f := by simp [bind, P.eval_eq]

theorem mem_bind {Q : X → Mixture Y} {y} (h : y ∈ (bind P Q).support) : ∃ x ∈ P.support, y ∈ (Q x).support :=
  (Finsupp.mem_support_finsetSum _ h).imp fun _ k => ⟨k.1, Finsupp.support_smul k.2⟩

theorem mem_map {u : X → Y} {y} (h : y ∈ (Mixture.map u P).support) : ∃ x ∈ P.support, u x = y := by
  classical exact Finset.mem_image.1 (Finsupp.mapDomain_support h)

variable (μ : ℕ → Mixture X)

abbrev Means (f : X → ℝ) (a : ℝ) : Prop := Tendsto (fun n => (μ n).eval f) atTop (𝓝 a)

section
variable {μ} {a b : ℝ}

theorem means_add (h : Means μ f a) (k : Means μ g b) : Means μ (fun x => f x + g x) (a + b) := by simpa only [Means, eval_fun_add] using h.add k
theorem means_sub (h : Means μ f a) (k : Means μ g b) : Means μ (fun x => f x - g x) (a - b) := by simpa only [Means, eval_fun_sub] using h.sub k
theorem means_mul (c : ℝ) (h : Means μ f a) : Means μ (fun x => c * f x) (c * a) := by simpa only [Means, eval_const_mul] using h.const_mul c

theorem means_sum (s : Finset Y) {f : Y → X → ℝ} {a : Y → ℝ} (h : ∀ i, Means μ (f i) (a i)) : Means μ (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) := by
  simpa only [Means, eval_fun_sum] using tendsto_finsetSum s fun i _ => h i

theorem means_congr (h : Means μ f a) (e : ∀ x, f x = g x) (k : a = b) : Means μ g b := funext e ▸ k ▸ h

theorem means_eval (P : Mixture Y) {f : Y → X → ℝ} (h : ∀ i ∈ P.support, Means μ (f i) 0) : Means μ (fun x => P.eval (f · x)) 0 := by
  simpa [Means, P.eval_eq, eval_fun_sum] using tendsto_finsetSum P.support fun i m => means_mul (P i) (h i m)

theorem eventually_eval_lt {s : X → ℝ} (bdd : ∃ K, ∀ n, (μ n).eval s ≤ K) (lt : a < b)
    (h : ∀ t > 0, ∃ g, Means μ g a ∧ ∀ n, ∀ x ∈ (μ n).support, f x ≤ g x + t * s x) : ∀ᶠ n in atTop, (μ n).eval f < b := by
  obtain ⟨K, k⟩ := bdd
  obtain ⟨t, p, q⟩ := exists_pos_mul_lt (sub_pos.2 lt) K
  obtain ⟨g, m, l⟩ := h t p
  filter_upwards [m.eventually_lt_const (lt_sub_comm.1 q)] with n r
  grw [eval_le_eval (l n), eval_fun_add, eval_const_mul, k n]; linarith

theorem means_squeeze (h : Means μ g a) (e : a = 0) (k : ∀ n, ∀ x ∈ (μ n).support, 0 ≤ f x ∧ f x ≤ g x) : Means μ f 0 :=
  squeeze_zero (fun n => by simpa using eval_le_eval fun x m => (k n x m).1) (fun n => eval_le_eval fun x m => (k n x m).2) (e ▸ h)

end

def null : Submodule ℝ (X → ℝ) where
  carrier := {f | Means μ (f · ^ 2) 0}
  zero_mem' := by simp [Means]
  add_mem' {f g} h k := means_squeeze (means_mul 2 (means_add h k)) (by simp) fun _ x _ => ⟨sq_nonneg _, add_sq_le⟩
  smul_mem' c f h := means_congr (means_mul (c ^ 2) h) (by simp [mul_pow]) (by simp)

def bounded (k : ℕ) : Submodule ℝ (X → ℝ) where
  carrier := {f | k ≠ 0 → ∃ K, ∀ n, (μ n).eval (|f ·| ^ k) ≤ K}
  zero_mem' n := ⟨0, by simp [n]⟩
  add_mem' {f g} p q z := let ⟨A, a⟩ := p z; let ⟨B, b⟩ := q z; ⟨2 ^ (k - 1) * (A + B), fun n => by
    grw [← a n, ← b n, ← eval_fun_add, ← eval_const_mul]
    exact (μ n).eval_mono fun x => by grw [Pi.add_apply, abs_add_le, add_pow_le (abs_nonneg _) (abs_nonneg _)]⟩
  smul_mem' c f p z := let ⟨A, a⟩ := p z; ⟨|c| ^ k * A, fun n => by grw [← a n, ← eval_const_mul]; simp [mul_pow]⟩

variable {μ}

theorem bounded_of_null (h : f ∈ null μ) : f ∈ bounded μ 2 := fun _ =>
  (Tendsto.bddAbove_range h).imp fun _ k n => by simpa using k ⟨n, rfl⟩

theorem means_null_mul (h : f ∈ null μ) (k : g ∈ bounded μ 2) : Means μ (fun x => f x * g x) 0 := by
  obtain ⟨K, k⟩ := k two_ne_zero
  refine squeeze_zero_norm (fun n => Real.abs_le_sqrt ?_) (by simpa only [zero_mul, Real.sqrt_zero] using (Tendsto.mul_const K h).sqrt :
    Tendsto (fun n => √((μ n).eval (f · ^ 2) * K)) _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (k n) ((μ n).eval_nonneg fun _ => sq_nonneg _))
  simp only [eval_eq, sq_abs]
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity) (fun _ _ => by positivity) fun _ _ => le_of_eq (by ring)

end GaussianFoundations.Points.Construction.Plane.Limit
