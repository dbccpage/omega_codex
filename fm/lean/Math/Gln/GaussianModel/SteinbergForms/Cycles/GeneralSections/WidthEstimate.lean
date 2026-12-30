import Gln.GaussianModel.SteinbergForms.Variety.Defs
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable

noncomputable section
namespace SteinbergForms.Cycle.Good
open Finset Filter Topology
open _root_.Complex (exp)
variable {G : DimGroup} {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem norm_sum_pow_le {s : Finset α} {c a : α → ℂ} {M} (m : ℕ) (h : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ k ∈ s, c k * exp (a k * z)‖ ≤ M) : ‖∑ k ∈ s, c k * a k ^ m‖ ≤ m.factorial * M := by
  have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (f := fun z => ∑ k ∈ s, c k * exp (a k * z)) (c := 0) m one_pos
    (Differentiable.diffContOnCl (by fun_prop)) (by simpa using h)
  rw [iteratedDeriv_fun_sum fun _ _ => by fun_prop] at this
  simpa [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul] using this

omit [DecidableEq α] in
theorem abs_sum_vol_le {s : Finset α} {c : α → ℝ} {w : α → Width} {M} (h : ∀ x y : ℂ, ‖x‖ = 1 → ‖y‖ = 1 → ‖∑ k ∈ s, c k * exp (w k 0 * x + w k 1 * y)‖ ≤ M) :
    |∑ k ∈ s, c k * G.vol (w k)| ≤ G.m.factorial * (G.m.factorial * M) := by
  have := norm_sum_pow_le (s := s) (c := fun k => c k * (w k 0 : ℂ) ^ G.m) (a := fun k => w k 1) (M := G.m.factorial * M) G.m fun y b => by
    simp only [mul_right_comm _ (_ ^ G.m)]
    exact norm_sum_pow_le _ fun x a => by simpa only [mul_assoc, ← Complex.exp_add, add_comm] using h x y a b
  rw [← Real.norm_eq_abs, ← Complex.norm_real]; simpa [DimGroup.vol, mul_pow, mul_assoc] using this

variable (G) in
def euler (w : α → Width) (ρ : α → ℕ) (e : Finset α) (x : Width) : ℝ := ∑ c ∈ e.powerset, (-1) ^ #c * (∏ a ∈ e \ c, (ρ a : ℝ)) * G.vol (x + c.sum w)

theorem euler_insert (w : α → Width) (ρ) {e b} (n : b ∉ e) (x) : euler G w ρ (insert b e) x = ρ b * euler G w ρ e x - euler G w ρ e (x + w b) := by
  rw [euler, sum_powerset_insert n, euler, euler, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; refine sum_congr rfl fun c m => ?_
  have k : b ∉ c := by grind
  rw [insert_sdiff_of_notMem _ k, prod_insert (by grind), card_insert_of_notMem k, sum_insert k, add_assoc, show insert b e \ insert b c = e \ c by grind]; ring

variable (G) in
theorem eventually_euler (v : ℝ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ {α : Type} [DecidableEq α] {w : α → Width} {ρ e} {x : Width}, (∀ a ∈ e, ρ a = 2) →
    (∀ a ∈ e, ∀ i, w a i ∈ Set.Icc 0 δ) → (∀ i, e.sum w i ≤ x i ∧ x i ≤ v) → |euler G w ρ e x - G.vol (x - e.sum w)| ≤ ε := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((eventually_le_nhds one_half_pos).and ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    (f := fun δ => G.m.factorial * (G.m.factorial * (Real.exp (2 * v) * (Real.exp (16 * δ * v) - 1))))).eventually_le_const p))] with δ (d : 0 < δ) ⟨half, small⟩ α _ w ρ e x two l b
  have := abs_sum_vol_le (G := G) (s := insertNone e.powerset) (c := Option.elim' (-1) fun c => (-1) ^ #c * ∏ a ∈ e \ c, (ρ a : ℝ))
    (w := Option.elim' (x - e.sum w) (x + ·.sum w)) (M := Real.exp (2 * v) * (Real.exp (16 * δ * v) - 1)) fun y z ny nz => by
    let u : Width →+ ℂ := .mk' (fun w => w 0 * y + w 1 * z) fun _ _ => by simp; ring
    have n {w : Width} (h : ∀ i, 0 ≤ w i) : ‖u w‖ ≤ w 0 + w 1 := (norm_add_le ..).trans (by simp [ny, nz, abs_of_nonneg (h _)])
    have s (i) : 0 ≤ e.sum w i := Finset.sum_apply i e w ▸ sum_nonneg fun a m => (l a m i).1
    trans ‖exp (u (x - e.sum w)) * (∏ a ∈ e, (1 + -(exp (u (w a)) - 1) ^ 2) - 1)‖
    · rw [prod_congr rfl (g := fun a => exp (u (w a)) * (-exp (u (w a)) + ρ a)) fun a m => by rw [two a m]; push_cast; ring, prod_mul_distrib, ← Complex.exp_sum,
        ← map_sum, mul_sub, ← mul_assoc, ← Complex.exp_add, ← map_add, sub_add_cancel, prod_add, mul_sum, sum_insertNone, sub_eq_neg_add _ (_ * 1)]
      refine (congrArg norm (congrArg₂ _ (by simp [u]) (sum_congr rfl fun c _ => ?_))).le
      change _ * exp (u (x + c.sum w)) = _; rw [map_add, map_sum, Complex.exp_add, Complex.exp_sum, prod_neg]; simp; ring
    rw [norm_mul]; refine mul_le_mul ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((n fun i => sub_nonneg.2 (b i).1).trans
      (by linarith [s 0, s 1, (b 0).2, (b 1).2])))) ((norm_prod_one_add_sub_one_le ..).trans ?_) (norm_nonneg _) (Real.exp_pos _).le
    gcongr; refine (sum_le_sum (g := fun a => 8 * δ * (w a 0 + w a 1)) fun a m => ?_).trans ?_
    · have k := n (l a m · |>.1); have := (l a m 0).2; have := (l a m 1).2
      rw [norm_neg, norm_pow]; grw [Complex.norm_exp_sub_one_le (by linarith)]; nlinarith [norm_nonneg (u (w a))]
    · rw [← mul_sum, sum_add_distrib, ← Finset.sum_apply, ← Finset.sum_apply]; nlinarith [b 0, b 1]
  simpa [euler, neg_add_eq_sub] using this.trans small

end SteinbergForms.Cycle.Good
