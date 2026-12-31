import Gln.GaussianModel.RankTwo.Foundations.Weights.Basic

noncomputable section
namespace RankTwoForms.Weight
open Filter

variable {P : Type*} (w : Weight P) {f g : P → ℝ} {ε : ℝ}

theorem sq_le_mul {r : P → ℝ} (p : ∀ z, 0 ≤ f z) (q : ∀ z, 0 ≤ g z) (h : ∀ z, r z ^ 2 ≤ f z * g z) (a : Bdd f := by fun_prop) (b : Bdd g := by fun_prop) :
    w r ^ 2 ≤ w f * w g := by
  have c : Bdd r := .of_abs_le fun z => Real.abs_le_sqrt (h z)
  have := discrim_le_zero (a := w f) (b := -2 * w r) (c := w g) fun t => by
    have := w.mono fun z => two_mul_le_add_of_sq_le_mul (r := r z * t) (mul_nonneg (p z) (mul_self_nonneg t)) (q z) (by nlinarith [h z, mul_self_nonneg t])
    simp only [map_add, const_mul, mul_const] at this; linarith
  rw [discrim] at this; linarith

theorem cauchy_schwarz (f g : P → ℝ) (a : Bdd f := by fun_prop) (b : Bdd g := by fun_prop) :
    (w fun z => f z * g z) ^ 2 ≤ (w fun z => f z ^ 2) * w fun z => g z ^ 2 :=
  w.sq_le_mul (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) fun _ => (mul_pow ..).le

theorem sqrt_mul_le (p : ∀ z, 0 ≤ f z) (q : ∀ z, 0 ≤ g z) (a : Bdd f := by fun_prop) (b : Bdd g := by fun_prop) : (w fun z => √(f z * g z)) ≤ √(w f * w g) :=
  Real.le_sqrt_of_sq_le (w.sq_le_mul p q fun z => (Real.sq_sqrt (mul_nonneg (p z) (q z))).le)

theorem sq_le_mass_mul (f : P → ℝ) (b : Bdd f := by fun_prop) : w f ^ 2 ≤ w.mass * w fun z => f z ^ 2 := by simpa using w.cauchy_schwarz (fun _ => 1) f

protected theorem max_le (f g : P → ℝ) (a : Bdd f := by fun_prop) (b : Bdd g := by fun_prop) : max (w f) (w g) ≤ w fun z => max (f z) (g z) :=
  max_le (w.mono fun _ => le_max_left ..) (w.mono fun _ => le_max_right ..)

protected theorem le_min (f g : P → ℝ) (a : Bdd f := by fun_prop) (b : Bdd g := by fun_prop) : (w fun z => min (f z) (g z)) ≤ min (w f) (w g) :=
  le_min (w.mono fun _ => min_le_left ..) (w.mono fun _ => min_le_right ..)

def var (f : P → ℝ) : ℝ := w fun z => (f z - w f) ^ 2

theorem var_nonneg (f : P → ℝ) (b : Bdd f := by fun_prop) : 0 ≤ w.var f := w.nonneg fun _ => sq_nonneg _

theorem chebyshev (f : P → ℝ) (e : 0 < ε) (b : Bdd f := by fun_prop) : w.prob {z | ε ≤ |f z - w f|} ≤ w.var f / ε ^ 2 :=
  (le_div_iff₀ (by positivity)).2 (w.markov (fun _ => sq_nonneg _) fun _ h => (pow_le_pow_left₀ e.le h 2).trans_eq (sq_abs _))

variable [w.IsMean]

theorem var_eq (f : P → ℝ) : w.var f = (w fun z => f z ^ 2) - w f ^ 2 := by simp [var, sub_sq]; ring

theorem sq_le (f : P → ℝ) (b : Bdd f := by fun_prop) : w f ^ 2 ≤ w fun z => f z ^ 2 := by simpa using w.sq_le_mass_mul f

theorem sqrt_le (p : ∀ z, 0 ≤ f z) (b : Bdd f := by fun_prop) : (w fun z => √(f z)) ≤ √(w f) := by simpa using w.sqrt_mul_le p fun _ => zero_le_one

theorem abs_sub_le_sqrt_var (f : P → ℝ) (b : Bdd f := by fun_prop) : (w fun z => |f z - w f|) ≤ √(w.var f) :=
  Real.le_sqrt_of_sq_le (by simpa only [sq_abs, var] using w.sq_le fun z => |f z - w f|)

theorem mem_of_convex {α : Type*} [Finite α] {S : Set (α → ℝ)} (c : Convex ℝ S) (cl : IsClosed S) {f : α → P → ℝ} (h : ∀ᶠ z in w.ae, (f · z) ∈ S)
    (b : ∀ k, Bdd (f k) := by fun_prop) : (fun k => w (f k)) ∈ S := by
  classical
  have := Fintype.ofFinite α
  by_contra n
  obtain ⟨φ, u, lt, gt⟩ := geometric_hahn_banach_closed_point c cl n
  obtain ⟨a, e⟩ : ∃ a : α → ℝ, ∀ x, φ x = ∑ k, x k * a k := ⟨_, φ.1.pi_apply_eq_sum_univ⟩
  simp only [e] at lt gt
  exact gt.not_ge (by simpa using w.mono_ae (h.mono fun z m => (lt _ m).le))

variable {φ : ℝ → ℝ} {S : Set ℝ}

theorem jensen (c : ConvexOn ℝ S φ) (co : ContinuousOn φ S) (cl : IsClosed S) (h : ∀ z, f z ∈ S) (b : Bdd f := by fun_prop) : φ (w f) ≤ w fun z => φ (f z) := by
  have b' : Bdd fun z => φ (f z) := b.elim fun C b =>
    (((isCompact_Icc (a := -C) (b := C)).inter_left cl).exists_bound_of_continuousOn (co.mono fun _ => And.left)).imp fun _ k z => k _ ⟨h z, _root_.abs_le.1 (b z)⟩
  let e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  exact (w.mem_of_convex (f := ![f, fun z => φ (f z)]) (c.convex_epigraph.linear_preimage e.toLinearMap) ((cl.epigraph co).preimage e.continuous)
    (.of_forall fun z => ⟨h z, le_rfl⟩) (Fin.forall_fin_two.2 ⟨b, b'⟩)).2

theorem jensen_concave (c : ConcaveOn ℝ S φ) (co : ContinuousOn φ S) (cl : IsClosed S) (h : ∀ z, f z ∈ S) (b : Bdd f := by fun_prop) :
    (w fun z => φ (f z)) ≤ φ (w f) := by simpa using w.jensen c.neg co.neg cl h

theorem pow_le (p : ∀ z, 0 ≤ f z) (n : ℕ) (b : Bdd f := by fun_prop) : w f ^ n ≤ w fun z => f z ^ n := w.jensen (convexOn_pow n) (continuousOn_pow n) isClosed_Ici p

theorem exp_le (f : P → ℝ) (b : Bdd f := by fun_prop) : (w f).exp ≤ w fun z => (f z).exp := w.jensen convexOn_exp (by fun_prop) isClosed_univ fun _ => trivial

end RankTwoForms.Weight
