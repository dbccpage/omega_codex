import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Labels.Basic
import Gln.GaussianModel.RationalPoints.Construction.Transport.Stages.Flatness

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology Finset MeasureTheory Galois Poincare Plane

theorem Poincare.norm_pow_le_sum (r : Chern) (n : ℕ) : ‖r‖ ^ n ≤ ∑ p, |r p| ^ n := by
  obtain ⟨p, h⟩ := Finite.exists_max fun p => |r p|
  exact (pow_le_pow_left₀ (by simp) ((pi_norm_le_iff_of_nonneg (by simp)).2 h) n).trans (single_le_sum (f := fun p => |r p| ^ n) (by simp) (mem_univ p))

namespace Plane
variable {Z : Flow} {S : Zeros.Spectrum Z} {e : S.N}

def chernEntry (p : Fin 2 × Fin 3) : Module.Dual ℝ (Forms e (Fin 2)) :=
  entry (![.A, .M] p.1) (Pi.single (![0, 1, 0] p.2) 1) (Pi.single (![0, 1, 1] p.2) 1)

def toChern : Forms e (Fin 2) →ₗ[ℝ] Chern := .pi chernEntry

theorem toChern_apply (g : Forms e (Fin 2)) (p) : toChern g p = mat (![.A, .M] p.1) g (![0, 1, 0] p.2) (![0, 1, 1] p.2) := by
  simp [toChern, chernEntry, entry]

theorem mat_eq_toChern (g : Forms e (Fin 2)) (a b) : mat .M g a b = toChern g (1, ![![0, 2], ![2, 1]] a b) := by
  fin_cases a <;> fin_cases b <;> simp [toChern_apply, (isSymm_mat g .M).apply 0 1]

variable {J : Type} [Fintype J] (w : J → ℝ) (g h : J → Forms e (Fin 2)) (p q : Fin 2 × Fin 3)

theorem sum_toChern_le (pos : ∀ j, 0 ≤ w j) (r : ℕ) : ∑ j, w j * ‖toChern (g j)‖ ^ r ≤ ∑ p, ∑ j, w j * |chernEntry p (g j)| ^ r :=
  (sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (norm_pow_le_sum ..) (pos j)).trans_eq (mul_sum ..)).trans_eq sum_comm

theorem sum_toChern_add : ∑ j, w j * toChern (h j) p + ∑ j, w j * (chernEntry p (g j - h j) * 1) = ∑ j, w j * chernEntry p (g j) := by
  simp [← sum_add_distrib, ← mul_add, toChern]

theorem sum_toChern_mul : ∑ j, w j * (toChern (h j) p * toChern (h j) q) + (∑ j, w j * (chernEntry p (g j - h j) * chernEntry q (h j)) +
    ∑ j, w j * (chernEntry q (g j - h j) * chernEntry p (h j)) + ∑ j, w j * (chernEntry p (g j - h j) * chernEntry q (g j - h j))) =
      ∑ j, w j * (chernEntry p (g j) * chernEntry q (g j)) := by
  simp only [← sum_add_distrib, toChern, LinearMap.pi_apply, map_sub]
  exact sum_congr rfl fun j _ => by ring

end Plane

namespace Transport.Scene
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N}
  {D : ℝ} (S : Scene k e D) {K K₀ : Lin} [Ranked K] [Complete K] [Module k K.M] [Linear k K] [Ranked K₀] [Complete K₀] [Module k K₀.M] [Linear k K₀]
  (Λ : S.stages.Limit (hyperfilter ℕ) k K)

theorem sum_norm_le (n r) (g : S.J n → Forms e (Fin 2)) : (S.stages n).sum (fun j => (S.stages n j).size * ‖toChern (g j)‖ ^ r) ≤
    ∑ p, ∑ j : S.J n, S.weight n j.1 * (S.seat n j.1).chain.rank j.2 * |chernEntry p (g j)| ^ r :=
  (S.sum_size n fun j => ‖toChern (g j)‖ ^ r).trans_le (sum_toChern_le _ g (fun _ => mul_nonneg (by simp) (by simp)) r)

theorem moment : ∃ C, ∀ᶠ n in hyperfilter ℕ, (S.stages n).sum (fun j => (S.stages n j).size * ‖toChern (S.near n j)‖ ^ 4) ≤ C := by
  choose C h using fun p => S.moments_near (chernEntry p) 4
  exact ⟨_, .of_forall fun n => (S.sum_norm_le n 4 (S.near n)).trans (sum_le_sum fun p _ => h p n)⟩

theorem exists_labels : ∃ l, Λ.Labels (fun n j => toChern (S.near n j)) l := S.moment.elim fun _ => Λ.exists_labels

def label : Label K Chern := (S.exists_labels Λ).choose

theorem labels : Λ.Labels (fun n j => toChern (S.near n j)) (S.label Λ) := (S.exists_labels Λ).choose_spec

theorem labels_chern : Λ.Labels (W := S.stages) (fun n j => toChern ((S.seat n j.1).chern j.2)) (S.label Λ) := (S.labels Λ).congr <| by
  simp only [← map_sub]
  refine squeeze_zero (fun n => (S.stages n).sum_nonneg fun j => mul_nonneg (Flat.Piece.size_nonneg _) (sq_nonneg _))
    (fun n => S.sum_norm_le n 2 fun j => (S.seat n j.1).chern j.2 - S.near n j) ?_
  simpa only [sq_abs, sum_const_zero] using (tendsto_finsetSum univ fun p _ => S.tendsto_near (chernEntry p)).mono_left Nat.hyperfilter_le_atTop

theorem tendsto_error (ℓ : Module.Dual ℝ (Forms e (Fin 2))) {v : ∀ n, S.J n → ℝ} {C}
    (h : ∀ᶠ n in atTop, ∑ j : S.J n, S.weight n j.1 * (S.seat n j.1).chain.rank j.2 * v n j ^ 2 ≤ C) :
    Tendsto (fun n => ∑ j : S.J n, S.weight n j.1 * (S.seat n j.1).chain.rank j.2 * (ℓ ((S.seat n j.1).chern j.2 - S.near n j) * v n j)) (hyperfilter ℕ) (𝓝 0) := by
  refine (squeeze_zero_norm' (h.mono fun n h => ?_) (by simpa only [zero_mul, Real.sqrt_zero] using ((S.tendsto_near ℓ).mul_const C).sqrt)).mono_left
    Nat.hyperfilter_le_atTop
  have pos (j : S.J n) (a : ℝ) : 0 ≤ S.weight n j.1 * (S.seat n j.1).chain.rank j.2 * a ^ 2 := mul_nonneg (mul_nonneg (by simp) (by simp)) (sq_nonneg a)
  exact Real.abs_le_sqrt ((sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => pos j _) (fun j _ => pos j _) fun j _ => le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left h (sum_nonneg fun j _ => pos j _)))

theorem eval_mean (n f) : Mixture.eval (∑ m, S.weight n m • Mixture.dirac (S.seat n m).toView) (·.mean f) =
    ∑ j : S.J n, S.weight n j.1 * (S.seat n j.1).chain.rank j.2 * f ((S.seat n j.1).chern j.2) := by
  simp only [eval_eq, Fintype.sum_sigma, View.mean, SlopeInstability.DegreeData.mean, sum_range, mul_sum, mul_assoc]; rfl

theorem tendsto_mean (p) : Tendsto (fun n => Mixture.eval (∑ m, S.weight n m • Mixture.dirac (S.seat n m).toView) (·.mean (chernEntry p))) (hyperfilter ℕ)
    (𝓝 (∫ r, r p ∂(S.label Λ).law)) := by
  have t := ((S.labels Λ).tendsto S.moment.choose_spec (A := 1) (continuous_apply p) fun r => (norm_le_pi_norm r p).trans (by nlinarith [sq_nonneg (‖r‖ - 1)])).add
    (S.tendsto_error (chernEntry p) (v := fun _ _ => 1) (C := 1) (by simp [S.total]))
  simp only [add_zero] at t
  exact t.congr fun n => ((congrArg (· + _) (S.sum_size n fun j => toChern (S.near n j) p)).trans
    (sum_toChern_add (fun j : S.J n => S.weight n j.1 * (S.seat n j.1).chain.rank j.2) (fun j => (S.seat n j.1).chern j.2) (S.near n) p)).trans (S.eval_mean n (chernEntry p)).symm

theorem tendsto_second (p q) : Tendsto (fun n => Mixture.eval (∑ m, S.weight n m • Mixture.dirac (S.seat n m).toView)
    (·.mean fun g => chernEntry p g * chernEntry q g)) (hyperfilter ℕ) (𝓝 (∫ r, r p * r q ∂(S.label Λ).law)) := by
  have cross p q := S.tendsto_error (chernEntry p) (v := fun n j => chernEntry q (S.near n j))
    (.of_forall fun n => le_of_eq_of_le (by simp only [sq_abs]) ((S.moments_near (chernEntry q) 2).choose_spec n))
  have t := ((S.labels Λ).tendsto S.moment.choose_spec (A := 1) (f := fun r => r p * r q) (by fun_prop) fun r =>
    (norm_mul_le_of_le (norm_le_pi_norm r p) (norm_le_pi_norm r q)).trans (by linarith)).add
      (((cross p q).add (cross q p)).add (S.tendsto_error (chernEntry p) ((S.tendsto_near (chernEntry q)).eventually_le_const one_pos)))
  simp only [add_zero] at t
  exact t.congr fun n => ((congrArg (· + _) (S.sum_size n fun j => toChern (S.near n j) p * toChern (S.near n j) q)).trans
    (sum_toChern_mul (fun j : S.J n => S.weight n j.1 * (S.seat n j.1).chain.rank j.2) (fun j => (S.seat n j.1).chern j.2) (S.near n) p q)).trans
      (S.eval_mean n fun g => chernEntry p g * chernEntry q g).symm

variable {S}

theorem Splits.moments (h : S.Splits) (Λ₀ : h.scene.stages.Limit (hyperfilter ℕ) k K₀) (Λ : S.stages.Limit (hyperfilter ℕ) k K) :
    Moments (S.label Λ).law (h.scene.label Λ₀).law D where
  prob := inferInstance
  prob₀ := inferInstance
  memLp := (S.labels Λ).memLp S.moment.choose_spec
  memLp₀ := (h.scene.labels Λ₀).memLp h.scene.moment.choose_spec
  mean p := tendsto_nhds_unique (S.tendsto_mean Λ p) <| (h.scene.tendsto_mean Λ₀ p).congr fun n => by
    rw [h.scene.eval_eq n, S.eval_eq n]
    exact sum_congr rfl fun m _ => congrArg _ ((S.seat n m).mean_linear _).symm
  second p q := by
    rw [← sub_eq_iff_eq_add']
    refine (tendsto_nhds_unique (((S.tendsto_second Λ p q).sub (h.scene.tendsto_second Λ₀ p q)).congr fun n => ?_)
      ((S.flat.second (![.A, .M] p.1) (![.A, .M] q.1) (Pi.single (![0, 1, 0] p.2) 1) (Pi.single (![0, 1, 1] p.2) 1) (Pi.single (![0, 1, 0] q.2) 1)
        (Pi.single (![0, 1, 1] q.2) 1)).mono_left Nat.hyperfilter_le_atTop)).trans ?_
    · rw [h.scene.eval_eq n, S.eval_eq n, S.eval_eq n]
      exact (sum_sub_distrib ..).symm.trans (sum_congr rfl fun m _ => (mul_sub ..).symm)
    · obtain ⟨σ, i⟩ := p; obtain ⟨τ, j⟩ := q
      have : ![Side.A, .M] σ = ![.A, .M] τ ↔ σ = τ := by revert σ τ; decide
      simp only [this]
      by_cases a : σ = τ
      · simp [a]
      · fin_cases i <;> fin_cases j <;> simp [a, one_add_one_eq_two]

end Transport.Scene
end GaussianFoundations.Points.Construction
