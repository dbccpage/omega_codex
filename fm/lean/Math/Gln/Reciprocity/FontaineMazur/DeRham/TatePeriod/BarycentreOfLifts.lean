import Gln.Reciprocity.FontaineMazur.DeRham.TatePeriod.CombBarycentre

noncomputable section

open Finset Real FontaineMazurTheory.Registers FontaineMazurTheory.Registers.Point
open FontaineMazurTheory.Traces (weight)
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.DeRham.Tate

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] (P : PrimeDepths Λ) {V Z ι : Type} [AddCommGroup V] [Finite V]
  [Finite Z] [Nonempty Z] [Fintype ι] (c c' : ℝ≥0) (f : Z → V) (y y' : Point G Z)

def liftBy : Point G (V × Z) := relabel (slide f).symm (.sum (c • block G V 1) y)

theorem lift_inv_smul {c : ℝ≥0} (pos : 0 < c) : lift f (c⁻¹ • y) = c⁻¹ • liftBy c f y := by
  rw [liftBy, ← relabel_smul, smul_pointSum, inv_smul_smul₀ pos.ne', lift]

theorem norm_liftBy_sq : ‖liftBy c f y‖ ^ 2 = ‖c • block G V 1‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [liftBy, norm_relabel]
  exact G.points.norm_sum_sq _ _

theorem dist_liftBy : dist (liftBy c f y) (liftBy c' f y) = |(c : ℝ) - c'| * √(log (Nat.card V)) := by
  have inner : ⟪liftBy c f y, liftBy c' f y⟫ = ⟪c • block G V 1, c' • block G V 1⟫ + ⟪y, y⟫ :=
    (G.points.inner_relabel ..).trans (G.points.inner_sum ..)
  have norm : ‖block G V 1‖ ^ 2 = log (Nat.card V) := G.points.norm_whole_sq V
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), EuclideanCone.dist_sq_eq, inner, norm_liftBy_sq, norm_liftBy_sq, mul_pow,
    sq_abs, sq_sqrt (log_natCast_nonneg _), ← norm]
  simp only [EuclideanCone.norm_smul, EuclideanCone.inner_smul_left, EuclideanCone.inner_smul_right, EuclideanCone.inner_self]
  ring

theorem defect_liftBy {δ : Λ} (hδ : 0 ≤ δ) : defect δ (liftBy c f y).filt (liftBy c f y').filt = defect δ y.filt y'.filt := by
  simp only [defect, norm_filt, norm_liftBy_sq]
  rw [liftBy, liftBy, pairing_relabel hδ, Point.pairing_sum hδ, pairing_self hδ, norm_filt]
  ring

theorem pointPool_lift (t : ℝ) {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (z : ℕ → Point G Z) :
    pointPool P t s (fun p => lift f (z p)) = liftBy (weight s).toNNReal f (pointPool P t s z) := by
  have : pointPool P t s (fun _ => block G V 1) = (weight s).toNNReal • block G V 1 :=
    Point.ext (pool_const P t hs (htLE_point _))
  rw [liftBy, ← this, sum_pointPool, relabel_pointPool]
  rfl

theorem dist_times_comb_lift_le {k q w J K T : ℕ} [NeZero K] [NeZero T] {A : Finset ℕ} {x l : ℝ} (β : ℝ) (ξ : ι → V)
    (killed : ∀ v : V, k • v = 0) (cop : q.Coprime (k * (K * T))) (primes : ∀ p ∈ teeth J A x, p.Coprime (k * (K * T)))
    (long : w * (log q + x + 1) + 4 * l ≤ log K) (near : |weight (teeth J A x) - c| ≤ exp (-l)) :
    dist (times (q ^ w) (comb P w (lift (seed ξ) (top ι G K T)) J A β x))
        (liftBy c (seed ξ) (times (q ^ w) (comb P w (top ι G K T) J A β x))) ≤
      (4 * √(12 * Fintype.card ι) + √(log (Nat.card V))) * exp (-l) := by
  rw [add_mul]
  refine (dist_triangle _ (liftBy (weight (teeth J A x)).toNNReal (seed ξ)
    (times (q ^ w) (comb P w (top ι G K T) J A β x))) _).trans (add_le_add ?_ ?_)
  swap
  · rw [dist_liftBy, Real.coe_toNNReal _ (Traces.Window.weight_nonneg _), mul_comm]
    gcongr
  rw [comb, comb, times, times, relabel_pointPool, relabel_pointPool, ← pointPool_lift P _ _ prime_teeth, mul_assoc]
  refine (dist_pointPool_le P _ prime_teeth fun p hp => ?_).trans (mul_le_mul_of_nonneg_right weight_teeth_le (by positivity))
  have a := cop.pow_left w
  have b := (primes p hp).pow_left w
  rw [← times, ← times, times_times (killed_prod killed) a b,
    times_times (killed_pi _) a.coprime_mul_left_right b.coprime_mul_left_right]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  refine dist_times_lift_sq_le K T ξ killed (a.mul_left b) (by positivity) ?_
  push_cast
  calc _ ≤ exp (log q) ^ w * exp (x + 1) ^ w / exp (log K) := by
        rw [exp_log (x := K) (mod_cast NeZero.pos K)]
        gcongr
        exacts [le_exp_log _, le_exp_of_log_le (of_mem_teeth hp).2.2]
    _ ≤ _ := by simp only [← exp_nat_mul, ← exp_add, ← exp_sub, exp_le_exp]; push_cast; linarith

end FontaineMazurTheory.DeRham.Tate
