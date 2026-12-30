import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Probability.Distributions.Gaussian.Fernique

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane.Walk
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped Matrix.Norms.Elementwise
variable {E F G H I J K : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedAddCommGroup H] [Fintype I] [Fintype J] [Fintype K]

@[fun_prop] structure Tame (f : E → F) : Prop where
  continuous : Continuous f
  bound : ∀ᶠ n : ℕ in atTop, ∀ x, ‖f x‖ ≤ (2 + ‖x‖) ^ n

section
variable {U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {B : U → V → W}

structure Bilin (B : U → V → W) : Prop where
  left : ∀ y, IsLinearMap ℝ (B · y)
  right : ∀ x, IsLinearMap ℝ (B x)

theorem Bilin.expand (h : Bilin B) : (∀ x y z, B (x + y) z = B x z + B y z) ∧ (∀ x y z, B x (y + z) = B x y + B x z) ∧
    (∀ x y z, B (x - y) z = B x z - B y z) ∧ (∀ x y z, B x (y - z) = B x y - B x z) ∧ (∀ (t : ℝ) x y, B (t • x) y = t • B x y) ∧
    (∀ (t : ℝ) x y, B x (t • y) = t • B x y) ∧ (∀ y, B 0 y = 0) ∧ ∀ x, B x 0 = 0 :=
  ⟨fun x y z => (h.1 z).1 x y, fun x => (h.2 x).1, fun x y z => (h.1 z).map_sub x y, fun x => (h.2 x).map_sub, fun t x y => (h.1 y).2 t x,
    fun t x => (h.2 x).2 t, fun y => (h.1 y).map_zero, fun x => (h.2 x).map_zero⟩

theorem Bilin.sum (h : Bilin B) (x : I → U) (y : J → V) : B (∑ i, x i) (∑ j, y j) = ∑ i, ∑ j, B (x i) (y j) :=
  (map_sum (h.1 _).mk' x _).trans (Finset.sum_congr rfl fun _ _ => map_sum (h.2 _).mk' y _)

end

namespace Tame
variable {f f' : E → F} {g : E → G} {u v : E → ℝ}

theorem of_le (c : Continuous f) (K : ℝ) (n : ℕ) (h : ∀ x, ‖f x‖ ≤ K * (2 + ‖x‖) ^ n) : Tame f := by
  obtain ⟨k, l⟩ := pow_unbounded_of_one_lt K one_lt_two
  refine ⟨c, (eventually_ge_atTop (k + n)).mono fun j p x => (h x).trans (le_trans ?_ (pow_le_pow_right₀ (by linarith [norm_nonneg x]) p))⟩
  grw [l.le, pow_add]; gcongr; simp

@[fun_prop] protected theorem id : Tame fun x : E => x := of_le continuous_id 1 1 (by simp)
@[fun_prop] theorem const (y : F) : Tame fun _ : E => y := of_le continuous_const ‖y‖ 0 (by simp)

@[fun_prop] theorem comp {k : F → G} (p : Tame k) (q : Tame f) : Tame fun x => k (f x) := by
  obtain ⟨a, A⟩ := p.2.exists
  obtain ⟨b, B⟩ := q.2.exists
  refine of_le (p.1.comp q.1) (3 ^ a) (b * a) fun x => (A _).trans ?_
  rw [pow_mul, ← mul_pow]; gcongr
  linarith [B x, one_le_pow₀ (n := b) (show 1 ≤ 2 + ‖x‖ by linarith [norm_nonneg x])]

@[fun_prop] theorem apply (i : I) : Tame fun x : I → F => x i := of_le (continuous_apply i) 1 1 fun x => by linarith [norm_le_pi_norm x i]

@[fun_prop] theorem pi {k : E → I → F} (h : ∀ i, Tame fun x => k x i) : Tame fun x i => k x i :=
  ⟨continuous_pi fun i => (h i).1, (eventually_all.2 fun i => (h i).2).mono fun _ p x => (pi_norm_le_iff_of_nonneg (by positivity)).2 (p · x)⟩

@[fun_prop] theorem prodMk (p : Tame f) (q : Tame g) : Tame fun x => (f x, g x) :=
  ⟨p.1.prodMk q.1, (p.2.and q.2).mono fun _ h x => max_le (h.1 x) (h.2 x)⟩

@[fun_prop] theorem fst {k : E → F × G} (p : Tame k) : Tame fun x => (k x).1 := ⟨p.1.fst, p.2.mono fun _ h x => (norm_fst_le _).trans (h x)⟩
@[fun_prop] theorem snd {k : E → F × G} (p : Tame k) : Tame fun x => (k x).2 := ⟨p.1.snd, p.2.mono fun _ h x => (norm_snd_le _).trans (h x)⟩
@[fun_prop] protected theorem norm (p : Tame f) : Tame fun x => ‖f x‖ := ⟨p.1.norm, by simpa using p.2⟩
@[fun_prop] protected theorem abs (p : Tame u) : Tame fun x => |u x| := p.norm

variable [NormedSpace ℝ F] [NormedSpace ℝ G] [NormedSpace ℝ H] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

theorem linear {ℓ : F → H} (h : IsLinearMap ℝ ℓ) (p : Tame f) : Tame fun x => ℓ (f x) :=
  let L := h.mk'.toContinuousLinearMap
  (of_le L.continuous ‖L‖ 1 fun x => L.le_opNorm_of_le (by simp)).comp p

theorem bilin {B : F → G → H} (h : Bilin B) (p : Tame f) (q : Tame g) : Tame fun x => B (f x) (g x) := by
  let L : F →L[ℝ] G →L[ℝ] H := (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ B (by simp [h.expand]) (by simp [h.expand]) (by simp [h.expand]) (by simp [h.expand])).toContinuousLinearMap
  refine (of_le L.continuous₂ ‖L‖ 2 fun x => (L.le_opNorm₂ x.1 x.2).trans ?_).comp (p.prodMk q)
  grw [norm_fst_le x, norm_snd_le x, mul_assoc, ← sq]; gcongr; simp

@[fun_prop] theorem add (p : Tame f) (q : Tame f') : Tame fun x => f x + f' x := linear IsLinearMap.isLinearMap_add (p.prodMk q)
@[fun_prop] theorem sub (p : Tame f) (q : Tame f') : Tame fun x => f x - f' x := linear IsLinearMap.isLinearMap_sub (p.prodMk q)
@[fun_prop] theorem neg (p : Tame f) : Tame fun x => -f x := linear IsLinearMap.isLinearMap_neg p

@[fun_prop] theorem smul (p : Tame u) (q : Tame f) : Tame fun x => u x • f x :=
  bilin (B := (· • ·)) ⟨IsLinearMap.isLinearMap_smul', IsLinearMap.isLinearMap_smul⟩ p q

@[fun_prop] theorem mul (p : Tame u) (q : Tame v) : Tame fun x => u x * v x := p.smul q
@[fun_prop] theorem div_const (p : Tame u) (c : ℝ) : Tame fun x => u x / c := p.mul (const _)

@[fun_prop] theorem pow (p : Tame u) (n : ℕ) : Tame fun x => u x ^ n := by
  induction n with
  | zero => exact const _
  | succ n ih => exact ih.mul p

@[fun_prop] theorem sqrt (p : Tame u) : Tame fun x => √(u x) :=
  (of_le Real.continuous_sqrt 1 1 fun x => by
    rw [Real.norm_of_nonneg x.sqrt_nonneg, Real.sqrt_le_left (by positivity)]; nlinarith [Real.le_norm_self x, norm_nonneg x]).comp p

@[fun_prop] theorem sum {ι : Type*} (s : Finset ι) {k : ι → E → F} (h : ∀ i, Tame (k i)) : Tame fun x => ∑ i ∈ s, k i x := by
  induction s using Finset.cons_induction with
  | empty => exact const _
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i).add ih

@[fun_prop] protected theorem dotProduct {s t : E → I → ℝ} (p : Tame s) (q : Tame t) : Tame fun x => s x ⬝ᵥ t x := by unfold dotProduct; fun_prop

@[fun_prop] protected theorem mulVec {A : E → Matrix I J ℝ} {s : E → J → ℝ} (p : Tame A) (q : Tame s) : Tame fun x => A x *ᵥ s x :=
  bilin (B := mulVec) ⟨fun _ => ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩, fun _ => ⟨by simp [mulVec_add], by simp [mulVec_smul]⟩⟩ p q

theorem matMul {A : E → Matrix I J ℝ} {B : E → Matrix J K ℝ} (p : Tame A) (q : Tame B) : Tame fun x => A x * B x :=
  bilin (B := fun (A : Matrix I J ℝ) (B : Matrix J K ℝ) => A * B) ⟨fun _ => ⟨by simp [Matrix.add_mul], by simp⟩, fun _ => ⟨by simp [Matrix.mul_add], by simp⟩⟩ p q

protected theorem transpose {A : E → Matrix I J ℝ} (p : Tame A) : Tame fun x => (A x)ᵀ := linear (ℓ := transpose) ⟨by simp, by simp⟩ p

end Tame

section
variable [NormedSpace ℝ F] [FiniteDimensional ℝ F] {s : Set F} {f : F → ℝ} {n : ℕ} (closed : IsClosed s) (c : ContinuousOn f s)
  (h : ∀ t ≥ (0 : ℝ), ∀ x ∈ s, t • x ∈ s ∧ f (t • x) = t ^ n * f x)
include closed c h

theorem exists_le_pow : ∃ K ≥ 0, ∀ x ∈ s, ‖f x‖ ≤ K * ‖x‖ ^ n := by
  obtain ⟨K, k⟩ := ((isCompact_closedBall 0 1).inter_left closed).exists_bound_of_continuousOn (c.mono Set.inter_subset_left)
  refine ⟨|K|, abs_nonneg K, fun x m => ?_⟩
  have p := (h ‖x‖⁻¹ (by positivity) x m).1
  have e := (h ‖x‖ (norm_nonneg x) _ p).2
  rw [show ‖x‖ • ‖x‖⁻¹ • x = x by by_cases e : x = 0 <;> simp [e]] at e
  grw [e, norm_mul, k _ ⟨p, by simp [norm_smul, inv_mul_le_one]⟩, ← le_abs_self K]; simp [mul_comm]

theorem Tame.homogeneous {g : E → F} (p : Tame g) (m : ∀ x, g x ∈ s) : Tame fun x => f (g x) := by
  obtain ⟨K, -, k⟩ := exists_le_pow closed c h
  exact ⟨c.comp_continuous p.1 m, ((Tame.const K).mul (p.norm.pow n)).2.mono fun _ l x => (k _ (m x)).trans (le_of_abs_le (l x))⟩

end

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]

theorem Tame.integrable {f : E → ℝ} (h : Tame f) : Integrable f μ := by
  obtain ⟨n, l⟩ := h.2.exists
  exact ((memLp_const (2 : ℝ)).add (IsGaussian.memLp_id μ n (by simp)).norm).integrable_norm_pow'.mono' h.1.aestronglyMeasurable
    (.of_forall fun x => (l x).trans (pow_le_pow_left₀ (by positivity) (le_abs_self _) n))

theorem mean_add {f g : E → ℝ} (p : Tame f) (q : Tame g) : ∫ x, f x + g x ∂μ = ∫ x, f x ∂μ + ∫ x, g x ∂μ := integral_add p.integrable q.integrable
theorem mean_sub {f g : E → ℝ} (p : Tame f) (q : Tame g) : ∫ x, f x - g x ∂μ = ∫ x, f x ∂μ - ∫ x, g x ∂μ := integral_sub p.integrable q.integrable

theorem mean_mono {f g : E → ℝ} (μ : Measure E) [IsGaussian μ] (l : ∀ x, f x ≤ g x) (p : Tame f := by fun_prop) (q : Tame g := by fun_prop) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := integral_mono p.integrable q.integrable l

theorem Tame.continuous_integral {f : F × E → ℝ} (h : Tame f) : Continuous fun y => ∫ x, f (y, x) ∂μ := continuous_iff_continuousAt.2 fun y => by
  obtain ⟨n, l⟩ := h.2.exists
  refine continuousAt_of_dominated (bound := fun x => (2 + (‖y‖ + 1 + ‖x‖)) ^ n) (.of_forall fun _ => (h.1.comp (by fun_prop)).aestronglyMeasurable) ?_
    (Tame.integrable (by fun_prop)) (.of_forall fun _ => (h.1.comp (by fun_prop)).continuousAt)
  filter_upwards [tendsto_norm.eventually_le_const (lt_add_one ‖y‖)] with z p
  exact .of_forall fun x => (l _).trans (by gcongr; exact max_le (by linarith [norm_nonneg x]) (by linarith [norm_nonneg y]))

end GaussianFoundations.Points.Construction.Plane.Walk
