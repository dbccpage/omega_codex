import Gln.GaussianModel.TensorProducts.IntersectionNumbers.Sums
import Gln.GaussianModel.AllRanks.Limit.BoundedSums
import Gln.GaussianModel.AllRanks.Limit.ConvexDivisors

noncomputable section
namespace GaussianTensorProducts.Number
open Grand.Limit Real

variable {ι κ : Type} {R α c : ι → ℝ} {a b : ι → ℝ → ℝ} {ρ : ℝ}

theorem bounded_exp {x : ι → ℝ} (h : Bounded R fun i => exp |α i|) (C C' : ℝ) (l : ∀ i, x i ≤ C * |α i| + C') : Bounded R fun i => exp (x i) :=
  ((h.rpow (abs_nonneg C)).mul (.const (exp C'))).of_nonneg (fun _ => exp_nonneg _) fun i => by
    rw [← exp_mul, ← exp_add, exp_le_exp]; nlinarith [l i, le_abs_self C, abs_nonneg (α i)]

def Lip (R : ι → ℝ) (a : ι → ℝ → ℝ) : Prop := ∃ K : ι → ℝ, Bounded R K ∧ ∀ i σ, |a i σ| ≤ K i ∧ ∀ s, |a i s - a i σ| ≤ K i * |s - σ|

namespace Lip

theorem congr (h : Lip R a) (e : ∀ i σ, a i σ = b i σ) : Lip R b := funext₂ e ▸ h

theorem comp (e : κ → ι) : Lip R a → Lip (fun k => R (e k)) fun k => a (e k) | ⟨_, k, h⟩ => ⟨_, k.comp e, fun _ => h _⟩

theorem const (h : Bounded R c) : Lip R fun i _ => c i := ⟨_, h.abs, fun _ _ => ⟨le_rfl, fun _ => by rw [sub_self, abs_zero]; positivity⟩⟩

theorem shift (α : ι → ℝ) : Lip R a → Lip R fun i σ => a i (σ - α i)
  | ⟨K, k, h⟩ => ⟨K, k, fun i σ => ⟨(h i _).1, fun s => by simpa using (h i (σ - α i)).2 (s - α i)⟩⟩

theorem add : Lip R a → Lip R b → Lip R fun i σ => a i σ + b i σ
  | ⟨_, k, h⟩, ⟨_, k', h'⟩ => ⟨_, k.add k', fun i σ => ⟨norm_add_le_of_le (E := ℝ) (h i σ).1 (h' i σ).1, fun s =>
    (dist_add_add_le_of_le (E := ℝ) ((h i σ).2 s) ((h' i σ).2 s)).trans_eq (add_mul ..).symm⟩⟩

theorem mul : Lip R a → Lip R b → Lip R fun i σ => a i σ * b i σ
  | ⟨K, k, h⟩, ⟨K', k', h'⟩ => ⟨fun i => 2 * (K i * K' i), by bounded, fun i σ => by
    have z := (abs_nonneg _).trans (h i σ).1
    have z' := (abs_nonneg _).trans (h' i σ).1
    refine ⟨(norm_mul_le_of_le (α := ℝ) (h i σ).1 (h' i σ).1).trans (by nlinarith), fun s => ?_⟩
    rw [show a i s * b i s - a i σ * b i σ = a i s * (b i s - b i σ) + (a i s - a i σ) * b i σ by ring]
    exact (norm_add_le_of_le (E := ℝ) (norm_mul_le_of_le (h i s).1 ((h' i σ).2 s)) (norm_mul_le_of_le ((h i σ).2 s) (h' i σ).1)).trans_eq (by ring)⟩

theorem continuous (h : Lip R a) (i) : Continuous (a i) := let ⟨_, _, k⟩ := h; (LipschitzWith.of_dist_le' fun s σ => (k i σ).2 s).continuous

theorem of_smooth {χ : ℝ → ℝ} (d : ContDiff ℝ (⊤ : ℕ∞) χ) (s : HasCompactSupport χ) : Lip R fun _ => χ := by
  obtain ⟨K, k⟩ := d.lipschitzWith_of_hasCompactSupport s (by simp)
  obtain ⟨M, m⟩ := d.continuous.bounded_above_of_compact_support s
  exact ⟨_, .const (max M K), fun _ σ => ⟨(m σ).trans (le_max_left ..), fun s => (k.dist_le_mul s σ).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))⟩⟩

theorem lip_oscillatingProfile (h : Bounded R c) (θ : ι → ℝ) : Lip R fun i => Zeros.oscillatingProfile (c i) (θ i) := ⟨_, h.big, fun i σ =>
  have m := Zeros.wave_mem_Icc (c i) (θ i) σ
  ⟨(abs_le.2 ⟨by linarith [m.1], m.2⟩).trans (one_le_big _), fun s => by grw [Zeros.abs_wave_sub_wave_le, abs_le_big (c i)]⟩⟩

theorem exists_exp (h : Bounded R fun i => exp |α i|) (r : ℝ) : ∃ a, Lip R a ∧ ∀ i σ, |σ - α i| ≤ 1 → a i σ = exp (r * σ) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have b : Bounded R fun i => exp (r * α i) := bounded_exp h |r| 0 fun i => by simpa using le_abs_self (r * α i)
  refine ⟨_, (const b).mul ((of_smooth (χ := fun σ => exp (r * σ) * χ σ) (.mul (by fun_prop) χ.contDiff) χ.hasCompactSupport.mul_left).shift α), fun i σ l => ?_⟩
  rw [χ.one_of_mem_closedBall (by simpa using l), mul_one, ← exp_add]; congr 1; ring

end Lip

structure Shape (R : ι → ℝ) (ρ : ℝ) (α : ι → ℝ) (a : ι → ℝ → ℝ) : Prop where
  bounded : Bounded R fun i => exp |α i|
  around (i) : Around ρ (α i) (a i)
  lip : Lip R a

namespace Shape

theorem comp (h : Shape R ρ α a) (e : κ → ι) : Shape (fun k => R (e k)) ρ (fun k => α (e k)) fun k => a (e k) := ⟨h.1.comp e, fun _ => h.2 _, h.3.comp e⟩

theorem exp_mul (h : Shape R ρ α a) (short : ρ ≤ 1) (r : ℝ) : Shape R ρ α fun i σ => exp (r * σ) * a i σ :=
  let ⟨_, l, e⟩ := Lip.exists_exp h.bounded r
  ⟨h.bounded, fun i => (h.around i).mul _, (l.mul h.lip).congr fun i σ => mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun k => e i σ ((h.around i σ k).trans short))⟩

theorem polar (h : Shape R ρ α a) (short : ρ ≤ 1) {c' : ι → ℝ} (b : Bounded R c) (b' : Bounded R c') : Shape R ρ α fun i σ => (c i + c' i * exp (-σ)) * a i σ :=
  ⟨h.bounded, fun i => (h.around i).mul _, (((Lip.const b).mul h.lip).add ((Lip.const b').mul (h.exp_mul short (-1)).lip)).congr fun i σ => by simp; ring⟩

end Shape

end GaussianTensorProducts.Number
