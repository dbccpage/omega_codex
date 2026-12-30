import Gln.GaussianModel.Foundations.Flag.Finite
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording
open Finset MeasureTheory ProbabilityTheory Filter
variable {I J : Type} [Fintype I] [Fintype J]

abbrev gauss (I : Type) [Fintype I] : Measure (I → ℝ) := .pi fun _ => gaussianReal 0 1

theorem preserves_gauss {e : J → I} (h : e.Injective) : MeasurePreserving (fun ξ j => ξ (e j)) (gauss I) (gauss J) := by
  refine ⟨by fun_prop, ?_⟩
  have := (iIndepFun_pi (μ := fun _ : I => gaussianReal 0 1) (X := fun _ x => x) fun _ => aemeasurable_id).precomp h
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun _ => (measurable_pi_apply _).aemeasurable).1 this]
  exact congrArg _ (funext fun j => (measurePreserving_eval _ (e j)).map_eq)

theorem memLp_normal (p : ℕ) : MemLp (fun x : ℝ => x) p (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by simp)

theorem integral_normal_sq : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  simpa [variance_eq_integral aemeasurable_id'] using variance_fun_id_gaussianReal (μ := 0) (v := 1)

theorem integral_matched {φ : ℝ → ℝ} (m : MemLp φ 2 (gaussianReal 0 1)) {e : I → I} (h : e.Injective) (s : Finset I) :
    Integrable (fun ξ => (∑ i ∈ s, φ (ξ (false, i)) * ξ (true, e i)) ^ 2) (gauss (Bool × I)) ∧
      ∫ ξ, (∑ i ∈ s, φ (ξ (false, i)) * ξ (true, e i)) ^ 2 ∂gauss (Bool × I) = #s * ∫ x, φ x ^ 2 ∂gaussianReal 0 1 := by
  classical
  let u (i : I) (v : Bool × I) (x : ℝ) := if v.1 then if v.2 = e i then x else 1 else if v.2 = i then φ x else 1
  have mu (i v) : MemLp (u i v) 2 (gaussianReal 0 1) := by
    unfold u; split_ifs; exacts [memLp_normal 2, memLp_const _, m, memLp_const _]
  have sq (ξ : Bool × I → ℝ) : (∑ i ∈ s, φ (ξ (false, i)) * ξ (true, e i)) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, ∏ v, u i v (ξ v) * u j v (ξ v) := by
    simp only [prod_mul_distrib, ← sum_mul_sum]; simp [u, Fintype.prod_prod_type, sq, mul_comm]
  have int (i j) : Integrable (fun ξ => ∏ v, u i v (ξ v) * u j v (ξ v)) (gauss (Bool × I)) :=
    .fintype_prod (f := fun v x => u i v x * u j v x) fun v => (mu i v).integrable_mul (mu j v)
  have val (i j) : ∫ ξ, ∏ v, u i v (ξ v) * u j v (ξ v) ∂gauss (Bool × I) = if i = j then ∫ x, φ x ^ 2 ∂gaussianReal 0 1 else 0 := by
    rw [integral_fintype_prod_eq_prod fun v x => u i v x * u j v x]
    split_ifs with c
    · subst c
      refine (Fintype.prod_eq_single (false, i) ?_).trans (by simp [u, pow_two])
      rintro ⟨_ | _, a⟩ n
      · simp [u, show a ≠ i by simpa using n]
      · by_cases c : a = e i <;> simp [u, c, ← pow_two, integral_normal_sq]
    · exact prod_eq_zero (mem_univ (true, e i)) (by simp [u, h.ne c])
  simp only [sq]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => int i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => int i j]
  simp [integral_finsetSum _ fun j _ => int _ j, val]

theorem exists_rounding {δ : ℝ} (pos : 0 < δ) : ∃ k > 0, ∃ (q : ℝ → Fin k → ZMod 2) (v : _ → ℝ),
    MemLp (fun x => v (q x)) 2 (gaussianReal 0 1) ∧ Measurable (fun x => v (q x)) ∧ ∫ x, (x - v (q x)) ^ 2 ∂gaussianReal 0 1 ≤ δ / k := by
  have two : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) := (memLp_two_iff_integrable_sq (by fun_prop)).2 <| by
    simpa [← pow_mul, Even.pow_abs (by decide : Even 4)] using (memLp_normal 4).integrable_norm_pow (by simp)
  have four : MemLp (fun x : ℝ => 1 + x ^ 2) 2 (gaussianReal 0 1) := ((memLp_const (1 : ℝ)).add two :)
  set M := ∫ x, (1 + x ^ 2) ^ 2 ∂gaussianReal 0 1
  obtain ⟨j, big⟩ := pow_unbounded_of_one_lt (2 * M / δ) one_lt_two
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 ^ j := ⟨_, rfl⟩
  have jm : (j + 1 : ℝ) ≤ m := mod_cast hm ▸ Nat.lt_two_pow_self
  have m0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) jm
  let z (x : ℝ) : Icc (-(m ^ 2 : ℤ)) (m ^ 2) := ⟨⌊m * max (min x m) (-m)⌋, mem_Icc.2 ⟨Int.le_floor.2 (by push_cast; nlinarith [le_max_right (min x m) (-m)]),
    Int.floor_le_iff.2 (by push_cast; nlinarith [max_le (min_le_right x m) (show -(m : ℝ) ≤ m by linarith)])⟩⟩
  obtain ⟨e⟩ : Nonempty (Icc (-(m ^ 2 : ℤ)) (m ^ 2) ↪ Fin (2 * j + 2) → ZMod 2) := Function.Embedding.nonempty_of_card_le <| by
    rw [Fintype.card_coe, Int.card_Icc, Int.toNat_le]; simp [hm, pow_add, pow_mul']; nlinarith [one_le_pow₀ (one_le_two (α := ℤ)) (n := j)]
  have := Nonempty.intro (z 0)
  refine ⟨2 * j + 2, by simp, fun x => e (z x), fun b => (m : ℝ)⁻¹ * (Function.invFun e b).1, ?_⟩
  have eq (x) : (m : ℝ)⁻¹ * (Function.invFun e (e (z x))).1 = Flag.round (m : ℝ)⁻¹ m x := by
    rw [Function.leftInverse_invFun e.injective]; simp [z, Flag.round]
  simp only [eq]
  have me : Measurable (Flag.round (m : ℝ)⁻¹ m) := (Flag.score_round_of_nonneg (by positivity) _).mono.measurable
  have err (x) : |x - Flag.round (m : ℝ)⁻¹ m x| ≤ (m : ℝ)⁻¹ * (1 + x ^ 2) := by
    obtain ⟨a, b⟩ := Flag.round_mem (inv_pos.2 m0) m x
    have : |x| - m ≤ (m : ℝ)⁻¹ * x ^ 2 := (le_inv_mul_iff₀ m0).2 (by nlinarith [sq_abs x, sq_nonneg (|x| - m)])
    have : |x - max (min x m) (-m)| ≤ (m : ℝ)⁻¹ * x ^ 2 := le_trans (by grind) (max_le this (show (0 : ℝ) ≤ _ by positivity))
    rw [abs_le] at this ⊢; constructor <;> linarith [this.1, this.2]
  have l : MemLp (fun x => x - Flag.round (m : ℝ)⁻¹ m x) 2 (gaussianReal 0 1) :=
    (four.const_mul _).mono' (measurable_id.sub me).aestronglyMeasurable (.of_forall err)
  refine ⟨by simpa [Pi.sub_def] using (memLp_normal 2).sub l, me, ?_⟩
  refine (integral_mono l.integrable_sq (four.const_mul (m : ℝ)⁻¹).integrable_sq fun x => sq_le_sq.2 ((err x).trans (le_abs_self _))).trans ?_
  simp only [mul_pow, integral_const_mul]
  rw [div_lt_iff₀ pos, show (2 : ℝ) ^ j = m by simp [hm]] at big
  rw [inv_pow, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]; push_cast
  linarith [mul_le_mul big.le jm (by positivity) (by positivity)]

end GaussianFoundations.Points.Construction.Recording
