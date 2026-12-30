import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.ProductWithLine

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Lines
open Angles Finset

variable {C ι : Type*} [Triangles C] [DecidableEq ι] [AddAction (ι → ℤ) C] {𝓛 : Lines C ι} {σ : Angles C} {k : ι}

theorem abs_arg_le {z : ℂ} (p : 0 < z.re) : |z.arg| ≤ |z.im| / z.re := by
  refine (Real.le_tan (abs_nonneg _) (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl p))).trans ?_
  obtain e | e := abs_choice z.arg
  · grw [e, Complex.tan_arg, ← le_abs_self]
  · grw [e, Real.tan_neg, Complex.tan_arg, ← neg_le_abs, neg_div]

theorem Fresh.above_le (H : 𝓛.Fresh k σ) {v : ℝ} (p : 0 < v) {b : ℤ} (l : 1 ≤ b) (θ : ℝ) (E : C) :
    (𝓛.line k (v * Complex.I) σ).above (θ + v / b) ((Pi.single k b : ι → ℤ) +ᵥ E) ≤ (b + v + 1) * (σ.above θ E + σ.above θ (step k +ᵥ E)) := by
  have l : (1 : ℝ) ≤ b := mod_cast l
  have m : v * Complex.I + b ∈ weights := .inl (by simpa using p)
  have : (v * Complex.I + b).arg ≤ v / b := by simpa [abs_of_pos p] using le_of_abs_le (abs_arg_le (z := v * Complex.I + b) (by simp; omega))
  have := arg_one_sub_nonpos m; have := Angles.arg_nonneg m
  grw [← twist_above (𝓛 := 𝓛), H.twist_line (by simpa using p), above_le_above (blend_le H.pair m), add_above, smul_above, smul_above, mul_add]
  apply add_le_add <;> refine mul_le_mul ((Complex.norm_le_abs_re_add_abs_im _).trans ?_) (σ.above_anti _ (by linarith)) (above_nonneg ..)
    (by linarith) <;> simp <;> grind

theorem Fresh.below_le (H : 𝓛.Fresh k σ) {v : ℝ} (p : 0 < v) {b : ℤ} (l : 1 ≤ b) (θ : ℝ) (E : C) :
    (𝓛.line k (v * Complex.I) σ).below (θ + -(v / b)) ((Pi.single k (-b) : ι → ℤ) +ᵥ E) ≤ (b + v + 1) * (σ.below θ E + σ.below θ (step k +ᵥ E)) := by
  have l : (1 : ℝ) ≤ b := mod_cast l
  have m : v * Complex.I + (-b : ℤ) ∈ weights := .inl (by simpa using p)
  have : |(1 - (v * Complex.I + (-b : ℤ))).arg| ≤ v / b := (abs_arg_le (by simp; linarith)).trans (by gcongr <;> simp [abs_of_pos p])
  have := neg_le_of_abs_le this; have := arg_one_sub_nonpos m; have := Angles.arg_nonneg m
  grw [← twist_below (𝓛 := 𝓛), H.twist_line (by simpa using p), below_le_below (blend_le H.pair m), add_below, smul_below, smul_below, mul_add]
  apply add_le_add <;> refine mul_le_mul ((Complex.norm_le_abs_re_add_abs_im _).trans ?_) (σ.below_mono _ (by linarith)) (below_nonneg ..)
    (by linarith) <;> simp <;> grind

theorem sum_corners_insert {R : Type*} [AddCommMonoid R] {s : Finset ι} (n : k ∉ s) (f : Finset ι → C → R) (E : C) :
    ∑ c ∈ (insert k s).powerset, f c ((corner c : ι → ℤ) +ᵥ E) =
      ∑ c ∈ s.powerset, f c ((corner c : ι → ℤ) +ᵥ E) + ∑ c ∈ s.powerset, f (insert k c) ((corner c : ι → ℤ) +ᵥ step k +ᵥ E) := by
  rw [sum_powerset_insert n]
  congr 1
  refine sum_congr rfl fun c m => ?_
  rw [vadd_vadd]
  congr 2; ext j; simp only [corner, Pi.add_apply, Pi.single_apply]; grind

variable (𝓛) in
def tower (v : ι → ℝ) : List ι → Angles C
  | [] => 𝓛.base
  | k :: l => 𝓛.line k (v k * Complex.I) (tower v l)

section
variable {v : ι → ℝ} (h : ∀ k, 0 < v k) {l : List ι}
include h

omit [DecidableEq ι] in
theorem mem_weights (k : ι) : v k * Complex.I ∈ weights := .inl (by simpa using h k)

theorem fresh_tower (n : (k :: l).Nodup) : 𝓛.Fresh k (𝓛.tower v l) := by
  induction l generalizing k with
  | nil => exact ⟨𝓛.cuts, fun z => by simpa [tower] using z 0 rfl⟩
  | cons j l ih => exact (ih (by grind)).line (ih n.of_cons) (by grind) (mem_weights h j)

theorem tower_cuts : ∀ {l : List ι}, l.Nodup → (𝓛.tower v l).HasCuts
  | [], _ => 𝓛.cuts
  | k :: _, n => blend_cuts (fresh_tower h n).pair (mem_weights h k)

theorem tower_perm {l'} (p : l.Perm l') (n : l.Nodup) : 𝓛.tower v l = 𝓛.tower v l' := by
  induction p with
  | nil => rfl
  | cons k _ ih => rw [tower, tower, ih n.of_cons]
  | swap k j l => exact (fresh_tower h (by grind)).line_comm (fresh_tower h n.of_cons) (by grind) (mem_weights h j) (mem_weights h k)
  | trans p _ f g => rw [f n, g (p.nodup n)]

theorem tower_Z (n : l.Nodup) (E : C) : (𝓛.tower v l).Z E = ∑ c ∈ l.toFinset.powerset,
    (∏ k ∈ l.toFinset, if k ∈ c then v k * Complex.I else 1 - v k * Complex.I) * 𝓛.base.Z ((corner c : ι → ℤ) +ᵥ E) := by
  induction l generalizing E with
  | nil => simp [tower, show (corner ∅ : ι → ℤ) = 0 from rfl]
  | cons k l ih =>
    have m : k ∉ l.toFinset := by simpa using n.notMem
    rw [tower, blend_Z (fresh_tower h n).pair (mem_weights h k), twist_Z, ih n.of_cons, ih n.of_cons, List.toFinset_cons,
      sum_corners_insert m fun c E => (∏ k ∈ insert k l.toFinset, if k ∈ c then v k * Complex.I else 1 - v k * Complex.I) * 𝓛.base.Z E]
    simp only [mul_sum, prod_insert m, ← mul_assoc]
    congr 1 <;> refine sum_congr rfl fun c _ => congr($(by grind) * $(prod_congr rfl (by grind)) * _)

theorem tower_le (f : Angles C → ℝ → C → ℝ) (x M : ι → ℝ) (b : ι → ℤ) (p : ∀ k, 0 ≤ M k) (H : ∀ k σ, 𝓛.Fresh k σ → ∀ θ E,
      f (𝓛.line k (v k * Complex.I) σ) (θ + x k) ((Pi.single k (b k) : ι → ℤ) +ᵥ E) ≤ M k * (f σ θ E + f σ θ (step k +ᵥ E)))
    (n : l.Nodup) (θ : ℝ) (E : C) : f (𝓛.tower v l) (θ + ∑ k ∈ l.toFinset, x k) ((∑ k ∈ l.toFinset, Pi.single k (b k) : ι → ℤ) +ᵥ E) ≤
      (∏ k ∈ l.toFinset, M k) * ∑ c ∈ l.toFinset.powerset, f 𝓛.base θ ((corner c : ι → ℤ) +ᵥ E) := by
  induction l generalizing E with
  | nil => simp [tower, show (corner ∅ : ι → ℤ) = 0 from rfl]
  | cons k l ih =>
    have m : k ∉ l.toFinset := by simpa using n.notMem
    rw [tower, List.toFinset_cons, sum_corners_insert m fun _ => f 𝓛.base θ, sum_insert m, sum_insert m, prod_insert m, add_vadd,
      add_comm (x k), ← add_assoc]
    grw [H k _ (fresh_tower h n), vadd_comm (step k)]
    linear_combination mul_le_mul_of_nonneg_left (add_le_add (ih n.of_cons E) (ih n.of_cons (step k +ᵥ E))) (p k)

end

end Lines

variable {C ι : Type*} [Triangles C] [Fintype ι] [DecidableEq ι] [AddAction (ι → ℤ) C]

open Finset in
theorem Lines.exists_isWide (𝓛 : Lines C ι) {v : ι → ℝ} (h : 1 ≤ v) : ∃ σ, 𝓛.IsWide v σ := by
  have p k : 0 < v k := one_pos.trans_le (h k)
  have n := (univ : Finset ι).nodup_toList
  have q {b : ι → ℤ} (l : 1 ≤ b) k : 0 ≤ b k + v k + 1 := by linarith [p k, show (1 : ℝ) ≤ b k from mod_cast l k]
  refine ⟨𝓛.tower v univ.toList, tower_cuts p n, fun E => by simp [tower_Z p n, multiaffineInterpolant], fun {a β} l => ?_, fun {b} l θ E => ?_,
    fun {b} l θ E => ?_⟩
  · have H k : 𝓛.Turns (𝓛.tower v univ.toList) (Pi.single k (a k)) (10 * (|a k| / v k)) := by
      have e := List.perm_cons_erase (mem_toList.2 (mem_univ k))
      rw [tower_perm p e n, mul_div_left_comm]
      exact (fresh_tower p (e.nodup n)).turns (h k) _
    have H := Turns.sum H univ
    rw [univ_sum_single, ← mul_sum] at H
    obtain ⟨M, -, H⟩ := H _ (sub_pos.2 l)
    exact ⟨M, fun θ E => ⟨(H θ _ E).2 (by linarith), (H θ _ E).1 (by linarith)⟩⟩
  · simpa [univ_sum_single] using tower_le (𝓛 := 𝓛) p Angles.above _ _ b (q l) (fun k _ H => H.above_le (p k) (l k)) n θ E
  · have := tower_le (𝓛 := 𝓛) p Angles.below _ _ (-b) (q l) (fun k _ H => H.below_le (p k) (l k)) n θ E
    rwa [toList_toFinset, univ_sum_single, sum_neg_distrib, powerset_univ] at this

end SteinbergRankThree.Picard.Slices
