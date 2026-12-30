import Gln.GaussianModel.Foundations.Moduli.Germ.Defs

noncomputable section
namespace GaussianFoundations.Moduli.Germ
open Set Filter Topology
variable {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] {R N a b c a' b' : ℝ} {x y : ℝ → α} {E : ℝ → ℝ → α}

theorem le_of_thin_layers {f : ℝ → ℝ} (p : 0 ≤ b) (h : ∀ s t, 0 ≤ s → s ≤ t → t ≤ b → f t ≤ f s + (t - s) ^ 2) : f b ≤ f 0 := by
  refine ge_of_tendsto (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (b ^ 2)).const_add (f 0)) ((eventually_gt_atTop 0).mono fun n q => ?_)
  have q : (0 : ℝ) < n := Nat.cast_pos.2 q
  have H (k : ℕ) (l : k ≤ n) : f (k * (b / n)) ≤ f 0 + k * (b / n) ^ 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := h (k * (b / n)) ((k + 1 : ℕ) * (b / n)) (by positivity) (by gcongr; omega) (by grw [l, mul_div_cancel₀ _ q.ne'])
      have ih := ih (by omega); push_cast at *; linarith
  convert H n le_rfl using 2 <;> field_simp

structure IsSquare (R : ℝ) (x y : ℝ → α) : Prop where
  pos : 0 < R
  anti_x : Antitone x
  anti_y : Antitone y
  x_zero : x 0 = ⊤
  y_zero : y 0 = ⊤
  rk_inf {a b : ℝ} : a ∈ Icc 0 R → b ∈ Icc 0 R → R ^ 2 * rk (x a ⊓ y b) = (R - a) * (R - b)

structure Leads (R : ℝ) (x y : ℝ → α) (c : ℝ) (E : ℝ → ℝ → α) : Prop extends IsSquare R x y where
  nonneg : 0 ≤ c
  le {a b : ℝ} : 0 ≤ a → 0 ≤ b → E a b ≤ E 0 0 ⊓ x a ⊓ y b
  binomial {a b a' b' : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ a' → 0 ≤ b' → a' + b' < c → E a b ≤ x (a + a') ⊔ y (b + b')
  law {a b b' : ℝ} : 0 ≤ a → 0 ≤ b → b ≤ b' → R ^ 2 * exc (E 0 b) (E a b ⊔ E 0 b') ≤ a * (b' - b)
  lead {a b b' : ℝ} : 0 ≤ a → 0 ≤ b → b ≤ b' → b' ≤ R → (R - a - c) * (b' - b) ≤ R ^ 2 * exc (E a b) (y b')

namespace IsSquare
variable (h : IsSquare R x y)
include h

theorem rk_x (m : a ∈ Icc 0 R) : R ^ 2 * rk (x a) = (R - a) * R := by simpa [h.y_zero] using h.rk_inf m ⟨le_rfl, h.pos.le⟩
theorem rk_y (m : b ∈ Icc 0 R) : R ^ 2 * rk (y b) = R * (R - b) := by simpa [h.x_zero] using h.rk_inf ⟨le_rfl, h.pos.le⟩ m
theorem x_top (l : a ≤ 0) : x a = ⊤ := top_unique (h.x_zero ▸ h.anti_x l)

theorem continuous_rk : Continuous fun a => rk (x a) := by
  have p := h.pos
  have z : x R = ⊥ := by simpa [p.ne'] using h.rk_x ⟨p.le, le_rfl⟩
  have e a : rk (x a) = (R - max 0 (min a R)) * R / R ^ 2 := by
    rw [← h.rk_x ⟨le_max_left .., by simp [p.le]⟩, mul_div_cancel_left₀ _ (by positivity)]
    obtain l | l := le_total a 0
    · simp [l, h.x_top]
    obtain k | k := le_total a R
    · simp [l, k]
    · simpa [k, p.le, z] using h.anti_x k
  simp only [e]; fun_prop

theorem layer (l : a ≤ R) (p : 0 ≤ b) (k : b ≤ b') (k' : b' ≤ R) : a * (b' - b) ≤ R ^ 2 * exc (y b) (x a ⊔ y b') := by
  obtain q | q := le_total a 0
  · simp only [h.x_top q, top_sup_eq, excess_eq_zero₂.2 le_top]; nlinarith
  have m : b ∈ Icc 0 R := ⟨p, k.trans k'⟩; have m' : b' ∈ Icc 0 R := ⟨p.trans k, k'⟩; have := h.anti_y k
  rw [exc, show y b ⊔ (x a ⊔ y b') = x a ⊔ y b by order]
  linear_combination R ^ 2 * (rk_sup_add_inf (x a) (y b') - rk_sup_add_inf (x a) (y b)) + h.rk_inf ⟨q, l⟩ m - h.rk_inf ⟨q, l⟩ m' - h.rk_y m + h.rk_y m'

end IsSquare

namespace Leads
variable (h : Leads R x y c E)
include h

theorem layer_le (p : 0 ≤ b) (k : b ≤ b') (k' : b' ≤ R) : R ^ 2 * exc (y b) (E 0 b ⊔ y b') ≤ c * (b' - b) := by
  have := h.lead le_rfl p k k'
  rw [excess_of_ge₂ (sup_le ((h.le le_rfl p).trans inf_le_right) (h.anti_y k))]; unfold exc at this
  linarith [h.rk_y ⟨p, k.trans k'⟩, h.rk_y ⟨p.trans k, k'⟩]

theorem sq_mul_corank_le (p : 0 ≤ b) (l : b ≤ R) : R ^ 2 * latticeCorank (E 0 0 ⊔ y b) ≤ c * b := by
  have := h.lead le_rfl le_rfl p l; unfold exc latticeCorank at *; linarith [h.rk_y ⟨p, l⟩]

theorem orders (m : a ∈ Icc 0 R) (m' : b ∈ Icc 0 R) (s : R ^ 2 * latticeCorank (E 0 0 ⊔ x a) ≤ c * a) :
    R ^ 2 * latticeCorank (x a ⊓ y b ⊔ E 0 0) ≤ (a + b) * c := by
  have l := h.le m.1 le_rfl
  have k : exc (x a) (x a ⊓ y b ⊔ E 0 0) ≤ exc (x a) (x a ⊓ y b ⊔ E a 0) := excess_mono₃ le_rfl (by order)
  have e := rk_sup_add_inf (x a ⊓ y b) (E a 0)
  have := h.lead m.1 le_rfl m'.1 m'.2
  rw [exc, excess_of_ge₂ (by order), show x a ⊔ (x a ⊓ y b ⊔ E 0 0) = E 0 0 ⊔ x a by order] at k
  rw [show x a ⊓ y b ⊓ E a 0 = E a 0 ⊓ y b by order] at e; rw [excess_eq_rank_sub_rank_inf₂] at this; unfold latticeCorank at *
  linear_combination R ^ 2 * (k - e) + s + this + h.rk_x m - h.rk_inf m m'

end Leads

variable [CompleteSpace α]

private def σ (x y : ℝ → α) (N : ℝ) : α := Flag.glb fun a => x a ⊔ y (N - a)

private theorem σ_le (h : IsSquare R x y) (l : a + b ≤ N) : σ x y N ≤ x a ⊔ y b :=
  (Flag.glb_le _ a).trans (sup_le_sup_left (h.anti_y (by linarith)) _)

namespace Leads
variable (h : Leads R x y c E)
include h

private theorem le_σ (p : 0 ≤ a) (q : 0 ≤ b) (l : N ≤ a + b + c) : E a b ≤ σ x y N := Flag.le_glb fun s => by
  have e := h.le p q
  have H t (k : t < s) : E a b ≤ x t ⊔ y (N - s) := by
    obtain i | i := le_total t a
    · have := h.anti_x i; order
    obtain j | j := le_total (N - s) b
    · have := h.anti_y j; order
    simpa using h.binomial p q (sub_nonneg.2 i) (sub_nonneg.2 j) (by linarith)
  have T := ((h.continuous_rk.tendsto s).sub_const (rk (x s))).mono_left (nhdsWithin_le_nhds (s := Iio s))
  refine excess_eq_zero₂.1 (le_antisymm (ge_of_tendsto (sub_self (rk (x s)) ▸ T) (eventually_nhdsWithin_of_forall fun t k => ?_)) (exc_nonneg ..))
  grw [H t k, excess_sup_right_le, excess_of_ge₂ (h.anti_x (le_of_lt k))]

private theorem inf_le_σ (p : 0 ≤ b) (l : c + b ≤ N) (l' : N ≤ R) : E 0 0 ⊓ (y b ⊔ σ x y N) ≤ E 0 b ⊔ σ x y N := by
  have := h.nonneg; set Z := σ x y N
  have H := le_of_thin_layers (f := fun b => R ^ 2 * (exc (E 0 0) (E 0 b ⊔ Z) - exc (E 0 0) (y b ⊔ Z))) p fun s t q k k' => by
    have e := h.le le_rfl q; have a := h.anti_y k
    have z : E (N - c - s) s ≤ Z := h.le_σ (by linarith) q (by linarith)
    have z' : Z ≤ x (N - t) ⊔ y t := σ_le h.1 (by linarith)
    have h₁ : exc (E 0 0) (E 0 t ⊔ Z) ≤ exc (E 0 0) (E 0 s ⊔ Z) + exc (E 0 s) (E (N - c - s) s ⊔ E 0 t) := by
      grw [excess_triangle₄ _ (E 0 s ⊔ Z) (E 0 t ⊔ Z), ← excess_sup_right_le (E 0 s) _ Z]; gcongr _ + exc _ ?_; order
    have h₂ : exc (E 0 s) (x (N - t) ⊔ y t) ≤ exc (E 0 0) (y t ⊔ Z) - exc (E 0 0) (y s ⊔ Z) := by
      refine (excess_mono₃ (c := E 0 0 ⊓ (y s ⊔ Z)) (d := y t ⊔ Z) (by order) (by order)).trans ?_
      simp [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (sup_le_sup_right a Z)]
    have h₃ : exc (y s) (x (N - t) ⊔ y t) ≤ exc (y s) (E 0 s ⊔ y t) + exc (E 0 s) (x (N - t) ⊔ y t) := by
      grw [← excess_sup_right_le (E 0 s) _ (y t), sup_right_idem, ← excess_triangle₄]
    linear_combination R ^ 2 * (h₁ + h₂ + h₃) + h.law (a := N - c - s) (by linarith) q k + h.layer_le q k (by linarith) +
      h.layer (a := N - t) (by linarith) q k (by linarith)
  simp only [h.y_zero, top_sup_eq, excess_eq_zero₂.2 le_top, excess_eq_zero₂.2 le_sup_left, sub_self] at H
  have H := le_of_mul_le_mul_left H (pow_pos h.pos 2); rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂] at H
  exact (eq_of_le_of_rk_le (inf_le_inf_left (E 0 0) (sup_le_sup_right ((h.le le_rfl p).trans inf_le_right) Z)) (by linarith)).ge.trans inf_le_right

theorem u_below (p : 0 ≤ b) (e : a' + b' = c + b) (l : c + b ≤ R) : E 0 0 ⊓ y b ≤ x a' ⊔ y b' := by
  have := h.inf_le_σ p le_rfl l; have := h.le_σ (N := c + b) le_rfl p (by linarith); have := σ_le h.1 e.le; order

private theorem mul_le_sq_mul_latticeCorank (p : 0 ≤ b) (l : c + b ≤ R) : c * b ≤ R ^ 2 * latticeCorank (E 0 0 ⊔ y b ⊔ σ x y (c + b)) := by
  have := h.nonneg; have := RankLattice.isModular (α := α); set Z := σ x y (c + b)
  have H := le_of_thin_layers (f := fun b => c * b + R ^ 2 * rk (E 0 0 ⊔ y b ⊔ Z)) p fun s t q k k' => by
    have a := h.anti_y k
    have e : E 0 0 ⊓ (y s ⊔ Z) ≤ E 0 s ⊔ Z := h.inf_le_σ q (by linarith) l
    have z : Z ≤ x (c + s - t) ⊔ y t := σ_le h.1 (by linarith)
    have z' : E 0 s ≤ x (c + s - t) ⊔ y t := (h.le_σ le_rfl q le_rfl).trans (σ_le h.1 (by linarith))
    have m := sup_inf_assoc_of_le (E 0 0) (sup_le_sup_right a Z)
    have i : exc (y s) (x (c + s - t) ⊔ y t) ≤ exc (y s) (E 0 0 ⊔ y t ⊔ Z) := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; gcongr _ - rk ?_; order
    nth_rw 2 [exc] at i; rw [show y s ⊔ (E 0 0 ⊔ y t ⊔ Z) = E 0 0 ⊔ y s ⊔ Z by order] at i
    linear_combination R ^ 2 * i + h.layer (a := c + s - t) (by linarith) q k (by linarith)
  have r := h.rk_y ⟨le_rfl, h.pos.le⟩
  simp only [h.y_zero, sup_top_eq, top_sup_eq] at H r; unfold latticeCorank; linarith

theorem sq_mul_latticeCorank_eq (p : 0 ≤ b) (l : c + b ≤ R) : R ^ 2 * latticeCorank (E 0 0 ⊔ y b) = c * b :=
  (h.sq_mul_corank_le p (by linarith [h.nonneg])).antisymm ((h.mul_le_sq_mul_latticeCorank p l).trans (by unfold latticeCorank; gcongr _ * (_ - rk ?_); exact le_sup_left))

theorem x_below (p : 0 ≤ b') (e : c + b' = a + b) (l : a + b ≤ R) : x a ⊓ y b ≤ E 0 0 ⊔ y b' := by
  have k := le_of_mul_le_mul_left ((h.sq_mul_latticeCorank_eq p (e ▸ l)).trans_le (h.mul_le_sq_mul_latticeCorank p (e ▸ l))) (pow_pos h.pos 2)
  rw [eq_of_le_of_rk_le le_sup_left ((sub_le_sub_iff_left 1).1 k)]
  exact le_sup_of_le_right (Flag.le_glb fun s => (le_total s a).elim (fun i => le_sup_of_le_left (inf_le_of_left_le (h.anti_x i)))
    fun i => le_sup_of_le_right (inf_le_of_right_le (h.anti_y (by linarith))))

end Leads
end GaussianFoundations.Moduli.Germ
