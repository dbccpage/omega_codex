import Gln.GaussianModel.Ramanujan.Labels.Digits.ConditionalEntropy
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Data.ZMod.Basic

noncomputable section

namespace RamanujanBound.Labels.Digits
open Entropy Finset Real

def Near (q d : ℕ) (y : ℤ) : Prop := ∃ z : ℤ, |z| ≤ d ∧ ↑q ∣ y + z

variable {q d : ℕ} {y z : ℤ}

theorem lt_of_not_near (pos : 0 < q) (h : ¬Near q d y) : d < y % q ∧ y % q + d < q := by
  have a := Int.emod_nonneg y (b := q) (by omega)
  have b := Int.emod_lt_of_pos y (b := q) (by omega)
  have c := Int.emod_add_mul_ediv y q
  constructor <;> contrapose! h
  · exact ⟨-(y % q), abs_le.2 (by omega), y / q, by omega⟩
  · exact ⟨q - y % q, abs_le.2 (by omega), y / q + 1, by linarith⟩

theorem div_of_not_near (pos : 0 < q) (h : ¬Near q d y) (l : |z - y| ≤ d) : z / q = y / q := by
  have a := lt_of_not_near pos h
  have c := Int.emod_add_mul_ediv y q
  rw [abs_le] at l
  exact ((Int.ediv_emod_unique (r := y % q + z - y) (by omega)).2 (by omega)).1

theorem probability_near_le_div {M : ℕ} (pos : 0 < M) (h : q ∣ M) (d : ℕ) (c : ℤ) : pr (fun x : Fin M => Near q d (x + c)) ≤ (2 * d + 1) / q := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨hq, hm⟩ : 0 < q ∧ 0 < m := by simpa using pos
  have one (c : ℤ) : pr (fun x : Fin (q * m) => (q : ℤ) ∣ x + c) ≤ 1 / q := by
    have := Nat.card_le_card_of_injective (fun x : {x : Fin (q * m) // (q : ℤ) ∣ x.1 + c} => (⟨x.1.1 / q, Nat.div_lt_of_lt_mul x.1.2⟩ : Fin m))
      fun x y e => Subtype.ext <| Fin.ext <| Nat.ext_div_modEq (n := q) (Fin.mk.inj e) (Nat.modEq_of_dvd (by simpa using y.2.sub x.2))
    rw [probability_eq_card_div]; grw [this]; apply le_of_eq; simp; field_simp
  refine (probability_mono (F := fun x => ∃ z : Icc (-d : ℤ) d, (q : ℤ) ∣ x.1 + (c + z))
    fun x ⟨z, l, h⟩ => ⟨⟨z, mem_Icc.2 (abs_le.1 l)⟩, by rwa [← add_assoc]⟩).trans ?_
  grw [probability_exists_le_sum]
  refine (sum_le_sum fun (z : Icc (-d : ℤ) d) _ => one (c + z)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_coe, Int.card_Icc, show ((d : ℤ) + 1 - -d).toNat = 2 * d + 1 by omega]; simp [div_eq_mul_inv]

structure Base (F : Type) [NormedField F] (b : ℕ) where
  two_le : 2 ≤ b
  cut : ℕ → F → F
  dig : ℕ → F → ZMod b
  unit : ℕ → F
  scale : ℕ → F
  cut_succ (j x) : cut (j + 1) x = cut j x + (dig j x).val * unit j
  norm_sub (j x) : ‖x - cut j x‖ ≤ 1 / b ^ j
  of_succ {j x y} : cut (j + 1) x = cut (j + 1) y → cut j x = cut j y ∧ dig j x = dig j y
  digitAdd (j x) (k : ℕ) : dig j (x + k * unit j) = dig j x + k
  count (j z) {ρ : ℝ} : 1 ≤ ρ → ∃ s : Finset F, #s ≤ 4 * ρ ∧ ∀ x, ‖x - z‖ ≤ ρ / b ^ j → cut j x ∈ s
  measurable (j z) : @MeasurableSet F (borel F) {x | cut j x = z}
  norm_scale {M : ℕ} {x : ℤ} : |x| ≤ M → ‖scale M * x‖ ≤ 1
  free {M q n : ℕ} : M = q * b ^ n → ∃ f : Fin M → Fin q, ∀ t (x y : Fin M), f x = f y →
    cut n (scale M * x.1 + t) - cut 0 (scale M * x.1 + t) = cut n (scale M * y.1 + t) - cut 0 (scale M * y.1 + t) → x = y
  edge {M q j : ℕ} (t : F) : 0 < q → M = q * b ^ j → ∃ c : ℤ, ∀ (d x : ℕ) z, ¬Near q d (x + c) → ‖z - (scale M * x + t)‖ ≤ d / M →
    cut j z = cut j (scale M * x + t)
  ultra [IsUltrametricDist F] {j x y} : ‖x - y‖ ≤ 1 / b ^ j → cut j x = cut j y

namespace Base
variable {F X : Type} [NormedField F] [Fintype X] {b : ℕ} (B : Base F b) {i j : ℕ} {x y : F} {ρ : ℝ}
include B

theorem one_le : (1 : ℝ) ≤ b := by have := B.two_le; norm_cast; omega

theorem pos : 0 < b := by have := B.two_le; omega

theorem of_le (l : i ≤ j) (h : B.cut j x = B.cut j y) : B.cut i x = B.cut i y := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih (B.of_succ h).1

theorem norm_le (h : B.cut j x = B.cut j y) : ‖x - y‖ ≤ 2 / b ^ j := by
  rw [← sub_sub_sub_cancel_right x y (B.cut j x)]
  exact (norm_sub_le_of_le (B.norm_sub j x) (h ▸ B.norm_sub j y)).trans_eq (by ring)

theorem extra_le {f : X → F} {Q : Var X} (one : 1 ≤ ρ) (h : ∀ x y, Q.val x = Q.val y → ‖f x - f y‖ ≤ ρ / b ^ j) :
    extra (.of fun x => B.cut j (f x)) Q ≤ logb 2 (4 * ρ) := by
  rw [← Q.of_val, extra_of]
  exact given_le_of_choices (by linarith) fun x => (B.count j (f x) one).imp fun s k => ⟨k.1, fun y e => k.2 _ (h _ _ e)⟩

theorem H_le {f : X → F} (one : 1 ≤ ρ) (h : ∀ x, ‖f x‖ ≤ ρ) (j : ℕ) : (Var.of fun x => B.cut j (f x)).H ≤ logb 2 (4 * ρ) + j * logb 2 b := by
  have := B.pos
  have l : 1 ≤ ρ * b ^ j := one_le_mul_of_one_le_of_one_le one (one_le_pow₀ B.one_le)
  rw [Var.H_of, ← given_const _ (), ← logb_pow, ← logb_mul (by positivity) (by positivity), mul_assoc]
  exact given_le_of_choices (by linarith) fun _ => (B.count j 0 l).imp fun s k => ⟨k.1, fun y _ => k.2 _ (by simpa [this.ne'] using h y)⟩

end Base
end RamanujanBound.Labels.Digits
