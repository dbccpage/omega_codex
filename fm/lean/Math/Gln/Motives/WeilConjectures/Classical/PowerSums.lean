import Mathlib

open Asymptotics Filter
open scoped Classical

namespace Weil
variable {α : Type*} {s : Finset α} {z b : α → ℂ} {g : ℕ → ℂ}

section
variable (hg : ∀ n, g n = ∑ j ∈ s, b j * z j ^ n) (inj : Set.InjOn z s) {r : α} (hr : r ∈ s)
  (hb : b r ≠ 0) (hz : z r ≠ 0)
include hg inj hr hb hz

theorem exists_pow_eq_sum :
    ∃ P : Polynomial ℂ, ∀ n, z r ^ n = ∑ k ∈ P.support, P.coeff k * g (n + k + 1) := by
  let P := Lagrange.interpolate s z (if · = r then (b r * z r)⁻¹ else 0)
  refine ⟨P, fun n ↦ ?_⟩
  calc _ = ∑ j ∈ s, b j * z j ^ (n + 1) * P.eval (z j) := by
        simp +contextual [P, -Lagrange.interpolate_apply, Lagrange.eval_interpolate_at_node _ inj,
          hr, pow_succ, field]
    _ = _ := by
        simp [hg, P.eval_eq_sum, P.sum_def, Finset.mul_sum, Finset.sum_comm (s := s), pow_add]
        ac_rfl

theorem not_isLittleO_powerSum : ¬g =o[atTop] (‖z r‖ ^ ·) := by
  intro small
  obtain ⟨P, hP⟩ := exists_pow_eq_sum hg inj hr hb hz
  have powers : (z r ^ · : ℕ → ℂ) =o[atTop] (z r ^ ·) := by
    nth_rw 1 [funext hP]
    refine .fun_sum fun k _ ↦ .const_mul_left ?_ _
    simpa [pow_add, mul_comm, isLittleO_const_mul_right_iff, hz, Function.comp_def, ← norm_pow,
      add_assoc] using small.comp_tendsto (tendsto_add_atTop_nat (k + 1))
  exact isLittleO_irrefl (.of_forall (by simp [hz])) powers

end

theorem norm_le_of_powerSum {s : Multiset ℂ} {C R : ℝ} (hR : 0 ≤ R)
    (bound : ∀ n ≠ 0, ‖(s.map (· ^ n)).sum‖ ≤ C * R ^ n) : ∀ ω ∈ s, ‖ω‖ ≤ R := by
  intro ω hω
  by_contra! lt
  have big : (fun n ↦ ∑ j ∈ s.toFinset, s.count j * j ^ n) =O[atTop] (R ^ ·) :=
    .of_bound C <| (eventually_ne_atTop 0).mono <| by
      simpa [Finset.sum_multiset_map_count, abs_of_nonneg hR] using bound
  exact not_isLittleO_powerSum (fun _ ↦ rfl) (Set.injOn_id _) (Multiset.mem_toFinset.2 hω)
    (by simp [hω]) (norm_pos_iff.1 (hR.trans_lt lt))
    (big.trans_isLittleO (isLittleO_pow_pow_of_lt_left hR lt))

end Weil
