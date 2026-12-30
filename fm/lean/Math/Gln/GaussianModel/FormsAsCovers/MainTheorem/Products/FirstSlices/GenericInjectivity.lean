import Gln.GaussianModel.QuaternionForms.Length.Gauge
import Mathlib.Order.Filter.Cocardinal
import Mathlib.Tactic

namespace FormsAsCovers.Summit.Products.First

open QuaternionForms Finset Filter
open scoped ENNReal

variable {R τ : Type} [Ring R] (G : Gauge R) {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module R (V n)] {f : τ → ∀ n, V n →ₗ[R] V (n + 1)}
  (fin : ∀ n, G (⊤ : Submodule R (V n)) ⊥ ≠ ∞) (closed : ∀ n, G.Closed (⊥ : Submodule R (V n))) (comm : ∀ s t n v, f s (n + 1) (f t n v) = f t (n + 1) (f s n v))

include fin closed comm in
theorem eventually_injective {r : ℕ} (none : ∀ s : Finset τ, #s = r → ∀ n v, (∀ t ∈ s, f t n v = 0) → v = 0) : ∀ᶠ t in cocountable, ∀ n, Function.Injective (f t n) := by
  classical
  suffices ∀ j (s : Finset τ), #s + j = r → ∀ᶠ t in cocountable, ∀ n v, (∀ u ∈ insert t s, f u n v = 0) → v = 0 from
    (this r ∅ (by simp)).mono fun t h n => (injective_iff_map_eq_zero _).2 fun v z => h n v (by simpa)
  intro j
  induction j with
  | zero => exact fun s e => .of_forall fun t n v z => none s e n v fun u m => z u (mem_insert_of_mem m)
  | succ j ih =>
    intro s e
    let K (t n) : Submodule R (V n) := ⨅ u ∈ insert t s, (f u n).ker
    have mem {t n v} : v ∈ K t n ↔ ∀ u ∈ insert t s, f u n v = 0 := by simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]
    have small (n k : ℕ) : ∀ᶠ t in cocountable, G (K t n) ⊥ ≤ (k : ℝ≥0∞)⁻¹ := by
      by_contra! bad
      have many (m : ℕ) : ∃ T : Finset τ, #T = m ∧ (∀ t ∈ T, t ∉ s) ∧ m * (k : ℝ≥0∞)⁻¹ ≤ G (⨆ t ∈ T, K t n) ⊥ ∧
          ∀ n (v : τ → V n), (∀ t ∈ T, v t ∈ K t n) → ∑ t ∈ T, v t = 0 → ∀ t ∈ T, v t = 0 := by
        induction m with
        | zero => exact ⟨∅, by simp⟩
        | succ m h =>
          obtain ⟨T, rfl, out, big, ind⟩ := h
          obtain ⟨t, large, inj, new⟩ := (bad.and_eventually (((eventually_all_finset T).2 fun u m => ih (insert u s)
            (by rw [card_insert_of_notMem (out u m)]; omega)).and (mem_cocountable.2 (compl_compl (↑(s ∪ T) : Set τ) ▸ (s ∪ T).countable_toSet)))).exists
          replace new : t ∉ s ∧ t ∉ T := not_or.1 (mem_union.not.1 new)
          have key n (v : τ → V n) (h : ∀ u ∈ T, v u ∈ K u n) (z : ∑ u ∈ T, v u ∈ K t n) (u) (m : u ∈ T) : v u = 0 :=
            inj u m n _ (forall_mem_insert .. |>.2 ⟨ind _ (f t n <| v ·) (fun u m => mem.2 fun w i => by rw [comm, mem.1 (h u m) w i, map_zero])
              (by rw [← map_sum, mem.1 z t (mem_insert_self ..)]) u m, mem.1 (h u m)⟩)
          refine ⟨insert t T, card_insert_of_notMem new.2, (forall_mem_insert ..).2 ⟨new.1, out⟩, ?_, fun n v h z => ?_⟩
          · have d : K t n ⊓ ⨆ u ∈ T, K u n = ⊥ := eq_bot_iff.2 fun _ ⟨a, b⟩ => by
              obtain ⟨v, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum ..).1 b
              exact sum_eq_zero (key n (v ·) (fun u _ => (v u).2) a)
            rw [Finset.iSup_insert, sup_comm, G.sup_left, sup_bot_eq, ← G.self_inf (K t n), d, Nat.cast_succ, add_one_mul]
            exact add_le_add big large.le
          · rw [forall_mem_insert] at h ⊢
            rw [sum_insert new.2] at z
            have := key n v h.2 (eq_neg_of_add_eq_zero_right z ▸ neg_mem h.1)
            exact ⟨by rwa [sum_eq_zero this, add_zero] at z, this⟩
      obtain ⟨m, l⟩ := ENNReal.exists_nat_mul_gt (a := (k : ℝ≥0∞)⁻¹) (by simp) (fin n)
      obtain ⟨T, -, -, big, -⟩ := many m
      exact l.not_ge (big.trans (G.mono_left le_top))
    have := CardinalInterFilter.toCountableInterFilter (cocountable (α := τ)) Cardinal.aleph0_lt_aleph_one
    filter_upwards [eventually_countable_forall.2 fun n => eventually_countable_forall.2 (small n)] with t h n v z
    exact closed n (by_contra fun p => let ⟨k, l⟩ := ENNReal.exists_inv_nat_lt p; l.not_ge (h n k)) (mem.2 z)

end FormsAsCovers.Summit.Products.First
