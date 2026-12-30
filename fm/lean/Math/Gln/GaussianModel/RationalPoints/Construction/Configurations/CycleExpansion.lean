import Gln.GaussianModel.RationalPoints.Construction.Configurations.Determinant
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Dynamics.PeriodicPts.Lemmas

noncomputable section
namespace GaussianFoundations.Points.Construction.WeightedConfiguration.DeterminantCycleExpansion
open Finset Equiv
open Function (update minimalPeriod)
variable {A I : Type*} [Ring A] {σ : Perm I} {M : I → I → A} {c i j k : I} {a : A}

def path (σ : Perm I) (M : I → I → A) : ℕ → I → A
  | 0, _ => 1
  | n + 1, k => M k (σ k) * path σ M n (σ k)

def cycle (σ : Perm I) (M : I → I → A) (j : I) : A := path σ M (minimalPeriod σ j) j

inductive Walk (σ : Perm I) (M : I → I → A) (j : I) : I → A → Prop
  | last {k : I} : σ k = j → Walk σ M j k (M k (σ k))
  | step {k : I} {a : A} : σ k ≠ j → Walk σ M j (σ k) a → Walk σ M j k (M k (σ k) * a)

theorem Walk.cycle_eq (h : Walk σ M j j a) : cycle σ M j = a := by
  suffices ∀ {k}, Walk σ M j k a → ∃ n, IsLeast {n | σ^[n + 1] k = j} n ∧ path σ M (n + 1) k = a by
    obtain ⟨n, ⟨p : Function.IsPeriodicPt .., l⟩, rfl⟩ := this h
    obtain ⟨m, e⟩ := Nat.exists_eq_add_one.2 (p.minimalPeriod_pos n.succ_pos)
    rw [cycle, (p.minimalPeriod_le n.succ_pos).antisymm (e ▸ Nat.succ_le_succ (l (show σ^[m + 1] j = j from e ▸ Function.iterate_minimalPeriod)))]
  clear h; intro k h
  induction h with
  | last e => exact ⟨0, ⟨e, fun _ _ => Nat.zero_le _⟩, mul_one _⟩
  | step n _ ih =>
    obtain ⟨m, l, rfl⟩ := ih
    exact ⟨m + 1, ⟨l.1, by rintro (_ | r) e; exacts [(n e).elim, Nat.succ_le_succ (l.2 e)]⟩, rfl⟩

theorem walk_cycle [Finite I] (σ : Perm I) (M : I → I → A) (j) : Walk σ M j j (cycle σ M j) := by
  have h (n k) (e : σ^[n + 1] k = j) : ∃ a, Walk σ M j k a := by
    induction n generalizing k with
    | zero => exact ⟨_, .last e⟩
    | succ n ih => exact (em (σ k = j)).elim (⟨_, .last ·⟩) fun d => (ih _ e).elim fun _ h => ⟨_, .step d h⟩
  obtain ⟨_ | n, p, e⟩ := σ.injective.mem_periodicPts j
  exacts [by simp at p, (h n j e).elim fun _ h => h.cycle_eq ▸ h]

variable [LinearOrder I]

theorem cycle_swap [Finite I] (fix : σ c = c) (n : i ≠ c) (m : j ≠ c) : cycle (σ * swap i c) M j = cycle σ (update M i fun l => M i c * M c l) j := by
  suffices ∀ {k a}, Walk σ (update M i fun l => M i c * M c l) j k a → k ≠ c → Walk (σ * swap i c) M j k a from (this (walk_cycle ..) m).cycle_eq
  have last := @Walk.last _ _ _ (σ * swap i c) M j; have step := @Walk.step _ _ _ (σ * swap i c) M j
  have first {a} (h : Walk (σ * swap i c) M j c a) : Walk (σ * swap i c) M j i (M i c * a) := by simpa [fix, m.symm, h] using @step i a
  intro k a h d
  induction h with
  | @last k e =>
    rcases eq_or_ne k i with rfl | q
    · simpa using first (last (by simpa))
    · simpa [swap_apply_of_ne_of_ne q d, e, q] using @last k
  | @step k a e _ ih =>
    replace ih := ih (fix ▸ σ.injective.ne d)
    rcases eq_or_ne k i with rfl | q
    · simpa [mul_assoc] using first (step (a := a) (by simpa) (by simpa))
    · simpa [swap_apply_of_ne_of_ne q d, e, q, ih] using @step k a

def Leads (σ : Perm I) (j : I) : Prop := ∀ n, j ≤ σ^[n] j

theorem leads_swap (fix : σ c = c) (l : j < c) : Leads (σ * swap i c) j ↔ Leads σ j := by
  have h (σ : Perm I) : Leads σ j ↔ ∃ P : I → Prop, P j ∧ ∀ k, P k → j ≤ k ∧ P (σ k) :=
    ⟨fun h => ⟨(∃ n, σ^[n] j = ·), ⟨0, rfl⟩, by rintro _ ⟨n, rfl⟩; exact ⟨h n, n + 1, Function.iterate_succ_apply' ..⟩⟩,
      fun ⟨P, p, h⟩ n => (h _ (Set.MapsTo.iterate (s := {k | P k}) (fun k p => (h k p).2) n p)).1⟩
  have inj (k) : σ k = c ↔ k = c := σ.injective.eq_iff' fix
  simp only [h, Perm.mul_apply, swap_apply_def]
  exact ⟨fun ⟨P, p, h⟩ => ⟨fun k => P k ∧ k ≠ c, ⟨p, l.ne⟩, fun k p => by have := h k; have := h c; grind⟩,
    fun ⟨P, p, h⟩ => ⟨fun k => if k = c then P i else P k, by grind, fun k p => by have := h k; have := h i; grind⟩⟩

variable [Fintype I] [Algebra ℝ A] (T : Zeros.ThetaDivisorTraces.Trace A)

open Classical in
theorem det_eq_sum (s : Finset I) (M : I → I → A) :
    det T s M = ∑ σ : Perm I with ∀ k ∉ s, σ k = k, (Perm.sign σ : ℤ) * ∏ j ∈ s with Leads σ j, T.t (cycle σ M j) := by
  simp only [prod_filter]
  induction s using Finset.induction_on_max generalizing M with
  | empty => rw [sum_eq_single_of_mem 1 (by simp) (by simp +contextual [Equiv.ext_iff])]; simp
  | insert c s l ih =>
    have n : c ∉ s := fun m => (l c m).false
    have split (f : Perm I → ℝ) : ∑ σ : Perm I with ∀ k ∉ insert c s, σ k = k, f σ = ∑ i ∈ insert c s, ∑ σ : Perm I with ∀ k ∉ s, σ k = k, f (σ * swap i c) := by
      rw [← sum_product']
      refine sum_nbij' (fun σ => (σ.symm c, σ * swap (σ.symm c) c)) (fun p => p.2 * swap p.1 c) (fun σ h => ?_) (fun p h => ?_) (by simp) (fun p h => ?_) (by simp)
      · have := σ.apply_symm_apply c
        simp only [mem_product, mem_filter, Perm.mul_apply, swap_apply_def] at h ⊢; grind
      · simp only [mem_product, mem_filter, Perm.mul_apply, swap_apply_def] at h ⊢; grind
      · have : (p.2 * swap p.1 c).symm c = p.1 := (symm_apply_eq _).2 (by simp [(mem_filter.1 (mem_product.1 h).2).2 c n])
        simp [this]
    rw [split, sum_insert n, det_insert T n, ih, der, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · refine sum_congr rfl fun σ h => ?_
      have fix := (mem_filter.1 h).2 c n
      have a : Leads σ c := fun n => (Function.iterate_fixed fix n).ge
      simp [← Perm.one_def, prod_insert n, a, (Walk.last (M := M) fix).cycle_eq, fix, mul_left_comm]
    refine sum_congr rfl fun i a => ?_
    rw [ih, ← sum_neg_distrib]
    refine sum_congr rfl fun σ h => ?_
    have out := (mem_filter.1 h).2; have fix := out c n
    have no : ¬Leads (σ * swap i c) c := fun h => (h 1).not_gt (by simpa using l (σ i) (by_contra fun k => k (by rwa [σ.injective (out _ k)])))
    simp +contextual [prod_insert n, no, leads_swap fix (l _ _), cycle_swap fix (l i a).ne (l _ _).ne, (l i a).ne]

end GaussianFoundations.Points.Construction.WeightedConfiguration.DeterminantCycleExpansion
