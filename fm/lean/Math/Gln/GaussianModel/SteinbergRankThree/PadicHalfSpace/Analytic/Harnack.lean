import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Ultra.Basic

noncomputable section
namespace SteinbergRankThree.Half.Harnack
open Real Finset

variable {X : Type*} [MetricSpace X] {s s' δ Δ : ℝ} {a b c t : X} {Z : Set X} {T : Finset X} {m : (X → ℝ) →ₗ[ℝ] ℝ} {κ : ℝ} {N : ℕ}

def lg (s : ℝ) (t b : X) : ℝ := log (max (exp s) (dist t b))

theorem lg_eq_of_dist_le (h : dist t b ≤ exp s) : lg s t b = s := by simp [lg, h]
theorem lg_sub_lg_eq_zero_of_exp_le_dist (h : exp s ≤ dist t b) (l : s' ≤ s) : lg s t b - lg s' t b = 0 := by simp [lg, h, (exp_le_exp.2 l).trans h]
theorem truncatedLog_sub_nonneg (l : s' ≤ s) (t b : X) : 0 ≤ lg s t b - lg s' t b := by unfold lg; rw [sub_nonneg]; gcongr

theorem lg_lipschitz (l : s' ≤ s) (t b : X) : lg s t b - lg s' t b ≤ s - s' := by
  obtain h | h := le_total (dist t b) (exp s)
  · rw [lg_eq_of_dist_le h]; exact sub_le_sub_left ((le_log_iff_exp_le (by positivity)).2 le_sup_left) _
  · rwa [lg_sub_lg_eq_zero_of_exp_le_dist h l, sub_nonneg]

def ind (s : ℝ) (t b : X) : ℝ := if dist t b ≤ exp s then 1 else 0

def Counts (m : (X → ℝ) →ₗ[ℝ] ℝ) (Z : Set X) : Prop := ∀ φ ψ, (∀ b, φ b ≤ ψ b ∧ (b ∈ Z → φ b = ψ b)) → m φ ≤ m ψ

def Cover (Z : Set X) (c : X) (s Δ : ℝ) (T : Finset X) : Prop := ∀ b ∈ Z, dist c b ≤ exp (s + Δ) → ∃ t ∈ T, dist t b ≤ exp (s - Δ)

def Bound (m : (X → ℝ) →ₗ[ℝ] ℝ) (κ : ℝ) (c : X) (s Δ : ℝ) : Prop :=
  ∀ t, dist c t ≤ exp (s + Δ) → ∀ u, s - Δ ≤ u → u ≤ s + Δ → κ + m (lg u t) ≤ 0

theorem up (h : dist a b ≤ exp s) (l : s ≤ s' := by linarith) : dist a b ≤ exp s' := h.trans (exp_le_exp.2 l)
theorem sym (h : dist a b ≤ s) : dist b a ≤ s := dist_comm a b ▸ h

variable [IsUltrametricDist X]

theorem tri (h : dist a b ≤ s) (k : dist b c ≤ s) : dist a c ≤ s := (dist_triangle_max ..).trans (max_le h k)

theorem logFunction_congr (h : dist c t ≤ exp s) : lg s c = lg s t := by
  have k {c t : X} (h : dist c t ≤ exp s) (b) : max (exp s) (dist c b) ≤ max (exp s) (dist t b) :=
    max_le le_sup_left (tri (le_sup_of_le_left h) le_sup_right)
  exact funext fun b => congrArg log ((k h b).antisymm (k (sym h) b))

theorem step_of_apart (h : Counts m Z) (p : 0 ≤ δ) (e : Δ = (8 * N + 9) * δ) (card : #T ≤ N) (cov : Cover Z c s Δ T) (bd : Bound m κ c s Δ)
    (near : ∀ t ∈ T, dist c t ≤ exp (s + δ)) (far : ∀ t ∈ T, ∀ u ∈ T, dist t u ≤ exp (s - δ) → t = u) (l : |s' - s| ≤ δ) :
    2 * (κ + m (lg s' c)) ≤ κ + m (lg s c) := by
  classical
  have le : δ ≤ Δ := by nlinarith [mul_nonneg N.cast_nonneg p]
  obtain ⟨n, mem, top⟩ := exists_max_image (insert 0 (insert (m (ind (s + δ) c)) (T.image fun t => -m (ind (s - δ) t)))) id (by simp)
  simp only [forall_mem_insert, forall_mem_image, id] at top
  obtain ⟨pos, big, small⟩ := top
  have low (φ : X → ℝ) (a : ∀ b, 0 ≤ φ b ∧ φ b ≤ 2 * δ * ind (s + δ) c b) (k : ∀ t ∈ T, ∀ b, dist t b ≤ exp (s - δ) → φ t = φ b) :
      -(N * (2 * δ * n)) ≤ m φ := by
    refine le_trans ?_ (h (∑ t ∈ T, φ t • ind (s - δ) t) φ fun b => ?_)
    · rw [neg_le, map_sum, ← sum_neg_distrib]
      refine (sum_le_card_nsmul _ _ (2 * δ * n) fun t i => ?_).trans (by rw [nsmul_eq_mul]; gcongr)
      have a := a t
      simp only [ind, near t i, ↓reduceIte, mul_one] at a
      rw [map_smul, smul_eq_mul]; nlinarith [small i]
    simp only [Finset.sum_apply, Pi.smul_apply, ind, smul_eq_mul, mul_boole]
    by_cases i : ∃ t ∈ T, dist t b ≤ exp (s - δ)
    · obtain ⟨t, i, d⟩ := i
      rw [sum_eq_single_of_mem t i fun u j n => ite_eq_right fun k => n (far u j t i (tri k (sym d)))]; simp [d, k t i b d]
    · rw [sum_eq_zero fun t j => ite_eq_right fun d => i ⟨t, j, d⟩]
      refine ⟨(a b).1, fun z => (a b).1.antisymm ((a b).2.trans_eq (mul_eq_zero_of_right _ (ite_eq_right fun d => ?_)))⟩
      obtain ⟨t, j, d⟩ := cov b z (up d)
      exact i ⟨t, j, up d⟩
  have osc (t) (d : dist c t ≤ exp (s + δ)) (u) (a : s - δ ≤ u) (b : u ≤ s + δ) : |m (lg (s + δ) c) - m (lg u t)| ≤ (N + 1) * (2 * δ * n) := by
    have i (x) : 0 ≤ lg (s + δ) t x - lg u t x ∧ lg (s + δ) t x - lg u t x ≤ 2 * δ * ind (s + δ) c x := by
      refine ⟨truncatedLog_sub_nonneg b t x, ?_⟩
      rw [ind]; split
      · linarith [lg_lipschitz b t x]
      next n => rw [lg_sub_lg_eq_zero_of_exp_le_dist (le_of_not_ge fun k => n (tri d k)) b, mul_zero]
    have j (x y) (k : dist x y ≤ exp (s - δ)) : lg (s + δ) t x - lg u t x = lg (s + δ) t y - lg u t y := by
      simpa only [lg, dist_comm t] using congrArg₂ (· t - · t) (logFunction_congr (s := s + δ) (up k)) (logFunction_congr (s := u) (up k))
    have A := low (lg (s + δ) t - lg u t) i fun x _ => j x
    have B := low ((2 * δ) • ind (s + δ) c - (lg (s + δ) t - lg u t)) (fun x => ⟨sub_nonneg.2 (i x).2, sub_le_self _ (i x).1⟩) fun x k y d => by
      simp [j x y d, ind, near x k, tri (near x k) (up d)]
    simp only [map_sub, map_smul, smul_eq_mul] at A B
    rw [logFunction_congr d, abs_le]; constructor <;> nlinarith [mul_nonneg p pos, mul_le_mul_of_nonneg_left big p]
  have key : κ + m (lg (s + δ) c) + 3 * ((N + 1) * (2 * δ * n)) ≤ 0 := by
    simp only [mem_insert, mem_image] at mem
    obtain rfl | i | ⟨t, j, i⟩ := mem
    · simpa using bd c (by simp [exp_nonneg]) (s + δ) (by linarith) (by linarith)
    · have A := h ((Δ - δ) • ind (s + δ) c) (lg (s + Δ) c - lg (s + δ) c) fun b => by
        simp only [Pi.smul_apply, Pi.sub_apply, ind, smul_eq_mul, mul_boole]; split
        next d => simp [lg_eq_of_dist_le d, lg_eq_of_dist_le (s := s + Δ) (up d)]
        next d =>
          refine ⟨truncatedLog_sub_nonneg (by linarith) c b, fun z => (lg_sub_lg_eq_zero_of_exp_le_dist (le_of_not_ge fun k => ?_) (by linarith)).symm⟩
          obtain ⟨t, j, k⟩ := cov b z k
          exact d (tri (near t j) (up k))
      have B := bd c (by simp [exp_nonneg]) (s + Δ) (by linarith) le_rfl
      rw [map_smul, map_sub, ← i, smul_eq_mul] at A
      subst e; nlinarith [mul_nonneg p pos, mul_nonneg N.cast_nonneg (mul_nonneg p pos)]
    · have A := h (lg (s - δ) t - lg (s - Δ) t) ((Δ - δ) • ind (s - δ) t) fun b => by
        simp only [Pi.smul_apply, Pi.sub_apply, ind, smul_eq_mul, mul_boole]; split
        next d =>
          refine ⟨(lg_lipschitz (by linarith) t b).trans (by linarith), fun z => ?_⟩
          obtain ⟨u, i, k⟩ := cov b z (tri (up (near t j)) (up d))
          obtain rfl := far t j u i (tri d (up (sym k)))
          simp [lg_eq_of_dist_le d, lg_eq_of_dist_le k]
        next d => simp [lg_sub_lg_eq_zero_of_exp_le_dist (le_of_not_ge d) (sub_le_sub_left le s)]
      have B := bd t (up (near t j)) (s - Δ) le_rfl (by linarith)
      have C := (abs_le.1 (osc t (near t j) _ le_rfl (by linarith))).2
      rw [map_smul, map_sub, neg_eq_iff_eq_neg.1 i, smul_eq_mul] at A
      subst e; linarith
  rw [abs_le] at l
  linarith [(abs_le.1 (osc c (by simp [exp_nonneg]) s (by linarith) (by linarith))).2,
    (abs_le.1 (osc c (by simp [exp_nonneg]) s' (by linarith) (by linarith))).1]

theorem step (h : Counts m Z) (p : 0 ≤ Δ) (card : #T ≤ N) (cov : Cover Z c s Δ T) (bd : Bound m κ c s Δ) {k : ℕ} (n : #T < k)
    (l : |s' - s| * (8 * N + 9) ^ k ≤ Δ) : 2 * (κ + m (lg s' c)) ≤ κ + m (lg s c) := by
  classical
  induction k generalizing T Δ with
  | zero => omega
  | succ k ih =>
    have M : (1 : ℝ) ≤ 8 * N + 9 := by linarith [N.cast_nonneg (α := ℝ)]
    obtain ⟨δ, q, e⟩ : ∃ δ, 0 ≤ δ ∧ Δ = (8 * N + 9) * δ := ⟨Δ / (8 * N + 9), by positivity, by field_simp⟩
    have le : δ ≤ Δ := e ▸ le_mul_of_one_le_left q M
    have l : |s' - s| * (8 * N + 9) ^ k ≤ δ := by rwa [e, pow_succ', mul_left_comm, mul_le_mul_iff_right₀ (by positivity)] at l
    by_cases! i : ∃ t ∈ T, Cover Z c s δ (T.erase t)
    · obtain ⟨t, i, cov⟩ := i
      have := card_erase_lt_of_mem i
      exact ih q (by omega) cov (fun t d u a b => bd t (up d) u (by linarith) (by linarith)) (by omega) l
    refine step_of_apart h q e card cov bd (fun t j => by_contra fun n => i t j fun b z d => ?_)
      (fun t j v o a => by_contra fun n => i t j fun b z d => ?_) ((le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ M)).trans l) <;>
      obtain ⟨u, j, k⟩ := cov b z (up d)
    · exact ⟨u, mem_erase.2 ⟨by rintro rfl; exact n (tri d (up (sym k))), j⟩, up k⟩
    · obtain rfl | e := eq_or_ne u t
      exacts [⟨v, mem_erase.2 ⟨Ne.symm n, o⟩, tri (sym a) (up k)⟩, ⟨u, mem_erase.2 ⟨e, j⟩, up k⟩]

variable (X) in
theorem harnack (N : ℕ) (p : 0 < Δ) (S : ℝ) : ∃ C : ℕ, 0 < C ∧ ∀ {m Z κ} {c : X} {T}, Counts m Z → #T ≤ N →
    (∀ s ≤ 0, Cover Z c s Δ T ∧ Bound m κ c s Δ) → ∀ s ≤ 0, ∀ s' ≤ 0, |s' - s| ≤ S → C * (κ + m (lg s' c)) ≤ κ + m (lg s c) := by
  obtain ⟨k, l⟩ := exists_nat_ge (S * (8 * N + 9) ^ (N + 1) / Δ)
  refine ⟨2 ^ (k + 1), by positivity, fun {m Z κ c T} h card b s a s' a' d => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, s' = s + (k + 1) * u := ⟨(s' - s) / (k + 1), by field_simp; ring⟩
  rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity)] at d
  have l : |u| * (8 * N + 9) ^ (N + 1) ≤ Δ := le_of_mul_le_mul_left (a := (k : ℝ) + 1) (by
    rw [div_le_iff₀ p] at l; nlinarith [mul_le_mul_of_nonneg_right d (show (0 : ℝ) ≤ (8 * N + 9) ^ (N + 1) by positivity)]) (by positivity)
  suffices ∀ j : ℕ, (j : ℝ) ≤ k + 1 → 2 ^ j * (κ + m (lg (s + j * u) c)) ≤ κ + m (lg s c) by simpa using this (k + 1)
  intro j n
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast at n ⊢
    obtain ⟨cov, bd⟩ := b (s + j * u) (by obtain _ | _ := le_total u 0 <;> nlinarith [j.cast_nonneg (α := ℝ)])
    refine le_trans ?_ (ih (by linarith))
    rw [pow_succ, mul_assoc]; gcongr _ * ?_
    exact step h p.le card cov bd (Nat.lt_succ_of_le card) (by simpa [add_mul] using l)

end SteinbergRankThree.Half.Harnack
