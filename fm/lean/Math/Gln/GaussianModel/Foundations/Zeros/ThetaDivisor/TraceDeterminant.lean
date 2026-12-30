import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.Defs

noncomputable section
namespace GaussianFoundations.Zeros.ThetaDivisorTraces
open Finset Function

structure Trace (A : Type*) [Ring A] [Algebra ℝ A] where
  t : A →ₗ[ℝ] ℝ
  one : t 1 = 1
  comm (x y) : t (x * y) = t (y * x)

namespace Trace
variable {A : Type*} [Ring A] [Algebra ℝ A] (T : Trace A) {s : Finset ℕ} {M M' N N' : ℕ → ℕ → A} {c y : ℕ}

def det (s : Finset ℕ) (M : ℕ → ℕ → A) : ℝ :=
  if h : s.Nonempty then
    T.t (M (s.max' h) (s.max' h)) * det (s.erase (s.max' h)) M -
      ∑ i ∈ s.erase (s.max' h), det (s.erase (s.max' h)) (update M i fun j => M i (s.max' h) * M (s.max' h) j)
  else 1
termination_by s.card
decreasing_by all_goals exact card_erase_lt_of_mem (max'_mem ..)

def der (s : Finset ℕ) (M N : ℕ → ℕ → A) : ℝ := ∑ i ∈ s, T.det s (update M i (N i))

def der₂ (s : Finset ℕ) (M N N' : ℕ → ℕ → A) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s.erase i, T.det s (update (update M i (N i)) j (N' j))

@[simp] theorem det_empty (M) : T.det ∅ M = 1 := by rw [det]; simp

theorem det_insert_max (h : ∀ i ∈ s, i < c) (M) :
    T.det (insert c s) M = T.t (M c c) * T.det s M - T.der s M fun i j => M i c * M c j := by
  have e : (insert c s).max' (insert_nonempty ..) = c :=
    le_antisymm (max'_le _ _ _ (by grind)) (le_max' _ _ (mem_insert_self ..))
  rw [det, dite_eq_left (insert_nonempty ..), e, erase_insert fun hc => (h c hc).false, der]

theorem det_congr (h : ∀ i ∈ s, ∀ j ∈ s, M i j = M' i j) : T.det s M = T.det s M' := by
  induction s using Finset.induction_on_max generalizing M M' with
  | empty => simp
  | insert c s hc ih =>
    rw [T.det_insert_max hc, T.det_insert_max hc, h c (by simp) c (by simp), ih (M' := M') (by grind), der, der]
    congr 1
    exact sum_congr rfl fun i hi => ih fun a ha b hb => by by_cases e : a = i <;> simp_all

theorem der_congr (h : ∀ i ∈ s, ∀ j ∈ s, M i j = M' i j) (h' : ∀ i ∈ s, ∀ j ∈ s, N i j = N' i j) :
    T.der s M N = T.der s M' N' :=
  sum_congr rfl fun i _ => T.det_congr fun a ha b hb => by by_cases e : a = i <;> simp_all

theorem der₂_congr {P P' : ℕ → ℕ → A} (h : ∀ i ∈ s, ∀ j ∈ s, M i j = M' i j)
    (h' : ∀ i ∈ s, ∀ j ∈ s, N i j = N' i j) (h'' : ∀ i ∈ s, ∀ j ∈ s, P i j = P' i j) :
    T.der₂ s M N P = T.der₂ s M' N' P' :=
  sum_congr rfl fun i _ => sum_congr rfl fun j _ => T.det_congr fun a ha b hb => by
    by_cases e : a = j <;> by_cases e' : a = i <;> simp_all

theorem der₂_comm (s M N N') : T.der₂ s M N N' = T.der₂ s M N' N := by
  rw [der₂, sum_comm' (t' := s) (s' := s.erase) (by grind)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j hj => by rw [update_comm (ne_of_mem_erase hj)]

private theorem der_insert_aux (hy : y ∉ s)
    (H : ∀ M, T.det (insert y s) M = T.t (M y y) * T.det s M - T.der s M fun i j => M i y * M y j) (M N) :
    T.der (insert y s) M N = T.t (N y y) * T.det s M + T.t (M y y) * T.der s M N -
      (T.der s M fun i j => M i y * N y j) - (T.der s M fun i j => N i y * M y j) -
      T.der₂ s M N fun i j => M i y * M y j := by
  have ne : ∀ i ∈ s, i ≠ y := by grind
  have h1 : T.det (insert y s) (update M y (N y)) =
      T.t (N y y) * T.det s M - T.der s M fun i j => M i y * N y j := by
    rw [H, update_self, T.det_congr (M' := M) (by simp +contextual [ne])]
    congr 1
    apply T.der_congr <;> simp +contextual [ne]
  have h2 : ∀ i ∈ s, T.det (insert y s) (update M i (N i)) = T.t (M y y) * T.det s (update M i (N i)) -
      (T.det s (update M i fun j => N i y * M y j) +
        ∑ j ∈ s.erase i, T.det s (update (update M i (N i)) j fun l => M j y * M y l)) := by
    intro i hi
    rw [H, update_of_ne (ne i hi).symm, der, ← add_sum_erase _ _ hi, update_idem, update_self]
    congr 2
    exact sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  rw [der, sum_insert hy, h1, sum_congr rfl h2, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  simp only [der, der₂]
  ring

theorem det_insert (hc : c ∉ s) (M) :
    T.det (insert c s) M = T.t (M c c) * T.det s M - T.der s M fun i j => M i c * M c j := by
  induction s using Finset.induction_on_max generalizing M with
  | empty => exact T.det_insert_max (by simp) M
  | insert y s hy ih =>
    rcases lt_or_gt_of_ne (show y ≠ c by grind) with h | h
    · exact T.det_insert_max (by grind) M
    have hc' : c ∉ s := by grind
    rw [insert_comm, T.det_insert_max (c := y) (by grind), ih hc', T.der_insert_aux hc' (ih hc'),
      T.det_insert_max hy, T.der_insert_aux (by grind) (T.det_insert_max hy), der₂_comm, T.comm (M c y)]
    simp only [mul_assoc]
    ring

theorem der_insert (hy : y ∉ s) (M N) :
    T.der (insert y s) M N = T.t (N y y) * T.det s M + T.t (M y y) * T.der s M N -
      (T.der s M fun i j => M i y * N y j) - (T.der s M fun i j => N i y * M y j) -
      T.der₂ s M N fun i j => M i y * M y j :=
  T.der_insert_aux hy (T.det_insert hy) M N

theorem exists_cofactors (hc : c ∈ s) (M) :
    ∃ w : ℕ → A, ∀ r, T.det s (update M c r) = ∑ j ∈ s, T.t (r j * w j) := by
  induction s using Finset.strongInduction generalizing c with
  | H s ih =>
  obtain ⟨s, hs, rfl⟩ : ∃ s', c ∉ s' ∧ insert c s' = s := ⟨s.erase c, by simp, insert_erase hc⟩
  choose! w hw using fun i => ih s (ssubset_insert hs) (c := i)
  have ne : ∀ i ∈ s, i ≠ c := by grind
  refine ⟨update (fun j => -∑ i ∈ s, w i j * M i c) c (T.det s M • 1), fun r => ?_⟩
  rw [T.det_insert hs, T.det_congr (M' := M) (by simp +contextual [ne]),
    T.der_congr (M' := M) (N' := fun i j => M i c * r j) (by simp +contextual [ne]) (by simp +contextual [ne]),
    der, sum_congr rfl fun i hi => hw i hi _, sum_comm, sum_insert hs, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · simp [mul_comm]
  · exact sum_congr rfl fun j hj => by simp [ne j hj, mul_sum, mul_assoc, T.comm (M _ c)]

theorem exists_der (s M) : ∃ w : ℕ → ℕ → A, ∀ N, T.der s M N = ∑ i ∈ s, ∑ j ∈ s, T.t (N i j * w i j) := by
  choose! w hw using fun i (hi : i ∈ s) => T.exists_cofactors hi M
  exact ⟨w, fun N => sum_congr rfl fun i hi => hw i hi _⟩

theorem det_eq_zero (hc : c ∈ s) (h : ∀ j ∈ s, M c j = 0) : T.det s M = 0 := by
  obtain ⟨w, hw⟩ := T.exists_cofactors hc M
  simpa +contextual [h] using hw (M c)

theorem det_insert_of_zero (hc : c ∉ s) (h : ∀ j ∈ s, M c j = 0) :
    T.det (insert c s) M = T.t (M c c) * T.det s M := by
  rw [T.det_insert hc, der, sum_eq_zero fun i hi => T.det_eq_zero hi (by simp +contextual [h]), sub_zero]

theorem det_smul (s) (x : ℕ → ℝ) (M : ℕ → ℕ → A) : (T.det s fun i j => x i • M i j) = (∏ i ∈ s, x i) * T.det s M := by
  induction s using Finset.induction_on generalizing x M with
  | empty => simp
  | insert c s hc ih =>
    rw [T.det_insert hc, T.det_insert hc, ih, prod_insert hc, mul_sub, der, der, mul_sum]
    congr 1
    · simp; ring
    refine sum_congr rfl fun i hi => ?_
    have e : x c * ∏ i ∈ s, x i = ∏ j ∈ s, (if j = i then x c else 1) * x j := by
      rw [prod_mul_distrib, prod_ite_eq', ite_eq_left hi]
    rw [e, ← ih]
    exact T.det_congr fun a _ b _ => by by_cases e : a = i <;> simp [e, smul_smul]

def withDiag (M : ℕ → ℕ → A) (a : ℕ → ℝ) (i j : ℕ) : A := if i = j then a i • 1 else M i j

theorem det_withDiag (hy : y ∉ s) (M a) : T.det (insert y s) (withDiag M a) =
    a y * T.det s (withDiag M a) - T.der s (withDiag M a) fun i j => M i y * M y j := by
  rw [T.det_insert hy]
  congr 1
  · simp [withDiag, T.one]
  · apply T.der_congr <;> grind [withDiag]

theorem der_withDiag (hy : y ∉ s) (M N a) : T.der (insert y s) (withDiag M a) N =
    T.t (N y y) * T.det s (withDiag M a) + a y * T.der s (withDiag M a) N -
      (T.der s (withDiag M a) fun i j => M i y * N y j) - (T.der s (withDiag M a) fun i j => N i y * M y j) -
      T.der₂ s (withDiag M a) N fun i j => M i y * M y j := by
  rw [T.der_insert hy]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_) ?_
  · simp [withDiag, T.one]
  · apply T.der_congr <;> grind [withDiag]
  · apply T.der_congr <;> grind [withDiag]
  · apply T.der₂_congr <;> grind [withDiag]

theorem der_withDiag_update (hy : y ∉ s) (M N a) : T.der (insert y s) (withDiag M a) N =
    T.der (insert y s) (withDiag M (update a y 0)) N + a y * T.der s (withDiag M a) N := by
  have e : ∀ i ∈ s, ∀ j ∈ s, withDiag M (update a y 0) i j = withDiag M a i j := by grind [withDiag]
  simp only [T.der_withDiag hy, T.det_congr e, fun N => T.der_congr e (N := N) fun _ _ _ _ => rfl,
    fun P => T.der₂_congr e (N := N) (P := P) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl, update_self]
  ring

theorem der_le {P : Type*} (M) (N : P → ℕ → ℕ → A) (Q : P → ℝ) (B : ℕ → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ w, ∃ C, ∀ p, |T.t (N p i j * w)| ≤ C * Q p) :
    ∃ C, ∀ p a, (∀ i ∈ s, |a i| ≤ B i) → |T.der s (withDiag M a) (N p)| ≤ C * Q p := by
  suffices H : ∀ U : Finset ℕ, ∃ C, ∀ p a, (∀ i ∈ s, |a i| ≤ B i) → (∀ i ∈ s, i ∉ U → a i = 0) →
      |T.der s (withDiag M a) (N p)| ≤ C * Q p from (H s).imp fun C hC p a ha => hC p a ha (by tauto)
  intro U
  induction U using Finset.induction_on generalizing s with
  | empty =>
    obtain ⟨w, hw⟩ := T.exists_der s (withDiag M 0)
    choose! C hC using h
    refine ⟨∑ i ∈ s, ∑ j ∈ s, C i j (w i j), fun p a _ h0 => ?_⟩
    rw [T.der_congr (M' := withDiag M 0) (fun i hi j _ => by simp [withDiag, h0 i hi]) fun _ _ _ _ => rfl, hw, sum_mul]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
    rw [sum_mul]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => hC i hi j hj _ p)
  | insert y U _ ih =>
    obtain ⟨C, hC⟩ := ih h
    by_cases hy : y ∈ s
    swap
    · exact ⟨C, fun p a ha h0 => hC p a ha (by clear * - h0 hy; grind)⟩
    obtain ⟨s, hs, rfl⟩ : ∃ s', y ∉ s' ∧ insert y s' = s := ⟨s.erase y, by simp, insert_erase hy⟩
    obtain ⟨C', hC'⟩ := ih (s := s) fun i hi j hj => h i (by simp [hi]) j (by simp [hj])
    refine ⟨C + B y * C', fun p a ha h0 => ?_⟩
    have hB := (abs_nonneg _).trans (ha y hy)
    rw [T.der_withDiag_update hs, add_mul, mul_assoc]
    refine (abs_add_le ..).trans (add_le_add (hC _ _ ?_ ?_) ?_)
    · clear * - ha hB; grind
    · clear * - h0; grind
    · rw [abs_mul]
      exact mul_le_mul (ha y hy) (hC' _ _ (by clear * - ha; grind) (by clear * - h0 hs; grind)) (abs_nonneg _) hB

theorem det_eq_theta (h : A) (k : ℕ) (hs : s.card = k + 1) (m : c ∈ s) (l : ℕ) :
    (T.det s fun i _ => if i = c then h ^ (l + 1) else h) = theta (fun l => T.t (h ^ (l + 1))) k l := by
  induction k generalizing s c l <;>
    obtain ⟨s, hc, rfl⟩ : ∃ s', c ∉ s' ∧ insert c s' = s := ⟨s.erase c, by simp, insert_erase m⟩ <;>
    rw [card_insert_of_notMem hc, Nat.add_right_cancel_iff] at hs <;> rw [T.det_insert hc, der, theta]
  · simp [card_eq_zero.1 hs]
  · rename_i k ih
    obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < s.card)
    rw [sum_congr rfl (g := fun _ => theta (fun l => T.t (h ^ (l + 1))) k (l + 1)), ← ih hs hy 0]
    · simpa [hs] using .inl (T.det_congr (by grind))
    · refine fun i hi => (T.det_congr fun a ha b _ => ?_).trans (ih hs hi _)
      by_cases e : a = i <;> simp [e, ne_of_mem_of_not_mem ha hc, ne_of_mem_of_not_mem hi hc, ← pow_succ']

end Trace
end GaussianFoundations.Zeros.ThetaDivisorTraces
