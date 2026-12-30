import Gln.GaussianModel.Foundations.Zeros.ThetaDivisor.TraceDeterminant

noncomputable section
namespace GaussianFoundations.Points.Construction.WeightedConfiguration.DeterminantCycleExpansion
open Finset Function
variable {A I J : Type*} [Ring A] [Algebra ℝ A] [DecidableEq I] [DecidableEq J] (T : Zeros.ThetaDivisorTraces.Trace A) {s t : Finset I} {M M' N N' : I → I → A} {c i j : I}

def det (s : Finset I) (M : I → I → A) : ℝ :=
  if h : s.Nonempty then
    T.t (M h.choose h.choose) * det (s.erase h.choose) M -
      ∑ i ∈ s.erase h.choose, det (s.erase h.choose) (update M i fun j => M i h.choose * M h.choose j)
  else 1
termination_by s.card
decreasing_by all_goals exact card_erase_lt_of_mem h.choose_spec

def der (s : Finset I) (M N : I → I → A) : ℝ := ∑ i ∈ s, det T s (update M i (N i))

def der₂ (s : Finset I) (M N N' : I → I → A) : ℝ := ∑ i ∈ s, ∑ j ∈ s.erase i, det T s (update (update M i (N i)) j (N' j))

def cof (s : Finset I) (M : I → I → A) (j c : I) : A :=
  if h : c ∈ s then if j = c then det T (s.erase c) M • 1 else -∑ i ∈ s.erase c, cof (s.erase c) M j i * M i c else 0
termination_by s.card
decreasing_by exact card_erase_lt_of_mem h

@[simp] theorem det_empty (M : I → I → A) : det T ∅ M = 1 := by rw [det]; simp
@[simp] theorem der_empty (M N : I → I → A) : der T ∅ M N = 0 := rfl

theorem exists_insert (h : c ∈ s) : ∃ t, c ∉ t ∧ insert c t = s := ⟨s.erase c, by simp, insert_erase h⟩

theorem exists_numbers (s : Finset I) (M : I → I → A) : ∃ (e : I → ℕ) (P : ℕ → ℕ → A), Set.InjOn e s ∧ ∀ i ∈ s, ∀ j ∈ s, P (e i) (e j) = M i j := by
  obtain ⟨e, inj⟩ := Set.countable_iff_exists_injOn.1 s.countable_toSet
  cases isEmpty_or_nonempty I
  · exact ⟨e, 0, inj, isEmptyElim⟩
  exact ⟨e, fun i j => M (invFunOn e s i) (invFunOn e s j), inj, fun i a j b => by simp only [inj.leftInvOn_invFunOn a, inj.leftInvOn_invFunOn b]⟩

theorem found_insert {e : I → ℕ} {P : ℕ → ℕ → A} (n : c ∉ s) (inj : Set.InjOn e ↑(insert c s))
    (h : ∀ i ∈ insert c s, ∀ j ∈ insert c s, P (e i) (e j) = M i j)
    (ih : ∀ {P M}, (∀ i ∈ s, ∀ j ∈ s, P (e i) (e j) = M i j) → T.det (s.image e) P = det T s M) :
    T.det ((insert c s).image e) P = T.t (M c c) * det T s M - der T s M fun i j => M i c * M c j := by
  have inj' : Set.InjOn e s := inj.mono (by simp)
  rw [image_insert, T.det_insert, Zeros.ThetaDivisorTraces.Trace.der, sum_image inj', ih (M := M) (by grind), h c (by simp) c (by simp), der]
  · congr 1
    refine sum_congr rfl fun i a => ih fun k b j d => ?_
    by_cases q : k = i
    · simp [*]
    · simp [inj'.ne b a q, *]
  · simp only [mem_image, not_exists, not_and]
    exact fun i a q => n (inj (by simp [a]) (by simp) q ▸ a)

theorem found_det {e : I → ℕ} {P : ℕ → ℕ → A} (inj : Set.InjOn e s) (h : ∀ i ∈ s, ∀ j ∈ s, P (e i) (e j) = M i j) : T.det (s.image e) P = det T s M := by
  induction s using Finset.strongInduction generalizing P M with | H s ih => ?_
  rcases s.eq_empty_or_nonempty with rfl | n
  · simp
  have q := insert_erase n.choose_spec
  have := found_insert T (notMem_erase n.choose s) (q.symm ▸ inj) (q.symm ▸ h) (ih _ (erase_ssubset n.choose_spec) (inj.mono (by simp)))
  rw [det, dite_eq_left n]; rwa [q] at this

theorem det_insert (n : c ∉ s) (M) : det T (insert c s) M = T.t (M c c) * det T s M - der T s M fun i j => M i c * M c j := by
  obtain ⟨e, P, inj, h⟩ := exists_numbers (insert c s) M
  rw [← found_det T inj h, found_insert T n inj h (found_det T (inj.mono (by simp)))]

theorem det_congr (h : ∀ i ∈ s, ∀ j ∈ s, M i j = M' i j) : det T s M = det T s M' := by
  obtain ⟨e, P, inj, k⟩ := exists_numbers s M
  rw [← found_det T inj k, found_det T inj (M := M') (by grind)]

theorem der_congr (h : ∀ i ∈ s, ∀ j ∈ s, M i j = M' i j) (k : ∀ i ∈ s, ∀ j ∈ s, N i j = N' i j) : der T s M N = der T s M' N' :=
  sum_congr rfl fun i _ => det_congr T fun l _ j _ => by by_cases e : l = i <;> simp [*]

theorem der₂_congr (h : ∀ i ∈ s, ∀ j ∈ s, M i j = M' i j) (N N') : der₂ T s M N N' = der₂ T s M' N N' :=
  sum_congr rfl fun i _ => sum_congr rfl fun k _ => det_congr T fun l _ j _ => by simp only [update_apply]; split_ifs <;> simp [*]

theorem der₂_comm (s : Finset I) (M N N') : der₂ T s M N N' = der₂ T s M N' N := by
  rw [der₂, sum_comm' (s' := s.erase) (t' := s) (by grind)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j m => by rw [update_comm (ne_of_mem_erase m)]

theorem det_map (e : J ↪ I) (s : Finset J) (M) : det T (s.map e) M = det T s fun i j => M (e i) (e j) := by
  obtain ⟨f, P, inj, h⟩ := exists_numbers (s.map e) M
  rw [← found_det T inj h, ← found_det T (e := f ∘ e) (P := P) (inj.comp e.injective.injOn (by simp [Set.MapsTo])) (by simpa using h),
    map_eq_image, image_image]

theorem der_map (e : J ↪ I) (s : Finset J) (M N) : der T (s.map e) M N = der T s (fun i j => M (e i) (e j)) fun i j => N (e i) (e j) := by
  simp only [der, sum_map, det_map]
  exact sum_congr rfl fun i _ => det_congr T fun l _ j _ => by by_cases e : l = i <;> simp [*]

theorem der₂_map (e : J ↪ I) (s : Finset J) (M N N') :
    der₂ T (s.map e) M N N' = der₂ T s (fun i j => M (e i) (e j)) (fun i j => N (e i) (e j)) fun i j => N' (e i) (e j) := by
  simp only [der₂, sum_map, det_map, ← map_erase]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => det_congr T fun l _ j _ => by
    simp only [update_apply, e.injective.eq_iff]; split_ifs <;> rfl

theorem der_insert (n : c ∉ s) (M N) : der T (insert c s) M N = T.t (N c c) * det T s M + T.t (M c c) * der T s M N -
    (der T s M fun i j => M i c * N c j) - (der T s M fun i j => N i c * M c j) - der₂ T s M N fun i j => M i c * M c j := by
  have ne : ∀ i ∈ s, i ≠ c := by grind
  have e (i) (m : i ∈ s) : det T (insert c s) (update M i (N i)) = T.t (M c c) * det T s (update M i (N i)) -
      det T s (update M i fun j => N i c * M c j) - ∑ k ∈ s.erase i, det T s (update (update M i (N i)) k fun j => M k c * M c j) := by
    rw [det_insert T n, der, ← add_sum_erase _ _ m, sub_sub]
    simp only [update_of_ne (ne i m).symm, update_self, update_idem]
    congr 2
    exact sum_congr rfl fun k m => by rw [update_of_ne (ne_of_mem_erase m)]
  rw [der, sum_insert n, sum_congr rfl e, det_insert T n, det_congr T (M' := M) (by simp +contextual [ne]),
    der_congr T (M' := M) (N' := fun i j => M i c * N c j) (by simp +contextual [ne]) (by simp +contextual [ne])]
  simp only [sum_sub_distrib, ← mul_sum, der, der₂, update_self]; ring

theorem cof_self (n : c ∉ s) (M) : cof T (insert c s) M c c = det T s M • 1 := by rw [cof]; simp [n]

theorem cof_last (n : c ∉ s) (m : j ∈ s) (M) : cof T (insert c s) M j c = -∑ i ∈ s, cof T s M j i * M i c := by
  rw [cof]; simp [n, ne_of_mem_of_not_mem m n]

theorem cof_congr (h : ∀ i ∈ s, i ≠ c → ∀ j ∈ s, M i j = M' i j) (a : j ∈ s) (b : c ∈ s) : cof T s M j c = cof T s M' j c := by
  induction s using Finset.strongInduction generalizing c with | H s ih => ?_
  obtain ⟨s, n, rfl⟩ := exists_insert b
  rcases mem_insert.1 a with rfl | a
  · rw [cof_self T n, cof_self T n, det_congr T (M' := M') (by grind)]
  rw [cof_last T n a, cof_last T n a]
  exact congrArg _ (sum_congr rfl fun i m => by rw [ih s (ssubset_insert n) (by grind) a m, h i (by grind) (by grind) c b])

theorem det_update (m : c ∈ s) (M r) : det T s (update M c r) = ∑ j ∈ s, T.t (r j * cof T s M j c) := by
  induction s using Finset.strongInduction generalizing c r with | H s ih => ?_
  obtain ⟨s, n, rfl⟩ := exists_insert m
  have ne : ∀ i ∈ s, i ≠ c := by grind
  rw [det_insert T n, det_congr T (M' := M) (by simp +contextual [ne]),
    der_congr T (M' := M) (N' := fun i j => M i c * r j) (by simp +contextual [ne]) (by simp +contextual [ne]),
    der, sum_congr rfl fun i m => ih s (ssubset_insert n) m _, sum_comm, sum_insert n, sub_eq_add_neg, ← sum_neg_distrib, cof_self T n]
  congr 1
  · simp [mul_comm]
  refine sum_congr rfl fun j m => ?_
  simp only [cof_last T n m, mul_neg, mul_sum, map_neg, map_sum, mul_assoc, T.comm (M _ c)]

theorem der_eq (s : Finset I) (M N) : der T s M N = ∑ i ∈ s, ∑ j ∈ s, T.t (N i j * cof T s M j i) := sum_congr rfl fun _ m => det_update T m ..

theorem det_eq_zero (m : c ∈ s) (h : ∀ j ∈ s, M c j = 0) : det T s M = 0 := by
  rw [← update_eq_self c M, det_update T m]; simp +contextual [h]

theorem cof_first (n : j ∉ s) (m : c ∈ s) (M) : cof T (insert j s) M j c = -∑ k ∈ s, M j k * cof T s M k c := by
  induction s using Finset.strongInduction generalizing c with | H s ih => ?_
  obtain ⟨s, n', rfl⟩ := exists_insert m
  have q : j ∉ s := by grind
  rw [insert_comm, cof_last T (by grind) (by simp), sum_insert q, sum_insert n', cof_self T q, cof_self T n',
    sum_congr rfl fun i m => by rw [ih s (ssubset_insert n') q m]]
  simp +contextual only [cof_last T n', neg_mul, mul_neg, sum_neg_distrib, sum_mul, mul_sum, mul_assoc, smul_one_mul, mul_smul_one]
  rw [sum_comm]

theorem star_cof [StarRing A] [StarModule ℝ A] (h : ∀ i j, star (M i j) = M j i) (a : j ∈ s) (b : c ∈ s) : star (cof T s M j c) = cof T s M c j := by
  induction s using Finset.strongInduction generalizing c with | H s ih => ?_
  obtain ⟨s, n, rfl⟩ := exists_insert b
  rcases mem_insert.1 a with rfl | a
  · simp [cof_self T n]
  simp +contextual [cof_last T n a, cof_first T n a, h, ih s (ssubset_insert n) a]

theorem det_union (d : Disjoint s t) (h : ∀ i ∈ t, ∀ j ∈ s, M i j = 0) : det T (s ∪ t) M = det T s M * det T t M := by
  induction t using Finset.induction_on generalizing M with
  | empty => simp
  | insert c t n ih =>
    obtain ⟨n', d⟩ := disjoint_insert_right.1 d
    have ne := disjoint_iff_ne.1 d
    have z := h c (by simp)
    rw [union_insert, det_insert T (by grind), det_insert T n, ih d (by grind), der, sum_union d, sum_eq_zero, der, mul_sub, mul_sum, zero_add, mul_left_comm]
    · refine congrArg _ (sum_congr rfl fun i m => ?_)
      rw [ih d fun k a j b => by by_cases e : k = i <;> simp [e, z j b, h k (by simp [a]) j b]]
      exact congrArg (· * _) (det_congr T fun k a _ _ => by simp [ne k a i m])
    · intro i m
      rw [ih d fun k a j b => by simp [(ne i m k a).symm, h k (by simp [a]) j b], det_eq_zero T m (by simp +contextual [z]), zero_mul]

theorem det_union_row (d : Disjoint s t) (m : c ∈ t) (h : ∀ i ∈ t, i ≠ c → ∀ j ∈ s, M i j = 0) : det T (s ∪ t) M =
    det T s M * det T t M - ∑ k ∈ t, der T s M fun i j => M i k * cof T t M k c * M c j := by
  induction t using Finset.strongInduction generalizing c M with | H t ih => ?_
  obtain ⟨t, n, rfl⟩ := exists_insert m
  obtain ⟨n', d⟩ := disjoint_insert_right.1 d
  have ne := disjoint_iff_ne.1 d
  have z : ∀ i ∈ t, ∀ j ∈ s, M i j = 0 := by grind
  have x (i) (m : i ∈ s) (r) : det T (s ∪ t) (update M i r) = det T s (update M i r) * det T t M := by
    rw [det_union T d fun k a j b => by simp [(ne i m k a).symm, z k a j b]]
    exact congrArg _ (det_congr T fun k a _ _ => by simp [(ne i m k a).symm])
  have y (l) (m : l ∈ t) (r) : det T (s ∪ t) (update M l r) = det T s M * det T t (update M l r) -
      ∑ k ∈ t, der T s M fun i j => M i k * cof T t M k l * r j := by
    have e : ∀ k ∈ s, ∀ j ∈ s, update M l r k j = M k j := fun k a _ _ => by simp [ne k a l m]
    rw [ih t (ssubset_insert n) d m (by simp +contextual [z]), det_congr T e]
    refine congrArg _ (sum_congr rfl fun k a => der_congr T e fun i b _ _ => ?_)
    rw [cof_congr T (M' := M) (by simp +contextual) a m]; simp [ne i b l m]
  have e (k) (m : k ∈ t) : (der T s M fun i j => M i k * cof T (insert c t) M k c * M c j) =
      -∑ l ∈ t, der T s M fun i j => M i k * cof T t M k l * (M l c * M c j) := by
    simp only [cof_last T n m, der_eq, mul_neg, neg_mul, mul_sum, sum_mul, map_neg, map_sum, sum_neg_distrib, mul_assoc, sum_comm (s := t)]
  rw [union_insert, det_insert T (by grind), det_insert T n, det_union T d z, der, sum_union d, sum_congr rfl fun i m => x i m _,
    sum_congr rfl fun i m => y i m _, sum_insert n, sum_congr rfl e, cof_self T n, sum_sub_distrib, sum_neg_distrib, sum_comm (s := t), ← sum_mul, ← mul_sum,
    ← der, ← der]
  have : (der T s M fun i j => M i c * det T t M • 1 * M c j) = det T t M * der T s M fun i j => M i c * M c j := by simp [der_eq, mul_sum]
  rw [this]; ring

variable (d : Disjoint s t) (h : ∀ i ∈ s, ∀ j ∈ t, M i j = 0 ∧ M j i = 0)
include d h

theorem det_union_update (m : i ∈ s) (r) : det T (s ∪ t) (update M i r) = det T s (update M i r) * det T t M := by
  have ne := disjoint_iff_ne.1 d.symm
  rw [det_union T d fun k a j b => by simp [ne k a i m, h j b k a]]
  exact congrArg _ (det_congr T fun k a _ _ => by simp [ne k a i m])

theorem der_union (N) : der T (s ∪ t) M N = der T s M N * det T t M + der T t M N * det T s M := by
  simp only [der, sum_union d, sum_mul]
  congr 1 <;> refine sum_congr rfl fun i m => ?_
  exacts [det_union_update T d h m _, by rw [union_comm, det_union_update T d.symm (by grind) m]]

def cross (s t : Finset I) (M N N' : I → I → A) : ℝ := ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ t, ∑ l ∈ s, T.t (N i k * cof T t M k j * N' j l * cof T s M l i)

theorem sum_der₂_union (N N' : I → I → A) : ∑ i ∈ s, ∑ j ∈ (s ∪ t).erase i, det T (s ∪ t) (update (update M i (N i)) j (N' j)) =
    der₂ T s M N N' * det T t M + der T s M N * der T t M N' - cross T s t M N N' := by
  have ne := disjoint_iff_ne.1 d
  have ne' := disjoint_iff_ne.1 d.symm
  rw [der₂, der, cross, sum_mul, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i a => ?_
  rw [erase_union_distrib, erase_eq_of_notMem (disjoint_left.1 d a), sum_union (d.mono_left (erase_subset ..)), add_sub_assoc, der, sum_mul, mul_sum,
    ← sum_sub_distrib]
  congr 1 <;> refine sum_congr rfl fun j b => ?_
  · have b := mem_of_mem_erase b
    rw [det_union T d fun k x l y => by simp [ne' k x i a, ne' k x j b, h l y k x]]
    exact congrArg _ (det_congr T fun k x _ _ => by simp [ne' k x i a, ne' k x j b])
  have e : ∀ k ∈ s, ∀ l ∈ s, update (update M i (N i)) j (N' j) k l = update M i (N i) k l := fun k x _ _ => by simp [ne k x j b]
  rw [det_union_row T d b fun k x n l y => by simp [n, ne' k x i a, h l y k x], det_congr T e,
    det_congr T (s := t) (M' := update M j (N' j)) fun k x _ _ => by by_cases e : k = j <;> simp [e, ne' k x i a]]
  refine congrArg _ (sum_congr rfl fun k x => ?_)
  rw [der_congr T e fun _ _ _ _ => rfl, cof_congr T (M' := M) (fun k x n _ _ => by simp [n, ne' k x i a]) x b, der,
    sum_eq_single_of_mem i a fun l y n => det_eq_zero T y (by simp [ne l y j b, n, h l y k x]), update_idem, det_update T a]
  simp [ne i a j b]

theorem der₂_union (N N') : der₂ T (s ∪ t) M N N' = (der₂ T s M N N' * det T t M + der T s M N * der T t M N' - cross T s t M N N') +
    (der₂ T t M N N' * det T s M + der T t M N * der T s M N' - cross T t s M N N') := by
  rw [← sum_der₂_union T d h, ← sum_der₂_union T d.symm (by grind), union_comm t, der₂, sum_union d]

end GaussianFoundations.Points.Construction.WeightedConfiguration.DeterminantCycleExpansion
