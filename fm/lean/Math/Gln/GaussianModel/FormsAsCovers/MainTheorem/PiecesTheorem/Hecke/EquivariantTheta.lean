import Gln.GaussianModel.FormsAsCovers.SheafTests.ThetaVanishing

noncomputable section
namespace FormsAsCovers.Summit.Hecke
open FormsAsCovers.Tests Space Finset
open MvPolynomial (X)

section
variable {R R' ι : Type*} [CommRing R] [CommRing R'] {t : ι → R} {u v u' v' s : R} {U I J : Finset ι} {n : ι}

def slope (U : Finset ι) (t : ι → R) (u v : R) : R := ∑ I ∈ U.powerset, (∏ i ∈ I, t i) * geom (#U - #I) u v

@[simp] theorem map_slope (f : R →+* R') : f (slope U t u v) = slope U (f <| t ·) (f u) (f v) := by simp [slope]

@[simp] theorem slope_empty : slope ∅ t u v = 0 := by simp [slope]

theorem slope_comm : slope U t u v = slope U t v u := sum_congr rfl fun _ _ => congrArg _ geom_comm

variable [DecidableEq ι]

theorem slope_insert (h : n ∉ U) : slope (insert n U) t u v = ∏ i ∈ U, (t i + v) + (t n + u) * slope U t u v := by
  simp only [slope, sum_powerset_insert h, prod_add, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun I m => ?_
  rw [mem_powerset] at m
  rw [card_insert_of_notMem h, card_insert_of_notMem (notMem_mono m h), prod_insert (notMem_mono m h), Nat.add_sub_add_right,
    Nat.succ_sub (card_le_card m), geom_succ, prod_const, card_sdiff_of_subset m]
  ring

theorem slope_insert' (h : n ∉ U) : slope (insert n U) t u v = ∏ i ∈ U, (t i + u) + (t n + v) * slope U t u v := by
  rw [slope_comm, slope_insert h, slope_comm]

theorem slope_zero : slope U (fun _ => 0) u v = geom #U u v := by
  induction U using Finset.induction with
  | empty => simp
  | insert n U h i => simp [slope_insert h, i, h, geom_succ]

theorem slope_union (d : Disjoint I J) : slope (I ∪ J) t u v = slope I t u v * ∏ i ∈ J, (t i + v) + (∏ i ∈ I, (t i + u)) * slope J t u v := by
  induction I using Finset.induction with
  | empty => simp
  | insert n I h i =>
    rw [disjoint_insert_left] at d
    rw [insert_union, slope_insert (by simp [h, d.1]), i d.2, slope_insert h, prod_insert h, prod_union d.2]; ring

theorem slope_step (a : (s + u) * (u - u') = 0) (b : (s + v) * (v - v') = 0) (c : (u - u') * (v - v') = 0) (U : Finset ι) :
    ∏ i ∈ U, (t i + v) + (s + u) * slope U t u v = ∏ i ∈ U, (t i + v') + (s + u + v - v') * slope U t u' v' := by
  have p (U : Finset ι) : (s + v) * (∏ i ∈ U, (t i + v) - ∏ i ∈ U, (t i + v')) = 0 := by
    induction U using Finset.induction with
    | empty => simp
    | insert n U h i => rw [prod_insert h, prod_insert h]; linear_combination (t n + v) * i + (∏ i ∈ U, (t i + v')) * b
  induction U using Finset.induction with
  | empty => simp
  | insert n U h i => simp only [prod_insert h, slope_insert h]; linear_combination (t n + u) * i + p U + slope U t u' v' * (a + c)

end

variable {P ι : Type} [DecidableEq ι] {Y : Space P} {D F α β : P → ℝ} {a b : ι → P → ℝ} {I J U : Finset ι} {n : ι} {t : ι → Poly P}

structure IsLow (Y : Space P) (D : P → ℝ) (I : Finset ι) (a : ι → P → ℝ) (t : ι → Poly P) (α : P → ℝ) : Prop where
  div : α ∈ Y.Div
  memDivisors₂ (i) : a i ∈ Y.Div
  null : ∀ i ∈ I, X (a i) - t i ∈ Y.null D
  le (p) : 0 < D p → ∀ i ∈ I, α p ≤ a i p
  eq (p) : 0 < D p → ∃ i ∈ I, a i p = α p

namespace IsLow

omit [DecidableEq ι] in
theorem cls (h : IsLow Y D I a t α) (m : n ∈ I) : Y.cls D (a n) = Y.toChow D (t n) := toChow_eq.2 (h.null n m)

omit [DecidableEq ι] in
theorem inf (h : IsLow Y D I a t α) : IsLow Y (D ⊓ F) I a t α :=
  ⟨h.div, h.memDivisors₂, fun i m => null_inf (h.null i m), fun p q => h.le p (lt_min_iff.1 q).1, fun p q => h.eq p (lt_min_iff.1 q).1⟩

theorem erase (h : IsLow Y D I a t α) (n) (ne : ∀ p, 0 < F p → a n p ≠ α p) : IsLow Y (D ⊓ F) (I.erase n) a t α :=
  ⟨h.div, h.memDivisors₂, fun i m => h.inf.null i (mem_of_mem_erase m), fun p q i m => h.inf.le p q i (mem_of_mem_erase m), fun p q => by
    have := h.inf.eq p q; have := ne p (lt_min_iff.1 q).2; grind⟩

theorem prod (h : IsLow Y D I a t α) (l : I ⊆ U) : ∏ i ∈ U, (t i + -X α) ∈ Y.null D := by
  refine Ideal.mem_of_dvd _ (prod_dvd_prod_of_subset _ _ _ l) ?_
  clear l
  induction I using Finset.induction generalizing D with
  | empty => exact null_empty fun p q => by simpa using h.eq p q
  | insert n I o i =>
    have := X_mul_mem (i (erase_insert o ▸ h.erase (F := |a n - α|) n (by simp [sub_eq_zero]))) (sub_mem (h.memDivisors₂ n) h.div)
    rw [mem_null, map_mul, mk_X, cls_sub (h.memDivisors₂ n) h.div, h.cls (mem_insert_self ..)] at this
    rwa [prod_insert o, mem_null, map_mul, ← sub_eq_add_neg, map_sub]

theorem prod' (h : IsLow Y D I a (-t) α) (l : I ⊆ U) : ∏ i ∈ U, (t i + X α) ∈ Y.null D :=
  Ideal.mem_of_dvd _ (prod_dvd_prod_of_dvd _ _ fun _ _ => ⟨-1, by simp [add_comm]⟩) (h.prod l)

theorem apart (h : IsLow Y D I a t α) (k : IsLow Y D J b (-t) β) (u : I ∪ J ⊆ U) (l : ∀ p, 0 < D p → ∀ i ∈ I ∩ J, D p ≤ a i p - α p + (b i p - β p)) :
    slope U t (-X α) (X β) ∈ Y.null D := by
  induction e : I ∩ J using Finset.induction generalizing D I J with
  | empty =>
    rw [← union_sdiff_of_subset (union_subset_left u), slope_union disjoint_sdiff]
    exact add_mem (Ideal.mul_mem_left _ _ (k.prod' (subset_sdiff.2 ⟨union_subset_right u, (disjoint_iff_inter_eq_empty.2 e).symm⟩)))
      (Ideal.mul_mem_right _ _ (h.prod le_rfl))
  | insert n s m i =>
    refine null_two (a n - α) (b n - β) (fun p q => l p q n (by simp [e])) (i (h.erase n (by simp +contextual [ne_of_gt])) k.inf (by grind) ?_ ?_)
      (i h.inf (k.erase n (by simp +contextual [ne_of_gt])) (by grind) ?_ ?_) (sub_mem (h.memDivisors₂ n) h.div) (sub_mem (k.memDivisors₂ n) k.div)
    any_goals exact fun p q j m => (min_le_left ..).trans (l p (lt_min_iff.1 q).1 j (by simp at m; simp [m]))
    · rw [erase_inter, e, erase_insert m]
    · rw [inter_erase, e, erase_insert m]

theorem drop (h : IsLow Y D I a t α) (m : n ∈ I) (ne : (I.erase n).Nonempty) : ∃ α', IsLow Y D (I.erase n) a t α' ∧ (∀ p, 0 < D p → α p = min (a n p) (α' p)) ∧
    (Y.cls D α - Y.toChow D (t n)) * (Y.cls D α - Y.cls D α') = 0 := by
  obtain ⟨α', d, k⟩ := exists_min h.memDivisors₂ ne
  have e (p) (q : 0 < D p) : α p = min (a n p) (α' p) := by
    obtain ⟨⟨i, x, y⟩, j, z, w⟩ := And.intro (h.eq p q) (k p).2
    have := h.le p q n m; have := h.le p q j (mem_of_mem_erase z); have := (k p).1 i; clear k; grind
  refine ⟨α', ⟨d, h.memDivisors₂, fun i m => h.null i (mem_of_mem_erase m), fun p _ => (k p).1, fun p _ => (k p).2⟩, e, ?_⟩
  have := cls_mul (D := D) (fun p q => by simp [e p q, sub_eq_zero, le_total]) (sub_mem h.div (h.memDivisors₂ n)) (sub_mem h.div d)
  rwa [cls_sub h.div d, cls_sub h.div (h.memDivisors₂ n), h.cls m] at this

theorem twice (h : IsLow Y D I a t α) (k : IsLow Y D J b (-t) β) (u : I ∪ J ⊆ U)
    (w : ∀ p, 0 < D p → ∀ j ∈ I ∩ J, ∃ i ∈ I ∩ J, i ≠ j ∧ a i p + b i p ≤ a j p + b j p) : slope U t (-X α) (X β) ∈ Y.null D := by
  induction U using Finset.induction generalizing D I J α β with
  | empty => simp
  | insert n U nu ih =>
    have := h.div; have := k.div; have := h.memDivisors₂; have := k.memDivisors₂
    obtain ⟨_, _⟩ := union_subset_iff.1 u
    by_cases ni : n ∈ I <;> by_cases nj : n ∈ J
    rotate_left
    · have x := X_mul_mem (ih (h.erase (F := |a n - α|) n (by simp [sub_eq_zero])) k.inf (by clear ih w; grind) fun p q => by
        rw [show I.erase n ∩ J = I ∩ J by clear ih w; grind]; exact w p (lt_min_iff.1 q).1)
      rw [slope_insert nu]
      refine add_mem (k.prod' (by clear ih w; grind)) ?_
      rw [mem_null, map_mul, mk_X, cls_sub (h.memDivisors₂ n) h.div, h.cls ni] at x
      rwa [mem_null, map_mul, ← sub_eq_add_neg, map_sub]
    · have x := X_mul_mem (ih h.inf (k.erase (F := |b n - β|) n (by simp [sub_eq_zero])) (by clear ih w; grind) fun p q => by
        rw [show I ∩ J.erase n = I ∩ J by clear ih w; grind]; exact w p (lt_min_iff.1 q).1)
      rw [slope_insert' nu]
      refine add_mem (h.prod (by clear ih w; grind)) ?_
      simp only [mem_null, map_mul, map_add, mk_X, cls_sub (k.memDivisors₂ n) k.div, k.cls nj, Pi.neg_apply, map_neg] at x ⊢
      linear_combination -x
    · rw [slope_insert nu]
      exact add_mem (k.prod' (by clear ih w; grind)) (Ideal.mul_mem_left _ _ (ih h k (by clear ih w; grind) w))
    have w' (p) (q : 0 < D p) : ∃ i ∈ I.erase n ∩ J.erase n, a i p + b i p ≤ a n p + b n p :=
      (w p q n (by simp [ni, nj])).imp (by simp +contextual)
    obtain e | ne := (I.erase n ∩ J.erase n).eq_empty_or_nonempty
    · exact null_empty fun p q => by simpa [e] using w' p q
    obtain ⟨α', h', eα, rα⟩ := h.drop ni (ne.mono inter_subset_left)
    obtain ⟨β', k', eβ, rβ⟩ := k.drop nj (ne.mono inter_subset_right)
    obtain ⟨μ, dμ, hμ⟩ := exists_min (Y := Y) (a := fun i => a i + b i) (fun i => by divisor) ne
    have := h'.div; have := k'.div
    have u' : I.erase n ∪ J.erase n ⊆ U := by rwa [← erase_union_distrib, ← subset_insert_iff]
    have low (p) (q : 0 < D p) : α' p + β' p ≤ a n p + b n p := by
      obtain ⟨i, m, l⟩ := w' p q
      linarith [h'.le p q i (mem_inter.1 m).1, k'.le p q i (mem_inter.1 m).2]
    have c := cls_mul (D := D) (fun p q => by have := low p q; simp only [Pi.sub_apply, eα p q, eβ p q]; clear * - this; grind)
      (sub_mem h.div h'.div) (sub_mem k.div k'.div)
    have x : X (a n - α + β - β') * slope U t (-X α') (X β') ∈ Y.null D := by
      refine X_mul_mem (null_two (a n + b n - μ) (μ - α' - β') (fun p q => ?_) (ih h'.inf.inf k'.inf.inf u' fun p q j m => ?_)
        (h'.inf.inf.apart k'.inf.inf u' fun p _ j m => ?_))
      · replace q := (lt_min_iff.1 q).1
        have := low p q
        refine (min_le_right ..).trans ?_
        simp only [Pi.abs_apply, Pi.sub_apply, Pi.add_apply, eα p q, eβ p q]; clear * - this; grind
      · obtain ⟨i, mi, e⟩ := (hμ p).2
        simp only [Pi.inf_apply, lt_min_iff, Pi.sub_apply, Pi.add_apply] at q e
        by_cases c : i = j
        · obtain ⟨r, mr, ne, l⟩ := w p q.1.1 j (by simp at m; simp [m])
          exact ⟨r, by clear * - mr l q e c; grind, ne, l⟩
        · exact ⟨i, mi, c, e.trans_le ((hμ p).1 j m)⟩
      · have := (hμ p).1 j m
        exact (min_le_right ..).trans (by simp only [Pi.sub_apply, Pi.add_apply] at this ⊢; linarith)
    have y := k'.prod' (subset_union_right.trans u')
    simp (disch := divisor) only [mem_null, map_mul, map_prod, map_add, map_slope, map_neg, mk_X, cls_sub, cls_add, h.cls ni, Pi.neg_apply] at x y c rβ ⊢
    rw [slope_insert nu, slope_step (u' := -Y.cls D α') (v' := Y.cls D β') (by linear_combination rα) (by linear_combination rβ) (by linear_combination -c)]
    linear_combination x + y

theorem theta (h : IsLow Y D I a t α) (k : IsLow Y D J b (-t) β) (u : I ∪ J ⊆ U) (d : F ∈ Y.Div) (l : D ≤ F)
    (w : ∀ p, 0 < D p → ∀ j ∈ I ∩ J, a j p - α p + (b j p - β p) < F p → ∃ i ∈ I ∩ J, i ≠ j ∧ a i p + b i p ≤ a j p + b j p) :
    slope U t (-X α) (X β) ∈ Y.null D := by
  obtain e | ne := (I ∩ J).eq_empty_or_nonempty
  · exact h.apart k u (by simp [e])
  obtain ⟨μ, dμ, hμ⟩ := exists_min (a := fun i => a i - α + (b i - β)) (fun i => add_mem (sub_mem (h.memDivisors₂ i) h.div) (sub_mem (k.memDivisors₂ i) k.div)) ne
  refine null_two μ (F - μ) (fun p _ => by simpa using l p) (h.inf.apart k.inf u fun p _ i m => (min_le_right ..).trans ((hμ p).1 i m))
    (h.inf.twice k.inf u fun p q j m => ?_)
  obtain ⟨i, mi, e⟩ := (hμ p).2
  have := (hμ p).1 j m
  simp only [Pi.inf_apply, lt_min_iff, Pi.sub_apply, Pi.add_apply] at q e this
  by_cases c : i = j
  · exact w p q.1 j m (by subst c; linarith [q.2])
  · exact ⟨i, mi, c, by linarith⟩

end IsLow
end FormsAsCovers.Summit.Hecke
