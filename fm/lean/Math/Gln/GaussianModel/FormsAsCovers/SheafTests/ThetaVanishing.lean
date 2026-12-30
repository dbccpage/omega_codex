import Gln.GaussianModel.FormsAsCovers.SheafTests.NullPolynomials
import Gln.GaussianModel.FormsAsCovers.SheafTests.PatchFarTest

namespace FormsAsCovers.Tests
open Finset
open MvPolynomial (X)

section
variable {R R' : Type*} [CommRing R] [CommRing R'] {k : ℕ} {u v u' v' : R}

@[simp] theorem geom_zero : geom 0 u v = 0 := rfl
@[simp] theorem map_geom (f : R →+* R') : f (geom k u v) = geom k (f u) (f v) := by simp [geom]
theorem geom_comm : geom k u v = geom k v u := geom_sum₂_comm ..
theorem geom_succ' : geom (k + 1) u v = u ^ k + v * geom k u v := geom_sum₂_succ_eq u v
theorem geom_succ : geom (k + 1) u v = v ^ k + u * geom k u v := by rw [geom_comm, geom_succ', geom_comm]
theorem geom_mul : geom k u v * (u - v) = u ^ k - v ^ k := geom_sum₂_mul ..

theorem geom_step (a : u * (u - u') = 0) (b : v * (v - v') = 0) (c : (u - u') * (v - v') = 0) (k : ℕ) :
    geom (k + 1) u v = v' ^ k + (u + v - v') * geom k u' v' := by
  have p (k) : v ^ (k + 1) = v * v' ^ k := by
    induction k with
    | zero => simp
    | succ k i => linear_combination v * i + v' ^ k * b
  induction k with
  | zero => simp [geom_succ]
  | succ k i => rw [geom_succ, i, p, geom_succ]; linear_combination geom k u' v' * (a + c)

end

namespace Space
variable {P ι : Type} [DecidableEq ι] {Y : Space P} {D F α β : P → ℝ} {a b : ι → P → ℝ} {I J U : Finset ι} {n : ι}

structure IsMin (Y : Space P) (D : P → ℝ) (I : Finset ι) (a : ι → P → ℝ) (α : P → ℝ) : Prop where
  div : α ∈ Y.Div
  memDivisors₃ (i) : a i ∈ Y.Div
  null : ∀ i ∈ I, X (a i) ∈ Y.null D
  le (p) : 0 < D p → ∀ i ∈ I, α p ≤ a i p
  eq (p) : 0 < D p → ∃ i ∈ I, a i p = α p

omit [DecidableEq ι] in
theorem exists_min (d : ∀ i, a i ∈ Y.Div) (h : I.Nonempty) : ∃ α ∈ Y.Div, ∀ p, (∀ i ∈ I, α p ≤ a i p) ∧ ∃ i ∈ I, a i p = α p :=
  ⟨I.inf' h a, inf'_induction h a (p := (· ∈ Y.Div)) (fun _ x _ => inf_div x) fun i _ => d i, fun p =>
    ⟨fun _ m => inf'_le a m p, by simpa only [Finset.inf'_apply, eq_comm] using exists_mem_eq_inf' h (a · p)⟩⟩

namespace IsMin

omit [DecidableEq ι] in
theorem inf (h : Y.IsMin D I a α) : Y.IsMin (D ⊓ F) I a α :=
  ⟨h.div, h.memDivisors₃, fun i m => null_inf (h.null i m), fun p q => h.le p (lt_min_iff.1 q).1, fun p q => h.eq p (lt_min_iff.1 q).1⟩

theorem erase (h : Y.IsMin D I a α) (n) (ne : ∀ p, 0 < F p → a n p ≠ α p) : Y.IsMin (D ⊓ F) (I.erase n) a α :=
  ⟨h.div, h.memDivisors₃, fun i m => h.inf.null i (mem_of_mem_erase m), fun p q i m => h.inf.le p q i (mem_of_mem_erase m), fun p q => by
    have := h.inf.eq p q; have := ne p (lt_min_iff.1 q).2; grind⟩

theorem pow (h : Y.IsMin D I a α) {k : ℕ} (l : #I ≤ k) : X α ^ k ∈ Y.null D := by
  induction k generalizing D I with
  | zero => exact null_empty fun p q => by simpa [card_eq_zero.1 (Nat.le_zero.1 l)] using h.eq p q
  | succ k i =>
    obtain rfl | ⟨n, m⟩ := I.eq_empty_or_nonempty
    · exact Ideal.mul_mem_right _ _ (i h (by simp))
    have := X_mul_mem (i (h.erase (F := |a n - α|) n (by simp [sub_eq_zero])) (by simpa [m])) (sub_mem (h.memDivisors₃ n) h.div)
    simp only [mem_null, map_mul, map_pow, mk_X, cls_sub (h.memDivisors₃ n) h.div, cls_eq_zero.2 (h.null n m)] at this ⊢
    linear_combination -this

theorem apart (h : Y.IsMin D I a α) (k : Y.IsMin D J b β) (u : I ∪ J ⊆ U) (l : ∀ p, 0 < D p → ∀ i ∈ I ∩ J, D p ≤ a i p - α p + (b i p - β p)) :
    geom #U (-X α) (X β) ∈ Y.null D := by
  induction e : I ∩ J using Finset.induction generalizing D I J with
  | empty =>
    have := card_union_add_card_inter I J
    have := card_le_card u
    refine sum_mem fun r m => ?_
    rw [neg_pow]
    by_cases c : #I ≤ r
    · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (h.pow c))
    · exact Ideal.mul_mem_left _ _ (k.pow (by simp only [e, card_empty] at *; omega))
  | insert n s m i =>
    refine null_two (a n - α) (b n - β) (fun p q => l p q n (by simp [e])) (i (h.erase n (by simp +contextual [ne_of_gt])) k.inf (by grind) ?_ ?_)
      (i h.inf (k.erase n (by simp +contextual [ne_of_gt])) (by grind) ?_ ?_) (sub_mem (h.memDivisors₃ n) h.div) (sub_mem (k.memDivisors₃ n) k.div)
    any_goals exact fun p q j m => (min_le_left ..).trans (l p (lt_min_iff.1 q).1 j (by simp at m; simp [m]))
    · rw [erase_inter, e, erase_insert m]
    · rw [inter_erase, e, erase_insert m]

theorem drop (h : Y.IsMin D I a α) (m : n ∈ I) (ne : (I.erase n).Nonempty) :
    ∃ α', Y.IsMin D (I.erase n) a α' ∧ (∀ p, 0 < D p → α p = min (a n p) (α' p)) ∧ Y.cls D α * (Y.cls D α - Y.cls D α') = 0 := by
  obtain ⟨α', d, k⟩ := exists_min h.memDivisors₃ ne
  have e (p) (q : 0 < D p) : α p = min (a n p) (α' p) := by
    obtain ⟨⟨i, x, y⟩, j, z, w⟩ := And.intro (h.eq p q) (k p).2
    have := h.le p q n m; have := h.le p q j (mem_of_mem_erase z); have := (k p).1 i; clear k; grind
  refine ⟨α', ⟨d, h.memDivisors₃, fun i m => h.null i (mem_of_mem_erase m), fun p _ => (k p).1, fun p _ => (k p).2⟩, e, ?_⟩
  have := cls_mul (D := D) (fun p q => by simp [e p q, sub_eq_zero, le_total]) (sub_mem h.div (h.memDivisors₃ n)) (sub_mem h.div d)
  rwa [cls_sub h.div d, cls_sub h.div (h.memDivisors₃ n), cls_eq_zero.2 (h.null n m), sub_zero] at this

theorem twice (h : Y.IsMin D I a α) (k : Y.IsMin D J b β) (u : I ∪ J ⊆ U)
    (t : ∀ p, 0 < D p → ∀ j ∈ I ∩ J, ∃ i ∈ I ∩ J, i ≠ j ∧ a i p + b i p ≤ a j p + b j p) : geom #U (-X α) (X β) ∈ Y.null D := by
  induction U using Finset.induction generalizing D I J α β with
  | empty => simp
  | insert n U nu ih =>
    have := h.div; have := k.div; have := h.memDivisors₃; have := k.memDivisors₃
    rw [card_insert_of_notMem nu]
    obtain ⟨_, _⟩ := union_subset_iff.1 u
    by_cases ni : n ∈ I <;> by_cases nj : n ∈ J
    rotate_left
    · have x := X_mul_mem (ih (h.erase (F := |a n - α|) n (by simp [sub_eq_zero])) k.inf (by clear ih t; grind) fun p q => by
        rw [show I.erase n ∩ J = I ∩ J by clear ih t; grind]; exact t p (lt_min_iff.1 q).1)
      have y := k.pow (card_le_card (t := U) (by clear ih t; grind))
      simp [mem_null, cls_sub (h.memDivisors₃ n) h.div, cls_eq_zero.2 (h.null n ni), geom_succ] at x y ⊢
      simp [x, y]
    · have x := X_mul_mem (ih h.inf (k.erase (F := |b n - β|) n (by simp [sub_eq_zero])) (by clear ih t; grind) fun p q => by
        rw [show I ∩ J.erase n = I ∩ J by clear ih t; grind]; exact t p (lt_min_iff.1 q).1)
      have y := h.pow (card_le_card (t := U) (by clear ih t; grind))
      simp [mem_null, cls_sub (k.memDivisors₃ n) k.div, cls_eq_zero.2 (k.null n nj), geom_succ'] at x y ⊢
      rw [neg_pow, x, y]; simp
    · rw [geom_succ]
      exact add_mem (k.pow (card_le_card (by clear ih t; grind))) (Ideal.mul_mem_left _ _ (ih h k (by clear ih t; grind) t))
    have t' (p) (q : 0 < D p) : ∃ i ∈ I.erase n ∩ J.erase n, a i p + b i p ≤ a n p + b n p :=
      (t p q n (by simp [ni, nj])).imp (by simp +contextual)
    obtain e | ne := (I.erase n ∩ J.erase n).eq_empty_or_nonempty
    · exact null_empty fun p q => by simpa [e] using t' p q
    obtain ⟨α', h', eα, rα⟩ := h.drop ni (ne.mono inter_subset_left)
    obtain ⟨β', k', eβ, rβ⟩ := k.drop nj (ne.mono inter_subset_right)
    obtain ⟨μ, dμ, hμ⟩ := exists_min (Y := Y) (a := fun i => a i + b i) (fun i => by divisor) ne
    have := h'.div; have := k'.div
    have u' : I.erase n ∪ J.erase n ⊆ U := by rwa [← erase_union_distrib, ← subset_insert_iff]
    have low (p) (q : 0 < D p) : α' p + β' p ≤ a n p + b n p := by
      obtain ⟨i, m, l⟩ := t' p q
      linarith [h'.le p q i (mem_inter.1 m).1, k'.le p q i (mem_inter.1 m).2]
    have c := cls_mul (D := D) (fun p q => by have := low p q; simp only [Pi.sub_apply, eα p q, eβ p q]; clear * - this; grind)
      (sub_mem h.div h'.div) (sub_mem k.div k'.div)
    have x : X (a n - α + β - β') * geom #U (-X α') (X β') ∈ Y.null D := by
      refine X_mul_mem (null_two (a n + b n - μ) (μ - α' - β') (fun p q => ?_) (ih h'.inf.inf k'.inf.inf u' fun p q j m => ?_)
        (h'.inf.inf.apart k'.inf.inf u' fun p _ j m => ?_))
      · replace q := (lt_min_iff.1 q).1
        have := low p q
        refine (min_le_right ..).trans ?_
        simp only [Pi.abs_apply, Pi.sub_apply, Pi.add_apply, eα p q, eβ p q]; clear * - this; grind
      · obtain ⟨i, mi, e⟩ := (hμ p).2
        simp only [Pi.inf_apply, lt_min_iff, Pi.sub_apply, Pi.add_apply] at q e
        by_cases c : i = j
        · obtain ⟨r, mr, ne, l⟩ := t p q.1.1 j (by simp at m; simp [m])
          exact ⟨r, by clear * - mr l q e c; grind, ne, l⟩
        · exact ⟨i, mi, c, e.trans_le ((hμ p).1 j m)⟩
      · have := (hμ p).1 j m
        exact (min_le_right ..).trans (by simp only [Pi.sub_apply, Pi.add_apply] at this ⊢; linarith)
    have y := k'.pow (card_le_card (subset_union_right.trans u'))
    simp (disch := divisor) only [mem_null, map_mul, map_pow, map_geom, map_neg, mk_X, cls_sub, cls_add, cls_eq_zero.2 (h.null n ni)] at x y c ⊢
    rw [geom_step (u' := -Y.cls D α') (by linear_combination rα) rβ (by linear_combination -c)]
    linear_combination x + y

theorem theta (h : Y.IsMin D I a α) (k : Y.IsMin D J b β) (u : I ∪ J ⊆ U) (d : F ∈ Y.Div) (l : D ≤ F)
    (t : ∀ p, 0 < D p → ∀ j ∈ I ∩ J, a j p - α p + (b j p - β p) < F p → ∃ i ∈ I ∩ J, i ≠ j ∧ a i p + b i p ≤ a j p + b j p) :
    geom #U (-X α) (X β) ∈ Y.null D := by
  obtain e | ne := (I ∩ J).eq_empty_or_nonempty
  · exact h.apart k u (by simp [e])
  obtain ⟨μ, dμ, hμ⟩ := exists_min (a := fun i => a i - α + (b i - β)) (fun i => add_mem (sub_mem (h.memDivisors₃ i) h.div) (sub_mem (k.memDivisors₃ i) k.div)) ne
  refine null_two μ (F - μ) (fun p _ => by simpa using l p) (h.inf.apart k.inf u fun p _ i m => (min_le_right ..).trans ((hμ p).1 i m))
    (h.inf.twice k.inf u fun p q j m => ?_)
  obtain ⟨i, mi, e⟩ := (hμ p).2
  have := (hμ p).1 j m
  simp only [Pi.inf_apply, lt_min_iff, Pi.sub_apply, Pi.add_apply] at q e this
  by_cases c : i = j
  · exact t p q.1 j m (by subst c; linarith [q.2])
  · exact ⟨i, mi, c, by linarith⟩

end IsMin

variable {k : ℕ} {e : P → ℝ} {a : Fin k → P → ℝ} {i j : Fin k}

theorem IsFrame.cls_eq (h : Y.IsFrame e a) (l : ∀ p, 0 < D p → a i p < e p ∧ a j p < e p) : Y.cls D (a i) = Y.cls D (a j) := by
  rw [← sub_eq_zero, ← cls_sub (h.div i) (h.div j)]
  exact cls_flat ⟨(h.flat i j).mono l, neg_sub (a i) _ ▸ (h.flat j i).mono fun p q => (l p q).symm⟩ (sub_mem (h.div i) (h.div j))

theorem IsFrame.isMin (h : Y.IsFrame e a) (l : F ≤ D) (s : ∀ p, 0 < D p → 2 * D p ≤ e p - a i p)
    (c : ∀ j, (∀ p, 0 < F p → a j p < 2 * D p) ∨ ∀ p, 0 < F p → D p < a j p) :
    ∃ I, Y.IsMin F I (fun j => a j - a i) (-a i) ∧ ∀ p, 0 < F p → ∀ j, a j p ≤ D p → j ∈ I := by
  classical
  have m (p) (q : 0 < F p) (j) (l : a j p ≤ D p) : j ∈ ({j | ∀ p, 0 < F p → a j p < 2 * D p} : Finset _) := by
    simpa using (c j).resolve_right fun h => (h p q).not_ge l
  refine ⟨_, ⟨neg_mem (h.div i), fun j => sub_mem (h.div j) (h.div i), fun j m => ?_, fun p _ j _ => by simpa using h.nonneg j p, fun p q => ?_⟩, m⟩
  · rw [← cls_eq_zero, cls_sub (h.div j) (h.div i), sub_eq_zero]
    exact h.cls_eq fun p q => by constructor <;> linarith [(mem_filter.1 m).2 p q, s p (q.trans_le (l p)), h.nonneg i p, l p]
  · obtain ⟨j, z⟩ := h.zero p
    exact ⟨j, m p q j (by linarith [l p, show a j p = 0 from z]), by simp [z]⟩

theorem IsFrame.pow (h : Y.IsFrame e a) (d : e ∈ Y.Div) (i) : X (a i) ^ k ∈ Y.null (e - a i) := by
  refine null_of_le (D := (2⁻¹ : ℝ) • (e - a i)) (null_split a h.div (Y.Div.smul_mem _ (sub_mem d (h.div i))) fun F l c => ?_) 2 (by simp)
  obtain ⟨I, m, -⟩ := h.isMin (i := i) l (by simp) c
  have := m.pow (card_finset_fin_le I)
  simp only [mem_null, map_pow, mk_X, cls_neg (h.div i)] at this ⊢
  rw [← neg_neg (Y.cls F _), neg_pow, this, mul_zero]

end Space

namespace Patch
open Space
variable {P Λ : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} (π : Patch Y k Λ) (i j : Fin k)

theorem theta_null : π.theta i j ∈ Y.null (π.piece i j ⊓ π.main) := by
  refine null_of_le (D := (2⁻¹ : ℝ) • (π.piece i j ⊓ π.main)) (null_of_div fun D d _ s => ?_) 2 (by simp)
  replace s (p) (q : 0 < D p) : 2 * D p ≤ π.e p - π.a i p ∧ 2 * D p ≤ π.e p - π.b j p ∧ 2 * D p ≤ π.main p := by
    have := s p q; simp only [piece, Pi.smul_apply, Pi.inf_apply, Pi.sub_apply, Pi.sup_apply, smul_eq_mul] at this; clear s; grind
  refine null_split (Sum.elim π.a π.b) (by simp [π.left.div, π.right.div]) d fun F l c => ?_
  obtain ⟨I, h, mi⟩ := π.left.isMin l (fun p q => (s p q).1) fun n => c (.inl n)
  obtain ⟨J, h', mj⟩ := π.right.isMin l (fun p q => (s p q).2.1) fun n => c (.inr n)
  have := h.theta h' (subset_univ _) d l fun p q n _ x => by
    obtain ⟨s₁, -, s₂⟩ := s p (q.trans_le (l p))
    simp only [Pi.sub_apply, Pi.neg_apply] at x ⊢
    obtain ⟨r, ne, y⟩ := π.twice p n (by linarith [l p, π.left.nonneg i p]) (by linarith [l p])
    exact ⟨r, mem_inter.2 ⟨mi p q r (by linarith [π.right.nonneg r p]), mj p q r (by linarith [π.left.nonneg r p])⟩, ne, by linarith⟩
  simpa [mem_null, theta, cls_neg (π.left.div i), cls_neg (π.right.div j)] using this

end Patch
end FormsAsCovers.Tests
