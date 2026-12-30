import Gln.GaussianModel.FormsAsCovers.SheafTests.ThetaVanishing

namespace FormsAsCovers.Near
open Tests Tests.Space Finset
variable {P ι R R' : Type} [CommRing R] [CommRing R'] {Y : Space P} {A B : Set P} {cl : (P → ℝ) →+ R} {u v α β F F' : P → ℝ} {a b : ι → P → ℝ}
  {I J U : Finset ι}

def Obeys (Y : Space P) (A : Set P) (cl : (P → ℝ) →+ R) : Prop :=
  ∀ l : List (P → ℝ), (∀ u ∈ l, u ∈ Y.Div) → (∀ p ∈ A, ∃ u ∈ l, u p = 0) → (l.map cl).prod = 0

namespace Obeys
variable (o : Obeys Y A cl)
include o

theorem mul (e : ∀ p ∈ A, u p = 0 ∨ v p = 0) (h : u ∈ Y.Div) (k : v ∈ Y.Div) : cl u * cl v = 0 := by
  simpa using o [u, v] (by simp [h, k]) (by simpa using e)

theorem empty (e : ∀ p, p ∉ A) (x : R) : x = 0 := by
  have : (1 : R) = 0 := o [] (by simp) (by simpa using e)
  rw [← mul_one x, this, mul_zero]

theorem beside (d : v ∈ Y.Div) {x : R}
    (h : ∀ (R' : Type) [CommRing R'] (f : R →+* R'), Obeys Y (A ∩ {p | v p ≠ 0}) (f.toAddMonoidHom.comp cl) → f x = 0) : cl v * x = 0 := by
  let S : Ideal R := LinearMap.ker (LinearMap.mulLeft R (cl v))
  refine (Ideal.Quotient.eq_zero_iff_mem (I := S)).1 (h _ _ fun l m e => ?_)
  have := (Ideal.Quotient.eq_zero_iff_mem (I := S) (a := (l.map cl).prod)).2 (o (v :: l) (by simpa [d] using m) fun p q => by
    by_cases c : v p = 0
    · simp [c]
    · simpa [c] using e p ⟨q, c⟩)
  rwa [map_list_prod, List.map_map] at this

end Obeys

theorem exists_halves (d : v ∈ Y.Div) (f : F ∈ Y.Div) :
    ∃ u ∈ Y.Div, ∀ p, 0 ≤ F p → |u p| ≤ min |v p| (F p) ∧ |v p - u p| ≤ max (|v p| - F p) 0 :=
  ⟨(v ⊓ F) ⊔ -F, by divisor, fun p _ => by simp only [Pi.sup_apply, Pi.inf_apply, Pi.neg_apply]; grind⟩

structure Least (Y : Space P) (A : Set P) (cl : (P → ℝ) →+ R) (I : Finset ι) (a : ι → P → ℝ) (α : P → ℝ) : Prop where
  div : α ∈ Y.Div
  coeffMemDivisors (i) : a i ∈ Y.Div
  null : ∀ i ∈ I, cl (a i) = 0
  le : ∀ p ∈ A, ∀ i ∈ I, α p ≤ a i p
  eq : ∀ p ∈ A, ∃ i ∈ I, a i p = α p

namespace Least

theorem mono (h : Least Y A cl I a α) (l : B ⊆ A) : Least Y B cl I a α := ⟨h.div, h.coeffMemDivisors, h.null, fun p q => h.le p (l q), fun p q => h.eq p (l q)⟩

theorem map (h : Least Y A cl I a α) (f : R →+* R') : Least Y A (f.toAddMonoidHom.comp cl) I a α :=
  ⟨h.div, h.coeffMemDivisors, fun i m => by simp [h.null i m], h.le, h.eq⟩

theorem on (h : Least Y A cl I a α) (f : R →+* R') : Least Y (A ∩ B) (f.toAddMonoidHom.comp cl) I a α := (h.mono Set.inter_subset_left).map f

variable [DecidableEq ι]

theorem erase (h : Least Y A cl I a α) (n) (ne : ∀ p ∈ A, a n p ≠ α p) : Least Y A cl (I.erase n) a α :=
  ⟨h.div, h.coeffMemDivisors, fun i m => h.null i (mem_of_mem_erase m), fun p q i m => h.le p q i (mem_of_mem_erase m), fun p q => by
    have := h.eq p q; have := ne p q; grind⟩

theorem pow (o : Obeys Y A cl) (h : Least Y A cl I a α) {k : ℕ} (l : #I ≤ k) : cl α ^ k = 0 := by
  induction k generalizing R A I with
  | zero => exact o.empty (fun p q => by simpa [card_eq_zero.1 (Nat.le_zero.1 l)] using h.eq p q) _
  | succ k i =>
    obtain rfl | ⟨n, m⟩ := I.eq_empty_or_nonempty
    · rw [pow_succ, i o h (by simp), zero_mul]
    have := o.beside (sub_mem (h.coeffMemDivisors n) h.div) (x := cl α ^ k) fun _ _ f o => by
      simpa using i o ((h.on f).erase n fun p q => sub_ne_zero.1 q.2) (by simpa [m])
    rw [map_sub, h.null n m] at this
    linear_combination -this

theorem apart (o : Obeys Y A cl) (d : v ∈ Y.Div) (h : Least Y (A ∩ {p | v p ≠ 0}) cl I a α) (k : Least Y (A ∩ {p | v p ≠ 0}) cl J b β) (s : I ∪ J ⊆ U)
    (l : ∀ p ∈ A ∩ {p | v p ≠ 0}, ∀ i ∈ I ∩ J, |v p| ≤ a i p - α p + (b i p - β p)) : cl v * geom #U (-cl α) (cl β) = 0 := by
  induction e : I ∩ J using Finset.induction generalizing v I J with
  | empty =>
    have := card_union_add_card_inter I J
    have := card_le_card s
    refine o.beside d fun _ _ f o => ?_
    rw [map_geom]
    refine sum_eq_zero fun r m => ?_
    rw [map_neg, neg_pow]
    by_cases c : #I ≤ r
    · simp [show f (cl α) ^ r = 0 from (h.map f).pow o c]
    · simp [show f (cl β) ^ (#U - 1 - r) = 0 from (k.map f).pow o (by simp only [e, card_empty] at *; omega)]
  | insert n t m i =>
    have mn : n ∈ I ∩ J := by simp [e]
    obtain ⟨u, du, hu⟩ := exists_halves d (sub_mem (h.coeffMemDivisors n) h.div |> sup_div (u := 0) (zero_mem _))
    replace hu p := hu p (le_max_left ..)
    have q (p) (m : p ∈ A) (x : u p ≠ 0 ∨ (v - u) p ≠ 0) : p ∈ A ∩ {p | v p ≠ 0} ∧ |u p| ≤ |v p| ∧ |(v - u) p| ≤ |v p| ∧
        (u p ≠ 0 → a n p ≠ α p) ∧ ((v - u) p ≠ 0 → b n p ≠ β p) := by
      have y := hu p
      simp only [Pi.sub_apply, Pi.sup_apply, Pi.zero_apply] at x y ⊢
      have m : p ∈ A ∩ {p | v p ≠ 0} := ⟨m, show v p ≠ 0 by clear * - x y; grind⟩
      have w := l p m n mn
      exact ⟨m, by clear * - y w; grind⟩
    have x := i du ((h.mono fun p m => (q p m.1 (.inl m.2)).1).erase n fun p m => (q p m.1 (.inl m.2)).2.2.2.1 m.2)
      (k.mono fun p m => (q p m.1 (.inl m.2)).1) (by clear * - s; grind)
      (fun p m j x => (q p m.1 (.inl m.2)).2.1.trans (l p (q p m.1 (.inl m.2)).1 j (by simp at x; simp [x]))) (by rw [erase_inter, e, erase_insert m])
    have y := i (sub_mem d du) (h.mono fun p m => (q p m.1 (.inr m.2)).1)
      ((k.mono fun p m => (q p m.1 (.inr m.2)).1).erase n fun p m => (q p m.1 (.inr m.2)).2.2.2.2 m.2) (by clear * - s; grind)
      (fun p m j x => (q p m.1 (.inr m.2)).2.2.1.trans (l p (q p m.1 (.inr m.2)).1 j (by simp at x; simp [x]))) (by rw [inter_erase, e, erase_insert m])
    rw [map_sub] at y
    linear_combination x + y

theorem drop (o : Obeys Y A cl) (h : Least Y A cl I a α) {n} (m : n ∈ I) (ne : (I.erase n).Nonempty) :
    ∃ α', Least Y A cl (I.erase n) a α' ∧ (∀ p ∈ A, α p = min (a n p) (α' p)) ∧ cl α * (cl α - cl α') = 0 := by
  obtain ⟨α', d, k⟩ := exists_min h.coeffMemDivisors ne
  have e (p) (q : p ∈ A) : α p = min (a n p) (α' p) := by
    obtain ⟨⟨i, x, y⟩, j, z, w⟩ := And.intro (h.eq p q) (k p).2
    have := h.le p q n m; have := h.le p q j (mem_of_mem_erase z); have := (k p).1 i; clear k o; grind
  refine ⟨α', ⟨d, h.coeffMemDivisors, fun i m => h.null i (mem_of_mem_erase m), fun p _ => (k p).1, fun p _ => (k p).2⟩, e, ?_⟩
  simpa [h.null n m] using o.mul (fun p q => by simp [e p q, sub_eq_zero, le_total]) (sub_mem h.div (h.coeffMemDivisors n)) (sub_mem h.div d)

theorem twice (o : Obeys Y A cl) (h : Least Y A cl I a α) (k : Least Y A cl J b β) (s : I ∪ J ⊆ U)
    (t : ∀ p ∈ A, ∀ j ∈ I ∩ J, ∃ i ∈ I ∩ J, i ≠ j ∧ a i p + b i p ≤ a j p + b j p) : geom #U (-cl α) (cl β) = 0 := by
  induction U using Finset.induction generalizing R A I J α β with
  | empty => simp
  | insert n U nu ih =>
    have := h.div; have := k.div; have := h.coeffMemDivisors; have := k.coeffMemDivisors
    rw [card_insert_of_notMem nu]
    obtain ⟨si, sj⟩ := union_subset_iff.1 s
    by_cases ni : n ∈ I <;> by_cases nj : n ∈ J
    rotate_left
    · have x := o.beside (sub_mem (h.coeffMemDivisors n) h.div) (x := geom #U (-cl α) (cl β)) fun _ _ f o => by
        simpa using ih o ((h.on f).erase n fun p q => sub_ne_zero.1 q.2) (k.on f) (by clear * - si sj nj; grind) fun p q => by
          rw [show I.erase n ∩ J = I ∩ J by clear * - nj; grind]; exact t p q.1
      have y := k.pow o (card_le_card (t := U) (by clear * - sj nj; grind))
      rw [map_sub, h.null n ni] at x
      rw [geom_succ]; linear_combination x + y
    · have x := o.beside (sub_mem (k.coeffMemDivisors n) k.div) (x := geom #U (-cl α) (cl β)) fun _ _ f o => by
        simpa using ih o (h.on f) ((k.on f).erase n fun p q => sub_ne_zero.1 q.2) (by clear * - si sj ni; grind) fun p q => by
          rw [show I ∩ J.erase n = I ∩ J by clear * - ni; grind]; exact t p q.1
      rw [map_sub, k.null n nj] at x
      rw [geom_succ', neg_pow, h.pow o (card_le_card (t := U) (by clear * - si ni; grind))]; linear_combination -x
    · rw [geom_succ, k.pow o (card_le_card (by clear * - sj nj; grind)), ih o h k (by clear * - si sj ni nj; grind) t]; simp
    have t' (p) (q : p ∈ A) : ∃ i ∈ I.erase n ∩ J.erase n, a i p + b i p ≤ a n p + b n p :=
      (t p q n (by simp [ni, nj])).imp (by simp +contextual)
    obtain e | ne := (I.erase n ∩ J.erase n).eq_empty_or_nonempty
    · exact o.empty (fun p q => by simpa [e] using t' p q) _
    obtain ⟨α', h', eα, rα⟩ := h.drop o ni (ne.mono inter_subset_left)
    obtain ⟨β', k', eβ, rβ⟩ := k.drop o nj (ne.mono inter_subset_right)
    obtain ⟨μ, dμ, hμ⟩ := exists_min (Y := Y) (a := fun i => a i + b i) (fun i => by divisor) ne
    have := h'.div; have := k'.div
    have s' : I.erase n ∪ J.erase n ⊆ U := by rwa [← erase_union_distrib, ← subset_insert_iff]
    have low (p) (q : p ∈ A) : α' p + β' p ≤ μ p ∧ μ p ≤ a n p + b n p := by
      obtain ⟨i, m, l⟩ := t' p q
      obtain ⟨j, mj, e : a j p + b j p = _⟩ := (hμ p).2
      exact ⟨by linarith [h'.le p q j (mem_inter.1 mj).1, k'.le p q j (mem_inter.1 mj).2], ((hμ p).1 i m).trans l⟩
    have c := o.mul (fun p q => by have := low p q; simp only [Pi.sub_apply, eα p q, eβ p q]; clear * - this; grind)
      (sub_mem h.div h'.div) (sub_mem k.div k'.div)
    have dv : a n - α + β - β' ∈ Y.Div := by divisor
    obtain ⟨u, du, hu⟩ := exists_halves (F := a n + b n - μ) dv (by divisor)
    replace hu (p) (q : p ∈ A) := hu p (sub_nonneg.2 (low p q).2)
    simp only [Pi.sub_apply, Pi.add_apply] at hu hμ
    have x := o.beside du (x := geom #U (-cl α') (cl β')) fun _ _ f o => by
      refine Eq.trans (by simp) (ih o (h'.on f) (k'.on f) s' fun p q j m => ?_)
      obtain ⟨i, mi, e⟩ := (hμ p).2
      have pos := (abs_pos.2 q.2).trans_le ((hu p q.1).1.trans (min_le_right ..))
      by_cases c : i = j
      · obtain ⟨r, mr, ne, l⟩ := t p q.1 j (by simp at m; simp [m])
        exact ⟨r, by clear * - mr l pos e c; grind, ne, l⟩
      · exact ⟨i, mi, c, e.trans_le ((hμ p).1 j m)⟩
    have x' := apart o (sub_mem dv du) (h'.mono Set.inter_subset_left) (k'.mono Set.inter_subset_left) s' fun p q j m => (hu p q.1).2.trans (by
      have y := low p q.1; have := (hμ p).1 j m
      rw [eα p q.1, eβ p q.1]; clear * - y this; grind)
    have y := k'.pow o (card_le_card (subset_union_right.trans s'))
    simp only [map_sub, map_add, h.null n ni] at x' c
    rw [geom_step (u' := -cl α') (by linear_combination rα) rβ (by linear_combination -c)]
    linear_combination x + x' + y

end Least

theorem Obeys.theta [Fintype ι] [DecidableEq ι] (o : Obeys Y A cl) {ξ η ε : P → ℝ} (h : Least Y A cl I (fun i => a i - ξ) (-ξ))
    (k : Least Y A cl J (fun i => b i - η) (-η)) (d : ε ∈ Y.Div) (pos : 0 ≤ ε) (small : ∀ u ∈ Y.Div, (∀ p ∈ A, |u p| ≤ ε p) → cl u = 0)
    (t : ∀ p ∈ A, ∀ j ∈ I ∩ J, ∃ i ∈ I ∩ J, i ≠ j ∧ a i p + b i p ≤ a j p + b j p + ε p) : geom (Fintype.card ι) (cl ξ) (-cl η) = 0 := by
  obtain e | ne := (I ∩ J).eq_empty_or_nonempty
  · simpa using h.twice o k (subset_univ _) (by simp [e])
  have dξ : ξ ∈ Y.Div := by simpa using h.div
  have da i : a i ∈ Y.Div := by simpa using sub_mem (h.coeffMemDivisors i) h.div
  have db i : b i ∈ Y.Div := by simpa using sub_mem (k.coeffMemDivisors i) k.div
  obtain ⟨μ, dμ, hμ⟩ := exists_min (Y := Y) (a := fun i => a i + b i) (fun i => by divisor) ne
  obtain ⟨r, hr⟩ : ∃ r : ι → P → ℝ, r = fun i => ε ⊓ ((μ + ε - a i - b i) ⊔ 0) := ⟨_, rfl⟩
  have dr i : r i ∈ Y.Div := by rw [hr]; divisor
  have br i p : 0 ≤ r i p ∧ r i p ≤ ε p := by rw [hr]; exact ⟨le_min (pos p) (le_max_right ..), min_le_left ..⟩
  have dx i : a i - ξ + r i ∈ Y.Div := by divisor
  obtain ⟨α, dα, hα⟩ := exists_min dx (ne.mono inter_subset_left)
  have h' : Least Y A cl I (fun i => a i - ξ + r i) α := ⟨dα, dx, fun i m => by
    rw [map_add, h.null i m, small _ (dr i) fun p _ => by rw [abs_of_nonneg (br i p).1]; exact (br i p).2, add_zero], fun p _ => (hα p).1, fun p _ => (hα p).2⟩
  have e := small (α + ξ) (by divisor) fun p q => by
    obtain ⟨⟨i, m, x⟩, j, n, y⟩ := And.intro (h.eq p q) (hα p).2
    have l := (hα p).1 i m; have l' := h.le p q j n
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at x y l l' ⊢
    rw [abs_le]; constructor <;> linarith [br i p, br j p]
  rw [map_add, add_eq_zero_iff_neg_eq] at e
  refine Eq.trans (by simp [e]) (h'.twice o k (subset_univ _) fun p q j m => ?_)
  simp only [Pi.add_apply] at hμ
  obtain ⟨i, mi, ne, l⟩ : ∃ i ∈ I ∩ J, i ≠ j ∧ a i p + b i p ≤ μ p + ε p := by
    obtain ⟨i, mi, e⟩ := (hμ p).2
    by_cases c : i = j
    · subst c; exact e ▸ t p q i m
    · exact ⟨i, mi, c, by linarith [show 0 ≤ ε p from pos p]⟩
  refine ⟨i, mi, ne, ?_⟩
  have x := (hμ p).1 i mi; have y := (hμ p).1 j m
  simp only [hr, Pi.add_apply, Pi.sub_apply, Pi.inf_apply, Pi.sup_apply, Pi.zero_apply]; clear * - x y l; grind

end FormsAsCovers.Near
