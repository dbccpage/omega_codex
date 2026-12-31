import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.Koszul

namespace SteinbergRankThree.Lam
open Finset

variable {R V A ι κ : Type*} [Ring R] [AddCommGroup V] [Module R V] [SetLike A V] [AddSubgroupClass A V] [LinearOrder ι] [LinearOrder κ]
  {q : ι → Module.End R V} {r : κ → Module.End R V} {M N : Finset ι → A} {x : V}

theorem kos_ite (p : ℕ → Prop) [DecidablePred p] (x : Finset ι → V) (S) :
    kos q (fun S => if p (S.card + 1) then x S else 0) S = if p S.card then kos q x S else 0 := by
  unfold kos
  split_ifs with h
  · exact sum_congr rfl fun c m => by simp only [card_erase_add_one m, h, ite_true]
  · exact sum_eq_zero fun c m => by simp only [card_erase_add_one m, h, ite_false, map_zero, smul_zero]

theorem kos_comm (h : ∀ a c, Commute (q a) (r c)) (x : Finset κ → Finset ι → V) (T S) :
    kos q (fun S => kos r (x · S) T) S = kos r (fun T => kos q (x T) S) T := by
  simp only [kos, map_sum, map_zsmul, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => by rw [smul_comm]; congr 2; exact LinearMap.congr_fun (h a c) _

theorem kos_pair {a b : ι} (l : a < b) (x : Finset ι → V) : kos q x {a, b} = q a (x {b}) - q b (x {a}) := by
  simp [kos, sum_pair l.ne, filter_insert, filter_singleton, l, l.not_gt, l.ne, erase_insert_of_ne, sub_eq_add_neg]

namespace KosExact

omit [AddSubgroupClass A V] in
theorem congr (h : KosExact q M) (e : ∀ S, M S = N S) : KosExact q N := funext e ▸ h

theorem quot (h : KosExact q M) (k : KosExact q N) (l : ∀ S, ∀ x ∈ N S, x ∈ M S) (c : ∀ a b, Commute (q a) (q b)) {x : Finset ι → V}
    (m : ∀ S, x S ∈ M S) (e : ∀ S, kos q x S ∈ N S) : ∃ y : Finset ι → V, (∀ S, y S ∈ M S) ∧ ∀ S, x S - kos q y S ∈ N S := by
  obtain ⟨z, n, d⟩ := k _ e (kos_kos c x)
  obtain ⟨y, o, f⟩ := h (x - z) (fun S => sub_mem (m S) (l _ _ (n S))) (by rw [kos_sub, d, sub_self])
  exact ⟨y, o, by simpa [f] using n⟩

theorem mem (h : KosExact q M) (k : KosExact q N) (l : ∀ S, ∀ x ∈ N S, x ∈ M S) (c : ∀ a b, Commute (q a) (q b)) (m : x ∈ M ∅)
    (e : ∀ a, q a x ∈ N {a}) : x ∈ N ∅ := by
  obtain ⟨y, -, f⟩ := h.quot k l c (x := fun S => if S.card + 1 = 1 then x else 0) (fun S => by split_ifs <;> simp_all) fun S => by
    rw [kos_ite (· = 1)]; split_ifs with o
    · obtain ⟨a, rfl⟩ := card_eq_one.1 o; simpa using e a
    · exact zero_mem _
  simpa using f ∅

theorem eq_zero (h : KosExact q M) (m : x ∈ M ∅) (e : ∀ a, q a x = 0) : x = 0 := by
  obtain ⟨y, -, f⟩ := h (fun S => if S.card + 1 = 1 then x else 0) (fun S => by split_ifs <;> simp_all) <| funext fun S => by
    rw [kos_ite (· = 1)]; split_ifs with o
    · obtain ⟨a, rfl⟩ := card_eq_one.1 o; simpa using e a
    · rfl
  simpa using (congrFun f ∅).symm

theorem one (h : KosExact q M) {x : ι → V} (m : ∀ a, x a ∈ M {a}) (e : ∀ a b, q a (x b) = q b (x a)) : ∃ y ∈ M ∅, ∀ a, q a y = x a := by
  refine (h (fun S => if S.card + 1 = 2 then ∑ a ∈ S, x a else 0) (fun S => ?_) (funext fun S => ?_)).elim fun y ⟨n, f⟩ =>
    ⟨_, n ∅, fun a => by simpa using congrFun f {a}⟩
  · split_ifs with o
    · obtain ⟨a, rfl⟩ := card_eq_one.1 (Nat.succ_injective o); simpa using m a
    · exact zero_mem _
  · rw [kos_ite (· = 2)]; split_ifs with o
    · obtain ⟨a, b, n, rfl⟩ := card_eq_two.1 o
      obtain l | l := n.lt_or_gt
      · simp [kos_pair l, e a b]
      · rw [pair_comm]; simp [kos_pair l, e a b]
    · rfl

theorem top [Fintype ι] (h : KosExact q M) (m : x ∈ M .univ) : ∃ y : ι → V, (∀ a, y a ∈ M (Finset.univ.erase a)) ∧ ∑ a, q a (y a) = x := by
  obtain ⟨y, n, f⟩ := h (fun S => if S = univ then x else 0) (fun S => by split_ifs <;> simp_all) <| funext fun S => sum_eq_zero fun c _ => by
    simp [show S.erase c ≠ univ from fun e => notMem_erase c S (e ▸ mem_univ c)]
  exact ⟨fun a => (-1 : ℤ) ^ (univ.filter (· < a)).card • y (univ.erase a), fun a => zsmul_mem (n _) _, by simpa [kos] using congrFun f univ⟩

variable {M : Finset κ → Finset ι → A}

variable (q) in
def Below (M : Finset ι → A) (n : ℕ) : Prop :=
  ∀ x : Finset ι → V, (∀ S, x S ∈ M S) → (∀ S, n ≤ S.card → x S = 0) → kos q x = 0 → ∃ y : Finset ι → V, (∀ S, y S ∈ M S) ∧ kos q y = x

omit [AddSubgroupClass A V] in
theorem of_below [Fintype ι] (h : ∀ n, Below q N n) : KosExact q N := fun x m =>
  h (Fintype.card ι + 1) x m fun S l => absurd S.card_le_univ (by omega)

variable (cq : ∀ a b, Commute (q a) (q b)) (c : ∀ a c, Commute (q a) (r c)) (cr : ∀ b c, Commute (r b) (r c)) (ex : ∀ S, KosExact r (M · S))
  (mq : ∀ T S, ∀ a ∈ S, ∀ x ∈ M T (S.erase a), q a x ∈ M T S) (mr : ∀ T S, ∀ c ∈ T, ∀ x ∈ M (T.erase c) S, r c x ∈ M T S)
include cq c cr ex mq mr

theorem coker {n} (h : ∀ k < n, ∀ T, Below q (M T) k) {x y : Finset κ → Finset ι → V} (m : ∀ T S, x T S ∈ M T S) (o : ∀ T S, y T S ∈ M T S)
    (z : ∀ T S, n ≤ S.card → x T S = 0) (e : ∀ T S, kos q (y T) S = kos r (x · S) T) :
    ∃ a b : Finset κ → Finset ι → V, (∀ T S, a T S ∈ M T S) ∧ (∀ T S, b T S ∈ M T S) ∧ ∀ T S, x T S = kos r (a · S) T + kos q (b T) S := by
  induction n generalizing x y with
  | zero => exact ⟨0, 0, by simp, by simp, by simp [z, kos]⟩
  | succ n ih =>
    obtain ⟨y, o, s, e⟩ : ∃ y : Finset κ → Finset ι → V, (∀ T S, y T S ∈ M T S) ∧ (∀ T S, n ≤ S.card → y T S = 0) ∧
        ∀ T S, kos q (y T) S = kos r (x · S) T := by
      refine ⟨fun T S => if S.card + 1 < n + 1 then y T S else 0, fun T S => ?_, fun T S l => ite_eq_right (by omega), fun T S => ?_⟩
      · dsimp only; split_ifs <;> simp [o]
      · rw [kos_ite (· < n + 1)]; split_ifs with l
        exacts [e T S, by simp [kos, z _ S (not_lt.1 l)]]
    choose w mw ew using fun T => h n n.lt_succ_self T (fun S => kos r (y · S) T) (fun S => kos_mem fun c k => mr T S c k _ (o _ _))
      (fun S l => by simp [kos, s _ S l]) (funext fun S => by simp only [kos_comm c, e]; exact congrFun (kos_kos cr _) T)
    obtain ⟨a, b, ma, -, f⟩ := ih (fun k l => h k (by omega)) o mw s fun T => congrFun (ew T)
    choose u mu eu using fun S => ex S ((x · S) - fun T => kos q (a T) S) (fun T => sub_mem (m T S) (kos_mem fun c k => mq T S c k _ (ma _ _))) <|
      funext fun T => by
        rw [kos_sub, Pi.sub_apply, ← e, ← kos_comm c, show y T = (fun S => kos r (a · S) T) + kos q (b T) from funext (f T), kos_add, kos_kos cq]
        simp
    exact ⟨fun T S => u S T, a, fun T S => mu S T, ma, fun T S => by simp [eu]⟩

theorem boundary {n} (h : ∀ k < n, ∀ T, Below q (M T) k) {x : Finset ι → V} (m : ∀ S, x S ∈ M ∅ S) (z : ∀ S, n ≤ S.card → x S = 0)
    (e : ∀ c, ∃ y : Finset ι → V, (∀ S, y S ∈ M {c} S) ∧ ∀ S, kos q y S = r c (x S)) : ∃ y : Finset ι → V, (∀ S, y S ∈ M ∅ S) ∧ kos q y = x := by
  choose y o e using e
  refine (coker cq c cr ex mq mr h (x := fun T S => if T.card + 1 = 1 then x S else 0) (y := fun T => if T.card = 1 then ∑ c ∈ T, y c else 0)
    (fun T S => ?_) (fun T S => ?_) (fun T S l => by simp [z S l]) fun T S => ?_).elim fun a ⟨b, _, n, f⟩ =>
      ⟨b ∅, n ∅, funext fun S => by simpa using (f ∅ S).symm⟩
  · split_ifs with k
    exacts [card_eq_zero.1 (Nat.succ_injective k) ▸ m S, zero_mem _]
  · split_ifs with k
    · obtain ⟨c, rfl⟩ := card_eq_one.1 k; simpa using o c S
    · exact zero_mem _
  · rw [kos_ite (· = 1)]; split_ifs with k
    · obtain ⟨c, rfl⟩ := card_eq_one.1 k; simpa using e c S
    · simp

end KosExact

theorem kos_homotopy [Fintype ι] {B : ι → Module.End R V} (c : ∀ a b, Commute (q a) (B b)) {x : Finset ι → V} (e : kos q x = 0) (S) :
    kos q (fun S => ∑ a ∈ Sᶜ, (-1 : ℤ) ^ (S.filter (· < a)).card • B a (x (insert a S))) S = ∑ a, q a (B a (x S)) := by
  obtain ⟨ε, hε⟩ : ∃ ε : Finset ι → ι → ℤ, ∀ S a, (-1 : ℤ) ^ (S.filter (· < a)).card = ε S a := ⟨_, fun _ _ => rfl⟩
  have sq (S a) : ε S a * ε S a = 1 := by simp [← hε, ← mul_pow]
  have ins {S a} (n : a ∉ S) (b) : ε (insert a S) b = if a < b then -ε S b else ε S b := by
    simp only [← hε, filter_insert]; split_ifs <;> simp [n, pow_succ]
  have er {S a} (m : a ∈ S) (b) : ε (S.erase a) b = if a < b then -ε S b else ε S b := by
    have := ins (notMem_erase a S) b
    rw [insert_erase m] at this; rw [this]; split_ifs <;> simp
  have c (a b y) : q a (B b y) = B b (q a y) := LinearMap.congr_fun (c a b) y
  have A (a) (n : a ∈ Sᶜ) : q a (B a (x S)) = ∑ b ∈ S, (ε S b * ε (S.erase b) a) • q b (B a (x (insert a (S.erase b)))) := by
    rw [mem_compl] at n
    have := congrArg (ε S a • B a ·) (congrFun e (insert a S))
    simp only [kos, hε, sum_insert n, ins n, lt_irrefl, ite_false, erase_insert n, map_add, map_sum, map_zsmul, smul_add, smul_sum, smul_smul, sq,
      one_smul, Pi.zero_apply, map_zero, smul_zero, ← c] at this
    rw [eq_neg_of_add_eq_zero_left this, ← sum_neg_distrib]
    refine sum_congr rfl fun b m => ?_
    have d : a ≠ b := fun e => n (e ▸ m)
    rw [er m, erase_insert_of_ne d]
    obtain l | l := d.lt_or_gt <;> simp [l, l.not_gt, mul_comm]
  rw [← sum_add_sum_compl S, sum_congr rfl A, sum_comm, ← sum_add_distrib]
  simp only [kos, hε]
  refine sum_congr rfl fun b m => ?_
  rw [compl_erase, sum_insert (by simpa), er m b, insert_erase m]
  simp only [lt_irrefl, ite_false, map_add, map_sum, map_zsmul, smul_add, smul_sum, smul_smul, sq, one_smul]

end SteinbergRankThree.Lam
