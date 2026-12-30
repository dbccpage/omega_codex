import Mathlib

namespace SteinbergRankThree.Picard.Modules.Flat

open Finset

variable {R : Type} [Ring R] {h : ℕ} (t : ℕ → Fin h → R) (T B : ℕ → AddSubgroup R)

def kos : (Finset (Fin h) → R) →+ Finset (Fin h) → R :=
  .mk' (fun f I => ∑ c ∈ I, (-1 : ℤ) ^ #(I.filter (· < c)) • (t #(I.erase c) c * f (I.erase c))) fun _ _ => funext fun _ => by
    simp only [Pi.add_apply, mul_add, smul_add, sum_add_distrib]

def kosMatrix (I J : Finset (Fin h)) : R := ∑ c ∈ I, if I.erase c = J then (-1 : ℤ) ^ #(I.filter (· < c)) • t #J c else 0

theorem sum_kosMatrix (f : Finset (Fin h) → R) (I) : ∑ J, kosMatrix t I J * f J = kos t f I := by
  simp only [kosMatrix, sum_mul]
  rw [sum_comm]; simp [kos, mul_assoc]

theorem map_kosMatrix {S : Type} [Ring S] (φ : R →+* S) (I J) : φ (kosMatrix t I J) = kosMatrix (fun a c => φ (t a c)) I J := by
  simp [kosMatrix, apply_ite]

structure IsNet : Prop where
  top {a x} (c) : a < h → x ∈ T a → t a c * x ∈ T (a + 1)
  bot {a x} (c) : a < h → x ∈ B a → t a c * x ∈ B (a + 1)
  comm {a x} (c d) : x ∈ T a → t (a + 1) c * (t a d * x) = t (a + 1) d * (t a c * x)

def Resolves : Prop := ∀ f, (∀ I, f I ∈ T #I) → (∀ I, kos t f I ∈ B #I) → ∃ g, (∀ I, g I ∈ T #I) ∧ ∀ I, f I - kos t g I ∈ B #I

variable {t T B} {t' : ℕ → Fin h → R} {T' B' : ℕ → AddSubgroup R} {f : Finset (Fin h) → R} {x : ℕ → R}

theorem kos_mem (m : ∀ {a x} c, a < h → x ∈ T a → t a c * x ∈ T (a + 1)) (k : ∀ I, f I ∈ T #I) (I) : kos t f I ∈ T #I :=
  sum_mem fun c i => zsmul_mem (card_erase_add_one i ▸ m c ((card_erase_lt_of_mem i).trans_le (card_finset_fin_le I)) (k _)) _

theorem kos_mul (e : ∀ a c, ∀ y ∈ T a, t' a c * (x a * y) = x (a + 1) * (t a c * y)) (k : ∀ I, f I ∈ T #I) (I) :
    kos t' (fun I => x #I * f I) I = x #I * kos t f I := by
  refine (sum_congr rfl fun c i => ?_).trans (mul_sum ..).symm
  rw [e _ _ _ (k _), card_erase_add_one i, mul_smul_comm]

theorem IsNet.kos_kos (n : IsNet t T B) (k : ∀ I, f I ∈ T #I) : kos t (kos t f) = 0 := by
  ext I
  let F (c d) := ((-1 : ℤ) ^ #(I.filter (· < c)) * (-1) ^ #((I.erase c).filter (· < d))) •
    (t (#((I.erase c).erase d) + 1) c * (t #((I.erase c).erase d) d * f ((I.erase c).erase d)))
  have z {c d} (i : c ∈ I) (l : c < d) : F c d + F d c = 0 := by
    simp only [F, erase_right_comm (a := d), n.comm d c (k _), ← add_smul, filter_erase]
    rw [erase_eq_of_notMem (s := I.filter _) (a := d) (by simp [l.le]), ← card_erase_add_one (s := I.filter (· < d)) (mem_filter.2 ⟨i, l⟩)]
    exact smul_eq_zero_of_left (by ring) _
  calc _ = ∑ p ∈ I.sigma I.erase, F p.1 p.2 := by
        simp only [sum_sigma, kos, AddMonoidHom.mk'_apply, mul_sum, smul_sum]
        exact sum_congr rfl fun c _ => sum_congr rfl fun d i => by simp only [F, card_erase_add_one i, mul_smul_comm, smul_smul]
    _ = 0 := by
        refine sum_involution (fun p _ => ⟨p.2, p.1⟩) (fun p m => ?_) (by aesop) (by aesop) (by simp)
        simp only [mem_sigma, mem_erase] at m
        exact m.2.1.lt_or_gt.elim (fun l => (add_comm ..).trans (z m.2.2 l)) (z m.1)

theorem mem_cut {A C : AddSubgroup R} {y z : R} : z ∈ A.map (.mulLeft y) ⊔ C ↔ ∃ w ∈ A, z - y * w ∈ C := by
  simp [AddSubgroup.mem_sup, ← eq_sub_iff_add_eq']

variable (n : IsNet t T B) (n' : IsNet t' T' B') (e : ∀ a c, ∀ y ∈ T a, t' a c * (x a * y) = x (a + 1) * (t a c * y))

section

include n n' e

theorem IsNet.cut : IsNet t' T' fun a => (T a).map (.mulLeft (x a)) ⊔ B' a where
  __ := n'
  bot c l m := let ⟨w, i, m⟩ := mem_cut.1 m; mem_cut.2 ⟨_, n.top c l i, by simpa only [mul_sub, e _ _ _ i] using n'.bot c l m⟩

theorem Resolves.cut (r : Resolves t T B) (r' : Resolves t' T' B') (inj : ∀ a ≤ h, ∀ y ∈ T a, x a * y ∈ T' a ∧ (x a * y ∈ B' a ↔ y ∈ B a)) :
    Resolves t' T' fun a => (T a).map (.mulLeft (x a)) ⊔ B' a := by
  replace inj (I : Finset (Fin h)) := inj #I (card_finset_fin_le I)
  intro f m z
  choose w i z using fun I => mem_cut.1 (z I)
  obtain ⟨g, j, b⟩ := r w i fun I => (inj I _ (kos_mem n.top i I)).2.1 <| by
    simpa [n'.kos_kos m, kos_mul e i] using kos_mem (f := kos t' f - fun I => x #I * w I) n'.bot z I
  obtain ⟨g', j', b'⟩ := r' (f - fun I => x #I * g I) (fun I => sub_mem (m I) (inj I _ (j I)).1) fun I => by
    simpa [kos_mul e j, mul_sub] using add_mem (z I) ((inj I _ (sub_mem (i I) (kos_mem n.top j I))).2.2 (b I))
  exact ⟨g', j', fun I => mem_cut.2 ⟨_, j I, sub_right_comm (f I) .. ▸ b' I⟩⟩

end

theorem Resolves.mem (r : Resolves t T B) {y} (m : y ∈ T 0) (k : ∀ c, t 0 c * y ∈ B 1) : y ∈ B 0 := by
  obtain ⟨g, -, e⟩ := r (Pi.single ∅ y) (fun I => by by_cases e : I = ∅ <;> simp [*]) fun I => sum_mem fun c i => zsmul_mem (by
    rw [← card_erase_add_one i]; by_cases e : I.erase c = ∅ <;> simp [e, k]) _
  simpa [kos] using e ∅

theorem mem_of_moments {A : AddSubgroup R} (sat : ∀ {n : ℤ} {y}, n ≠ 0 → n • y ∈ A → y ∈ A) {s : Finset ℕ} {m : ℕ → R}
    (k : ∀ p < #s, ∑ i ∈ s, (i : ℤ) ^ p • m i ∈ A) : ∀ i ∈ s, m i ∈ A := by
  induction s using cons_induction generalizing m with
  | empty => simp
  | cons a s o ih =>
    have : ∀ i ∈ s, m i ∈ A := fun i j => sat (n := i - a) (by grind) <| ih (m := fun i => (i - a : ℤ) • m i) (fun p l => by
      convert sub_mem (k (p + 1) (by simpa only [card_cons] using Nat.succ_lt_succ l)) (zsmul_mem (k p (by grind)) a) using 1
      simp only [smul_sum, ← sum_sub_distrib, smul_smul, ← sub_smul, pow_succ', ← sub_mul]
      simp only [sum_cons, sub_self, zero_mul, zero_smul, zero_add]; simp only [mul_comm]) i j
    refine (forall_mem_cons o _).2 ⟨?_, this⟩
    simpa only [pow_zero, one_smul, sum_cons, add_mem_cancel_right (sum_mem this)] using k 0 (by grind)

theorem mem_of_combinations (top : ∀ {a y} c, y ∈ T a → t a c * y ∈ T (a + 1)) (bot : ∀ {a y} c, y ∈ B a → t a c * y ∈ B (a + 1))
    (comm : ∀ {a y} c d, y ∈ T a → t (a + 1) c * (t a d * y) = t (a + 1) d * (t a c * y))
    (pure : ∀ {a y}, y ∈ T a → (∀ c, t a c * y ∈ B (a + 1)) → y ∈ B a) (sat : ∀ {a} {n : ℤ} {y}, n ≠ 0 → n • y ∈ B a → y ∈ B a)
    {s : Finset ℕ} {m : ℕ → R} {a} (k : ∀ i ∈ s, m i ∈ T a ∧ ∑ c : Fin h, (i : ℤ) ^ c.1 • (t a c * m i) ∈ B (a + 1))
    (u : ∀ p < h, ∑ i ∈ s, (i : ℤ) ^ p • m i ∈ B a) : ∀ i ∈ s, m i ∈ B a := by
  suffices ∀ j ≤ h, ∀ q P, h ≤ P → #s ≤ P + q → ∀ a (m : ℕ → R), (∀ i ∈ s, m i ∈ T a ∧ ∑ c : Fin h, (i : ℤ) ^ c.1 • (t a c * m i) ∈ B (a + 1)) →
      (∀ p < P, ∑ i ∈ s, (i : ℤ) ^ p • m i ∈ B a) → (∀ c : Fin h, j ≤ c → ∀ i ∈ s, t a c * m i ∈ B (a + 1)) → ∀ i ∈ s, m i ∈ B a from
    this h le_rfl #s h le_rfl (by simp) a m k u (by omega)
  intro j l
  induction j with
  | zero => exact fun _ _ _ _ a m k _ z i w => pure (k i w).1 fun c => z c (by simp) i w
  | succ j outer =>
    intro q
    induction q with
    | zero => exact fun P _ l a m _ u _ => mem_of_moments sat fun p w => u p (by omega)
    | succ q inner =>
      intro P lo hi a m k u z
      refine outer (by omega) _ P lo hi a m k u fun c w => w.eq_or_lt.elim ?_ (z c)
      rintro rfl
      refine inner (P + 1) (by omega) (by omega) _ (t a c * m ·) (fun i w => ⟨top c (k i w).1, ?_⟩) (fun p w => ?_)
        fun d l i w => comm c d (k i w).1 ▸ bot c (z d l i w)
      · simpa only [mul_sum, mul_smul_comm, comm c _ (k i w).1] using bot c (k i w).2
      have low (d) (p) (w : p < P) : ∑ i ∈ s, (i : ℤ) ^ p • (t a d * m i) ∈ B (a + 1) := by
        simpa only [mul_sum, mul_smul_comm] using bot d (u p w)
      obtain w | rfl := Nat.lt_succ_iff_lt_or_eq.1 w
      · exact low c p w
      have := sum_mem fun i (w : i ∈ s) => zsmul_mem (k i w).2 (i ^ (p - c))
      simp only [smul_sum, smul_smul, ← pow_add] at this
      rwa [sum_comm, ← add_sum_erase _ _ (mem_univ c), Nat.sub_add_cancel (by omega), add_mem_cancel_right] at this
      exact sum_mem fun d w => (ne_of_mem_erase w).lt_or_gt.elim (fun w => low d _ (by omega)) fun l => sum_mem fun i w => zsmul_mem (z d l i w) _

end SteinbergRankThree.Picard.Modules.Flat
