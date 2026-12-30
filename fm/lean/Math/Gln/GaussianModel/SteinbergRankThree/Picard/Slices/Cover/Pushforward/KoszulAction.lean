import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Koszul.LongExactSequence

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Push
open GaussianFoundations Finset Picard.Graded

variable {κ S : Type} [CommRing S] {sec : (κ → ℕ) → AddSubgroup S} {D a b c e e' : κ → ℕ} {n : ℕ} (E : Graded sec D) (d : κ → ℕ) (s : Fin n → S)

abbrev Chain (n : ℕ) := Finset (Fin n) → Unit → E.L.M

variable {E} in
def terms (X : (κ → ℕ) → E.L.Sub Unit) (a : κ → ℕ) : AddSubgroup (Chain E n) where
  carrier := {f | ∀ I, f I ∈ X (a + #I • d)}
  zero_mem' _ := zero_mem _
  add_mem' h k I := add_mem (h I) (k I)
  neg_mem' h I := neg_mem (h I)

def mul (a b : κ → ℕ) (t : S) : Chain E n →+ Chain E n :=
  .mk' (fun f I => E.act (a + #I • d) (b + #I • d) t (f I)) fun _ _ => funext fun _ => map_add ..

def del (a : κ → ℕ) : Chain E n →+ Chain E n :=
  .mk' (E.diff a d s) fun _ _ => funext fun _ => by simp only [diff, Pi.add_apply, map_add, smul_add, sum_add_distrib]

def first (i : ℕ) : Chain E n →+ Chain E n :=
  .mk' (fun f I => if #I < i then f I else 0) fun _ _ => funext fun _ => ite_add_zero

variable {E d s} {f : Chain E n} {t u : S} {i : ℕ}

theorem mul_apply (I) : mul E d a b t f I = E.act (a + #I • d) (b + #I • d) t (f I) := rfl

theorem del_apply (I) : del E d s a f I =
    ∑ c ∈ I, (-1 : ℤ) ^ #(I.filter (· < c)) • E.act (a + #(I.erase c) • d) (a + #I • d) (s c) (f (I.erase c)) := rfl

theorem first_apply (I) : first E i f I = if #I < i then f I else 0 := rfl

theorem step (h : a + e = b) {k : κ → ℕ} : a + k + e = b + k := by rw [add_right_comm, h]

theorem room (h : a + e = b) {k : κ → ℕ} (l : b + k ≤ D) : a + k ≤ D := le_trans (step h ▸ le_self_add) l

theorem mul_top (h : a + e = b) (l : b + n • d ≤ D) (k : t ∈ sec e) (m : f ∈ terms d E.top a) : mul E d a b t f ∈ terms d E.top b :=
  fun I => E.act_top (step h) (degree_le l I) k (m I)

theorem mul_bot (h : a + e = b) (l : b + n • d ≤ D) (k : t ∈ sec e) (m : f ∈ terms d E.bot a) : mul E d a b t f ∈ terms d E.bot b :=
  fun I => E.act_bot (step h) (degree_le l I) k (m I)

theorem mul_unit (l : a + n • d ≤ D) (m : f ∈ terms d E.top a) : mul E d a a 1 f = f := funext fun I => E.act_one (degree_le l I) (m I)

theorem mul_mul (h : a + e = b) (h' : b + e' = c) (l : c + n • d ≤ D) (k : t ∈ sec e') (k' : u ∈ sec e) (m : f ∈ terms d E.top a) :
    mul E d a c (t * u) f = mul E d b c t (mul E d a b u f) := funext fun I => E.act_mul (step h) (step h') (degree_le l I) k k' (m I)

theorem mul_total {ι : Type*} [Fintype ι] {t : ι → S} (h : a + e = b) (l : b + n • d ≤ D) (k : ∀ i, t i ∈ sec e) (m : f ∈ terms d E.top a) :
    mul E d a b (∑ i, t i) f = ∑ i, mul E d a b (t i) f :=
  funext fun I => (act_sum (step h) (degree_le l I) (fun i _ => k i) (m I)).trans (by rw [Finset.sum_apply]; rfl)

theorem first_mem {X} (m : f ∈ terms d X a) : first E i f ∈ terms d X a := fun I => by
  rw [first_apply]; split_ifs; exacts [m I, zero_mem _]

theorem first_first : first E i (first E i f) = first E i f := funext fun I => by simp +contextual [first_apply]

theorem first_mul : first E i (mul E d a b t f) = mul E d a b t (first E i f) := funext fun I => by
  simp only [first_apply, mul_apply]; split_ifs <;> simp

theorem first_del : first E (i + 1) (del E d s a f) = del E d s a (first E i f) := funext fun I => by
  have k {c} (m : c ∈ I) : #(I.erase c) < i ↔ #I < i + 1 := by rw [← card_erase_add_one m]; omega
  simp only [first_apply, del_apply]
  split_ifs with h
  · exact sum_congr rfl fun c m => by simp only [k m, h, ite_true]
  · exact (sum_eq_zero fun c m => by simp only [k m, h, ite_false, map_zero, smul_zero]).symm

section
variable (p : ∀ c, s c ∈ sec d)
include p

theorem del_top (l : a + n • d ≤ D) (m : f ∈ terms d E.top a) : del E d s a f ∈ terms d E.top a := fun I =>
  sum_mem fun c k => zsmul_mem (E.act_top (degree_erase k) (degree_le l I) (p c) (m _)) _

theorem del_bot (l : a + n • d ≤ D) (m : f ∈ terms d E.bot a) : del E d s a f ∈ terms d E.bot a := fun I =>
  sum_mem fun c k => zsmul_mem (E.act_bot (degree_erase k) (degree_le l I) (p c) (m _)) _

theorem del_mul (h : a + e = b) (l : b + n • d ≤ D) (k : t ∈ sec e) (m : f ∈ terms d E.top a) :
    del E d s b (mul E d a b t f) = mul E d a b t (del E d s a f) := funext fun I => by
  simp only [del_apply, mul_apply, map_sum, map_zsmul]
  exact sum_congr rfl fun c o => by rw [act_comm (step h) (degree_erase o) (degree_erase o) (degree_le l I) (p c) k (m _)]

theorem del_del (l : a + n • d ≤ D) (m : f ∈ terms d E.top a) : del E d s a (del E d s a f) = 0 := by
  funext I
  let t (i j : Fin n) := ((-1 : ℤ) ^ #(I.filter (· < i)) * (-1) ^ #((I.erase i).filter (· < j))) •
    E.act (a + #((I.erase i).erase j) • d) (a + #I • d) (s i * s j) (f ((I.erase i).erase j))
  have k {i j} (m : i ∈ I) (l : i < j) : t i j + t j i = 0 := by
    simp only [t, filter_erase]
    rw [mul_comm (s j), erase_right_comm (a := j), ← add_smul, erase_eq_of_notMem (a := j) (s := I.filter _) (by simp [l.le]),
      ← card_erase_add_one (s := I.filter (· < j)) (mem_filter.2 ⟨m, l⟩)]
    simp [pow_succ, mul_comm]
  have e : del E d s a (del E d s a f) I = ∑ p ∈ I.offDiag, t p.1 p.2 := by
    rw [sum_finset_product I.offDiag I I.erase (by grind)]
    simp only [del_apply, t, map_sum, map_zsmul, smul_sum, mul_smul]
    exact sum_congr rfl fun i u => sum_congr rfl fun j v => by rw [E.act_mul (degree_erase v) (degree_erase u) (degree_le l I) (p i) (p j) (m _)]
  refine e.trans (sum_involution (fun p _ => p.swap) (fun p m => ?_) (by grind) (by grind) (by simp))
  obtain ⟨a, b, n⟩ := mem_offDiag.1 m
  exact n.lt_or_gt.elim (k a) fun l => (add_comm _ _).trans (k b l)

end

variable (E d s) in
def cycles (a : κ → ℕ) : AddSubgroup (Chain E n) := terms d E.top a ⊓ (terms d E.bot a).comap (del E d s a)

variable (E d s) in
def boundaries (a : κ → ℕ) : AddSubgroup (Chain E n) where
  carrier := {f | ∃ g ∈ terms d E.top a, f - del E d s a g ∈ terms d E.bot a}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := fun ⟨_, m, h⟩ ⟨_, m', h'⟩ => ⟨_, add_mem m m', by rw [map_add, add_sub_add_comm]; exact add_mem h h'⟩
  neg_mem' := fun ⟨_, m, h⟩ => ⟨_, neg_mem m, by rw [map_neg, ← neg_sub']; exact neg_mem h⟩

theorem mul_cycle (p : ∀ c, s c ∈ sec d) (h : a + e = b) (l : b + n • d ≤ D) (k : t ∈ sec e) (m : f ∈ cycles E d s a) :
    mul E d a b t f ∈ cycles E d s b := ⟨mul_top h l k m.1, AddSubgroup.mem_comap.2 (del_mul p h l k m.1 ▸ mul_bot h l k m.2)⟩

theorem signs {I : Finset (Fin n)} {i j} (m : i ∈ I) (o : j ∉ I) : (-1 : ℤ) ^ #(I.filter (· < i)) * (-1) ^ #((I.erase i).filter (· < j)) =
    -((-1) ^ #(I.filter (· < j)) * (-1) ^ #((insert j I).filter (· < i))) := by
  rw [filter_erase, filter_insert]
  obtain l | l := (ne_of_mem_of_not_mem m o).lt_or_gt
  · rw [← card_erase_add_one (s := I.filter (· < j)) (mem_filter.2 ⟨m, l⟩)]
    simp [l.not_gt, pow_succ, mul_comm]
  · simp [l, l.not_gt, o, pow_succ, mul_comm]

theorem mul_boundary (m : f ∈ cycles E d s a) (j) : mul E d a (a + d) (s j) f ∈ boundaries E d s (a + d) := by
  have k {I : Finset (Fin n)} (o : j ∉ I) : a + #(insert j I) • d = a + d + #I • d := by rw [card_insert_of_notMem o, succ_nsmul', add_assoc]
  have q (k : ℕ) (x : Unit → E.L.M) : (-1 : ℤ) ^ k • (-1 : ℤ) ^ k • x = x := by rw [smul_smul, ← mul_pow]; simp
  refine ⟨fun I => if j ∈ I then 0 else (-1 : ℤ) ^ #(I.filter (· < j)) • f (insert j I), fun I => ?_, fun I => ?_⟩
  · dsimp only; split_ifs with o; exacts [zero_mem _, zsmul_mem (k o ▸ m.1 _) _]
  rw [Pi.sub_apply, del_apply, mul_apply]
  by_cases o : j ∈ I
  · rw [sum_eq_single_of_mem j o fun i _ h => by simp [o, h.symm], ← k (notMem_erase j I)]
    simp only [notMem_erase, ite_false, insert_erase o, map_zsmul, filter_erase]
    rw [erase_eq_of_notMem (by simp), q, sub_self]
    exact zero_mem _
  · convert zsmul_mem (m.2 (insert j I)) ((-1) ^ #(I.filter (· < j))) using 1
    · rw [k o]
    rw [del_apply, sum_insert o, erase_insert o, k o, smul_add, show (insert j I).filter (· < j) = I.filter (· < j) by simp [filter_insert], q,
      sub_eq_add_neg, ← sum_neg_distrib, smul_sum]
    refine congrArg _ (sum_congr rfl fun i h => ?_)
    have u : j ∉ I.erase i := fun h => o (mem_of_mem_erase h)
    simp only [u, ite_false, erase_insert_of_ne (ne_of_mem_of_not_mem h o).symm, k u, map_zsmul, smul_smul, signs h o, neg_smul, neg_neg]

end SteinbergRankThree.Picard.Slices.Push
