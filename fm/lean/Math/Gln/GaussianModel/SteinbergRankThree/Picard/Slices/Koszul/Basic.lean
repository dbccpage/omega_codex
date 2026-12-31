import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.GradedModules

namespace SteinbergRankThree.Picard.Graded
open GaussianFoundations Finset

variable {κ S : Type} [CommRing S] {sec : (κ → ℕ) → AddSubgroup S} {D a b c d : κ → ℕ} {n : ℕ} {s : Fin n → S} {ε η : ℝ} {E : Graded sec D}
  {t u : S} {x : Unit → E.L.M}

theorem mem_image_sup {L : Lin} {ι μ : Type} [Finite ι] [Finite μ] {f : L.Map ι μ} {X Y y} : y ∈ f.image X ⊔ Y ↔ ∃ x ∈ X, y - f x ∈ Y := by
  simp [Lin.Sub.mem_sup, ← eq_sub_iff_add_eq']

theorem rank_nonneg (E : Graded sec D) (a) : 0 ≤ E.rank a := sub_nonneg.2 (rk_mono (E.bot_le a))

theorem act_zero (e : a + d = b) (l : b ≤ D) (m : x ∈ E.top a) : E.act a b 0 x = 0 := by
  simpa using E.act_add e l (zero_mem _) (zero_mem _) m

theorem act_sub (e : a + d = b) (l : b ≤ D) (h : t ∈ sec d) (k : u ∈ sec d) (m : x ∈ E.top a) :
    E.act a b (t - u) x = E.act a b t x - E.act a b u x := by rw [eq_sub_iff_add_eq, ← E.act_add e l (sub_mem h k) k m, sub_add_cancel]

theorem act_sum {ι : Type*} {I : Finset ι} {t : ι → S} (e : a + d = b) (l : b ≤ D) (h : ∀ i ∈ I, t i ∈ sec d) (m : x ∈ E.top a) :
    E.act a b (∑ i ∈ I, t i) x = ∑ i ∈ I, E.act a b (t i) x := by
  induction I using Finset.cons_induction with
  | empty => exact act_zero e l m
  | cons i I _ k => rw [forall_mem_cons] at h; rw [sum_cons, sum_cons, E.act_add e l h.1 (sum_mem h.2) m, k h.2]

theorem act_comm {b' d'} (e : a + d = b) (f : b + d' = c) (e' : a + d' = b') (l : c ≤ D) (h : t ∈ sec d') (k : u ∈ sec d) (m : x ∈ E.top a) :
    E.act b c t (E.act a b u x) = E.act b' c u (E.act a b' t x) := by
  rw [← E.act_mul e f l h k m, mul_comm, E.act_mul e' (by rw [← f, ← e, ← e', add_right_comm]) l k h m]

variable (E a d s) in
def diff (f : Finset (Fin n) → Unit → E.L.M) (I : Finset (Fin n)) : Unit → E.L.M :=
  ∑ c ∈ I, (-1 : ℤ) ^ #(I.filter (· < c)) • E.act (a + #(I.erase c) • d) (a + #I • d) (s c) (f (I.erase c))

theorem koszul_apply (f) : E.koszul a d s f = fun p => E.diff a d s (fun I i => f (I, i)) p.1 p.2 := by
  ext p
  simp only [koszul, Lin.Map.matrix_apply, Lin.Map.sum_apply, Finset.sum_apply, diff]
  refine sum_comm.trans (sum_congr rfl fun c _ => ?_)
  rw [Fintype.sum_eq_single (p.1.erase c) fun J k => by simp [k.symm], ite_eq_left rfl]
  rfl

theorem degree_erase {I : Finset (Fin n)} {i} (m : i ∈ I) : a + #(I.erase i) • d + d = a + #I • d := by
  rw [← card_erase_add_one m, succ_nsmul, add_assoc]

theorem degree_le (l : a + n • d ≤ D) (I : Finset (Fin n)) : a + #I • d ≤ D :=
  fun j => (Nat.add_le_add_left (Nat.mul_le_mul_right (d j) (card_finset_fin_le I)) (a j)).trans (l j)

theorem mem_chains {L : Lin} {X : (κ → ℕ) → L.Sub Unit} {f} : f ∈ chains a d n X ↔ ∀ I, (fun i => f (I, i)) ∈ X (a + #I • d) := Lin.Sub.mem_pi

theorem chains_mono {L : Lin} {X Y : (κ → ℕ) → L.Sub Unit} (l : X ≤ Y) : chains a d n X ≤ chains a d n Y :=
  fun _ m => mem_chains.2 fun I => l _ (mem_chains.1 m I)

@[simp] theorem diff_empty (f) : E.diff a d s f ∅ = 0 := rfl

@[simp] theorem diff_singleton (f i) : E.diff a d s f {i} = E.act a (a + d) (s i) (f ∅) := by simp [diff, filter_singleton]

theorem diff_pair (f) {i j} (l : i < j) :
    E.diff a d s f {i, j} = E.act (a + d) (a + d + d) (s i) (f {j}) - E.act (a + d) (a + d + d) (s j) (f {i}) := by
  simp only [diff, sum_pair l.ne, card_pair l.ne, two_nsmul, ← add_assoc]
  simp [filter_insert, filter_singleton, l, l.not_gt, l.ne, erase_insert_of_ne, sub_eq_add_neg]

theorem defect_nonneg : 0 ≤ E.defect a d s := exc_nonneg ..

theorem defect_le_zero : E.defect a d s ≤ 0 ↔ ∀ f : Finset (Fin n) → Unit → E.L.M, (∀ I, f I ∈ E.top (a + #I • d)) →
    (∀ I, E.diff a d s f I ∈ E.bot (a + #I • d)) →
      ∃ g : Finset (Fin n) → Unit → E.L.M, (∀ I, g I ∈ E.top (a + #I • d)) ∧ ∀ I, f I - E.diff a d s g I ∈ E.bot (a + #I • d) := by
  rw [defect_nonneg.ge_iff_eq', defect, excess_eq_zero₂]
  simp only [SetLike.le_def, Lin.Sub.mem_inf, mem_image_sup, Lin.Map.mem_preimage, mem_chains, koszul_apply]
  exact ⟨fun h f m z => let ⟨g, k⟩ := @h f.uncurry ⟨m, z⟩; ⟨g.curry, k⟩, fun h f m => let ⟨g, k⟩ := h f.curry m.1 m.2; ⟨g.uncurry, k⟩⟩

theorem Exact.mono (h : E.Exact d s ε) (l : ε ≤ η) : E.Exact d s η := fun a k => (h a k).trans l

theorem Regular.mono [DecidableEq κ] {n : κ → ℕ} {s : ∀ j, Fin (n j) → S} (h : E.Regular s ε) (l : ε ≤ η) : E.Regular s η := fun j => (h j).mono l

theorem Exact.mem_bot (h : E.Exact d s) (e : a + d = b) (l : a + n • d ≤ D) (m : x ∈ E.top a) (z : ∀ i, E.act a b (s i) x ∈ E.bot b) :
    x ∈ E.bot a := by
  obtain ⟨g, -, k⟩ := defect_le_zero.1 (h a l) (fun I => if I = ∅ then x else 0) (fun I => by split_ifs with k <;> simp [k, m])
    fun I => sum_mem fun i k => zsmul_mem (by rw [← degree_erase k]; by_cases o : I.erase i = ∅ <;> simp [o, e, z]) _
  simpa using k ∅

theorem Exact.exists_div (h : E.Exact d s) (e : a + d = b) (f : b + d = c) (l : a + n • d ≤ D) {y : Fin n → Unit → E.L.M} (m : ∀ i, y i ∈ E.top b)
    (z : ∀ i j, E.act b c (s i) (y j) - E.act b c (s j) (y i) ∈ E.bot c) : ∃ x ∈ E.top a, ∀ i, y i - E.act a b (s i) x ∈ E.bot b := by
  obtain ⟨g, t, k⟩ := defect_le_zero.1 (h a l) (fun I => if #I = 1 then ∑ i ∈ I, y i else 0)
    (fun I => by split_ifs with k <;> simp [k, e, sum_mem fun i _ => m i]) fun I => by
      by_cases o : #I = 2
      · obtain ⟨i, j, p, rfl⟩ : ∃ i j, i < j ∧ I = {i, j} :=
          let ⟨i, j, p, q⟩ := card_eq_two.1 o
          p.lt_or_gt.elim (⟨i, j, ·, q⟩) (⟨j, i, ·, q.trans (pair_comm ..)⟩)
        rw [o, diff_pair _ p, two_nsmul, ← add_assoc, e, f]
        simpa using z i j
      · refine sum_mem fun i k => zsmul_mem ?_ _
        have : #(I.erase i) ≠ 1 := by have := card_erase_add_one k; omega
        simp only [this, ite_false, map_zero, zero_mem]
  exact ⟨g ∅, by simpa using t ∅, fun i => by simpa [e] using k {i}⟩

theorem Exact.exists_sum (h : E.Exact d s) (e : a + n • d = c) (f : b + d = c) (l : c ≤ D) (m : x ∈ E.top c) :
    ∃ y : Fin n → Unit → E.L.M, (∀ i, y i ∈ E.top b) ∧ x - ∑ i, E.act b c (s i) (y i) ∈ E.bot c := by
  have o : a + #(univ : Finset (Fin n)) • d = c := by rwa [card_fin]
  have p (i : Fin n) : a + #(univ.erase i) • d = b := add_right_cancel (b := d) (by rw [degree_erase (mem_univ i), o, f])
  obtain ⟨g, t, k⟩ := defect_le_zero.1 (h a (e ▸ l)) (fun I => if I = univ then x else 0)
    (fun I => by split_ifs with k; exacts [by rwa [k, o], zero_mem _])
    fun I => sum_mem fun i _ => by simp [show I.erase i ≠ univ from fun k => notMem_erase i I (k ▸ mem_univ i)]
  refine ⟨fun i => (-1 : ℤ) ^ #(univ.filter (· < i)) • g (univ.erase i), fun i => zsmul_mem (p i ▸ t _) _, ?_⟩
  simpa only [diff, o, p, ite_true, map_zsmul] using k univ

end SteinbergRankThree.Picard.Graded
