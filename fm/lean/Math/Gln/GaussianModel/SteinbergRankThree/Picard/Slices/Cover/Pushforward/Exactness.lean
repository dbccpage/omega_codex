import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Pushforward.KoszulAction
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Pushforward.Annihilation
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Defs

namespace SteinbergRankThree.Picard.Slices.Push
open GaussianFoundations Finset Picard.Graded

variable {ι S : Type} [DecidableEq ι] [CommRing S] {R : Pencils ι S} {D a b c d e : ι → ℕ} {E : Graded R.sec D} {n i : ℕ} {s : Fin n → S}
  {f : Chain E n}

variable (E d s) in
def ExactBelow (i : ℕ) (a : ι → ℕ) : Prop := ∀ f ∈ cycles E d s a, first E i f = f → f ∈ boundaries E d s a

variable (r : E.Regular R.x) (p : ∀ c, s c ∈ R.sec d)
include r p

theorem ExactBelow.boundary {k} (h : ExactBelow d E s i c) (u : a + Pi.single k 1 = b) (v : b + Pi.single k 1 = c) (l : c + n • d ≤ D)
    (m : f ∈ terms d E.top a) (o : first E (i + 1) f = f) (z : ∀ j, mul E d a b (R.x k j) f ∈ boundaries E d s b) : f ∈ boundaries E d s a := by
  have lb := room v l
  have la := room u lb
  have x := R.x_mem k
  have two (I : Finset (Fin n)) : a + #I • d + 2 • Pi.single k 1 = c + #I • d := by rw [← v, ← u]; abel
  have win (I : Finset (Fin n)) := (two I).trans_le (degree_le l I)
  have z (j) : ∃ g ∈ terms d E.top b, first E i g = g ∧ mul E d a b (R.x k j) f - del E d s b g ∈ terms d E.bot b :=
    let ⟨g, t, z⟩ := z j
    ⟨first E i g, first_mem t, first_first, by simpa only [map_sub, first_mul, o, first_del] using first_mem (i := i + 1) z⟩
  choose g t q z using z
  obtain ⟨y, ty, zy⟩ := h (mul E d b c (R.x k 0) (g 1) - mul E d b c (R.x k 1) (g 0))
    ⟨(terms d E.top c).sub_mem (mul_top v l (x 0) (t 1)) (mul_top v l (x 1) (t 0)), AddSubgroup.mem_comap.2 (by
      convert sub_mem (mul_bot v l (x 1) (z 0)) (mul_bot v l (x 0) (z 1)) using 1
      simp only [map_sub, del_mul p v l (x _) (t _), ← mul_mul u v l (x _) (x _) m, mul_comm (R.x k 1)]
      abel)⟩ (by simp only [map_sub, first_mul, q])
  obtain ⟨w, tw, zw⟩ : ∃ w : Fin 2 → Chain E n, (∀ j, w j ∈ terms d E.top b) ∧
      y - (mul E d b c (R.x k 0) (w 0) + mul E d b c (R.x k 1) (w 1)) ∈ terms d E.bot c := by
    choose w t z using fun I => (r k).exists_sum (two I) (step v) (degree_le l I) (ty I)
    simp only [Fin.sum_univ_two] at z
    exact ⟨fun j I => w I j, fun j I => t I j, z⟩
  obtain ⟨G, tG, dG, zG⟩ : ∃ G : Fin 2 → Chain E n, (∀ j, G j ∈ terms d E.top b) ∧ (∀ j, del E d s b (G j) = del E d s b (g j)) ∧
      mul E d b c (R.x k 0) (G 1) - mul E d b c (R.x k 1) (G 0) ∈ terms d E.bot c := by
    refine ⟨![g 0 + del E d s b (w 1), g 1 - del E d s b (w 0)],
      Fin.forall_fin_two.2 ⟨add_mem (t 0) (del_top p lb (tw 1)), sub_mem (t 1) (del_top p lb (tw 0))⟩, by simp [del_del p lb (tw _)], ?_⟩
    convert add_mem zy (del_bot p l zw) using 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_add, del_mul p v l (x _) (tw _)]
    abel
  have zG : ∀ j j', mul E d b c (R.x k j) (G j') - mul E d b c (R.x k j') (G j) ∈ terms d E.bot c := by
    simpa [zG] using neg_mem zG
  obtain ⟨F, tF, zF⟩ : ∃ F ∈ terms d E.top a, ∀ j, G j - mul E d a b (R.x k j) F ∈ terms d E.bot b := by
    choose F t z using fun I => (r k).exists_div (step u) (step v) (win I) (tG · I) (zG · · I)
    exact ⟨F, t, fun j I => z I j⟩
  have zF (j) : mul E d a b (R.x k j) (f - del E d s a F) ∈ terms d E.bot b := by
    simpa only [map_sub, dG, del_mul p u lb (x j) tF, sub_add_sub_cancel] using add_mem (z j) (del_bot p lb (zF j))
  exact ⟨F, tF, fun I => (r k).mem_bot (step u) (win I) (sub_mem m (del_top p la tF) I) (zF · I)⟩

variable [Fintype ι] (net : ∀ μ, pencilDegree μ = e + d → ∃ t : Fin n → S, (∀ c, t c ∈ R.sec e) ∧ ∏ v, R.x v.1 v.2 ^ μ v = ∑ c, s c * t c)
include net

theorem exactBelow_succ (l : a + (e + d + 1) + n • d ≤ D) (h : ∀ b ≤ a + (e + d + 1), ExactBelow d E s i b) : ExactBelow d E s (i + 1) a := by
  intro f m o
  have w {b} (k : b ≤ e + d + 1) : a + b + n • d ≤ D := le_trans (by gcongr) l
  have w' {b} (k : b ≤ e + d) := w (k.trans le_self_add)
  have key := descend (Q := fun b => ∀ μ, pencilDegree μ = b → ∀ t ∈ R.sec b, ∏ v, R.x v.1 v.2 ^ μ v = t →
    mul E d a (a + b) t f ∈ boundaries E d s (a + b)) (zero_le (a := e + d)) ?_ ?_ 0 rfl 1 R.one_mem (by simp)
  · rwa [add_zero, mul_unit (room rfl l) m.1] at key
  · rintro μ k _ - rfl
    obtain ⟨t, u, k⟩ := net μ k
    have l := w' le_rfl
    rw [k, mul_total rfl l (fun c => add_comm d e ▸ R.mul_mem (p c) (u c)) m.1]
    rw [← add_assoc] at l ⊢
    exact sum_mem fun c _ => mul_mul rfl rfl l (p c) (u c) m.1 ▸ mul_boundary (mul_cycle p rfl (room rfl l) (u c) m) c
  · intro b k _ u q μ z t x y
    have v : b + Pi.single k 1 + Pi.single k 1 ≤ e + d + 1 := add_le_add u fun j => by simp only [Pi.single_apply]; split_ifs <;> simp
    refine (h (a + _) (add_le_add le_rfl v)).boundary r p (add_assoc ..) (add_assoc ..) (w v) (mul_top rfl (w' (le_self_add.trans u)) x m.1)
      (by rw [first_mul, o]) fun j => ?_
    rw [← mul_mul rfl (add_assoc ..) (w' u) (R.x_mem k j) x m.1, mul_comm]
    refine q (μ + .single (k, j) 1) ?_ _ (R.mul_mem x (R.x_mem k j)) ?_
    · ext k'; fin_cases j <;> simp [← z, pencilDegree, Finsupp.single_apply, Pi.single_apply, eq_comm] <;> ring
    · simp [pow_add, prod_mul_distrib, y, Finsupp.single_apply, -mul_ite]

theorem exactBelow (l : a + i • (e + d + 1) + n • d ≤ D) : ExactBelow d E s i a := by
  induction i generalizing a with
  | zero => exact fun f _ o => (show 0 = f from o) ▸ zero_mem _
  | succ i h =>
    rw [succ_nsmul', ← add_assoc a] at l
    exact exactBelow_succ r p net (room rfl l) fun b k => h (le_trans (by gcongr) l)

theorem defect_le (l : a + ((n + 1) • (e + d + 1) + n • d) ≤ D) : E.defect a d s ≤ 0 := defect_le_zero.2 fun f m z =>
  exactBelow r p net ((add_assoc ..).trans_le l) f ⟨m, z⟩ (funext fun I => by simp [first_apply, card_finset_fin_le])

end SteinbergRankThree.Picard.Slices.Push
