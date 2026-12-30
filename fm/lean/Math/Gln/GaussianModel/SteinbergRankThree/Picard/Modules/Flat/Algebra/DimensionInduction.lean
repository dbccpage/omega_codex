import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.GeneralSections
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.Algebra.QuotientAnnihilation

namespace SteinbergRankThree.Picard.Modules.Flat

open GaussianFoundations Maass Filter Finset

variable {Ω : Lin} {h l J : ℕ} {o : ℕ → Ops Ω h l J} {b c : Fin J} {k k₀ : Fin J → ℕ} {W : Elements Ω J} {w f y : Finset (Fin h) → UltrafilterGermRing Ω}

theorem kosMatrix_mem (le : k ≤ 1) (I I') : kosMatrix (own o) I I' ∈ words o c (#I', k) (#I, k) := sum_mem fun j i => ite_mem.2 ⟨by
  rintro rfl
  exact zsmul_mem (card_erase_add_one i ▸ ⟨_, fun _ _ => .own j ((card_erase_lt_of_mem i).trans_le (card_finset_fin_le I)) le, rfl⟩) _, by simp⟩

theorem mul_mem_words {e e' e'' x y} : x ∈ words o c e' e'' → y ∈ words o c e e' → x * y ∈ words o c e e''
  | ⟨x, m, p⟩, ⟨y, m', q⟩ => ⟨x * y, fun n i => .mul (m n i) (m' n i), p ▸ q ▸ rfl⟩

theorem IsNet.comb_kos {T B s} (n : IsNet (own o) T B) (t : ∀ I, y I ∈ T #I) (z : ∀ I, kos (own o) f I ∈ B #I)
    (e : ∀ I, f I - kos (own o) y I - comb o b s 0 * w I ∈ B #I) (I) : comb o b s 0 * kos (own o) w I ∈ B #I := by
  simpa [n.kos_kos t, kos_mul (T := ⊤) (x := fun _ => _) (fun a i y _ => (commute_own_comb o a i b s 0).left_comm y) fun _ => trivial] using
    sub_mem (z I) (kos_mem (f := f - kos (own o) y - fun I => comb o b s 0 * w I) n.bot e I)

theorem Obeys.exchange {M s} (r : Obeys o c M W k₀) (reg : ∀ m, (M m).Regular o k₀) (inj : ∀ m, (M m).Injective h k₀ b (comb o b s))
    (lo : k₀ ≤ k) (hi : k ≤ 1) (kb : k b = 0) (kc : k c = 0) (ne : b ≠ c) (s') (t : ∀ I, w I ∈ W.T (#I, k))
    (z : ∀ I, comb o b s 0 * kos (own o) w I ∈ W.B (#I, k + Pi.single b 1)) :
    ∃ y, (∀ I, y I ∈ W.T (#I, k + Pi.single c 1)) ∧ ∀ I, comb o c s' 0 * w I - kos (own o) y I ∈ W.B (#I, k + Pi.single c 1) := by
  have f (I : Finset (Fin h)) : Deg.Fit h c k₀ (#I, k) := ⟨⟨card_finset_fin_le I, hi, kc⟩, lo⟩
  have f' (I : Finset (Fin h)) : Deg.Fit h c (k₀ + Pi.single b 1) (#I, k + Pi.single b 1) :=
    ⟨⟨card_finset_fin_le I, fun i => by have := hi i; by_cases i = b <;> simp_all, by simp [kc, ne]⟩, by simpa⟩
  have := r.kills (g := fun I I' => comb o b s 0 * kosMatrix (own o) I I') (p := kosMatrix (own o)) s' f (f' · |>.base) f
  simp only [Elements.Solves, mul_assoc, ← mul_sum, sum_kosMatrix, one_mul] at this
  exact this (fun m x t z => ((reg m).own lo).2 x t fun I => inj m _ (f I).auxiliary_le k lo _ (kos_mem ((reg m).own lo).1.top t I) (kb ▸ z I))
    (fun I I' => mul_mem_words (by simpa [Deg.down] using (f' I).comb_mem (o := o) s) (kosMatrix_mem hi I I')) (kosMatrix_mem hi) w t z

variable [Tensor Ω] [Complete Ω] [IsRich Ω] [IsAddTorsionFree Ω.M]

theorem resolves (S : Finset (Fin J)) {X : ℕ → ℕ → Pieces Ω J} {μ : ℕ → ℕ → ℝ} (hi : k ≤ 1) (kb : k b = 1) (kc : k c = 0) (lo : k₀ ≤ k)
    (free : k₀ b = 0) (more : ∀ i ∈ S, i ≠ b ∧ k₀ i = 0 ∧ k i = 1) (x : ∀ m, Coherent o (X m) (μ m) k₀) (g : ∀ m, Grows h #S (μ m) k₀ (X m))
    (r : ∀ c, Obeys o c (fun m => graded (μ m) (X m)) W k₀) (n : ∀ k ≥ k₀, k ≤ 1 → IsNet (own o) (W.T ⟨·, k⟩) (W.B ⟨·, k⟩)) :
    Resolves (own o) (W.T ⟨·, k⟩) (W.B ⟨·, k⟩) := by
  have up {k₀ k : Fin J → ℕ} {i} (lo : k₀ ≤ k) (p : k₀ i = 0) (q : k i = 1) : k₀ + Pi.single i 1 ≤ k := fun j => by
    have := lo j; by_cases j = i <;> simp_all
  induction S using cons_induction generalizing k₀ X W with
  | empty =>
    obtain ⟨k, lo', rfl⟩ := exists_below (up lo free kb)
    refine fun f t _ => ⟨0, by simp, fun I => ?_⟩
    simpa using (r b).generate (α := Empty) (e := (#I, k)) (e₀ := 0) (p := 0) ⟨⟨card_finset_fin_le I, le_of_add_le_left hi, by simpa using kb⟩, lo'⟩
      nofun nofun (fun m _ t => by simpa using (x m).le_of_grows (g m) b (card_finset_fin_le I) lo' t) _ (t I)
  | cons i S new ih =>
    rw [card_cons] at g
    obtain ⟨⟨ne, i0, i1⟩, rest⟩ := (forall_mem_cons ..).1 more
    obtain ⟨s, u⟩ := (eventually_countable_forall.2 fun m => ((x m).slow_injective i).and ((x m).slow_grows (g m) i)).exists
    obtain ⟨s', inj⟩ := (eventually_countable_forall.2 fun m => (x m).slow_injective c).exists
    intro f t z
    obtain ⟨y, ty, e⟩ := ih (W := W.cut i (comb o i s)) (up lo i0 i1) (by simp [free, ne])
      (fun j m => by simp [rest j m, ne_of_mem_of_not_mem m new]) (fun m => (x m).cut (u m).1) (u · |>.2)
      (fun c => by simpa only [graded_cut] using (r c).cut i s) (fun _ p q => by
        obtain ⟨k, lo, rfl⟩ := exists_below p
        simpa [Deg.down] using (n k lo (le_of_add_le_left q)).cut (x := fun _ => _) (n _ (le_add_right lo) q) fun a j y _ => (commute_own_comb o a j i s (k i)).left_comm y)
      f t fun I => AddSubgroup.mem_sup_right (z I)
    have ic : i ≠ c := by grind only
    obtain ⟨k, lo', rfl⟩ := exists_below (up lo i0 i1)
    have ki : k i = 0 := by simpa using i1
    have hi' := le_of_add_le_left hi
    replace kc : k c = 0 := (Nat.add_eq_zero_iff.1 kc).1
    simp only [Elements.cut_B, mem_cut, Deg.down, add_tsub_cancel_right, i1] at e
    choose w tw e using e
    obtain ⟨y', ty', e'⟩ := (r c).exchange (x · |>.regular) (u · |>.1) lo' hi' ki kc ic s' tw ((n _ lo hi).comb_kos ty z e)
    obtain ⟨y', ty', e'⟩ := (r i).exchange (x · |>.regular) inj lo' hi' kc ki ic.symm s tw <|
      (n _ (le_add_right lo') (up hi' kc rfl)).comb_kos (f := 0) (y := -y') (by simpa) (by simp) fun I => by simpa using neg_mem (e' I)
    exact ⟨y + y', fun I => add_mem (ty I) (ty' I), fun I => by simpa [← sub_sub] using add_mem (e I) (e' I)⟩

end SteinbergRankThree.Picard.Modules.Flat
