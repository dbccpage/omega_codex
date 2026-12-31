import Gln.GaussianModel.Foundations.Galois.Defs
import Gln.GaussianModel.Foundations.Sites.Words

namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ] {A B : L.Sub ι} {A' B' : L.Sub κ} {δ ε : ℝ} {S : Set Site}

theorem NearIndep.mono [Ranked L] (h : NearIndep δ A B A' B') (l : δ ≤ ε) : NearIndep ε A B A' B' := fun X x Y y => (h X x Y y).trans l

theorem rk_left_sup [Ranked L] (B : L.Sub ι) (B' : L.Sub κ) :
    rk (B.left κ ⊔ B'.right ι) = Nat.card κ * rk B + Nat.card ι * rk B' - rk (B.tens B') := by
  simpa [eq_sub_iff_add_eq, tens] using rk_sup_add_inf (B.left κ) (B'.right ι)

theorem NearIndep.exc_mul_exc_le_exc_tens_add [Ranked L] (h : NearIndep δ A B A' B') : exc A B * exc A' B' ≤ exc (A.tens A') (B.left κ ⊔ B'.right ι) + 6 * δ := by
  have d X X' x y := abs_le.1 (h X x X' y)
  have t := excess_triangle₄ (A.left κ) (A.tens A' ⊔ A.tens B' ⊔ (A ⊓ B).left κ) (B.left κ ⊔ B'.right ι)
  have u : exc (A.tens A' ⊔ A.tens B' ⊔ (A ⊓ B).left κ) (B.left κ ⊔ B'.right ι) = exc (A.tens A') (B.left κ ⊔ B'.right ι) := by
    simp only [exc, tens, left_inf]; congr 2; order
  have v : rk ((A.tens A' ⊔ A.tens B') ⊓ (A ⊓ B).left κ) ≤ rk ((A ⊓ B).tens (A' ⊔ B')) := by
    simp only [tens, right_sup]; exact rk_mono (by order)
  rw [u, exc, ← sup_assoc, ← left_sup, rk_left_sup, rk_left_sup, excess_of_ge₂ (by simp only [tens, left_inf]; order)] at t
  have m := rk_sup_add_inf (A.tens A') (A.tens B')
  have m' := rk_sup_add_inf (A.tens A' ⊔ A.tens B') ((A ⊓ B).left κ)
  rw [← tens_inf, inf_idem] at m
  rw [rk_left] at t m'
  rw [excess_eq_rank_sub_rank_inf₂ A, excess_eq_rank_sub_rank_inf₂ A']
  linear_combination t + v - m - m' + (d (A ⊔ B) B' (by simp) (by simp)).2 + (d B B' (by simp) (by simp)).1 + (d A A' (by simp) (by simp)).1 +
    (d A B' (by simp) (by simp)).1 + (d A (A' ⊓ B') (by simp) (by simp)).2 + (d (A ⊓ B) (A' ⊔ B') (by simp) (by simp)).2 +
    (rk B' - Nat.card κ) * rk_sup_add_inf A B + rk (A ⊓ B) * rk_sup_add_inf A' B'

variable [Tensor L]

theorem nearIndep (a : On S A) (b : On S B) (a' : On Sᶜ A') (b' : On Sᶜ B') (h : 0 ≤ δ) : NearIndep δ A B A' B' := fun X x Y y => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at x y
  rwa [Tensor.rk_tens (S := S) (by rcases x with rfl | rfl | rfl | rfl <;> in_class) (by rcases y with rfl | rfl | rfl | rfl <;> in_class),
    sub_self, abs_zero]

theorem excess_tensor₂ (a : On S A) (b : On S B) (a' : On Sᶜ A') (b' : On Sᶜ B') :
    exc (A.tens A') (B.left κ ⊔ B'.right ι) = exc A B * exc A' B' := by
  refine le_antisymm ?_ (by simpa using (nearIndep a b a' b' le_rfl).exc_mul_exc_le_exc_tens_add)
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, Tensor.rk_tens a a', sub_le_comm,
    ← rk_tens_sup_tens ⟨S, a, by in_class⟩ ⟨S, by in_class, a'⟩ ⟨S, by in_class, by in_class⟩ inf_le_left inf_le_left]
  simp only [tens, left_inf, right_inf]; exact rk_mono (by order)

theorem SubField.cancel (F : SubField L) {C : L.Sub ι} {E : L.Sub Unit} (i : Indep B E) (m : F C) (h : dist C (B ⊓ E.pow ι) < ε * rk E) :
    ∃ D, F D ∧ dist B D < ε := by
  obtain ⟨S, T, cS, cT, d, oB, oE⟩ := i.exists_countable
  obtain ⟨g, c, -⟩ := exists_copies ℕ cS cT cS d
  have e0 : 0 < ε := pos_of_mul_pos_left (dist_nonneg.trans_lt h) (rk_nonneg E)
  set δ := dist C (B ⊓ E.pow ι)
  obtain ⟨s, l', l⟩ := exists_between ((div_lt_iff₀' e0).2 h)
  have s0 : 0 < s := (div_nonneg dist_nonneg e0.le).trans_lt l'
  have lim := (((tendsto_binTail_one (rk_nonneg E) (rk_le_one E) l (k := fun j => ⌈s * j⌉₊)
    (.of_forall fun j => (Nat.ceil_lt_add_one (by positivity)).le)).const_sub 1).const_mul (rk B)).add_const (δ / s)
  obtain ⟨j, j0, hj⟩ := ((eventually_gt_atTop 0).and (lim.eventually_lt_const (u := ε) (by simpa using (div_lt_comm₀ e0 s0).1 l'))).exists
  have sum := sum_dist_sorted_le (fun a => perm (g a) C) (fun a => perm (g a) (B ⊓ E.pow ι)) j
  simp only [Emb.dist_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  have sub : Finset.range ⌈s * j⌉₊ ⊆ .range j := Finset.range_mono (Nat.ceil_le.2 (mul_le_of_le_one_left j.cast_nonneg (l.le.trans (rk_le_one E))))
  obtain ⟨r, hr, near⟩ := Finset.exists_le_of_sum_le (g := fun _ => δ / s) (Finset.nonempty_range_iff.2 (by positivity))
    (((Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => dist_nonneg).trans sum).trans (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact (le_of_eq (by field_simp; rfl)).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil (s * j)) (div_nonneg dist_nonneg s0.le))))
  refine ⟨_, F.sorted (j := j) (k := r + 1) fun a _ => F.perm_mem (g a) m, ((dist_triangle_right ..).trans (add_le_add ?_ near)).trans_lt hj⟩
  simp only [Hom.map_inf, Lax.map_pow, On.fixed oB (c.fix _)]
  rw [sorted_inf_pow (fun a _ => c.indep_shared oB oE a) r.succ_pos, dist_comm, dist_of_le inf_le_left,
    rk_inf_pow (.symm (.sorted fun a _ => (c.indep_shared oB oE a).symm)), c.rk_sorted oE, mul_one_sub]
  gcongr
  exacts [rk_nonneg B, binTail_antitone (rk_nonneg E) (rk_le_one E) j (Finset.mem_range.1 hr)]

end GaussianFoundations.Galois
