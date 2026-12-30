import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Twist.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Hypotheses

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf RankTwoForms.Hybrid Filter Topology Pieces

variable {K F : RankTwoForms.Ground} (e : K.Hom F) (towers : HasTowers K) (hard : Strong K.k) (copies : ∀ n, Nonempty (OrderedCopies e.emb n)) {D : F.S.Prim}
include towers hard copies

theorem Pieces.walled (plus : Nef (1 / 2, D)) (minus : Nef (1 / 2, -D)) : Walled e (1, D) := walled_of_scale fun δ p => by
  obtain ⟨k, k0, X, ⟨N, A, n, a, b, r, rfl⟩, near⟩ := exists_wall e towers hard copies plus minus p
  exact ⟨k, k0, _, ⟨N, A, n, ⟨a, by simpa [one_add_one_eq_two] using b⟩, rfl⟩, by simpa using r, near⟩

theorem imitated (h : IsTrue D) (ne : D ≠ 0) : Nonempty (Imitated e D) := by
  obtain ⟨a, plus, minus⟩ := h
  obtain ⟨t, t0, small⟩ := exists_pos_mul_lt one_half_pos ‖a‖
  have nef {D : F.S.Prim} (h : Nef (a, D)) : Nef (1 / 2, t • D) := by
    convert (h.smul t0.le).add (F.S.nef_rulings (a := 1 / 2 - t • a) fun i => show 0 ≤ 1 / 2 - t * a i by
      nlinarith [(Real.le_norm_self _).trans (norm_le_pi_norm a i)]) using 1
    simp
  replace plus := nef plus
  replace minus := smul_neg t D ▸ nef minus
  obtain ⟨u, N, R, A, Y, Z, top, mem, sparse, full, inv, r, deg', meets⟩ := exists_pieces (c := 1) (walled e towers hard copies plus minus)
    (walled e towers hard copies minus (by rwa [neg_neg])) (plus.norm_snd_le.trans_lt (by norm_num))
  exact ⟨u, N, R, A, top, .of_forall mem, sparse, full,
    ⟨(1, t • D), by simpa [real_inner_smul_left, t0.ne'], fun W w => (Varieties.dot_apply ..).symm.trans (meets W w)⟩,
    twist e top (.of_forall mem) sparse full inv r deg'⟩

end SteinbergRankThree.Descent
