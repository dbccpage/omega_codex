import Gln.Reciprocity.FontaineMazur.Local.Lattice.GenericGroups
import Gln.Reciprocity.FontaineMazur.Local.Lattice.Grading.BarycentreAverager
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.PlacesOverPrime

noncomputable section

open CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Registers Finset
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Lattice.Generation

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {s : ℕ}

section

variable {V A : Type} [Fintype V] [Finite A] [Nonempty A] {d : V → Λ} (h : Depth.Apart univ d) (pos : 0 < totalSize d)

theorem pair_smul {δ : Λ} (h : 0 ≤ δ) (hs : 0 < s) (y x : G.points.Point A) :
    (G.pairingAt δ).pair y ((s : ℝ≥0) • x) = s * (G.pairingAt ((s : ℝ) • δ)).pair y x := by
  have hs' : (0 : ℝ) < s := by positivity
  rcases h.eq_or_lt with rfl | h
  · simp only [_root_.smul_zero, Ground.pairingAt, lt_irrefl, dite_false]
    rw [Points.innerPairing_pair, Points.innerPairing_pair, EuclideanCone.inner_smul_right]; rfl
  · rw [Ground.pairingAt_pair h, Ground.pairingAt_pair ((smul_nonneg hs'.le h.le).lt_of_ne' (smul_ne_zero hs'.ne' h.ne')), Point.filt_smul, pairing_smul_right h.le, size_smul,
      NNReal.coe_natCast]
    field_simp

include pos

theorem total_share : ∑ k, share d k = 1 := by simp only [share, ← sum_div]; exact div_self pos.ne'

theorem test {c : G.points.Point A} {H : ℝ} (ht : HtLE (Point.filt c) H) (z : V → G.points.Point A) :
    ∑ k, share d k * (G.pairingAt (d k)).pair c (z k) - H / totalSize d ≤ ⟪c, bary h z⟫ := by
  have a := (isBarycentre_barycentre h fun k => Point.filt (z k)).le_inner ht
  have each k : share d k * (G.pairingAt (d k)).pair c (z k) = pairing (d k) (Point.filt c) (Point.filt (z k)) / totalSize d := by
    rcases (h.nonneg k (mem_univ _)).eq_or_lt with e | e
    · simp [share, ← e]
    · have := size_pos e
      rw [Ground.pairingAt_pair e, share]; field_simp
  simp only [each, ← sum_div, ← sub_div, bary, EuclideanCone.inner_smul_right]
  rw [Real.coe_toNNReal _ (by positivity), inv_mul_eq_div]
  gcongr
  exact a

theorem mass_bary (z : V → G.points.Point A) : G.points.mass (bary h z) = ∑ k, share d k * G.points.mass (z k) := by
  obtain ⟨m, w, bar⟩ := Grading.exists_barycentreData G A h pos 1
  simpa only [w, bar, one_smul, NNReal.coe_one, one_mul] using m.mass_bar z

end

variable {I : Type} {S : Scale I} {V A : I → Type} [∀ i, Fintype (V i)] [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] [m : S.Moderate A]
  {d : ∀ i, V i → Λ} (h : ∀ i, Depth.Apart univ (d i)) (pos : ∀ i, 0 < totalSize (d i))

variable (S) in
abbrev meanScale : Scale (Σ i, V i) :=
  S.mean (fun i => share (d i)) (fun i k => div_nonneg (size_nonneg ((h i).nonneg k (mem_univ _))) (pos i).le) fun i => (total_share (pos i)).le

variable {c : ∀ i, G.points.Point (A i)} {z : ∀ i, V i → G.points.Point (A i)} {H : I → ℝ} (hs : 0 < s)
  (box : S.IsSharp (P := fun _ => G.points) c) (ht : ∀ i, HtLE (Point.filt (c i)) (H i)) (low : S.Small fun i => H i / totalSize (d i))
  (crude : (meanScale S h pos).IsCrudeSubgroup₂ (P := fun _ => G.points) fun j => z j.1 j.2)

include hs box ht low crude

theorem lower (le : ∀ E : Elements (meanScale S h pos) fun j => G.pairingAt ((s : ℝ) • d j.1 j.2),
      (E.group fun j => z j.1 j.2) ≤ E.group fun j => c j.1) :
    S.Small fun i => -G.points.mass (bary (h i) fun k => datum G.points s true (z i k)) -
      ⟪c i, bary (h i) fun k => datum G.points s true (z i k)⟫ := by
  have : (meanScale S h pos).Moderate fun j => A j.1 := m.mean
  have key := Small.sum_mul (Sharp.small_of_le_group (Sharp.pull (T := meanScale S h pos) box Sigma.fst Small.mean) crude le)
  refine ((key.const_mul s).add low).mono fun i => ?_
  grw [← test (h i) (pos i) (ht i), mass_bary _ (pos i), ← sub_add, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
  gcongr with k hk
  rw [datum, pair_smul ((h i).nonneg k hk) hs, Points.mass_smul, NNReal.coe_natCast]
  linarith

theorem upper (le : ∀ E : Elements (meanScale S h pos) fun j => G.pairingAt ((s : ℝ) • d j.1 j.2),
      (E.group fun j => c j.1) ≤ E.group fun j => z j.1 j.2) :
    S.Small fun i => -G.points.mass (c i) - ⟪c i, bary (h i) fun k => datum G.points s false (z i k)⟫ := by
  have : (meanScale S h pos).Moderate fun j => A j.1 := m.mean
  have key := Small.sum_mul (Sharp.small_of_group_le (Sharp.pull (T := meanScale S h pos) box Sigma.fst Small.mean) crude le)
  refine ((key.const_mul s).add low).mono fun i => ?_
  conv_lhs => rw [← one_mul (-G.points.mass _), ← total_share (pos i), sum_mul]
  grw [← test (h i) (pos i) (ht i), ← sub_add, mul_sum, ← sum_sub_distrib]
  gcongr with k hk
  rw [datum, Points.Pairing.pair_coneAdd_neg, pair_smul ((h i).nonneg k hk) hs, Points.Pairing.pair_coneAdd_whole]
  linarith

end FontaineMazurTheory.Local.Lattice.Generation
