import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.DiskantInequality

namespace RankTwoForms.Hybrid.Grid
open GaussianFoundations GaussianFoundations.Galois Maass Finset
open Cyc (deg Moving deg_mul_mono deg_mul_nonneg deg_pow_mul_mono)
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}
  {c e m x y V W R D : NS 𝓕} {w : Cyc 𝓕} {k : ℕ}

theorem mul_pow_congr {S : Type*} [CommRing S] {c a b : S} (h : c * a = c * b) (k : ℕ) : c * a ^ k = c * b ^ k := by
  induction k with
  | zero => simp
  | succ k ih => linear_combination a * ih + b ^ k * h

theorem mul_eq_zero_of_le (p : 0 ≤ c) (l : c ≤ m) (v : V.Nef) (z : m.cyc * V.cyc = 0) : c.cyc * V.cyc = 0 := Cyc.ext_moving fun _ w => by
  have w := (Moving.of v).mul w.cyc
  have := (deg_mul_mono l w).antisymm' (by simpa [← mul_assoc, z] using deg_mul_nonneg p w)
  simpa [← mul_assoc, z] using this.symm

theorem sum_deg_le {γ : Type} [Fintype γ] {c m : γ → NS 𝓕} {t : ℝ} (t0 : 0 ≤ t) (v : V.Nef) (m0 : ∀ g, 0 ≤ m g) (n : ∀ g, (V - m g).Nef)
    (all : (t • V - ∑ g, m g).Nef) (p : ∀ g, 0 ≤ c g) (z : ∀ g, (c g).cyc * V.cyc = 0) (l : ∑ g, c g ≤ D) (d : D.Nef) (mov : Moving w) (k) :
    ∑ g, deg 𝓕 (c g * (V - m g).cyc ^ k * w) ≤ t ^ k * deg 𝓕 (D * V.cyc ^ k * w) := by
  classical
  calc _ ≤ ∑ g, deg 𝓕 (c g * ((t • V - ∑ g, m g).cyc ^ k * w)) := sum_le_sum fun g _ => by
        have o : (∑ h ∈ univ.erase g, (V - m h)).Nef := .sum fun h _ => n h
        have e : c g * (t • V - ∑ g, m g).cyc = c g * ((∑ h ∈ univ.erase g, (V - m h)).cyc + (V - m g).cyc) := by
          rw [← NS.coe_add, sum_erase_add _ _ (mem_univ g)]
          simp only [NS.coe_sub, NS.coe_smul, NS.coe_sum, mul_sub, mul_sum, mul_smul_comm, z, smul_zero, zero_sub, sum_neg_distrib]
        rw [← mul_assoc, mul_pow_congr e]
        have n := n g
        generalize ∑ h ∈ univ.erase g, (V - m h) = x at o
        generalize V - m g = y at n
        clear e
        induction k generalizing w with
        | zero => simp
        | succ k ih =>
          have a := ih ((Moving.of n).mul mov)
          have b := deg_mul_nonneg (p g) ((((Moving.of o).add (.of n)).pow k).mul ((Moving.of o).mul mov))
          have := add_le_add a b
          rw [add_zero, ← map_add] at this
          convert this using 2 <;> ring
    _ ≤ deg 𝓕 (D * ((t • V - ∑ g, m g).cyc ^ k * w)) := by
      rw [← map_sum, ← sum_mul, ← NS.coe_sum]; exact deg_mul_mono l (((Moving.of all).pow k).mul mov)
    _ ≤ _ := by
      rw [mul_left_comm]
      refine (deg_pow_mul_mono all (v.smul t0) (sub_le_self _ (sum_nonneg fun g _ => m0 g)) k ((Moving.of d).mul mov)).trans_eq ?_
      rw [NS.coe_smul, smul_pow, smul_mul_assoc, map_smul, mul_left_comm, mul_assoc, smul_eq_mul]

theorem deg_pow_le (a : x.Nef) (b : y.Nef) (l : y ≤ x) (n : (W - c).Nef) (mov : Moving w)
    (h : ∀ i j, i + j + 1 = k → deg 𝓕 ((x - y).cyc * W.cyc * (x.cyc ^ i * y.cyc ^ j * w)) ≤ 0) : deg 𝓕 (c * x.cyc ^ k * w) ≤ deg 𝓕 (c * y.cyc ^ k * w) := by
  rw [← sub_nonpos, ← map_sub, ← sub_mul, ← mul_sub, ← geom_sum₂_mul, sum_mul, mul_sum, sum_mul, map_sum]
  refine sum_nonpos fun i m => ?_
  have := sub_nonpos.2 ((h i (k - 1 - i) (by grind)).trans
    (deg_mul_nonneg (sub_nonneg.2 l) ((Moving.of n).mul ((((Moving.of a).pow i).mul ((Moving.of b).pow (k - 1 - i))).mul mov))))
  rw [← map_sub] at this
  convert this using 2; push_cast; ring

theorem deg_common_le (p : 0 ≤ c) (ce : c ≤ e) (em : e ≤ m) (v : V.Nef) (r : R.Nef) (nc : (R + V - c).Nef) (ne : (V - e).Nef) (nm : (V - m).Nef)
    (mv : m.cyc * V.cyc = 0) (er : e.cyc * R.cyc = 0) (mov : Moving w) (a : deg 𝓕 (c * (V - m).cyc ^ (k + 1) * w) ≤ 0)
    (b : deg 𝓕 (m * (V - m).cyc ^ k * (R * w)) ≤ 0) : deg 𝓕 (c * (R + V - c).cyc ^ (k + 1) * w) ≤ 0 := by
  have ev := mul_eq_zero_of_le (p.trans ce) em v mv
  have cv := mul_eq_zero_of_le p ce v ev
  have cr := mul_eq_zero_of_le p ce r er
  calc _ ≤ deg 𝓕 (c * (R + (V - e)).cyc ^ (k + 1) * w) := deg_pow_le nc (r.add ne) (by rw [← add_sub_assoc]; exact sub_le_sub_left ce _) nc mov fun _ _ _ => by
        rw [show (R + V - c - (R + (V - e))).cyc * (R + V).cyc = 0 by push_cast; linear_combination er + ev - cr - cv]; simp
    _ = deg 𝓕 (c * (V - e).cyc ^ (k + 1) * w) := by rw [mul_pow_congr (b := (V - e).cyc) (by rw [NS.coe_add, mul_add, cr, zero_add])]
    _ ≤ _ := by
      refine (deg_pow_le ne nm (sub_le_sub_left em _) nc mov fun i j h => ?_).trans a
      have mov' := ((Moving.of nm).pow j).mul ((Moving.of r).mul mov)
      have := deg_pow_le (k := i) ne nm (sub_le_sub_left em _) nm mov' fun _ _ _ => by simp [sub_mul, mv, ev]
      rw [show (V - e - (V - m)).cyc * (R + V).cyc = m * R by push_cast; linear_combination mv - er - ev]
      obtain rfl : i + j = k := by omega
      refine le_trans (by convert this using 2; ring) (le_trans (le_of_eq (by congr 1; ring)) b)

theorem eq_zero_of_mul_pow {t : Finset ι} (p : 0 ≤ c) (n : (W - c).Nef) (v : W.Nef) (big : 0 < (W - c + ∑ i ∈ t, NS.ruling 𝓕 i).vol)
    (z : c.cyc * (W - c).cyc ^ k = 0) (card : Fintype.card ι = k + #t + 1) : c = 0 := by
  classical
  have (t : Finset ι) : (W - c + ∑ i ∈ t, NS.ruling 𝓕 i).cyc ^ (k + #t) * c = 0 := by
    induction t using Finset.induction with
    | empty => simpa [mul_comm] using z
    | insert i t m ih =>
      rw [sum_insert m, card_insert_of_notMem m, add_comm (NS.ruling 𝓕 i), ← add_assoc, NS.coe_add]
      exact Ideal.add_pow_add_pred_mem_of_pow_mem (LinearMap.ker (LinearMap.mulRight (Cyc 𝓕) c.cyc)) (n := 2) ih (by rw [NS.ruling_sq]; exact zero_mem _)
  have r : (∑ i ∈ t, NS.ruling 𝓕 i).Nef := .sum fun i _ => NS.nef_ruling i
  suffices W - c + ∑ i ∈ t, NS.ruling 𝓕 i = W + ∑ i ∈ t, NS.ruling 𝓕 i by simpa
  refine NS.eq_of_le_of_vol (n.add r) (v.add r) (big.trans_le ((n.add r).vol_mono (v.add r) (by simpa))) (by simpa) ?_
  have T := NS.teissier_inequality₂ (n.add r) (v.add r)
  specialize this t
  have e : W + ∑ i ∈ t, NS.ruling 𝓕 i = W - c + ∑ i ∈ t, NS.ruling 𝓕 i + c := by abel
  generalize W - c + ∑ i ∈ t, NS.ruling 𝓕 i = x at *
  rw [NS.vol, div_pos_iff_of_pos_right (by positivity)] at big
  refine div_le_div_of_nonneg_right (le_of_mul_le_mul_left (T.trans_eq ?_) (pow_pos big _)) (by positivity)
  rw [e, NS.coe_add, mul_add, card, Nat.add_sub_cancel, this, add_zero, ← pow_succ, ← pow_succ]

end RankTwoForms.Hybrid.Grid
