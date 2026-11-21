import Std

namespace Reasoning.GradeTwo.RationalEntropy

-- OWE-4849
def oddSeries (h r d : Rat) : Nat → Rat
  | 0 => 0
  | k+1 => h/d + oddSeries (h*r) r (d+2) k

theorem geometric_tail_enclosure (k : Nat) (h r c d : Rat)
    (hh : 0 ≤ h) (hr : 0 ≤ r) (hc : 0 ≤ c) (one : c+r=1) (hd : 0<d) :
    0 ≤ oddSeries h r d k ∧ (oddSeries h r d k * d)*c ≤ h := by
  induction k generalizing h d with
  | zero => simpa only [oddSeries, Rat.zero_mul] using And.intro (Rat.le_refl (a:=0)) hh
  | succ k ih =>
    have inc : d ≤ d+2 := by
      have := (Rat.add_le_add_left (c:=d)).mpr (show (0:Rat)≤2 by decide)
      simpa only [Rat.add_zero] using this
    have hd2 : 0 < d+2 := Rat.not_le.mp (fun e => (Rat.not_le.mpr hd) (Rat.le_trans inc e))
    obtain ⟨pos, bound⟩ := ih (h*r) (d+2) (Rat.mul_nonneg hh hr) hd2
    let next := oddSeries (h*r) r (d+2) k
    have dh : 0 ≤ h/d := Rat.not_lt.mp (fun lt => by
      have := (Rat.div_lt_iff hd).mp lt
      rw [Rat.zero_mul] at this
      exact (Rat.not_lt.mpr hh) this)
    have step : next*d*c ≤ h*r := by
      apply Rat.le_trans _ bound
      apply Rat.mul_le_mul_of_nonneg_right _ hc
      apply Rat.mul_le_mul_of_nonneg_left _ pos
      exact inc
    refine ⟨Rat.add_nonneg dh pos, ?_⟩
    change (h/d + next)*d*c ≤ h
    rw [Rat.add_mul, Rat.div_mul_cancel (Rat.ne_of_lt hd).symm, Rat.add_mul]
    have key := (Rat.add_le_add_left (c:=h*c)).mpr step
    rwa [← Rat.mul_add, one, Rat.mul_one] at key

theorem positive_denominator_bound (s h m : Rat) (hm : 0 < m) (bound : s*m ≤ h) : s ≤ h/m := by
  apply Rat.not_lt.mp
  intro lt
  have := (Rat.div_lt_iff hm).mp lt
  exact (Rat.not_lt.mpr bound) this


def seriesState (h r d : Rat) : Nat → Rat × Rat
  | 0 => (h,d)
  | n+1 => seriesState (h*r) r (d+2) n

theorem split_truncation (n k : Nat) (h r d : Rat) :
    oddSeries h r d (n+k) = oddSeries h r d n +
      oddSeries (seriesState h r d n).1 r (seriesState h r d n).2 k := by
  induction n generalizing h d with
  | zero => simp [seriesState, oddSeries, Rat.zero_add]
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [seriesState, oddSeries, ih, Rat.add_assoc]

theorem series_state_positive (n : Nat) (h r d : Rat) (hh : 0 ≤ h)
    (hr : 0 ≤ r) (hd : 0 < d) :
    0 ≤ (seriesState h r d n).1 ∧ 0 < (seriesState h r d n).2 := by
  induction n generalizing h d with
  | zero => exact ⟨hh,hd⟩
  | succ n ih =>
    have inc : d ≤ d+2 := by
      have := (Rat.add_le_add_left (c:=d)).mpr (show (0:Rat)≤2 by decide)
      simpa only [Rat.add_zero] using this
    exact ih (h*r) (d+2) (Rat.mul_nonneg hh hr)
      (Rat.not_le.mp (fun e => (Rat.not_le.mpr hd) (Rat.le_trans inc e)))

theorem entropy_tail_at_cut (n k : Nat) (h r d p : Rat)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (gap : 0 < 1-r)
    (hh : 0 ≤ h) (hd : 0 < d) :
    let next := seriesState h r d n
    p * oddSeries h r d n ≤ p * oddSeries h r d (n+k) ∧
    p * oddSeries h r d (n+k) ≤
      p * (oddSeries h r d n + next.1 / (next.2*(1-r))) := by
  let st := seriesState h r d n
  obtain ⟨nextNonneg,oddPos⟩ := series_state_positive n h r d hh hr hd
  have htail := geometric_tail_enclosure k st.1 r (1-r) st.2 nextNonneg hr (Rat.le_of_lt gap)
    Rat.sub_add_cancel oddPos
  have bound := positive_denominator_bound (oddSeries st.1 r st.2 k) st.1 (st.2*(1-r))
    (Rat.mul_pos oddPos gap) (by rw [← Rat.mul_assoc]; exact htail.2)
  rw [split_truncation]
  constructor
  · apply Rat.mul_le_mul_of_nonneg_left _ hp
    have := (Rat.add_le_add_left (c:=oddSeries h r d n)).mpr htail.1
    simpa only [Rat.add_zero] using this
  · exact Rat.mul_le_mul_of_nonneg_left ((Rat.add_le_add_left).mpr bound) hp

theorem log_two_endpoints :
    (2/3 : Rat) < oddSeries (2/3) (1/9) 1 2 ∧
    oddSeries (2/3) (1/9) 1 1 + (2/27)/(3*(1-1/9)) = 25/36 ∧ (25/36:Rat) < 1 := by decide +kernel

end Reasoning.GradeTwo.RationalEntropy
