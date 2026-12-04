import Owe3095.ClockCore

namespace ClockCore

universe u
variable {R : Type u} [Zero R] [Add R] [Sub R] [Neg R] [Mul R] [LE R] [LT R]

/-- The extra strict-order law needed for the positivity of grouped durations. -/
class PositiveAdd (R : Type u) [Zero R] [Add R] [LT R] : Prop where
  add_pos {a b : R} : 0 < a → 0 < b → 0 < a + b


/-- A single trace of n calibrated edges and n+1 readings. -/
structure Trace (k : R) (n : Nat) where
  reading : Fin (n + 1) → R
  duration : Fin n → R
  budget : Fin n → R
  positive : ∀ i, 0 < duration i
  edge : ∀ i, Within (discrepancy k (reading i.castSucc) (reading i.succ) (duration i)) (budget i)

/-- Sum the m edge weights starting at s, with no samples outside the trace. -/
def spanSum {n : Nat} (weight : Fin n → R) (s : Nat) :
    (m : Nat) → s + m ≤ n → R
  | 0, _ => 0
  | m+1, stop => spanSum weight s m (by omega) + weight ⟨s + m, by omega⟩

theorem Trace.segment {k : R} {n : Nat} (T : Trace k n) (s m : Nat) (stop : s + m ≤ n) :
    Chain k (T.reading ⟨s, by omega⟩) (T.reading ⟨s + m, by omega⟩)
      (spanSum T.duration s m stop) (spanSum T.budget s m stop) := by
  induction m with
  | zero => exact .empty _
  | succ m ih =>
    let i : Fin n := ⟨s + m, by omega⟩
    exact .snoc (ih (by omega)) (T.reading i.succ) (T.duration i) (T.budget i)
      (T.positive i) (T.edge i)

/-- The edge sum for exactly [s,t), for ordered reading indices of the trace. -/
def sumBetween {n : Nat} (weight : Fin n → R) (s t : Fin (n+1)) (st : s ≤ t) : R :=
  spanSum weight s.val (t.val - s.val) (by have := t.isLt; omega)

theorem Trace.between {k : R} {n : Nat} (T : Trace k n) (s t : Fin (n+1)) (st : s ≤ t) :
    Chain k (T.reading s) (T.reading t)
      (sumBetween T.duration s t st) (sumBetween T.budget s t st) := by
  have ends : s.val + (t.val - s.val) = t.val := by have : s.val ≤ t.val := st; omega
  have seg := T.segment s.val (t.val - s.val) (by rw [ends]; exact Nat.le_of_lt_succ t.isLt)
  have idx : (⟨s.val + (t.val - s.val), by omega⟩ : Fin (n+1)) = t := Fin.ext ends
  unfold sumBetween
  simpa only [idx] using seg

variable [Scale R]

theorem Trace.every_interval {k : R} {n : Nat} (T : Trace k n)
    (s t : Fin (n+1)) (st : s ≤ t) :
    Within (discrepancy k (T.reading s) (T.reading t) (sumBetween T.duration s t st))
      (sumBetween T.budget s t st) :=
  interval_bound (T.between s t st)

theorem duration_positive [PositiveAdd R] {k : R} {n : Nat} (T : Trace k n)
    (s t : Fin (n+1)) (st : s < t) : 0 < sumBetween T.duration s t (Fin.le_of_lt st) := by
  have order : s.val < t.val := st
  have span_pos (m : Nat) : ∀ (stop : s.val + (m+1) ≤ n), 0 < spanSum T.duration s.val (m+1) stop := by
    induction m with
    | zero =>
      intro stop
      simpa only [spanSum, Nat.add_zero, Scale.add_comm (0 : R), Scale.add_zero] using
        T.positive ⟨s.val, by omega⟩
    | succ m ih =>
      intro stop
      exact PositiveAdd.add_pos (ih (by omega)) (T.positive _)
  have positive (m : Nat) (nonempty : 0 < m) (stop : s.val + m ≤ n) :
      0 < spanSum T.duration s.val m stop := by
    cases m with
    | zero => exact (Nat.not_lt_zero _ nonempty).elim
    | succ m => exact span_pos m stop
  exact positive _ (Nat.sub_pos_of_lt order) _

/-- Replace exactly the selected nonempty interval by one edge with the same
    readings, duration and calibration, permitting a larger coarse budget. -/
theorem Trace.retained_block [PositiveAdd R] {k : R} {n : Nat} (T : Trace k n)
    (s t : Fin (n+1)) (st : s < t) (coarse : R)
    (enough : sumBetween T.budget s t (Fin.le_of_lt st) ≤ coarse) :
    Within (discrepancy k (T.reading s) (T.reading t)
      (sumBetween T.duration s t (Fin.le_of_lt st))) coarse ∧
    Chain k (T.reading s) (T.reading t) (sumBetween T.duration s t (Fin.le_of_lt st)) coarse := by
  have segment := T.between s t (Fin.le_of_lt st)
  have block := coarsen_block segment (duration_positive T s t st) enough
  exact ⟨interval_bound block, block⟩

/-- Select the surviving fine readings in strictly increasing order, including the endpoints. -/
structure Partition (n m : Nat) where
  cut : Fin (m + 1) → Fin (n + 1)
  increasing : ∀ {s t}, s < t → cut s < cut t
  first : cut 0 = 0
  last : cut (Fin.last m) = Fin.last n

theorem Partition.monotone {n m : Nat} (p : Partition n m) {s t} (h : s ≤ t) :
    p.cut s ≤ p.cut t := by
  rcases Nat.lt_or_eq_of_le (show s.val ≤ t.val from h) with smaller | equal
  · exact Fin.le_of_lt (p.increasing smaller)
  · exact (Fin.ext equal) ▸ Fin.le_refl _

omit [LT R] in
private theorem spanSum_append {n : Nat} (w : Fin n → R) (s a b : Nat)
    (last : s + (a+b) ≤ n) :
    spanSum w s (a+b) last =
      spanSum w s a (by omega) + spanSum w (s+a) b (by omega) := by
  induction b with
  | zero => simp [spanSum, Scale.add_zero]
  | succ b ih =>
    change spanSum w s (a+b) (by omega) + w ⟨s+(a+b), by omega⟩ =
      spanSum w s a (by omega) + (spanSum w (s+a) b (by omega) + w ⟨(s+a)+b, by omega⟩)
    rw [ih (by omega), Scale.add_assoc]
    simp only [Nat.add_assoc]

omit [LT R] in
private theorem sumBetween_add {n : Nat} (w : Fin n → R) (s t u : Fin (n+1))
    (st : s ≤ t) (tu : t ≤ u) :
    sumBetween w s t st + sumBetween w t u tu = sumBetween w s u (Fin.le_trans st tu) := by
  have le₁ : s.val ≤ t.val := st
  have le₂ : t.val ≤ u.val := tu
  have eq₁ : s.val + (t.val - s.val) = t.val := by omega
  have eq₂ : (t.val - s.val) + (u.val - t.val) = u.val - s.val := by omega
  have h := spanSum_append w s.val (t.val - s.val) (u.val - t.val) (by omega)
  unfold sumBetween
  simpa only [eq₁, eq₂] using h.symm

/-- Sum of the values between consecutive cuts on a coarse interval. -/
def Partition.blockSum {n m : Nat} (p : Partition n m) (w : Fin n → R) (i : Fin m) : R :=
  sumBetween w (p.cut i.castSucc) (p.cut i.succ) (p.monotone (Nat.le_succ i.val))

omit [LT R] in
theorem Partition.sum_blocks {n m : Nat} (p : Partition n m) (w : Fin n → R)
    (s t : Fin (m+1)) (st : s ≤ t) :
    sumBetween (p.blockSum w) s t st = sumBetween w (p.cut s) (p.cut t) (p.monotone st) := by
  have walk (a b : Nat) (stop : a+b ≤ m) :
      spanSum (p.blockSum w) a b stop =
        sumBetween w (p.cut ⟨a, by omega⟩) (p.cut ⟨a+b, by omega⟩)
          (p.monotone (show a ≤ a+b by omega)) := by
    induction b with
    | zero => simp [spanSum, sumBetween]
    | succ b ih =>
      rw [spanSum, ih (by omega)]
      apply sumBetween_add
  have order : s.val ≤ t.val := st
  have ends : s.val + (t.val - s.val) = t.val := by omega
  have h := walk s.val (t.val - s.val) (by omega)
  unfold sumBetween at ⊢
  simpa only [ends, sumBetween] using h

omit [LT R] in
private theorem spanSum_mono {n : Nat} (f g : Fin n → R) (le : ∀ i, f i ≤ g i)
    (s l : Nat) (stop : s+l ≤ n) : spanSum f s l stop ≤ spanSum g s l stop := by
  induction l with
  | zero => exact Scale.le_refl _
  | succ l ih =>
    simp only [spanSum]
    exact Scale.add_le_add (ih (by omega)) (le _)

/-- Keep the endpoint readings and the exact block durations, using an allowance
    at least as large as the sum of the fine edge budgets in each block. -/
def Trace.coarsen [PositiveAdd R] {k : R} {n m : Nat} (T : Trace k n) (p : Partition n m) (g : Fin m → R)
    (enough : ∀ i, p.blockSum T.budget i ≤ g i) : Trace k m where
  reading j := T.reading (p.cut j)
  duration := p.blockSum T.duration
  budget := g
  positive i := duration_positive T _ _ (p.increasing (Nat.lt_succ_self i.val))
  edge i := (T.retained_block _ _ (p.increasing (Nat.lt_succ_self i.val)) (g i) (enough i)).1

/-- Any proposed coarse trace meeting these three block comparisons agrees in
    signed discrepancy on every retained interval and allows at least the fine budget. -/
theorem Trace.refinement_intervals {k : R} {n m : Nat} (fine : Trace k n) (coarse : Trace k m)
    (p : Partition n m) (readings : ∀ i, fine.reading (p.cut i) = coarse.reading i)
    (durations : ∀ i, p.blockSum fine.duration i = coarse.duration i)
    (allowances : ∀ i, p.blockSum fine.budget i ≤ coarse.budget i)
    (s t : Fin (m+1)) (st : s ≤ t) :
    discrepancy k (fine.reading (p.cut s)) (fine.reading (p.cut t))
        (sumBetween fine.duration (p.cut s) (p.cut t) (p.monotone st)) =
      discrepancy k (coarse.reading s) (coarse.reading t) (sumBetween coarse.duration s t st) ∧
    sumBetween fine.budget (p.cut s) (p.cut t) (p.monotone st) ≤
      sumBetween coarse.budget s t st := by
  constructor
  · rw [readings, readings, ← p.sum_blocks fine.duration s t st, funext durations]
  · rw [← p.sum_blocks fine.budget s t st]
    exact spanSum_mono _ _ allowances _ _ _

#print axioms Trace.segment
#print axioms Trace.between
#print axioms Trace.every_interval
#print axioms duration_positive
#print axioms Trace.retained_block
#print axioms Partition.monotone
#print axioms Partition.sum_blocks
#print axioms Trace.coarsen
#print axioms Trace.refinement_intervals

end ClockCore
