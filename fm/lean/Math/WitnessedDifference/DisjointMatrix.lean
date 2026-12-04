namespace WitnessedDifference.DisjointMatrix

def sumI (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumI f n + f n

def applyM (n : Nat) (m : Nat → Nat → Int) (x : Nat → Int) (r : Nat) :=
  sumI (fun j => m r j * x j) n

def Disjoint (n : Nat) (x y : Nat → Int) := ∀ j, j<n → x j ≠ 0 → y j = 0
def Sparse (rows cols : Nat) (m : Nat → Nat → Int) :=
  ∀ r, r<rows → ∀ i j, i<cols → j<cols → m r i ≠ 0 → m r j ≠ 0 → i=j
def atom (j i : Nat) : Int := if i=j then 1 else 0

private theorem singleton (f : Nat → Int) (n j : Nat) :
    sumI (fun i => f i * atom j i) n = if j<n then f j else 0 := by
  induction n with
  | zero => simp [sumI]
  | succ n ih =>
    rw [sumI, ih]; unfold atom
    by_cases h : n=j
    · subst j; simp
    · rw [if_neg h,Int.mul_zero,Int.add_zero]
      by_cases hj : j<n <;> simp [hj,show (j<n+1) ↔ j<n by constructor <;> intro hk <;> omega]

private theorem witness {f x : Nat → Int} {n : Nat} (h : sumI (fun j => f j*x j) n ≠ 0) :
    ∃ i, i<n ∧ f i≠0 ∧ x i≠0 := by
  induction n with
  | zero => exact False.elim (h rfl)
  | succ n ih =>
    by_cases h0 : f n*x n=0
    · have w := ih (by simpa only [sumI,h0,Int.add_zero] using h)
      obtain ⟨i,hi,he,hx⟩ := w; exact ⟨i,by omega,he,hx⟩
    · exact ⟨n,by omega,fun he => h0 (by rw [he,Int.zero_mul]),fun hx => h0 (by rw [hx,Int.mul_zero])⟩

theorem preserves_iff_sparse (rows cols : Nat) (m : Nat → Nat → Int) :
    (∀ x y, Disjoint cols x y → Disjoint rows (applyM cols m x) (applyM cols m y)) ↔
      Sparse rows cols m := by
  constructor
  · intro h r hr i j hi hj hri hrj
    by_cases eq : i=j
    · exact eq
    · have disj : Disjoint cols (atom i) (atom j) := by
        intro k _ hk
        by_cases hki : k=i
        · subst k; simp [atom,eq]
        · exact False.elim (hk (if_neg hki))
      have atI : applyM cols m (atom i) r = m r i := (singleton (m r) _ i).trans (if_pos hi)
      have atJ : applyM cols m (atom j) r = m r j := (singleton (m r) _ j).trans (if_pos hj)
      exact False.elim (hrj (atJ ▸ h _ _ disj r hr (atI ▸ hri)))
  · intro hs x y hd r hr hx
    by_cases hy : applyM cols m y r = 0
    · exact hy
    · obtain ⟨i,hi,mi,xi⟩ := witness hx
      obtain ⟨j,hj,mj,yj⟩ := witness hy
      obtain rfl := hs r hr i j hi hj mi mj
      exact False.elim (yj (hd i hi xi))

private theorem sum_at (f : Nat → Int) (n j : Nat) (zero : ∀ i, i<n → i≠j → f i=0) :
    sumI f n = if j<n then f j else 0 := by
  induction n with
  | zero => simp [sumI]
  | succ n ih =>
    rw [sumI,ih (fun i h => zero i (by omega))]
    by_cases h : n=j
    · subst j; simp
    · rw [zero n (by omega) h,Int.add_zero]
      by_cases hj : j<n <;> simp [hj,show (j<n+1) ↔ j<n by constructor <;> intro hk <;> omega]

private theorem sum_zero (n : Nat) : sumI (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumI,ih,Int.add_zero]

def Lossless (rows cols : Nat) (m : Nat → Nat → Int) :=
  ∀ x y, (∀ r, r<rows → applyM cols m x r = applyM cols m y r) →
    ∀ j, j<cols → x j=y j

theorem lossless_iff_columns (rows cols : Nat) (m : Nat → Nat → Int) (hs : Sparse rows cols m) :
    Lossless rows cols m ↔ ∀ j, j<cols → ∃ r, r<rows ∧ m r j ≠ 0 := by
  constructor
  · intro hl j hj
    have finite (n : Nat) : (∀ i, i<n → m i j = 0) ∨ ∃ r, r<n ∧ m r j ≠ 0 := by
      induction n with
      | zero => exact Or.inl (by intro i hi; omega)
      | succ n ih =>
        rcases ih with h | ⟨r,hr,hw⟩
        · by_cases eq : m n j=0
          · exact Or.inl (by intro i hi; by_cases he : i=n; exact he ▸ eq; exact h i (by omega))
          · exact Or.inr ⟨n,by omega,eq⟩
        · exact Or.inr ⟨r,by omega,hw⟩
    rcases finite rows with h | yes
    · have eq := hl (atom j) (fun _ => 0) (by
        intro r hr
        unfold applyM; rw [singleton,if_pos hj,h r hr]
        simpa only [Int.mul_zero] using (sum_zero cols).symm) j hj
      simp [atom] at eq
    · exact yes
  · intro hc x y h j hj
    obtain ⟨r,hr,he⟩ := hc j hj
    have atJ (v : Nat → Int) : applyM cols m v r = m r j * v j := by
      unfold applyM
      rw [sum_at _ _ j,if_pos hj]
      intro i hi ne
      by_cases h0 : m r i=0
      · rw [h0,Int.zero_mul]
      · exact False.elim (ne (hs r hr i j hi hj h0 he))
    have eq := h r hr
    rw [atJ,atJ] at eq
    exact Int.eq_of_mul_eq_mul_left he eq

def norm1 (n : Nat) (weight x : Nat → Int) := sumI (fun j => weight j * (x j).natAbs) n

private theorem add_sum (n : Nat) (f g : Nat → Int) :
    sumI (fun i => f i + g i) n = sumI f n + sumI g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumI,ih]; omega

private theorem mul_sum (n : Nat) (c : Int) (f : Nat → Int) :
    sumI (fun j => c*f j) n = c*sumI f n := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => simp only [sumI,ih,Int.mul_add]

private theorem swap_sum (n k : Nat) (f : Nat → Nat → Int) :
    sumI (fun r => sumI (f r) k) n = sumI (fun j => sumI (fun r => f r j) n) k := by
  induction k with
  | zero => exact sum_zero _
  | succ k ih => simp only [sumI,add_sum,ih]

private theorem abs_row (cols : Nat) (f x : Nat → Int)
    (hs : ∀ i j, i<cols → j<cols → f i≠0 → f j≠0 → i=j) :
    ((sumI (fun j => f j*x j) cols).natAbs : Int) =
      sumI (fun j => (f j).natAbs * ((x j).natAbs : Int)) cols := by
  induction cols with
  | zero => rfl
  | succ n ih =>
    by_cases hn : f n=0
    · simpa only [sumI,hn,Int.zero_mul,Int.add_zero,Int.natAbs_zero,Int.natCast_zero] using
        ih (fun i j hi hj => hs i j (by omega) (by omega))
    · have zero (i : Nat) (hi : i<n+1) (ne : i≠n) : f i = 0 := by
        by_cases h : f i=0
        · exact h
        · exact False.elim (ne (hs i n hi (by omega) h hn))
      rw [sum_at _ _ n (fun i hi ne => by rw [zero i hi ne,Int.zero_mul]),
          sum_at _ _ n (fun i hi ne => by simp [zero i hi ne]),if_pos (Nat.lt_succ_self n)]
      simp [Int.natAbs_mul]

theorem calibrated_scale (rows cols : Nat) (m : Nat → Nat → Int) (v w : Nat → Int)
    (scale : Int) (hs : Sparse rows cols m)
    (hc : ∀ j, j<cols → norm1 rows v (fun r => m r j) = scale*w j) (x : Nat → Int) :
    norm1 rows v (applyM cols m x) = scale * norm1 cols w x := by
  unfold norm1 at *
  have row (r : Nat) (hr : r<rows) :
      v r * ((applyM cols m x r).natAbs : Int) =
      sumI (fun j => v r * ((m r j).natAbs : Int) * (x j).natAbs) cols := by
    unfold applyM
    rw [abs_row _ _ _ (hs r hr),←mul_sum]
    simp only [Int.mul_assoc]
  have cong (n : Nat) (a b : Nat → Int) (hab : ∀ j, j<n → a j=b j) :
      sumI a n=sumI b n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sumI,sumI,ih (fun j hj => hab j (by omega)),hab n (by omega)]
  rw [cong rows _ _ row,swap_sum,←mul_sum]
  apply cong
  intro j hj
  have h := mul_sum rows ((x j).natAbs : Int) (fun r => v r * (m r j).natAbs)
  rw [hc j hj] at h
  simpa only [Int.mul_comm ((x j).natAbs : Int),Int.mul_assoc] using h


/-- Two copies of the fixed ordered pairs from a transposed two-mark slot
and a fixed two-mark slot have eight fixed points. Four output marks, with
any action on them, have a square number of fixed ordered pairs. -/
theorem pair_fixed_point_obstruction (fixed : Nat) : fixed*fixed ≠ 2*(0*0+2*2) := by
  by_cases h : fixed≤2
  · have := Nat.mul_le_mul h h; omega
  · have h3 : 3≤fixed := by omega
    have := Nat.mul_le_mul h3 h3; omega

end WitnessedDifference.DisjointMatrix
