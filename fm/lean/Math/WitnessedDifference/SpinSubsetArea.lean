import WitnessedDifference.H3SeedThirdFourth
import WitnessedDifference.AreaSpectrumLadder

/-! Integer subset incidence for OWE-10702. At length n a word describes a subset
of n labelled sites. We use the existing enumeration convention: false means present.
Coordinates are integers; the dot product declares distinct subsets orthonormal. -/
namespace WitnessedDifference.SpinSubsetArea

open H3SeedThirdFourth (countFalse countTrue count_length pascal)

abbrev State := List Bool → Int

/-- Amplitude at a target subset after adding one absent site in the source. -/
def raiseOp (f : State) : List Bool → Int
  | [] => 0
  | false :: w => f (true :: w) + raiseOp (fun v => f (false :: v)) w
  | true :: w => raiseOp (fun v => f (true :: v)) w

/-- Amplitude at a target subset after deleting one present site in the source. -/
def lowerOp (f : State) : List Bool → Int
  | [] => 0
  | false :: w => lowerOp (fun v => f (false :: v)) w
  | true :: w => f (false :: w) + lowerOp (fun v => f (true :: v)) w

def embed (u : Nat → Int) : State := fun w => u (countFalse w)
def orbit (r : Nat) : State := embed (fun k => if k = r then 1 else 0)

private theorem count_perm {w v : List Bool} (p : w.Perm v) : countFalse w = countFalse v := by
  induction p with
  | nil => rfl
  | cons b _ ih => cases b <;> simp [countFalse, ih]
  | swap b c _ => cases b <;> cases c <;> rfl
  | trans _ _ ih ih' => exact ih.trans ih'

private theorem perm_sorted (w : List Bool) :
    w.Perm (List.replicate (countFalse w) false ++ List.replicate (countTrue w) true) := by
  induction w with
  | nil => exact .nil
  | cons b w ih =>
    cases b with
    | false => exact ih.cons false
    | true => exact List.perm_cons_append_cons true ih

/-- At fixed n, exchange-invariance is equivalent to depending only on
the number of occupied sites. The representative for each weight is explicit. -/
theorem exchange_iff_layer_coordinates (n : Nat) (f : State) :
    (∀ w v, w.length = n → w.Perm v → f w = f v) ↔
    ∃ u, ∀ w, w.length = n → f w = embed u w := by
  constructor
  · intro invariant
    refine ⟨fun k => f (List.replicate k false ++ List.replicate (n-k) true), ?_⟩
    intro w hw
    have h := count_length w
    have rest : countTrue w = n-countFalse w := by omega
    simpa only [embed, rest] using invariant w _ hw (perm_sorted w)
  · rintro ⟨u, hu⟩ w v hw p
    have hv : v.length = n := p.length_eq.symm.trans hw
    rw [hu w hw, hu v hv]
    exact congrArg u (count_perm p)

theorem raise_embed (u : Nat → Int) (w : List Bool) :
    raiseOp (embed u) w = (countFalse w : Int) * u (countFalse w - 1) := by
  induction w generalizing u with
  | nil => simp [raiseOp, countFalse]
  | cons b w ih =>
    cases b with
    | true => exact ih u
    | false =>
      change u (countFalse w) + raiseOp (embed (fun k => u (k+1))) w =
        ((countFalse w + 1 : Nat) : Int) * u (countFalse w + 1 - 1)
      rw [ih]
      cases h : countFalse w with
      | zero => simp
      | succ k => simp [Int.add_mul, Int.add_comm]

theorem lower_embed (u : Nat → Int) (w : List Bool) :
    lowerOp (embed u) w = (countTrue w : Int) * u (countFalse w + 1) := by
  induction w generalizing u with
  | nil => simp [lowerOp, countTrue]
  | cons b w ih =>
    cases b with
    | false => exact ih (fun k => u (k+1))
    | true =>
      change u (countFalse w + 1) + lowerOp (embed u) w =
        ((countTrue w + 1 : Nat) : Int) * u (countFalse w + 1)
      rw [ih]
      simp [Int.add_mul, Int.add_comm]

theorem raise_orbit (r : Nat) (w : List Bool) :
    raiseOp (orbit r) w = ((r : Int)+1) * orbit (r+1) w := by
  simp only [orbit, raise_embed, embed]
  split <;> split <;> rename_i h₁ h₂
  all_goals first | omega | (simp_all; omega)

theorem lower_orbit (r : Nat) (w : List Bool) :
    lowerOp (orbit (r+1)) w = ((w.length - r : Nat) : Int) * orbit r w := by
  simp only [orbit, lower_embed, embed, Nat.add_right_cancel_iff]
  split <;> rename_i h
  · have := count_length w
    simp only [Int.mul_one]
    omega
  · simp

theorem endpoint_flips (w : List Bool) :
    lowerOp (orbit 0) w = 0 ∧ raiseOp (orbit w.length) w = 0 := by
  have := count_length w
  constructor
  · simp [orbit, lower_embed]
  · rw [raise_orbit]
    simp [orbit, embed, show countFalse w ≠ w.length + 1 by omega]

/-- Complete inner product on the 2^n coordinates, recursively partitioned by
the first bit. -/
def inner : Nat → State → State → Int
  | 0, f, g => f [] * g []
  | n+1, f, g =>
    inner n (fun w => f (false :: w)) (fun w => g (false :: w)) +
    inner n (fun w => f (true :: w)) (fun w => g (true :: w))

private theorem inner_add_left (n : Nat) (f g h : State) :
    inner n (fun w => f w + g w) h = inner n f h + inner n g h := by
  induction n generalizing f g h with
  | zero => exact Int.add_mul _ _ _
  | succ n ih => simp only [inner, ih]; omega

private theorem inner_add_right (n : Nat) (f g h : State) :
    inner n f (fun w => g w + h w) = inner n f g + inner n f h := by
  induction n generalizing f g h with
  | zero => exact Int.mul_add _ _ _
  | succ n ih => simp only [inner, ih]; omega

theorem flip_adjoint (n : Nat) (f g : State) :
    inner n (raiseOp f) g = inner n f (lowerOp g) := by
  induction n generalizing f g with
  | zero => simp [inner, raiseOp, lowerOp]
  | succ n ih =>
    simp only [inner, raiseOp, lowerOp, inner_add_left, inner_add_right, ih]
    ac_rfl

theorem lower_raise_embed (u : Nat → Int) (w : List Bool) :
    lowerOp (raiseOp (embed u)) w =
      (countTrue w : Int) * ((countFalse w : Int) + 1) * u (countFalse w) := by
  have eq : raiseOp (embed u) = embed (fun k => (k : Int) * u (k-1)) :=
    funext (raise_embed u)
  rw [eq, lower_embed]
  simp [Int.mul_assoc]

def weight (n : Nat) (w : List Bool) : Int := 2*(countFalse w : Int) - (n : Int)
def casimir (n : Nat) (f : State) (w : List Bool) : Int :=
  4 * lowerOp (raiseOp f) w + (weight n w * weight n w + 2 * weight n w) * f w

theorem casimir_symmetric (n : Nat) (u : Nat → Int) (w : List Bool) (hw : w.length = n) :
    casimir n (embed u) w = ((n : Int) * (n+2)) * embed u w := by
  have hlen : (countTrue w : Int) = (n : Int) - (countFalse w : Int) := by
    have := count_length w
    omega
  simp only [casimir, lower_raise_embed, hlen, weight, embed]
  rw [← Int.mul_assoc, ← Int.add_mul]
  congr 1
  rw [show 2 * (countFalse w : Int) = (countFalse w : Int) + countFalse w by omega]
  simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.mul_one]
  rw [Int.mul_comm (countFalse w : Int) (n : Int)]
  rw [Int.mul_comm (n : Int) 2]
  omega

theorem weight_bounds_parity (n : Nat) (w : List Bool) (hw : w.length = n) :
    -(n : Int) ≤ weight n w ∧ weight n w ≤ (n : Int) ∧
    weight n w + (n : Int) = 2 * (countFalse w : Int) := by
  have := count_length w
  simp only [weight]
  constructor
  · omega
  constructor <;> omega

theorem doubled_ladder (n r : Nat) (hr : r ≤ n) :
    AreaSpectrumLadder.ladder n (2*(r:Int)-n) = 4 * ((n-r : Nat) : Int) * (r+1) := by
  have h : ((n-r : Nat) : Int) = (n:Int) - (r:Int) := by omega
  simp only [AreaSpectrumLadder.ladder, h]
  have left : (n:Int) - (2*(r:Int)-n) = 2 * ((n:Int)-r) := by omega
  have right : (n:Int) + (2*(r:Int)-n) + 2 = 2*((r:Int)+1) := by omega
  rw [left, right]
  simp only [← Int.mul_assoc]
  congr 1
  rw [Int.mul_right_comm]
  rfl

/-- Finite sum on [0,m). -/
def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m+1, f => sumTo m f + f m

private theorem sum_shift (m : Nat) (f : Nat → Int) :
    sumTo (m+1) f = f 0 + sumTo m (fun k => f (k+1)) := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih =>
    change sumTo (m+1) f + f (m+1) = f 0 + (sumTo m _ + f (m+1))
    rw [ih, Int.add_assoc]

private theorem sum_add (m : Nat) (f g : Nat → Int) :
    sumTo m (fun k => f k + g k) = sumTo m f + sumTo m g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumTo, ih]; omega

def weightedSum (n : Nat) (f : Nat → Int) : Int :=
  sumTo (n+1) (fun k => (pascal n k : Int) * f k)

private theorem weighted_step (n : Nat) (f : Nat → Int) :
    weightedSum (n+1) f = weightedSum n f + weightedSum n (fun k => f (k+1)) := by
  unfold weightedSum
  rw [sum_shift (n+1)]
  simp only [pascal, Int.natCast_one, Int.one_mul, Int.natCast_add, Int.add_mul, sum_add]
  have tail := sum_shift (n+1) (fun k => (pascal n k : Int) * f k)
  change sumTo (n+1) _ + (pascal n (n+1) : Int) * f (n+1) = _ at tail
  rw [H3SeedThirdFourth.pascal_gt n (n+1) (by omega), H3SeedThirdFourth.pascal_base n] at tail
  simp only [Int.natCast_zero, Int.natCast_one, Int.zero_mul, Int.add_zero, Int.one_mul] at tail
  omega

/-- Compression preserves the actual subset-basis inner product for arbitrary
integer coordinate sequences. Coordinates beyond n are never used. -/
theorem compressed_gram (n : Nat) (u v : Nat → Int) :
    inner n (embed u) (embed v) = weightedSum n (fun k => u k * v k) := by
  induction n generalizing u v with
  | zero => simp [inner, embed, countFalse, weightedSum, sumTo, pascal]
  | succ n ih =>
    change inner n (embed (fun k => u (k+1))) (embed (fun k => v (k+1))) +
      inner n (embed u) (embed v) = _
    rw [ih, ih, weighted_step, Int.add_comm]

private theorem sum_point (m r : Nat) (f : Nat → Int) :
    sumTo m (fun k => if k = r then f k else 0) = if r < m then f r else 0 := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih =>
    simp only [sumTo, ih]
    split <;> split <;> split <;> simp_all <;> omega

theorem orbit_gram (n r s : Nat) :
    inner n (orbit r) (orbit s) = if r = s then (pascal n r : Int) else 0 := by
  unfold orbit
  rw [compressed_gram]
  unfold weightedSum
  have rewritePoint (k : Nat) :
      (pascal n k : Int) * ((if k = r then 1 else 0) * (if k = s then 1 else 0)) =
       if k = r then (if r = s then (pascal n k : Int) else 0) else 0 := by
    by_cases h : k = r <;> by_cases e : r = s <;> simp_all
  simp only [rewritePoint, sum_point]
  split
  · rfl
  · rename_i h
    rw [H3SeedThirdFourth.pascal_gt n r (by omega)]
    simp

/-- Every genuine layer has positive squared norm, so its norm ratio carries
the squared coefficient without division by a zero vector. -/
theorem orbit_norm_pos (n r : Nat) (hr : r ≤ n) :
    0 < inner n (orbit r) (orbit r) := by
  rw [orbit_gram, if_pos rfl]
  suffices 0 < pascal n r by omega
  induction n generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    rw [hr0]
    decide
  | succ n ih =>
    cases r with
    | zero => simp [pascal]
    | succ r =>
      have h := ih r (by omega)
      exact Nat.add_pos_left h _

private theorem inner_congr_right (n : Nat) (f g h : State)
    (agree : ∀ w, w.length = n → g w = h w) : inner n f g = inner n f h := by
  induction n generalizing f g h with
  | zero => simp [inner, agree [] rfl]
  | succ n ih =>
    simp only [inner]
    congr 1
    · apply ih; intro w hw; apply agree; simp [hw]
    · apply ih; intro w hw; apply agree; simp [hw]

private theorem inner_scale_right (n : Nat) (f g : State) (a : Int) :
    inner n f (fun w => a * g w) = a * inner n f g := by
  induction n generalizing f g with
  | zero => simp [inner, Int.mul_left_comm]
  | succ n ih => simp only [inner, ih, Int.mul_add]

theorem raised_squared_norm (n r : Nat) :
    inner n (raiseOp (orbit r)) (raiseOp (orbit r)) =
    ((n-r : Nat) : Int) * ((r:Int)+1) * inner n (orbit r) (orbit r) := by
  rw [flip_adjoint, ← inner_scale_right]
  apply inner_congr_right
  intro w hw
  simp only [orbit, lower_raise_embed, embed]
  split
  · rename_i h
    have hcount := count_length w
    have : countTrue w = n - r := by omega
    simp [h, this]
  · simp

/-- The antisymmetric state has a nonzero coordinate and vanishes under Q. -/
def antisymmetric : State
  | [false, true] => 1
  | [true, false] => -1
  | _ => 0

theorem two_site_sector :
    (∀ w : List Bool, w.length = 2 →
      casimir 2 (orbit 1) w = 8 * orbit 1 w ∧ casimir 2 antisymmetric w = 0) ∧
    antisymmetric [false,true] = 1 := by
  constructor
  · intro w hw
    match w with
    | [a,b] => cases a <;> cases b <;> decide
    | [] => simp at hw
    | [_] => simp at hw
    | _ :: _ :: _ :: t => simp at hw
  · rfl

#print axioms exchange_iff_layer_coordinates
#print axioms raise_embed
#print axioms lower_embed
#print axioms raise_orbit
#print axioms lower_orbit
#print axioms endpoint_flips
#print axioms flip_adjoint
#print axioms orbit_gram
#print axioms orbit_norm_pos
#print axioms compressed_gram
#print axioms raised_squared_norm
#print axioms casimir_symmetric
#print axioms weight_bounds_parity
#print axioms doubled_ladder
#print axioms two_site_sector

end WitnessedDifference.SpinSubsetArea
