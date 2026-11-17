set_option exponentiation.threshold 4096

/-
Choice-free finite checks for half-L1 loss gaps, erasure kernels, prior weights,
and kernel composition.
Empty import closure.
The fibre criterion stays at the action-sufficiency result.
Bell checks stay at the Bell floor.
The query budget stays at the query-budget result.
Report-only acceptance stays at the report-acceptor floor.
Pivot search order and named error enumerations are not restated as checked identities.
-/

namespace DeficiencyLp

def ppart (d : Int) : Int :=
  if 0 < d then d else 0

def fullLoss (d s : Int) : Int :=
  if 0 < d then s else 0

theorem ppart_pos {d : Int} (h : 0 < d) : ppart d = d := by
  unfold ppart
  rw [if_pos h]

theorem ppart_not_pos {d : Int} (h : ¬ 0 < d) : ppart d = 0 := by
  unfold ppart
  rw [if_neg h]

theorem part_diff (d : Int) : ppart d - ppart (-d) = d := by
  by_cases hp : 0 < d
  · have hnot : ¬ 0 < -d := by
      intro hn
      exact Int.lt_irrefl d (Int.lt_trans ((Int.neg_pos).mp hn) hp)
    rw [ppart_pos hp, ppart_not_pos hnot, Int.sub_zero]
  · by_cases hn : d < 0
    · have hpos : 0 < -d := (Int.neg_pos).mpr hn
      have hpnot : ¬ 0 < d := (Int.not_lt).mpr (Int.le_of_lt hn)
      rw [ppart_not_pos hpnot, ppart_pos hpos, Int.zero_sub, Int.neg_neg]
    · have hz : d = 0 := Int.le_antisymm ((Int.not_lt).mp hp) ((Int.not_lt).mp hn)
      rw [hz]
      rw [ppart_not_pos (by decide : ¬ 0 < (0 : Int))]
      decide

theorem abs_as_parts (d : Int) : (d.natAbs : Int) = ppart d + ppart (-d) := by
  by_cases hp : 0 < d
  · have hnot : ¬ 0 < -d := by
      intro hn
      exact Int.lt_irrefl d (Int.lt_trans ((Int.neg_pos).mp hn) hp)
    rw [ppart_pos hp, ppart_not_pos hnot, Int.add_zero]
    exact Int.natAbs_of_nonneg (Int.le_of_lt hp)
  · by_cases hn : d < 0
    · have hpos : 0 < -d := (Int.neg_pos).mpr hn
      have hpnot : ¬ 0 < d := (Int.not_lt).mpr (Int.le_of_lt hn)
      rw [ppart_not_pos hpnot, ppart_pos hpos, Int.zero_add, ← Int.natAbs_neg]
      exact Int.natAbs_of_nonneg (Int.le_of_lt hpos)
    · have hz : d = 0 := Int.le_antisymm ((Int.not_lt).mp hp) ((Int.not_lt).mp hn)
      rw [hz, Int.neg_zero, Int.natAbs_zero, ppart_not_pos (by decide : ¬ 0 < (0 : Int)), Int.zero_add]
      exact Int.ofNat_zero

theorem parts_reassoc (a1 b1 a2 b2 a3 b3 : Int) :
    (a1 + a2 + a3) - (b1 + b2 + b3) = (a1 - b1) + (a2 - b2) + (a3 - b3) := by
  simp only [Int.sub_eq_add_neg, Int.neg_add]
  ac_rfl

theorem parts_balance (a b : Int) :
    ppart a + ppart b + ppart (-(a + b)) = ppart (-a) + ppart (-b) + ppart (a + b) := by
  have hdiff :
      (ppart a + ppart b + ppart (-(a + b))) - (ppart (-a) + ppart (-b) + ppart (a + b))
        = a + b + -(a + b) := by
    rw [parts_reassoc, part_diff, part_diff]
    have hthird := part_diff (-(a + b))
    rw [Int.neg_neg] at hthird
    rw [hthird]
  have hz : a + b + -(a + b) = 0 := Int.add_right_neg (a + b)
  rw [hz] at hdiff
  exact (Int.sub_eq_zero).mp hdiff

theorem half_l1_three (a b : Int) :
    ((a.natAbs + b.natAbs + (-(a + b)).natAbs : Nat) : Int)
      = 2 * (ppart a + ppart b + ppart (-(a + b))) := by
  have hcast :
      ((a.natAbs + b.natAbs + (-(a + b)).natAbs : Nat) : Int)
        = (a.natAbs : Int) + (b.natAbs : Int) + ((-(a + b)).natAbs : Int) := by
    rw [Int.natCast_add, Int.natCast_add]
  rw [hcast, abs_as_parts a, abs_as_parts b, abs_as_parts (-(a + b))]
  have hregroup :
      (ppart a + ppart (-a)) + (ppart b + ppart (-b)) +
          (ppart (-(a + b)) + ppart (-(-(a + b))))
        = (ppart a + ppart b + ppart (-(a + b))) +
          (ppart (-a) + ppart (-b) + ppart (a + b)) := by
    rw [Int.neg_neg]
    ac_rfl
  rw [hregroup, parts_balance, ← Int.two_mul]

theorem coord_upper (d s loss : Int) (hl0 : 0 ≤ loss) (hls : loss ≤ s) :
    d * loss ≤ ppart d * s := by
  by_cases hp : 0 < d
  · rw [ppart_pos hp]
    exact Int.mul_le_mul_of_nonneg_left hls (Int.le_of_lt hp)
  · rw [ppart_not_pos hp, Int.zero_mul]
    exact Int.mul_nonpos_of_nonpos_of_nonneg ((Int.not_lt).mp hp) hl0

theorem coord_lower (d s loss : Int) (hl0 : 0 ≤ loss) (hls : loss ≤ s) :
    -(ppart (-d) * s) ≤ d * loss := by
  by_cases hn : 0 < -d
  · rw [ppart_pos hn]
    have hd : d ≤ 0 := Int.le_of_lt ((Int.neg_pos).mp hn)
    have hsub : 0 ≤ s - loss := (Int.sub_nonneg).mpr hls
    have hdiff : d * s - d * loss ≤ 0 := by
      rw [← Int.mul_sub]
      exact Int.mul_nonpos_of_nonpos_of_nonneg hd hsub
    have hflip : 0 ≤ d * loss - d * s := by
      have hrewrite : -(d * s - d * loss) = d * loss - d * s := by
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_comm]
      have hnn : 0 ≤ -(d * s - d * loss) := (Int.neg_nonneg).mpr hdiff
      rw [hrewrite] at hnn
      exact hnn
    have hle : d * s ≤ d * loss := (Int.sub_nonneg).mp hflip
    rw [Int.neg_mul, Int.neg_neg]
    exact hle
  · rw [ppart_not_pos hn, Int.zero_mul, Int.neg_zero]
    have hnot : ¬ d < 0 := fun hlt => hn ((Int.neg_pos).mpr hlt)
    exact Int.mul_nonneg ((Int.not_lt).mp hnot) hl0

theorem gap_upper (a b s x y z : Int) (hx0 : 0 ≤ x) (hx : x ≤ s) (hy0 : 0 ≤ y) (hy : y ≤ s)
    (hz0 : 0 ≤ z) (hz : z ≤ s) :
    a * x + b * y + (-(a + b)) * z ≤ (ppart a + ppart b + ppart (-(a + b))) * s := by
  have h1 := coord_upper a s x hx0 hx
  have h2 := coord_upper b s y hy0 hy
  have h3 := coord_upper (-(a + b)) s z hz0 hz
  have hadd :
      a * x + b * y + (-(a + b)) * z
        ≤ ppart a * s + ppart b * s + ppart (-(a + b)) * s :=
    Int.add_le_add (Int.add_le_add h1 h2) h3
  rw [← Int.add_mul, ← Int.add_mul] at hadd
  exact hadd

theorem gap_lower (a b s x y z : Int) (hx0 : 0 ≤ x) (hx : x ≤ s) (hy0 : 0 ≤ y) (hy : y ≤ s)
    (hz0 : 0 ≤ z) (hz : z ≤ s) :
    -((ppart (-a) + ppart (-b) + ppart (a + b)) * s)
      ≤ a * x + b * y + (-(a + b)) * z := by
  have h1 := coord_lower a s x hx0 hx
  have h2 := coord_lower b s y hy0 hy
  have h3 := coord_lower (-(a + b)) s z hz0 hz
  have hadd :
      -(ppart (-a) * s) + -(ppart (-b) * s) + -(ppart (-(-(a + b))) * s)
        ≤ a * x + b * y + (-(a + b)) * z :=
    Int.add_le_add (Int.add_le_add h1 h2) h3
  rw [Int.neg_neg] at hadd
  have hfac :
      -(ppart (-a) * s) + -(ppart (-b) * s) + -(ppart (a + b) * s)
        = -((ppart (-a) + ppart (-b) + ppart (a + b)) * s) := by
    rw [← Int.neg_add, ← Int.neg_add, ← Int.add_mul, ← Int.add_mul]
  rw [hfac] at hadd
  exact hadd

theorem variation_bounds (a b s x y z : Int) (hx0 : 0 ≤ x) (hx : x ≤ s) (hy0 : 0 ≤ y)
    (hy : y ≤ s) (hz0 : 0 ≤ z) (hz : z ≤ s) :
    -((ppart a + ppart b + ppart (-(a + b))) * s)
        ≤ a * x + b * y + (-(a + b)) * z ∧
      a * x + b * y + (-(a + b)) * z
        ≤ (ppart a + ppart b + ppart (-(a + b))) * s := by
  refine ⟨?_, gap_upper a b s x y z hx0 hx hy0 hy hz0 hz⟩
  have hlow := gap_lower a b s x y z hx0 hx hy0 hy hz0 hz
  rw [← parts_balance] at hlow
  exact hlow

theorem coord_attain (d s : Int) : d * fullLoss d s = ppart d * s := by
  unfold fullLoss
  by_cases hp : 0 < d
  · rw [if_pos hp, ppart_pos hp]
  · rw [if_neg hp, Int.mul_zero, ppart_not_pos hp, Int.zero_mul]

theorem attaining_full (a b s : Int) :
    a * fullLoss a s + b * fullLoss b s + (-(a + b)) * fullLoss (-(a + b)) s
      = (ppart a + ppart b + ppart (-(a + b))) * s := by
  rw [coord_attain, coord_attain, coord_attain, ← Int.add_mul, ← Int.add_mul]

theorem box_count : 7 * 7 * 4 * 4 * 4 = 3136 := by
  decide

theorem large_transport :
    ((2 : Int) ^ 180).natAbs + ((-((2 : Int) ^ 180)).natAbs) + ((0 : Int).natAbs)
        = 2 * ((2 : Int) ^ 180).natAbs ∧
      ((2 : Int) ^ 180) * 0 + (-((2 : Int) ^ 180)) * ((2 : Int) ^ 180) = -((2 : Int) ^ 360) ∧
      ((2 : Int) ^ 180) * ((2 : Int) ^ 180) = (2 : Int) ^ 360 := by
  decide

theorem near_far_gaps :
    ((8 : Int) - 3 * 2 = 2) ∧ (2 * (5 - 0) = 10) ∧ ((8 : Int) - 3 * 0 = 8) ∧ (8 * 5 = 40) := by
  decide

theorem two_max_covers (left d : Nat) (h : left ≤ d) : d ≤ 2 * max left (d - left) := by
  by_cases hle : left ≤ d - left
  · rw [Nat.max_eq_right hle, Nat.two_mul]
    have hsum : left + (d - left) ≤ (d - left) + (d - left) := Nat.add_le_add_right hle (d - left)
    rw [Nat.add_sub_of_le h] at hsum
    exact hsum
  · have hge : d - left ≤ left := Nat.le_of_lt ((Nat.not_le).mp hle)
    rw [Nat.max_eq_left hge, Nat.two_mul]
    have hsum : left + (d - left) ≤ left + left := Nat.add_le_add_left hge left
    rw [Nat.add_sub_of_le h] at hsum
    exact hsum

theorem balanced_half (left d : Nat) (h : left ≤ d) (he : left = d - left) :
    2 * max left (d - left) = d := by
  have hle : d - left ≤ left := by
    rw [← he]
    exact Nat.le_refl _
  have hswap : left + left = (d - left) + left := congrArg (fun n => n + left) he
  rw [Nat.max_eq_left hle, Nat.two_mul, hswap, Nat.sub_add_cancel h]

theorem unbalanced_strict (left d : Nat) (h : left ≤ d) (hne : left ≠ d - left) :
    d < 2 * max left (d - left) := by
  by_cases hle : left ≤ d - left
  · have hlt : left < d - left := Nat.lt_of_le_of_ne hle hne
    rw [Nat.max_eq_right (Nat.le_of_lt hlt), Nat.two_mul]
    have hsum : left + (d - left) < (d - left) + (d - left) := Nat.add_lt_add_right hlt (d - left)
    rw [Nat.add_sub_of_le h] at hsum
    exact hsum
  · have hlt : d - left < left := (Nat.not_le).mp hle
    rw [Nat.max_eq_left (Nat.le_of_lt hlt), Nat.two_mul]
    have hsum : left + (d - left) < left + left := Nat.add_lt_add_left hlt left
    rw [Nat.add_sub_of_le h] at hsum
    exact hsum

theorem checked_kernel_count : (32 * 33) / 2 + 32 = 560 := by
  decide

theorem identity_garble_zero :
    ((4 : Int) * 1 + 0 * 0 = 4) ∧ ((4 : Int) * 0 + 0 * 1 = 0) ∧
      ((0 : Int) * 1 + 4 * 0 = 0) ∧ ((0 : Int) * 0 + 4 * 1 = 4) := by
  decide

theorem noisy_garble_zero :
    ((4 : Int) * 3 + 0 * 1 = 12) ∧ ((4 : Int) * 1 + 0 * 3 = 4) ∧
      ((0 : Int) * 3 + 4 * 1 = 4) ∧ ((0 : Int) * 1 + 4 * 3 = 12) ∧
      (12 = 3 * 4) ∧ (4 = 1 * 4) := by
  decide

theorem binary_pair_closed :
    ∀ L : Fin 5, ∀ R : Fin 5, L.val ≤ R.val →
      (4 * ((L.val + R.val : Nat) : Int) - 8 * (L.val : Int) = 4 * ((R.val - L.val : Nat) : Int)) ∧
        (4 * ((8 - (L.val + R.val) : Nat) : Int) - 8 * ((4 - L.val : Nat) : Int)
          = -(4 * ((R.val - L.val : Nat) : Int))) := by
  decide

theorem binary_pair_lower :
    ∀ a : Fin 9, ∀ L : Fin 5, ∀ R : Fin 5, L.val ≤ R.val →
      4 * (R.val - L.val) ≤
        max ((4 * (a.val : Int) - 8 * (L.val : Int)).natAbs)
          ((4 * (a.val : Int) - 8 * (R.val : Int)).natAbs) := by
  decide

theorem three_max_bound (x y z : Nat) : x + y + z ≤ 3 * max x (max y z) := by
  have hx : x ≤ max x (max y z) := Nat.le_max_left _ _
  have hy : y ≤ max x (max y z) :=
    Nat.le_trans (Nat.le_max_left y z) (Nat.le_max_right x (max y z))
  have hz : z ≤ max x (max y z) :=
    Nat.le_trans (Nat.le_max_right y z) (Nat.le_max_right x (max y z))
  have hsum : x + y + z ≤ max x (max y z) + max x (max y z) + max x (max y z) :=
    Nat.add_le_add (Nat.add_le_add hx hy) hz
  have hthree :
      max x (max y z) + max x (max y z) + max x (max y z) = 3 * max x (max y z) := by
    generalize hmax : max x (max y z) = m
    have htwice : m + m = 2 * m := (Nat.two_mul m).symm
    have hlast : 2 * m + m = 2 * m + 1 * m :=
      congrArg (fun n => 2 * m + n) (Nat.one_mul m).symm
    have hfac : 2 * m + 1 * m = (2 + 1) * m := (Nat.add_mul 2 1 m).symm
    calc
      m + m + m = 2 * m + m := by rw [htwice]
      _ = 2 * m + 1 * m := hlast
      _ = (2 + 1) * m := hfac
      _ = 3 * m := rfl
  rw [hthree] at hsum
  exact hsum

theorem three_point_ratio : max (3 - 1) (max (3 - 1) (3 - 1)) = 2 ∧ 2 * 3 = 3 * 2 := by
  decide

theorem three_point_lower :
    ∀ a : Fin 4, ∀ b : Fin 4, ∀ c : Fin 4, a.val + b.val + c.val = 3 →
      6 ≤ 3 * max (3 - a.val) (max (3 - b.val) (3 - c.val)) := by
  decide

theorem three_mul (x : Int) : 3 * x = x + x + x := by
  rw [show (3 : Int) = 2 + 1 by rfl, Int.add_mul, Int.two_mul, Int.one_mul]

theorem move_neg (x y z : Int) : x + y + z + -y = x + z := by
  rw [Int.add_assoc, Int.add_comm z (-y), ← Int.add_assoc, Int.add_assoc x y (-y),
    Int.add_right_neg, Int.add_zero]

theorem neg_three_add (a : Int) : -(3 * a) + a = -(2 * a) := by
  rw [three_mul, Int.neg_add, Int.neg_add]
  calc
    -a + -a + -a + a = -a + -a + (-a + a) := by rw [Int.add_assoc]
    _ = -a + -a + 0 := by rw [Int.add_left_neg]
    _ = -a + -a := by rw [Int.add_zero]
    _ = -(a + a) := by rw [← Int.neg_add]
    _ = -(2 * a) := by rw [← Int.two_mul]

theorem neg_add_three (b : Int) : -b + 3 * b = 2 * b := by
  rw [three_mul]
  calc
    -b + (b + b + b) = -b + (b + (b + b)) := by rw [Int.add_assoc b b b]
    _ = (-b + b) + (b + b) := by rw [← Int.add_assoc]
    _ = 0 + (b + b) := by rw [Int.add_left_neg]
    _ = b + b := by rw [Int.zero_add]
    _ = 2 * b := by rw [← Int.two_mul]

theorem lhs_form (D a b : Int) :
    (4 * D - 3 * a - b) + (a + 3 * b) = 4 * D + -(2 * a) + 2 * b := by
  calc
    (4 * D - 3 * a - b) + (a + 3 * b)
        = 4 * D + (-(3 * a) + -b) + (a + 3 * b) := by
          simp only [Int.sub_eq_add_neg, Int.add_assoc]
    _ = 4 * D + (-(3 * a) + a) + (-b + 3 * b) := by
          ac_rfl
    _ = 4 * D + -(2 * a) + 2 * b := by
          rw [neg_three_add, neg_add_three]

theorem rhs_form (D a b : Int) :
    2 * ((2 * D - a) + b) = 4 * D + -(2 * a) + 2 * b := by
  rw [Int.mul_add, Int.mul_sub, ← Int.mul_assoc]
  rw [show ((2 : Int) * 2) = 4 by rfl]
  simp only [Int.sub_eq_add_neg]

theorem reverse_split (D a b : Int) :
    (4 * D - 3 * a - b) + (a + 3 * b) = 2 * ((2 * D - a) + b) := by
  rw [lhs_form, rhs_form]

theorem reverse_span (D a b : Int) (ha : a ≤ D) (hb : 0 ≤ b) : D ≤ 2 * D - a + b := by
  rw [Int.two_mul]
  refine (Int.sub_nonneg).mp ?_
  have hda : 0 ≤ D - a := (Int.sub_nonneg).mpr ha
  have hsum : 0 ≤ (D - a) + b := Int.add_nonneg hda hb
  have hregroup : (D + D) + -a + b = D + D + (-a + b) := by
    rw [← Int.add_assoc]
  have heq : ((D + D) + -a + b) + -D = (D + -a) + b := by
    rw [hregroup, move_neg D D (-a + b), Int.add_assoc]
  have hsub : (D + D - a + b) - D = ((D + D) + -a + b) + -D := by
    simp only [Int.sub_eq_add_neg]
  rw [hsub, heq, ← Int.sub_eq_add_neg]
  exact hsum

theorem reverse_quarter (D a b : Int) (ha : a ≤ D) (hb : 0 ≤ b) :
    D ≤ max (4 * D - 3 * a - b) (a + 3 * b) := by
  have hsplit := reverse_split D a b
  have hspan := reverse_span D a b ha hb
  have htwo : (0 : Int) < 2 := by decide
  have h2 : 2 * D ≤ 2 * ((2 * D - a) + b) :=
    Int.mul_le_mul_of_nonneg_left hspan (Int.le_of_lt htwo)
  by_cases hxy : 4 * D - 3 * a - b ≤ a + 3 * b
  · rw [Int.max_eq_right hxy]
    have hy : (4 * D - 3 * a - b) + (a + 3 * b) ≤ (a + 3 * b) + (a + 3 * b) :=
      Int.add_le_add_right hxy (a + 3 * b)
    rw [hsplit, ← Int.two_mul] at hy
    exact Int.le_of_mul_le_mul_left (Int.le_trans h2 hy) htwo
  · have hle : a + 3 * b ≤ 4 * D - 3 * a - b := Int.le_of_lt (Int.lt_of_not_ge hxy)
    rw [Int.max_eq_left hle]
    have hx : (a + 3 * b) + (4 * D - 3 * a - b) ≤ (4 * D - 3 * a - b) + (4 * D - 3 * a - b) :=
      Int.add_le_add_right hle (4 * D - 3 * a - b)
    rw [Int.add_comm (a + 3 * b), hsplit, ← Int.two_mul] at hx
    exact Int.le_of_mul_le_mul_left (Int.le_trans h2 hx) htwo

theorem reverse_identity (D : Int) : 4 * D - 3 * D - 0 = D ∧ D + 3 * 0 = D := by
  constructor
  · rw [Int.sub_zero]
    rw [← Int.sub_mul]
    have h1 : (4 - 3 : Int) = 1 := by decide
    rw [h1, Int.one_mul]
  · rw [Int.mul_zero, Int.add_zero]

theorem erasure_rows :
    ((1 : Int) * 1 + 1 * 1 = 1 * 2) ∧
      (5 * 1 + (-1) * 5 + 1 * 10 = 5 * 2) ∧
      ((-5) * 1 + (-1) * 5 + 1 * 0 = (-5) * 2) ∧
      (5 * 1 + (-1) * 5 + 1 * 0 = 0) ∧
      ((-5) * 1 + (-1) * 5 + 1 * 10 = 0) ∧
      ((-2) * 5 + 1 * 5 + 1 * 5 + 1 * 0 = 0) ∧
      (5 * 1 + (-1) * 5 + 1 * 0 = 0) ∧
      ((-5) * 1 + (-1) * 5 + 1 * 10 = 0) ∧
      (5 * 1 + (-1) * 5 + 1 * 10 = 5 * 2) ∧
      ((-5) * 1 + (-1) * 5 + 1 * 0 = (-5) * 2) ∧
      ((-2) * 5 + 1 * 5 + 1 * 5 + 1 * 0 = 0) := by
  decide

theorem dual_columns :
    ((1 : Int) * 0 + 5 * 0 + (-5) * (-1) + 5 * (-1) + (-5) * 0 = 0) ∧
      ((1 : Int) * 0 + 5 * (-1) + (-5) * 0 + 5 * 0 + (-5) * (-1) = 0) ∧
      ((-2 : Int) * (-1) + (-2) * (-1) = 4) ∧
      ((-1 : Int) * 0 + (-1) * (-1) + 1 * (-1) = 0) ∧
      ((1 : Int) * 0 = 0) ∧
      ((1 : Int) * (-1) = -1) ∧
      ((-1 : Int) * (-1) + (-1) * 0 + 1 * (-1) = 0) ∧
      ((1 : Int) * (-1) = -1) ∧
      ((1 : Int) * 0 = 0) ∧
      ((1 : Int) * (-1) = -1) ∧
      ((-1 : Int) * (-1) + (-1) * 0 + 1 * (-1) = 0) ∧
      ((1 : Int) * (-1) = -1) ∧
      ((1 : Int) * 0 = 0) ∧
      ((-1 : Int) * 0 + (-1) * (-1) + 1 * (-1) = 0) ∧
      ((1 : Int) * 0 = 0) ∧
      ((1 : Int) * (-1) = -1) ∧
      ((1 : Int) * (-1) = -1) ∧
      (4 ≤ 4) := by
  decide

theorem certificate_ratio : (5 : Int) * 4 = 10 * 2 ∧ (2 : Nat) * 5 * 1 = 10 ∧ 5 * 2 = 10 := by
  decide

theorem row_five_moves : (-2 : Int) * 4 + 5 + 5 + 0 = 2 ∧ 2 ≠ 0 ∧ (-1 : Int) < 0 := by
  decide

theorem weighted_expand_left (a b k D : Nat) (hk : k ≤ D) (hab : a ≤ b) :
    a * (D - k) + b * k = a * D + (b - a) * k := by
  have hbk : b * k = (b - a) * k + a * k := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hab]
  have hak : a * (D - k) + a * k = a * D := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hk]
  calc
    a * (D - k) + b * k = a * (D - k) + ((b - a) * k + a * k) := by rw [hbk]
    _ = a * (D - k) + (a * k + (b - a) * k) := by rw [Nat.add_comm ((b - a) * k)]
    _ = a * (D - k) + a * k + (b - a) * k := by rw [← Nat.add_assoc]
    _ = a * D + (b - a) * k := by rw [hak]

theorem weighted_expand_right (a b k D : Nat) (hk : k ≤ D) (hba : b ≤ a) :
    a * (D - k) + b * k = b * D + (a - b) * (D - k) := by
  have ha : a * (D - k) = (a - b) * (D - k) + b * (D - k) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hba]
  have hb : b * (D - k) + b * k = b * D := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hk]
  calc
    a * (D - k) + b * k = (a - b) * (D - k) + b * (D - k) + b * k := by rw [ha]
    _ = (a - b) * (D - k) + (b * (D - k) + b * k) := by rw [Nat.add_assoc]
    _ = (a - b) * (D - k) + b * D := by rw [hb]
    _ = b * D + (a - b) * (D - k) := by rw [Nat.add_comm]

theorem weighted_lower (a b k D : Nat) (hk : k ≤ D) : min a b * D ≤ a * (D - k) + b * k := by
  by_cases hab : a ≤ b
  · rw [Nat.min_eq_left hab, weighted_expand_left a b k D hk hab]
    exact Nat.le_add_right (a * D) ((b - a) * k)
  · have hba : b ≤ a := Nat.le_of_lt ((Nat.not_le).mp hab)
    rw [Nat.min_eq_right hba, weighted_expand_right a b k D hk hba]
    exact Nat.le_add_right (b * D) ((a - b) * (D - k))

theorem weighted_attain_left (a b D : Nat) (hab : a ≤ b) :
    a * (D - 0) + b * 0 = min a b * D := by
  rw [Nat.min_eq_left hab, Nat.sub_zero, Nat.mul_zero, Nat.add_zero]

theorem weighted_attain_right (a b D : Nat) (hba : b ≤ a) :
    a * (D - D) + b * D = min a b * D := by
  rw [Nat.min_eq_right hba, Nat.sub_self, Nat.mul_zero, Nat.zero_add]

theorem twice_min_le (a b : Nat) : 2 * min a b ≤ a + b := by
  by_cases hab : a ≤ b
  · rw [Nat.min_eq_left hab, Nat.two_mul]
    exact Nat.add_le_add_left hab a
  · have hba : b ≤ a := Nat.le_of_lt ((Nat.not_le).mp hab)
    rw [Nat.min_eq_right hba, Nat.two_mul]
    exact Nat.add_le_add_right hba b

theorem twice_min_eq (a b : Nat) : 2 * min a b = a + b ↔ a = b := by
  constructor
  · intro h
    by_cases hab : a ≤ b
    · rw [Nat.min_eq_left hab, Nat.two_mul] at h
      exact Nat.add_left_cancel h
    · have hba : b ≤ a := Nat.le_of_lt ((Nat.not_le).mp hab)
      rw [Nat.min_eq_right hba, Nat.two_mul, Nat.add_comm a b] at h
      exact (Nat.add_left_cancel h).symm
  · intro h
    rw [h, Nat.min_self, Nat.two_mul]

theorem twice_min_lt (a b : Nat) (hne : a ≠ b) : 2 * min a b < a + b := by
  exact Nat.lt_of_le_of_ne (twice_min_le a b) (fun h => hne ((twice_min_eq a b).mp h))

theorem prior_grid : 6 * 6 - 1 = 35 := by
  decide

theorem uniform_half_for_seven : (7 : Nat) * 1 = 7 ∧ 7 * 2 = 14 ∧ 2 * 7 = 14 := by
  decide

theorem identity_pad (d : Nat) : d + 0 = d :=
  Nat.add_zero d

theorem garbling_scores_zero : ((4 : Int) - 4 = 0) ∧ ((0 : Int) - 0 = 0) ∧ (4 : Nat) + 0 = 4 := by
  decide

theorem compose_gap (c d q r δ : Int) :
    c * (2 * q + δ) + d * ((3 + 3) - (2 * q + δ)) - (3 + 3) * r
      = 2 * (c * q + d * (3 - q) - 3 * r) + (c - d) * δ := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_add, Int.mul_neg, Int.two_mul]
  rw [Int.neg_mul d δ]
  ac_rfl

theorem compose_abs (c d q r δ : Int) :
    (c * (2 * q + δ) + d * ((3 + 3) - (2 * q + δ)) - (3 + 3) * r).natAbs
      ≤ ((c - d) * δ).natAbs + (2 * (c * q + d * (3 - q) - 3 * r)).natAbs := by
  rw [compose_gap, Nat.add_comm]
  exact Int.natAbs_add_le (2 * (c * q + d * (3 - q) - 3 * r)) ((c - d) * δ)

theorem natabs_mul_le (k : Int) (spread : Nat) (δ : Int) (h : k.natAbs ≤ spread) :
    (k * δ).natAbs ≤ spread * δ.natAbs := by
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul_right δ.natAbs h

theorem leg_spread : ∀ c : Fin 4, ∀ d : Fin 4, ((c.val : Int) - (d.val : Int)).natAbs ≤ 3 := by
  decide

theorem leg_budget :
    ((5 : Int) * 2 = 10) ∧ ((10 : Int) * 3 = 30) ∧
      (((10 : Int) - 6).natAbs + ((0 : Int) - 4).natAbs) / 2 = 4 ∧
      (((9 : Int) - 0).natAbs + ((6 : Int) - 15).natAbs) / 2 = 9 ∧
      (4 * 3 + 9 * 2 = 30) ∧ (3 < 4) ∧ (8 < 9) := by
  decide

theorem rectangular_image :
    ((2 : Int) * 1 = 2) ∧ ((2 : Int) * 2 = 4) ∧
      (2 * 1 + 4 * 0 = 2) ∧ (2 * 0 + 4 * 2 = 8) ∧ (2 * 1 + 4 * 0 = 2) := by
  decide

theorem slack_accepts :
    ((8 : Int) - 6 = 2) ∧ ((4 : Int) - 6 = -2) ∧ (2 ≤ 3) ∧ (2 ≤ 2) ∧ (3 + 2 ≤ 2 * 8) ∧
      ((8 : Int) - 0 = 8) ∧ ((4 : Int) - 12 = -8) ∧ (8 ≤ 8) ∧ (8 ≤ 8) ∧ (8 + 8 ≤ 2 * 8) := by
  decide

theorem slack_rejects : (7 : Int) < 8 ∧ (8 + 9 = 17) ∧ (16 < 17) := by
  decide

theorem large_slack :
    ((2 : Int) ^ 180) * ((2 : Int) ^ 180) = (2 : Int) ^ 360 ∧ ((2 : Int) ^ 180) * 0 = 0 := by
  decide

theorem garble_rows :
    ((1 : Nat) + 0 = 1) ∧ (0 + 3 = 3) ∧ (1 + 1 = 2) ∧ (1 + 1 = 2) ∧ (0 + 3 = 3) ∧ (1 + 0 = 1) := by
  decide

theorem binary_gap_three_twentieths :
    (max (6 * 2) (2 * 0) + max (6 * 0) (2 * 6) + max (6 * 8) (2 * 4) + max (6 * 0) (2 * 0) = 72) ∧
      (12 + 48 = 60) ∧ (72 - 60 = 12) ∧ ((6 + 2) * 10 = 80) ∧ (12 * 20 = 80 * 3) := by
  decide

theorem class_two_thirds : (3 - 1) * 3 = 3 * 2 := by
  decide

theorem pair_half : (2 - 1) * 2 = 2 * 1 := by
  decide

theorem support_one_third : (2 : Nat) * 3 = 6 ∧ 2 * 3 = 6 * 1 := by
  decide

theorem support_lower :
    ∀ x : Fin 4, ∀ y : Fin 4, ∀ z : Fin 4, x.val + y.val + z.val = 3 →
      2 * 3 ≤ 3 * max (2 * x.val) (max (2 * y.val) (2 * z.val)) := by
  decide

theorem point_fiber_half : (2 - 1) * 2 = 2 * 1 := by
  decide

theorem tableau_cells : (11 + 17 + 1 = 29) ∧ (12 : Nat) * 29 = 348 := by
  decide

end DeficiencyLp
