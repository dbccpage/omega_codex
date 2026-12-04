/- An ordered additive clock scale. The finite-chain proofs use exactly the
   operations and laws listed here. In particular the left multiplier need
   only distribute over addition, fix zero, and be shared by every edge. -/
namespace ClockCore

universe u
variable {R : Type u} [Zero R] [Add R] [Sub R] [Neg R] [Mul R] [LE R]

class Scale (R : Type u) [Zero R] [Add R] [Sub R] [Neg R] [Mul R] [LE R] where
  add_assoc (a b c : R) : (a+b)+c = a+(b+c)
  add_comm (a b : R) : a+b = b+a
  add_zero (a : R) : a+0 = a
  neg_add_cancel (a : R) : -a+a = 0
  sub_eq_add_neg (a b : R) : a-b = a + -b
  neg_add (a b : R) : -(a+b) = -a + -b
  neg_zero : -(0 : R) = 0
  mul_add (k a b : R) : k*(a+b) = k*a + k*b
  mul_zero (k : R) : k*0 = 0
  le_refl (a : R) : a ≤ a
  le_trans {a b c : R} : a ≤ b → b ≤ c → a ≤ c
  neg_le_neg {a b : R} : a ≤ b → -b ≤ -a
  add_le_add {a b c d : R} : a ≤ b → c ≤ d → a+c ≤ b+d

variable [Scale R]

private theorem zero_add (a : R) : 0 + a = a :=
  (Scale.add_comm _ _).trans (Scale.add_zero _)

private theorem sub_self (a : R) : a - a = 0 :=
  (Scale.sub_eq_add_neg _ _).trans ((Scale.add_comm _ _).trans (Scale.neg_add_cancel _))

private theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← Scale.add_assoc, Scale.add_comm a b, Scale.add_assoc]

def discrepancy (k first last duration : R) := k * (last - first) - duration

def Within (error budget : R) : Prop := -budget ≤ error ∧ error ≤ budget

private theorem split_readings (a b c : R) : (b - a) + (c - b) = c - a := by
  calc
    (b-a) + (c-b) = (c + -b) + (b + -a) := by
      rw [Scale.sub_eq_add_neg, Scale.sub_eq_add_neg, Scale.add_comm (b + -a)]
    _ = c + ((-b + b) + -a) := by rw [Scale.add_assoc c, Scale.add_assoc (-b)]
    _ = c - a := by rw [Scale.neg_add_cancel, zero_add, Scale.sub_eq_add_neg]

private theorem interchange (x y z w : R) : (x+y)+(z+w) = (x+z)+(y+w) :=
  (Scale.add_assoc x y (z+w)).trans
    ((congrArg (x + ·) (add_left_comm y z w)).trans (Scale.add_assoc x z (y+w)).symm)

theorem telescope (k a b c d e : R) :
    discrepancy k a c (d + e) = discrepancy k a b d + discrepancy k b c e := by
  unfold discrepancy
  calc
    k*(c-a)-(d+e) = (k*(b-a) + k*(c-b)) + (-d + -e) := by
      rw [← Scale.mul_add, split_readings, ← Scale.neg_add, Scale.sub_eq_add_neg (k*(c-a))]
    _ = (k*(b-a) - d) + (k*(c-b) - e) := by
      rw [interchange, Scale.sub_eq_add_neg (k*(b-a)), Scale.sub_eq_add_neg (k*(c-b))]

theorem within_add {x y u v : R} (hx : Within x u) (hy : Within y v) :
    Within (x + y) (u + v) := by
  exact ⟨(Scale.neg_add u v) ▸ Scale.add_le_add hx.1 hy.1, Scale.add_le_add hx.2 hy.2⟩

variable [LT R]

inductive Chain (k : R) : R → R → R → R → Prop where
  | empty (r) : Chain k r r 0 0
  | snoc {a b d budget} (prefixChain : Chain k a b d budget)
      (c length allowance : R) (positive : 0 < length)
      (edge : Within (discrepancy k b c length) allowance) :
      Chain k a c (d + length) (budget + allowance)

inductive Blocks (k : R) : R → R → R → R → R → Prop where
  | empty (r) : Blocks k r r 0 0 0
  | snoc {a b c d e u v f g}
      (prior : Blocks k a b d u v) (block : Chain k b c e f)
      (positive : 0 < e) (budget : f ≤ g) :
      Blocks k a c (d+e) (u+f) (v+g)

theorem interval_bound {k a b d budget : R} (p : Chain k a b d budget) :
    Within (discrepancy k a b d) budget := by
  induction p with
  | empty =>
    unfold Within discrepancy
    rw [sub_self, Scale.mul_zero, sub_self, Scale.neg_zero]
    exact ⟨Scale.le_refl _, Scale.le_refl _⟩
  | @snoc middle dur paid _ last len allowance _ edge ih =>
    rw [telescope k a middle last dur len]
    exact within_add ih edge

theorem concatenate {k a b c d e u v : R} (left : Chain k a b d u)
    (right : Chain k b c e v) : Chain k a c (d + e) (u + v) := by
  induction right with
  | empty => simpa only [Scale.add_zero] using left
  | snoc _ z length allowance pos edge ih =>
    simpa only [Scale.add_assoc] using Chain.snoc ih z length allowance pos edge

omit [LT R] in
theorem within_relax {x u v : R} (h : Within x u) (budget : u ≤ v) : Within x v :=
  ⟨Scale.le_trans (Scale.neg_le_neg budget) h.1, Scale.le_trans h.2 budget⟩

theorem coarsen_block {k a b d u v : R} (p : Chain k a b d u)
    (positive : 0 < d) (budget : u ≤ v) : Chain k a b d v := by
  simpa only [zero_add] using
    Chain.snoc (.empty a) b d v positive (within_relax (interval_bound p) budget)

theorem block_intervals {k a b d fine coarse : R} (p : Blocks k a b d fine coarse) :
    Chain k a b d fine ∧ Chain k a b d coarse ∧ fine ≤ coarse := by
  induction p with
  | empty => exact ⟨.empty _, .empty _, Scale.le_refl _⟩
  | snoc _ block pos budget ih =>
    obtain ⟨left, right, le⟩ := ih
    exact ⟨concatenate left block, concatenate right (coarsen_block block pos budget),
      Scale.add_le_add le budget⟩

theorem common_discrepancy {k a b d fine coarse : R} (p : Blocks k a b d fine coarse) :
    Within (discrepancy k a b d) fine ∧ Within (discrepancy k a b d) coarse := by
  obtain ⟨f, c, _⟩ := block_intervals p
  exact ⟨interval_bound f, interval_bound c⟩

end ClockCore

#print axioms ClockCore.telescope
#print axioms ClockCore.interval_bound
#print axioms ClockCore.concatenate
#print axioms ClockCore.coarsen_block
#print axioms ClockCore.block_intervals
#print axioms ClockCore.common_discrepancy
