import Std

/- OWE-3095. Signed error and budgets use one rational scale. Any contiguous
   interval of the supplied chain is itself a Chain with the same calibration. -/
namespace CalibratedChain

def discrepancy (k first last duration : Rat) := k * (last - first) - duration

def Within (error budget : Rat) : Prop := -budget ≤ error ∧ error ≤ budget

inductive Chain (k : Rat) : Rat → Rat → Rat → Rat → Prop where
  | empty (r) : Chain k r r 0 0
  | snoc {a b d budget} (prefixChain : Chain k a b d budget)
      (c length allowance : Rat) (positive : 0 < length)
      (edge : Within (discrepancy k b c length) allowance) :
      Chain k a c (d + length) (budget + allowance)

theorem telescope (k a b c d e : Rat) :
    discrepancy k a c (d+e) = discrepancy k a b d + discrepancy k b c e := by
  unfold discrepancy
  grind

theorem interval_bound {k a b d budget : Rat} (p : Chain k a b d budget) :
    Within (discrepancy k a b d) budget := by
  induction p with
  | empty => unfold Within discrepancy; grind
  | @snoc middle dur paid _ last len allowance _ edge ih =>
    rw [telescope k a middle last dur len]
    unfold Within at edge ih ⊢
    grind

theorem concatenate {k a b c d e u v : Rat} (left : Chain k a b d u)
    (right : Chain k b c e v) : Chain k a c (d+e) (u+v) := by
  induction right with
  | empty => simpa only [Rat.add_zero] using left
  | snoc _ z length allowance pos edge ih =>
    simpa [Rat.add_assoc] using Chain.snoc ih z length allowance pos edge

theorem coarsen_block {k a b d u v : Rat} (p : Chain k a b d u)
    (positive : 0 < d) (budget : u ≤ v) : Chain k a b d v := by
  have h := interval_bound p
  have relaxed : Within (discrepancy k a b d) v := by
    unfold Within at h ⊢
    grind
  simpa only [Rat.zero_add] using Chain.snoc (.empty a) b d v positive relaxed

-- A partition retains both endpoint readings and the duration of every block.
-- Each fine block has its own possibly tighter budget. At a block boundary
-- the corresponding fine and coarse intervals share their discrepancy.
inductive Blocks (k : Rat) : Rat → Rat → Rat → Rat → Rat → Prop where
  | empty (r) : Blocks k r r 0 0 0
  | snoc {a b c d e u v f g}
      (prior : Blocks k a b d u v) (block : Chain k b c e f)
      (positive : 0 < e) (budget : f ≤ g) :
      Blocks k a c (d+e) (u+f) (v+g)

theorem block_intervals {k a b d fine coarse : Rat} (p : Blocks k a b d fine coarse) :
    Chain k a b d fine ∧ Chain k a b d coarse ∧ fine ≤ coarse := by
  induction p with
  | empty => exact ⟨.empty _, .empty _, Rat.le_refl⟩
  | snoc _ block pos budget ih =>
    obtain ⟨left, right, le⟩ := ih
    exact ⟨concatenate left block, concatenate right (coarsen_block block pos budget), by grind⟩

theorem common_discrepancy {k a b d fine coarse : Rat} (p : Blocks k a b d fine coarse) :
    Within (discrepancy k a b d) fine ∧ Within (discrepancy k a b d) coarse := by
  obtain ⟨f, c, _⟩ := block_intervals p
  exact ⟨interval_bound f, interval_bound c⟩

end CalibratedChain

#print axioms CalibratedChain.telescope
#print axioms CalibratedChain.interval_bound
#print axioms CalibratedChain.concatenate
#print axioms CalibratedChain.coarsen_block
#print axioms CalibratedChain.block_intervals
#print axioms CalibratedChain.common_discrepancy
