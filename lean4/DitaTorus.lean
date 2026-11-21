import DitaTorus.Cover
import DitaTorus.Seeds

/-! Full six-seed Diţă exclusion. Scalars may be any linearly ordered commutative
ring with decidable equality and the specified positive roots, in particular the
real scalars of an ordinary complex vector. Coordinates are pairs of scalars.
All twelve matrix columns and all six vector coordinates participate in the proof. -/
namespace DitaTorus
open Std Lean.Grind
attribute [local instance] Ring.intCast
set_option linter.unusedSectionVars false
variable {F : Type} [CommRing F] [LE F] [LT F] [IsLinearOrder F] [LawfulOrderLT F]
  [OrderedRing F] [DecidableEq F]

/-- Unbiasedness to the standard basis, where 6 r² = 1. -/
def Flat (r : F) (v : Nat → Pair F) : Prop := ∀ k, k < 6 → (v k).normSq = r*r

/-- The closed band |p − 1/6| ≤ 1/40000, with denominators cleared. -/
def OverlapBand (p : F) : Prop := (Span.mk 39994 40006).Has (((240000:Int):F)*p)

theorem gauge_cover_gap {r : F} {c : Nat → Nat → Pair F} {v : Nat → Pair F}
    (hr : ((6:Int):F)*(r*r)=1) (flat : Flat r v)
    (hc : CoefficientBoxes (fun j k => (c j k).scale (((6000:Int):F)*r))) :
    ∃ j, j < 12 ∧ ¬ OverlapBand (dot (c j) v).normSq := by
  let g := (v 0).conj.scale ((6000:Int):F)
  let u k := g.times (v k)
  have gnorm : g.normSq = ((6000000:Int):F) := by
    unfold g; rw [Pair.norm_scale,Pair.norm_conj,flat 0 (by decide),← Ring.intCast_mul]
    exact cancel_six r hr 6000000
  have u0 : u 0 = fixedPoint := by
    unfold u g
    rw [Pair.scale_times,Pair.conj_self,flat 0 (by decide)]
    simp only [Pair.scale,Semiring.mul_zero,fixedPoint,Ring.intCast_zero]
    rw [show ((6000:Int):F)*(r*r) = ((1000:Int):F) from cancel_six r hr 1000]
  have unit (k : Nat) (hk : k < 6) : (u k).normSq=((1000000:Int):F) := by
    unfold u; rw [Pair.norm_times,gnorm,flat k hk]; exact cancel_six r hr 1000000
  have units : UnitPhases (tailFive u) := by intro s; cases s <;> exact unit _ (by decide)
  have reg : Region ⟨Certificate.arc1,Certificate.arc1,Certificate.arc1,Certificate.arc1,Certificate.arc1⟩
      (tailFive u) := by
    intro s
    cases s <;> exact ⟨Certificate.circle_tree_checked,circle_has (unit _ (by decide))⟩
  obtain ⟨j,hj,miss⟩ := certified_sound Certificate.root_covered hc units reg
  refine ⟨j,hj,fun near => miss ?_⟩
  let sc k := (c j k).scale (((6000:Int):F)*r)
  have same : total sc (tailFive u) = dot sc u := by simp only [total,tailFive,dot,u0]
  change (Span.mk gapLow gapHigh).Has (total sc (tailFive u)).normSq
  rw [same]
  unfold sc u
  rw [scaled_dot,Pair.norm_scale,Pair.norm_times,gnorm,gain_square r hr 6000 6000000 (by decide),
    ← Semiring.mul_assoc, ← Ring.intCast_mul]
  let a : F := (dot (c j) v).normSq
  have h : (Span.mk 39994 40006).Has (((240000:Int):F)*a) := near
  have p := pos_cast (F:=F) 150000000 (by decide)
  have hl := mulMono h.1 p
  have hh := mulMono h.2 p
  have factor : (((240000:Int):F)*a)*((150000000:Int):F) = ((36000000000000:Int):F)*a := by
    rw [Semiring.mul_assoc,CommSemiring.mul_comm a,← Semiring.mul_assoc,← Ring.intCast_mul]
    rfl
  rw [factor,← Ring.intCast_mul] at hl hh
  exact ⟨hl,hh⟩

/-- A quantitative exclusion for every vector flat in the standard basis and
    every entrywise Cartesian perturbation in the closed 1/1000 neighborhood.
    The returned index is a column of the original input matrices. -/
theorem six_seed_neighborhood_gap (s : Seed) (r w : F) (b : Nat → Nat → Pair F)
    (hr0 : 0 ≤ r) (hr : ((6:Int):F)*(r*r)=1)
    (hw0 : 0 ≤ w) (hw : w*w=((750000:Int):F)) (hn : Neighborhood s r w b)
    (v : Nat → Pair F) (flat : Flat r v) :
    ∃ j, j < 12 ∧ ¬ OverlapBand (dot (fun k => (b j k).conj) v).normSq := by
  let m := s.mirror
  have flat' : Flat r (fun k => orient m (v k)) := by
    intro k hk; rw [orient_norm]; exact flat k hk
  obtain ⟨j,hj,excluded⟩ := gauge_cover_gap hr flat' (scaled_columns hr0 hr hw0 hw hn)
  refine ⟨s.sourceCol j,(seed_tables s ⟨j,hj⟩).1,?_⟩
  have orientCoeff (flag : Bool) (z : Pair F) : orient (!flag) z = orient flag z.conj := by
    cases flag <;> cases z <;> simp [orient,Pair.conj,AddCommGroup.neg_neg]
  have e : dot (orientedColumn s b j) (fun k => orient m (v k)) =
      orient m (dot (fun k => (b (s.sourceCol j) k).conj) v) := by
    have cols : orientedColumn s b j = fun k => orient m (b (s.sourceCol j) k).conj :=
      funext fun k => orientCoeff s.mirror (b (s.sourceCol j) k)
    rw [cols,orient_dot]
  rw [e,orient_norm] at excluded
  exact excluded

/-- No vector is unbiased to the standard basis and to all twelve other columns. -/
theorem six_seed_no_common_vector (s : Seed) (r w : F) (b : Nat → Nat → Pair F)
    (hr0 : 0 ≤ r) (hr : ((6:Int):F)*(r*r)=1)
    (hw0 : 0 ≤ w) (hw : w*w=((750000:Int):F)) (hn : Neighborhood s r w b) :
    ¬ ∃ v, Flat r v ∧ ∀ j, j < 12 → (dot (fun k => (b j k).conj) v).normSq = r*r := by
  rintro ⟨v,hv,hall⟩
  obtain ⟨j,hj,miss⟩ := six_seed_neighborhood_gap s r w b hr0 hr hw0 hw hn v hv
  apply miss
  unfold OverlapBand
  rw [hall j hj,show ((240000:Int):F)*(r*r)=((40000:Int):F) from cancel_six r hr 40000]
  exact ⟨castLe (by decide),castLe (by decide)⟩

/-- The unperturbed center of each seed is included by taking zero entry error. -/
theorem six_seed_centers (s : Seed) (r w d : F)
    (hr0 : 0 ≤ r) (hr : ((6:Int):F)*(r*r)=1)
    (hw0 : 0 ≤ w) (hw : w*w=((750000:Int):F)) (hd : ((1000:Int):F)*d=1) :
    let b := fun j k => ((rootValue w (s.columnPhase j k)).scale r).scale d
    ¬ ∃ v, Flat r v ∧ ∀ j, j < 12 → (dot (fun k => (b j k).conj) v).normSq = r*r := by
  dsimp only
  apply six_seed_no_common_vector s r w _ hr0 hr hw0 hw
  intro j _ k _
  refine ⟨⟨((0:Int):F),((0:Int):F)⟩,⟨⟨castLe (by decide),castLe (by decide)⟩,
    ⟨castLe (by decide),castLe (by decide)⟩⟩,?_⟩
  simp only [Pair.scale,Pair.plus,Ring.intCast_zero,AddCommMonoid.add_zero]
  rw [← Semiring.mul_assoc,hd,Semiring.one_mul,← Semiring.mul_assoc,hd,Semiring.one_mul]

/-- The extreme point (1000, 0) blocks a proposed trim to x ≤ 999. -/
theorem rejects_missing_circle_boundary :
    trimOK circle {circle with re := ⟨-1000,999⟩} = false := by decide +kernel

/-- A column witness succeeds on an actual leaf. Substitution of another
    column fails on precisely the same box. -/
theorem checks_leaf_column :
    let v : Five Arc := ⟨Certificate.arc16,Certificate.arc16,Certificate.arc16,Certificate.arc16,Certificate.arc8⟩
    check (.hit 7) v = true ∧ check (.hit 11) v = false := by decide +kernel

end DitaTorus
