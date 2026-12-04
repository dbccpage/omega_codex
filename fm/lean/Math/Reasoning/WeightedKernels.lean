import WitnessedDifference.EvaluatorGluingDefect
import WitnessedDifference.LggrIKernelComposition

namespace Reasoning.WeightedKernels

open WitnessedDifference.EvaluatorGluingDefect in
theorem recover_H2c (samples : List EvalTriple) (green : ∀ t ∈ samples, loc t = true) :
    cnt lrgr samples = 0 ∧ cnt pgd samples = 0 ∧
    cnt ngd samples = egd samples ∧ egd samples = samples.length - cnt gpass samples := by
  have countPass (xs : List EvalTriple) : cnt gpass xs ≤ xs.length := by
    induction xs with
    | nil => decide
    | cons t ts h =>
      cases t with
      | mk a b c => cases c <;> simp [cnt, gpass, b2n] <;> omega
  induction samples with
  | nil => decide
  | cons t ts ih =>
    have localPass := green t List.mem_cons_self
    have ⟨hr, hp, hn, he⟩ := ih (fun s hs => green s (List.mem_cons_of_mem t hs))
    have bound := countPass ts
    rcases t with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> (try cases localPass)
    all_goals simp only [egd] at *
    all_goals simp [cnt, lrgr, pgd, ngd, gpass, nz, loc, delta, dl, b2i, b2n, hr, hp, hn]
    all_goals omega

/-- A boundary and the two finite segment lists incident to it. -/
structure BoundaryRow (B L R : Type) where
  boundary : B
  lefts : List L
  rights : List R

def pairs {B L R : Type} (row : BoundaryRow B L R) : List (B × L × R) :=
  row.rights.flatMap (fun r => row.lefts.map (fun l => (row.boundary, l, r)))

open WitnessedDifference.PathSum

theorem recover_P5_source {B L R : Type} (rows : List (BoundaryRow B L R))
    (el ql al : L → Int) (er qr ar : R → Int)
    (eg qg ag : B × L × R → Int)
    (eval : ∀ p ∈ rows.flatMap pairs, eg p = er p.2.2 * el p.2.1)
    (proposal : ∀ p ∈ rows.flatMap pairs, qg p = qr p.2.2 * ql p.2.1)
    (action : ∀ p ∈ rows.flatMap pairs, ag p = ar p.2.2 * al p.2.1) :
    sum intAmps (rows.flatMap pairs) (fun p => eg p * (qg p * ag p)) =
      sum intAmps rows (fun row =>
        sum intAmps row.rights (fun r => er r * (qr r * ar r)) *
        sum intAmps row.lefts (fun l => el l * (ql l * al l))) := by
  let left := fun l => el l * (ql l * al l)
  let right := fun r => er r * (qr r * ar r)
  have memberSum (xs : List (B × L × R)) (mem : ∀ p ∈ xs, p ∈ rows.flatMap pairs) :
      sum intAmps xs (fun p => eg p * (qg p * ag p)) =
      sum intAmps xs (fun p => right p.2.2 * left p.2.1) := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      have h := mem p List.mem_cons_self
      simp only [sum, ih (fun v hv => mem v (List.mem_cons_of_mem p hv))]
      apply congrArg (fun z : Int => z + sum intAmps ps (fun v => right v.2.2 * left v.2.1))
      rw [eval p h, proposal p h, action p h]
      simp only [left, right, Int.mul_left_comm, Int.mul_comm]
  rw [memberSum _ (fun _ h => h), sum_flatMap]
  apply sum_congr
  intro row
  unfold pairs
  rw [sum_flatMap]
  change _ = (intAmps.mul (sum intAmps row.rights right) (sum intAmps row.lefts left))
  rw [sum_mul]
  apply sum_congr
  intro r
  rw [sum_map, mul_sum]
  rfl

open WitnessedDifference.LggrIKernelComposition
variable {State Boundary : Type} {toState : Boundary → State} {a c : State} {Path : State → State → Type}

theorem recover_P5_independent_corpus [DecidableEq (Path a c)]
    (g1 : G1_BoundarySliceDecomposition State Boundary toState a c Path)
    (global : Corpus (Path a c)) (bs : Corpus Boundary)
    (rights : (b : Boundary) → Corpus (Path (toState b) c))
    (lefts : (b : Boundary) → Corpus (Path a (toState b)))
    (qg ag : Path a c → Int)
    (qr ar : (b : Boundary) → Path (toState b) c → Int)
    (ql al : (b : Boundary) → Path a (toState b) → Int)
    (eg : Path a c → Bool)
    (er : (b : Boundary) → Path (toState b) c → Bool)
    (el : (b : Boundary) → Path a (toState b) → Bool)
    (g2 : ∀ b r l, ag (g1.concat (b := b) r l) = ar b r * al b l)
    (g3 : ∀ b r l, eg (g1.concat (b := b) r l) = (er b r && el b l))
    (g4 : ∀ b r l, qg (g1.concat (b := b) r l) = qr b r * ql b l) :
    sum intAmps global.items (fun p => evaluated intAmps (eg p) (qg p * ag p)) =
      sum intAmps bs.items (fun b =>
        (sum intAmps (rights b).items (fun r => evaluated intAmps (er b r) (qr b r * ar b r))) *
        (sum intAmps (lefts b).items (fun l => evaluated intAmps (el b l) (ql b l * al b l)))) := by
  apply C1_evaluated_kernel_composition intAmps g1 global bs rights lefts
    (fun p => qg p * ag p) (fun b r => qr b r * ar b r) (fun b l => ql b l * al b l) eg er el
  · intro b r l
    change qg (g1.concat r l) * ag (g1.concat r l) = (qr b r * ar b r) * (ql b l * al b l)
    rw [g2,g4]
    simp only [Int.mul_left_comm,Int.mul_comm]
  · exact g3

end Reasoning.WeightedKernels
