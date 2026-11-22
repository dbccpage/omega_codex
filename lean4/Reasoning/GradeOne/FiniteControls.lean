import Std
import WitnessedDifference.GroupoidCoordinates

namespace Reasoning.GradeOne.FiniteControls

/-- Surds are represented by the two coefficients of 1 and √D after clearing
the common positive denominator. The eigenvalues have numerators t ± √D. -/
def absEigenSigns (t disc : Int) : (Int × Int) × (Int × Int) :=
  (if t < 0 ∧ disc < t*t then (-t,-1) else (t,1),
   if t > 0 ∧ disc < t*t then (t,-1) else (-t,1))

-- OWE-4709
theorem trace_norm_branches (a d u v : Int) :
    let t := a+d
    let disc := (a-d)*(a-d)+4*(u*u+v*v)
    let r := absEigenSigns t disc
    (r.1.1+r.2.1,r.1.2+r.2.2) =
      if t*t ≤ disc then (0,2) else (2*(t.natAbs : Int),0) := by
  dsimp only
  generalize ht : a+d = t
  generalize hd : (a-d)*(a-d)+4*(u*u+v*v) = delta
  have posSq (x : Int) : 0 ≤ x*x := by
    cases x with
    | ofNat n => exact Int.natCast_nonneg _
    | negSucc n => exact Int.natCast_nonneg _
  have pos : 0 ≤ delta := by
    rw [← hd]
    exact Int.add_nonneg (posSq _) (Int.mul_nonneg (by decide) (Int.add_nonneg (posSq _) (posSq _)))
  by_cases big : t*t ≤ delta
  · simp [absEigenSigns,big,Int.not_lt.mpr big] <;> omega
  · have small := Int.lt_of_not_ge big
    by_cases negative : t < 0
    · have notpos : ¬ t > 0 := by omega
      simp [absEigenSigns, big, small, negative, notpos]
      omega
    · have nonzero : t ≠ 0 := by rintro rfl; simp at small; omega
      have p : 0 < t := by omega
      simp [absEigenSigns, big, small, negative,p]
      omega

def coeffs (t : Int × Int × Int) := (t.1,t.2.1,2*t.2.2)
def edges (a b c : Int) := (b-a,c-b,a-c)
def reconstruct (a : Int) (e : Int × Int × Int) := (a,a+e.1,a+e.1+e.2.1)

-- OWE-4714
theorem reconstruction_cost (a b c : Int) :
    reconstruct a (edges a b c) = (a,b,c) ∧
    edges 0 0 0 = edges 1 1 1 ∧ coeffs (0,0,0) ≠ coeffs (1,1,1) ∧
    (edges a b c).1+(edges a b c).2.1+(edges a b c).2.2 = 0 ∧
    5*5*5=125 ∧ 5*5*9=225 := by
  refine ⟨?_, by decide, by decide, ?_, rfl, rfl⟩
  · simp only [edges,reconstruct,Prod.mk.injEq]
    exact ⟨True.intro,by omega,by omega⟩
  · change (b-a)+(c-b)+(a-c)=0
    omega

-- OWE-4730
theorem rooted_coordinates :
    (type_of% @WitnessedDifference.GroupoidCoordinates.reconstruct_coordinate) ∧
    (type_of% @WitnessedDifference.GroupoidCoordinates.coordinate_reconstruct) :=
  ⟨@WitnessedDifference.GroupoidCoordinates.reconstruct_coordinate,
   @WitnessedDifference.GroupoidCoordinates.coordinate_reconstruct⟩

-- OWE-4730
theorem two_monoids :
    (∀ a b c : Bool, ((a && b) && c) = (a && (b && c))) ∧
    (∀ a b : Bool, (a && b) = (b && a)) ∧
    (∀ a : Bool, (true && a) = a ∧ (a && true) = a) ∧
    (¬∃ a : Bool, false && a = true) ∧
    (∀ a b c : Fin 3, ((a.val+b.val)%3+c.val)%3=(a.val+(b.val+c.val)%3)%3) ∧
    (∀ a : Fin 3, (a.val+0)%3=a.val ∧ (0+a.val)%3=a.val) ∧
    (∀ i : Fin 3, (i.val+(3-i.val))%3=0 ∧ ((3-i.val)+i.val)%3=0) := by decide

/-- Both left sides have length two, so their only proper overlap has one symbol. -/
def rules : List (List Char × List Char) := [(['a','b'],['c']),(['b','c'],['a'])]
def overlaps := rules.flatMap fun (l,r) => rules.filterMap fun (l',r') =>
  if l.getLast? = l'.head? then some (l ++ l'.drop 1, r ++ l'.drop 1, l.take 1 ++ r')
  else none

-- OWE-4830
theorem critical_overlap : overlaps = [(['a','b','c'],['c','c'],['a','a'])] := by decide

/-- The lift law prevents any two inputs from sharing their image. -/
-- OWE-4846
theorem lift_injective {A B : Type} (u : A → B) (r : B → Option A)
    (law : ∀ a, r (u a) = some a) {a b : A} (same : u a = u b) : a=b :=
  Option.some.inj ((law a).symm.trans ((congrArg r same).trans (law b)))

/-- Enumerate an ordered list of images without replacement, followed by one
recovery label per unused output. Label zero denotes refusal. -/
def freeWords (labels : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (List.range labels).flatMap fun i => (freeWords labels n).map (i :: ·)

def liftWords {B : Type} (labels : Nat) : Nat → List B → List (List B × List Nat)
  | 0, xs => (freeWords labels xs.length).map (fun w => ([],w))
  | a+1, xs => (List.finRange xs.length).flatMap fun i =>
      (liftWords labels a (xs.eraseIdx i.val)).map (fun (us,rs) => (xs[i]::us,rs))

def falling (b : Nat) : Nat → Nat
  | 0 => 1
  | a+1 => b*falling (b-1) a

-- OWE-4846
private theorem uniform_length {A B : Type} (xs : List A) (f : A → List B) (k : Nat)
    (h : ∀ x, (f x).length=k) : (xs.flatMap f).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,ih,h,Nat.succ_mul,Nat.add_comm]

-- OWE-4846
private theorem free_count (l n : Nat) : (freeWords l n).length = l^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold freeWords
    rw [uniform_length _ _ (l^n) (fun _ => (List.length_map _).trans ih),List.length_range,Nat.pow_succ,Nat.mul_comm]

-- OWE-4846
theorem lift_count {B : Type} (labels a : Nat) (xs : List B) :
    (liftWords labels a xs).length = falling xs.length a * labels^(xs.length-a) := by
  induction a generalizing xs with
  | zero => simp [liftWords,free_count,falling]
  | succ a ih =>
    unfold liftWords
    let k := falling (xs.length-1) a * labels^(xs.length-1-a)
    have row (i : Fin xs.length) :
        (((liftWords labels a (xs.eraseIdx i.val)).map
          (fun (us,rs) => (xs[i]::us,rs))).length)=k := by
      rw [List.length_map, ih,List.length_eraseIdx_of_lt i.isLt]
    rw [uniform_length _ _ k row,List.length_finRange]
    change xs.length * (falling (xs.length-1) a * labels^(xs.length-1-a)) =
      (xs.length * falling (xs.length-1) a) * labels^(xs.length-(a+1))
    rw [Nat.mul_assoc,show xs.length-1-a = xs.length-(a+1) by omega]

-- OWE-4846
theorem recovery_count (a b : Nat) :
    (liftWords (a+1) a (List.range b)).length = falling b a*(a+1)^(b-a) := by
  simpa only [List.length_range] using lift_count (a+1) a (List.range b)

end Reasoning.GradeOne.FiniteControls
