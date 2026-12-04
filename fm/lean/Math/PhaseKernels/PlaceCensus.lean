import PhaseKernels.PlaceCostP5

namespace PhaseKernels.PlaceCensus

/-- Encoded five-entry row: the first entry is zero and the other four are
base-five digits. This is also the normalised onsite-profile encoding. -/
def digits (n : Nat) : Array Nat := #[0,n%5,n/5%5,n/25%5,n/125%5]
def five := [0,1,2,3,4]
def rows := ((List.range 625).map digits).filter fun r =>
  (five.map fun i => r[i]!).eraseDups.length == 5

def flatDiff (a b : Array Nat) : Bool :=
  (five.map fun i => (a[i]!+5-b[i]!)%5).eraseDups.length == 5

/-- Every row must have flat difference from every preceding row. -/
def extend (allowed : List (Array Nat)) (previous : List (Array Nat)) :
    Nat → List (Array (Array Nat))
  | 0 => [previous.reverse.toArray]
  | n+1 => (allowed.filter (fun r => previous.all (flatDiff r))).flatMap
      fun r => extend allowed (r::previous) n

def tables := extend rows [#[0,0,0,0,0]] 4

/-- Packed histogram with five base-eight digits. All counts are at most five. -/
def units := #[1,8,64,512,4096]
def hist (a b c d : Nat) := 1+units[a%5]!+units[b%5]!+units[c%5]!+units[d%5]!
def rotate (h : Nat) := h/8 + (h%8)*4096
def orbit (h : Nat) := [h,rotate h,rotate (rotate h),rotate (rotate (rotate h)),
  rotate (rotate (rotate (rotate h)))]

/-- After removing the phase at k=0 and the constant column term, the four
remaining exponents differ by A[x,k]+A[k,y]+s[k]. Precompute the 25 offsets. -/
def offsets (a : Array (Array Nat)) := five.flatMap fun x =>
  five.map fun y => (a[x]![1]!+a[1]![y]!,a[x]![2]!+a[2]![y]!,
                     a[x]![3]!+a[3]![y]!,a[x]![4]!+a[4]![y]!)

def accepted (os : List (Nat × Nat × Nat × Nat)) (s : Array Nat) : Bool :=
  let h := hist s[1]! s[2]! s[3]! s[4]!
  let hs := orbit h
  h != 4681 && os.all fun (a,b,c,d) => hs.contains (hist (a+s[1]!) (b+s[2]!) (c+s[3]!) (d+s[4]!))

def profiles := (List.range 625).map digits

def census :=
  tables.map fun a => let os := offsets a; (profiles.filter (accepted os)).length

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem dephased_mass_count : tables.length = 144 := by decide +kernel

theorem profile_count : tables.length * profiles.length = 90000 := by
  rw [dephased_mass_count]; decide +kernel

private theorem match_cons {x y : Nat} {xs ys : List Nat}
    (head : x=y) (tail : xs=ys) : x::xs=y::ys := by rw [head,tail]

def counts : List Nat := [
  20,0,0,0,0,0,0,0,0,20,0,0,0,0,20,0,0,0,0,20,0,0,0,0,
  0,0,0,0,0,20,0,0,0,0,20,0,0,0,0,0,0,20,0,20,0,0,0,0,
  0,0,0,20,0,0,0,0,20,0,0,0,0,0,0,0,20,0,20,0,0,0,0,0,
  0,0,0,0,0,20,0,20,0,0,0,0,0,0,0,20,0,0,0,0,20,0,0,0,
  0,0,0,0,20,0,20,0,0,0,0,0,0,20,0,0,0,0,20,0,0,0,0,0,
  0,0,0,0,20,0,0,0,0,20,0,0,0,0,20,0,0,0,0,0,0,0,0,20]

/-- Each of the 144 closed profiles is checked by kernel reduction separately. -/
theorem census_eq : census = counts := by
  unfold counts census
  iterate 144
    apply match_cons
    · decide +kernel
  rfl

theorem accepted_count : census.sum = 480 := by rw [census_eq]; decide +kernel

theorem supporting_tables : (census.filter (fun n => 0 < n)).length = 24 := by
  rw [census_eq]; decide +kernel

end PhaseKernels.PlaceCensus
