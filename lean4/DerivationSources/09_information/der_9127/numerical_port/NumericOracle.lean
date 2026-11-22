import WitnessedDifference.SingleCrossing
import Init.Data.Float.Model.Float

/- This is executable software binary64 arithmetic, not a new calculus theorem.
For positive grid inputs, the default half powers are independently evaluated
as sqrt(x) and x*sqrt(x), so comparison permits the declared rounding bound.
No native Float arithmetic or external NumPy calls occur in this oracle. -/
namespace F3Numeric
abbrev F := Float.Model
def z : F := Float.Model.ofNat 0
def o : F := Float.Model.ofNat 1
def half : F := Float.Model.ofBits 4602678819172646912
def kappa : F := Float.Model.ofBits 4605380978949069210
def eps32 : F := Float.Model.ofBits 4395513236313604096 -- 2^-47 = 32 epsilon

def grid (i : Nat) : F := if i=1000 then o else Float.Model.ofNat i * (o / Float.Model.ofNat 1000)
def clip (x : F) : F := if x.lt z then z else if o.lt x then o else x

def curve (m : Nat) (x : F) : Array F :=
  let c := if m=0 then half+(o-half)*x.sqrt else if m=3 then x else o
  let d := clip (if m=0 then kappa*(x*x.sqrt) else if m=3 then x else kappa)
  #[c,d,c*(o-d)]

def close (a b : F) : Bool :=
  a.beq b || ((a-b).abs.le (eps32 * (if o.lt a.abs then a.abs else o)))

def require (b : Bool) (label : String) : IO Unit :=
  if b then pure () else throw (IO.userError ("f3-numeric: "++label))

def parse (s : String) : IO UInt64 := do
  let some n := s.toNat? | throw (IO.userError "f3-numeric: invalid integer")
  require (n < 18446744073709551616 && toString n == s) "canonical UInt64"
  pure n.toUInt64

def main (args : List String) : IO Unit := do
  let p ← match args with
    | [p] => pure p
    | _ => throw (IO.userError "f3-numeric: expected table path")
  let rows := ((← IO.FS.readFile p).splitOn "\n").toArray
  require (rows.size == 3004 && rows[3003]! == "") "coverage/final newline"
  for j in [:3] do
    let m := #[0,3,13][j]!
    for i in [:1001] do
      let fields := (rows[j*1001+i]!.splitOn " ").toArray
      require (fields.size == 7) "field count"
      require (fields[0]! == "N" && fields[1]! == toString m && fields[2]! == toString i) "identity/order"
      let a ← parse fields[3]!
      require (a == (grid i).toBits) "grid bits"
      let expected := curve m (grid i)
      for k in [:3] do
        let b ← parse fields[4+k]!
        require (close expected[k]! (Float.Model.ofBits b)) "software arithmetic"
  IO.println "F3 NUMERIC VERIFIED: 3003 grid rows; independent software binary64/sqrt; bounded rounding comparison"
end F3Numeric

-- Reuse existing analytic proofs unchanged; these are not consequences of the grid.
#print axioms WitnessedDifference.SingleCrossing.SourceInteger.sign_positive_before_single_crossing
#print axioms WitnessedDifference.SingleCrossing.SourceInteger.sign_negative_after_single_crossing
#print axioms WitnessedDifference.SingleCrossing.SourceInteger.always_positive_derivative_has_no_negative_side

def main := F3Numeric.main
