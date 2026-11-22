import WitnessedDifference.ActivationScore
import Init.Data.Float.Model.Float

/-! Executable comparison against Lean core software binary64 arithmetic.
No native Float arithmetic or original Python execution is used here.
This compares a declared corpus, not all binary64 inputs or a real derivative. -/

namespace F2HelperOracle

def require (ok : Bool) (label : String) : IO Unit :=
  if ok then pure () else throw (IO.userError ("f2-helper: " ++ label))

def named : Array (Array UInt64) := #[
  #[4596373779694328218,4602678819172646912,4602678819172646912,4605380978949069210,4547007122018943789], -- source_match
  #[4596373779694328218,4602678819172646912,4621819117588971520,4605380978949069210,4547007122018943789], -- source_nonmatch
  #[0,4547007122018943788,0,0,4547007122018943789], -- positive_below
  #[0,4547007122018943789,0,0,4547007122018943789], -- positive_at
  #[0,4547007122018943790,0,0,4547007122018943789], -- positive_above
  #[0,13770379158873719596,0,0,4547007122018943789], -- negative_below
  #[0,13770379158873719597,0,0,4547007122018943789], -- negative_at
  #[0,13770379158873719598,0,0,4547007122018943789], -- negative_above
  #[0,0,0,0,0], -- zero_tolerance
  #[0,0,0,0,13770379158873719597], -- negative_tolerance
  #[0,4607182418800017408,0,0,9218868437227405312], -- finite_infinite_tolerance
  #[0,0,0,0,9223372036854775808], -- negative_zero_tolerance
  #[13830554455654793216,9218868437227405311,9218868437227405311,4611686018427387904,4547007122018943789], -- overflow_cancellation
  #[4485585228861014016,4607182418833571840,4607182418800017408,4607182418800017408,4359484439294640128] -- separate_rounding
]

def probes : Array UInt64 := #[9223372036854775808,0,1,9223372036854775809,4503599627370495,4503599627370496,9218868437227405311,18442240474082181119,9218868437227405312,18442240474082181120,9221120237041090560,18444492273895866368,9218868437227405313,13830554455654793216,4607182418800017408,4547007122018943789,13770379158873719597,4596373779694328218]
def grid : Array UInt64 := #[13830554455654793216,0,4602678819172646912,4607182418800017408,4611686018427387904]
def tolerance : UInt64 := 4547007122018943789

def cases : Array (Array UInt64) := Id.run do
  let mut out := named
  for slot in [:5] do
    for p in probes do
      out := out.push (named[0]!.set! slot p)
  for d in grid do
    for cp in grid do
      for dp in grid do
        for c in grid do
          out := out.push #[d,cp,dp,c,tolerance]
  return out

def decision (xs : Array UInt64) : Bool :=
  let d := Float.Model.ofBits xs[0]!
  let cp := Float.Model.ofBits xs[1]!
  let dp := Float.Model.ofBits xs[2]!
  let c := Float.Model.ofBits xs[3]!
  let t := Float.Model.ofBits xs[4]!
  let lhs := cp * (Float.Model.ofNat 1 - d)
  let rhs := c * dp
  (lhs-rhs).abs.lt t

open WitnessedDifference FiniteHermitianization ConstructiveRationalHost
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

def exactFixture : IO Unit := do
  let c : Q := 4/5
  let d : Q := 1/5
  require (ActivationScore.score (fun _ => c) (fun _ => d) 0 == (16:Q)/25) "rational source score"
  require (ActivationScore.slope (fun _ => c) (fun _ => d) 0 (1/2) (1/2) == (0:Q)) "rational source balance"
  require (ActivationScore.slope (fun _ => c) (fun _ => d) 0 (1/2) 10 == (-38:Q)/5) "rational source nonmatch"

def main (args : List String) : IO Unit := do
  let p ← match args with
    | [p] => pure p
    | _ => throw (IO.userError "f2-helper: expected table path")
  let text ← IO.FS.readFile p
  let rows := (text.splitOn "\n").toArray
  require (cases.size == 729 && rows.size == 730 && rows[729]! == "") "coverage/final newline"
  exactFixture
  for i in [:cases.size] do
    let xs := cases[i]!
    let expected := "F2H " ++ toString i ++ " " ++ String.intercalate " " (xs.toList.map toString) ++
      (if decision xs then " 1" else " 0")
    require (rows[i]! == expected) "identity/order/input bits/decision"
  IO.println "F2 HELPER VERIFIED: 729 software binary64 decisions; 3 exact rational source values"

end F2HelperOracle

def main := F2HelperOracle.main
