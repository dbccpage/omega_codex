import Init.Data.Rat
import WitnessedDifference.LggrIFiveTraceSource
import WitnessedDifference.EvaluatorGluingDefect

/-!
LGGR Volume I, B2 only. Source: LGGR 5a132051a6ca5f44eed0d3e72c964d524b04208f,
Section 2.2 and the B2 ledger row. The imported source leaf is byte-identical.
These adapters reuse its five count proofs; rational wrappers use denominator 5.
The repeated negative-defect row is retained. This is a supplied finite fixture,
not a population estimate, deployed evaluation or a claim about weighted paths.
See DER-364 for source custody, exact correspondence and independent Rust checks.
-/
namespace WitnessedDifference.LggrIFiveTrace
open EvaluatorGluingDefect

/-- Ordered manuscript rows; rows two and three are distinct occurrences. -/
def fixture : List EvalTriple :=
  [⟨true, true, true⟩, ⟨true, true, false⟩, ⟨true, true, false⟩,
   ⟨true, false, false⟩, ⟨false, true, false⟩]

theorem fixture_length : fixture.length = 5 := rfl

theorem local_count_source : (cnt loc fixture : Int) = PaperAE004.phoneLocalSum := rfl
theorem global_count_source : (cnt gpass fixture : Int) = PaperAE004.phoneGlobalSum := rfl
theorem delta_sum_source : sumDelta fixture = PaperAE004.phoneDeltaSum := rfl
theorem ngd_count_source : cnt ngd fixture = PaperAE004.phoneNegativeDefectCount := rfl

/-- B2: the original equality proof, transported to Omega's list counters. -/
theorem B2_phone_identity :
    (cnt gpass fixture : Int) - cnt loc fixture = sumDelta fixture := by
  rw [global_count_source, local_count_source, delta_sum_source]
  exact PaperAE004.phone_identity_global_minus_local

theorem B2b_phone_local_passes : (cnt loc fixture : Int) = 3 :=
  local_count_source.trans PaperAE004.phone_local_sum

theorem B2c_phone_global_passes : (cnt gpass fixture : Int) = 1 :=
  global_count_source.trans PaperAE004.phone_global_sum

theorem B2d_phone_delta_sum : sumDelta fixture = -2 :=
  delta_sum_source.trans PaperAE004.phone_delta_sum

theorem B2e_phone_ngd_count : cnt ngd fixture = 2 :=
  ngd_count_source.trans PaperAE004.phone_negative_defect_count

/-- A reduced rational with the fixture length as denominator, certified nonzero. -/
def rate (numerator : Int) (h : numerator.natAbs.Coprime fixture.length) : Rat :=
  { num := numerator, den := fixture.length, den_nz := by decide, reduced := h }

def localPassRate : Rat := rate (cnt loc fixture) (by decide)
def globalPassRate : Rat := rate (cnt gpass fixture) (by decide)
def meanDefect : Rat := rate (sumDelta fixture) (by decide)
def negativeDefectRate : Rat := rate (cnt ngd fixture) (by decide)

/-- Canonical reduced rational 3/5; its numerator is the reused local count. -/
theorem B2_local_pass_rate : localPassRate = ⟨3, 5, by decide, by decide⟩ :=
  Rat.ext B2b_phone_local_passes fixture_length

theorem B2_global_pass_rate : globalPassRate = ⟨1, 5, by decide, by decide⟩ :=
  Rat.ext B2c_phone_global_passes fixture_length

theorem B2_mean_defect : meanDefect = ⟨-2, 5, by decide, by decide⟩ :=
  Rat.ext B2d_phone_delta_sum fixture_length

theorem B2_negative_defect_rate : negativeDefectRate = ⟨2, 5, by decide, by decide⟩ :=
  Rat.ext (congrArg Int.ofNat B2e_phone_ngd_count) fixture_length

/-- All four canonical fractions, with the original count proofs as dependencies. -/
theorem B2_exact_rates :
    localPassRate = ⟨3, 5, by decide, by decide⟩ ∧
    globalPassRate = ⟨1, 5, by decide, by decide⟩ ∧
    meanDefect = ⟨-2, 5, by decide, by decide⟩ ∧
    negativeDefectRate = ⟨2, 5, by decide, by decide⟩ :=
  ⟨B2_local_pass_rate, B2_global_pass_rate, B2_mean_defect, B2_negative_defect_rate⟩

end WitnessedDifference.LggrIFiveTrace
