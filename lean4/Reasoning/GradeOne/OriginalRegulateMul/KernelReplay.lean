import Reasoning.GradeOne.NativeKernelReplay
import Reasoning.GradeOne.OriginalRegulateMul.Audit

open Lean

run_cmd
  GradeOneKernel.recheck (← getEnv)
    [`Rat.mul, `ratioAdmits, `passesGuards,
     `Reasoning.GradeOne.OriginalRegulateMul.mulFieldsProp, `Reasoning.GradeOne.OriginalRegulateMul.mul_fields,
     `Reasoning.GradeOne.OriginalRegulateMul.prop4649, `collapsed_pair_passes,
     `Reasoning.GradeOne.OriginalRegulateMul.prop4650, `deletion_shaped_passes,
     `Reasoning.GradeOne.OriginalRegulateMul.prop4659, `ratio_infinite_rejects,
     `Reasoning.GradeOne.OriginalRegulateMul.prop4660, `ratio_positive_admits,
     `Reasoning.GradeOne.OriginalRegulateMul.prop4661, `ratio_positive_rejects,
     `Reasoning.GradeOne.OriginalRegulateMul.prop4662, `tearing_after_descent]
