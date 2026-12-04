import Reasoning.GradeOne.NativeKernelReplay
import Reasoning.GradeOne.OriginalLiftsSub.Audit

open Lean

run_cmd
  let roots := [`Rat.normalize.reduced, `Rat.sub, `admits, `not_lt_of_gt,
    `guardrail_rejects_before_primary, `primary_decrease_accepts,
    `primary_increase_rejects, `secondary_increase_rejects,
    `Reasoning.GradeOne.OriginalLiftsSub.subFieldsProp, `Reasoning.GradeOne.OriginalLiftsSub.sub_fields,
    `Reasoning.GradeOne.OriginalLiftsSub.prop4640, `Reasoning.GradeOne.OriginalLiftsSub.prop4643,
    `Reasoning.GradeOne.OriginalLiftsSub.prop4644, `Reasoning.GradeOne.OriginalLiftsSub.prop4645]
  GradeOneKernel.recheck (← getEnv) roots
