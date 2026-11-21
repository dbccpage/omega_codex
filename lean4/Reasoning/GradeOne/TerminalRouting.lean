import Reasoning.GradeOne.TerminalPolicy

namespace Reasoning.GradeOne.TerminalRouting

-- OWE-4393
theorem certificate_implies_every_gate_laws :
    (type_of% @_root_.PaperER007.certificate_implies_every_gate) ∧
    (type_of% @_root_.PaperER007.refusal_or_repair_preempts_certificate) ∧
    (type_of% @_root_.PaperER007.refusal_rows_preempt_certificate) ∧
    (type_of% @_root_.PaperER007.repair_rows_preempt_certificate) :=
  ⟨@_root_.PaperER007.certificate_implies_every_gate,
   @_root_.PaperER007.refusal_or_repair_preempts_certificate,
   @_root_.PaperER007.refusal_rows_preempt_certificate,
   @_root_.PaperER007.repair_rows_preempt_certificate⟩

-- OWE-4394
theorem validator_report_exhaustive_laws :
    (type_of% @_root_.PaperER007.validator_report_exhaustive) ∧
    (type_of% @_root_.PaperER007.validator_report_census) :=
  ⟨@_root_.PaperER007.validator_report_exhaustive,
   @_root_.PaperER007.validator_report_census⟩

end Reasoning.GradeOne.TerminalRouting
