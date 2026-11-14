import research.unnamed_structure.C1.Mutants
open UnnamedStructure.C1 UnnamedStructure.C1.Mutants
-- Intentionally false; refutesM04 is the checked certificate.
example : M04 := by
  intro P Q h
  exact (build_invariants h).1
