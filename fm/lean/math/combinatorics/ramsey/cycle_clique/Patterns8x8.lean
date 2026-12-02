import Mathlib
import combinatorics.ramsey.cycle_clique.BallPacking
import combinatorics.ramsey.cycle_clique.CachedDecisions
import combinatorics.ramsey.cycle_clique.CertificateDecisions
import combinatorics.ramsey.cycle_clique.CertificateModel
import combinatorics.ramsey.cycle_clique.Certificates003
import combinatorics.ramsey.cycle_clique.CliqueBits
import combinatorics.ramsey.cycle_clique.CompactDecisions
import combinatorics.ramsey.cycle_clique.CompactLabels
import combinatorics.ramsey.cycle_clique.EdgeBits
import combinatorics.ramsey.cycle_clique.EdgeDecisions
import combinatorics.ramsey.cycle_clique.FiniteGraphs
import combinatorics.ramsey.cycle_clique.LabelDecisions
import combinatorics.ramsey.cycle_clique.MatrixBits
import combinatorics.ramsey.cycle_clique.PatternReduction

namespace OAI

namespace CycleClique
open scoped SimpleGraph

noncomputable def patterns_8_8_0 : List (List (List ℕ)) := [[[],[],[],[],[],[],[],[]]]

theorem patterns_8_8_0_verified : ∀ D ∈ patterns_8_8_0, PatternVerified 8 8 D := by

  simp only [patterns_8_8_0, List.forall_mem_cons]

  exact ⟨⟨certificate_80, certificate_80_valid⟩, (by simp)⟩

noncomputable def patterns_8_8 : List (List (List ℕ)) := patterns_8_8_0 ++ ([])

theorem patterns_8_8_verified : ∀ D ∈ patterns_8_8, PatternVerified 8 8 D := by

  simp only [patterns_8_8, List.forall_mem_append]

  exact ⟨patterns_8_8_0_verified, by simp⟩

theorem patterns_8_8_coverage : patternChoices 8 0 [] = patterns_8_8 := by decide +kernel

theorem finite_patterns_8_8 : ∀ D ∈ patternChoices 8 (8-8) [], PatternVerified 8 8 D := by

  rw [patterns_8_8_coverage]

  exact patterns_8_8_verified

end CycleClique

end OAI
