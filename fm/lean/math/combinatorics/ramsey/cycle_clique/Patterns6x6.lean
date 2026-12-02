import Mathlib
import combinatorics.ramsey.cycle_clique.BallPacking
import combinatorics.ramsey.cycle_clique.CachedDecisions
import combinatorics.ramsey.cycle_clique.CertificateDecisions
import combinatorics.ramsey.cycle_clique.CertificateModel
import combinatorics.ramsey.cycle_clique.Certificates001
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

noncomputable def patterns_6_6_0 : List (List (List ℕ)) := [[[],[],[],[],[],[]]]

theorem patterns_6_6_0_verified : ∀ D ∈ patterns_6_6_0, PatternVerified 6 6 D := by

  simp only [patterns_6_6_0, List.forall_mem_cons]

  exact ⟨⟨certificate_20, certificate_20_valid⟩, (by simp)⟩

noncomputable def patterns_6_6 : List (List (List ℕ)) := patterns_6_6_0 ++ ([])

theorem patterns_6_6_verified : ∀ D ∈ patterns_6_6, PatternVerified 6 6 D := by

  simp only [patterns_6_6, List.forall_mem_append]

  exact ⟨patterns_6_6_0_verified, by simp⟩

theorem patterns_6_6_coverage : patternChoices 6 0 [] = patterns_6_6 := by decide +kernel

theorem finite_patterns_6_6 : ∀ D ∈ patternChoices 6 (6-6) [], PatternVerified 6 6 D := by

  rw [patterns_6_6_coverage]

  exact patterns_6_6_verified

end CycleClique

end OAI
