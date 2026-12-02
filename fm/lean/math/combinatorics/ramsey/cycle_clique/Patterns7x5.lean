import Mathlib
import combinatorics.ramsey.cycle_clique.BallPacking
import combinatorics.ramsey.cycle_clique.CachedDecisions
import combinatorics.ramsey.cycle_clique.CertificateDecisions
import combinatorics.ramsey.cycle_clique.CertificateModel
import combinatorics.ramsey.cycle_clique.Certificates002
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

noncomputable def patterns_7_5_0 : List (List (List ℕ)) := [[[],[],[],[],[]],[[],[],[],[1]],[[],[],[],[2]],[[],[],[1,1]],[[],[1],[1]]]

theorem patterns_7_5_0_verified : ∀ D ∈ patterns_7_5_0, PatternVerified 7 5 D := by

  simp only [patterns_7_5_0, List.forall_mem_cons]

  exact ⟨⟨certificate_39, certificate_39_valid⟩, ⟨⟨certificate_40, certificate_40_valid⟩, ⟨⟨certificate_41, certificate_41_valid⟩, ⟨⟨certificate_42, certificate_42_valid⟩, ⟨⟨certificate_43, certificate_43_valid⟩, (by simp)⟩⟩⟩⟩⟩

noncomputable def patterns_7_5 : List (List (List ℕ)) := patterns_7_5_0 ++ ([])

theorem patterns_7_5_verified : ∀ D ∈ patterns_7_5, PatternVerified 7 5 D := by

  simp only [patterns_7_5, List.forall_mem_append]

  exact ⟨patterns_7_5_0_verified, by simp⟩

theorem patterns_7_5_coverage : patternChoices 5 2 [] = patterns_7_5 := by decide +kernel

theorem finite_patterns_7_5 : ∀ D ∈ patternChoices 5 (7-5) [], PatternVerified 7 5 D := by

  rw [patterns_7_5_coverage]

  exact patterns_7_5_verified

end CycleClique

end OAI
