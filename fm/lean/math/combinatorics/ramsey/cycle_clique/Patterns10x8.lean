import Mathlib
import combinatorics.ramsey.cycle_clique.BallPacking
import combinatorics.ramsey.cycle_clique.CachedDecisions
import combinatorics.ramsey.cycle_clique.CertificateDecisions
import combinatorics.ramsey.cycle_clique.CertificateModel
import combinatorics.ramsey.cycle_clique.Certificates007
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

noncomputable def patterns_10_8_0 : List (List (List ℕ)) := [[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[1]],[[],[],[],[],[],[],[2]],[[],[],[],[],[],[1,1]],[[],[],[],[],[1],[1]]]

theorem patterns_10_8_0_verified : ∀ D ∈ patterns_10_8_0, PatternVerified 10 8 D := by

  simp only [patterns_10_8_0, List.forall_mem_cons]

  exact ⟨⟨certificate_214, certificate_214_valid⟩, ⟨⟨certificate_215, certificate_215_valid⟩, ⟨⟨certificate_216, certificate_216_valid⟩, ⟨⟨certificate_217, certificate_217_valid⟩, ⟨⟨certificate_218, certificate_218_valid⟩, (by simp)⟩⟩⟩⟩⟩

noncomputable def patterns_10_8 : List (List (List ℕ)) := patterns_10_8_0 ++ ([])

theorem patterns_10_8_verified : ∀ D ∈ patterns_10_8, PatternVerified 10 8 D := by

  simp only [patterns_10_8, List.forall_mem_append]

  exact ⟨patterns_10_8_0_verified, by simp⟩

theorem patterns_10_8_coverage : patternChoices 8 2 [] = patterns_10_8 := by decide +kernel

theorem finite_patterns_10_8 : ∀ D ∈ patternChoices 8 (10-8) [], PatternVerified 10 8 D := by

  rw [patterns_10_8_coverage]

  exact patterns_10_8_verified

end CycleClique

end OAI
