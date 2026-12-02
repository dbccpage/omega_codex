import analysis.mutually_unbiased.mixed_semantics.Nodes47
import analysis.mutually_unbiased.mixed_semantics.Rules
import analysis.mutually_unbiased.mixed_semantics.Permutations

namespace OAI

namespace MUB6.Certificate.MixedSemantics

open scoped BigOperators

theorem zero3061 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (hF : AllTransitionsFourierZero B) :
    mixedMoment B node3061 node3061Labels = 0 := by
  exact mixedMoment_alpha B hF node3061 node3061Labels 2 permutation152
    (by decide +kernel)

theorem zero3065 (B : Fin 7 → Basis) (_hB : IsMUBFamily B)
    (hF : AllTransitionsFourierZero B) :
    mixedMoment B node3065 node3065Labels = 0 := by
  exact mixedMoment_alpha B hF node3065 node3065Labels 2 permutation152
    (by decide +kernel)

end MUB6.Certificate.MixedSemantics

end OAI
