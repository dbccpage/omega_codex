import Gln.Results.AllFields.WeilDeligneOperations.AlgebraicRepresentations

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂

theorem result : Result :=
  have : Fact St_character := ⟨fun x _ _ _ _ _ h g => ReciprocityAllWeights.LocalGlobalCompatibility.Away.trace_eq_trace (WeilDeligneTheory.IsAttachedWeilDeligne.awd (x := x) h) g⟩
  ⟨words, exactOperations.2, exactLifts.2, Growth.result.2.1, Growth.result.2.2.1, existence, fun _ _ _ _ _ _ _ _ _ p =>
    ⟨sums p, subquotient p, tensor p, contragredient p, twist p, restriction p, induction p, composite p⟩⟩

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
