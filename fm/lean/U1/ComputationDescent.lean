import RelationFoundations

/-! A computation can supply a report and ask a second question about the same input.
These are additional terms on the local Genesis model. -/
namespace Eschaton.ComputationDescent

/-- Two requirements on a single-valued readout conflict at equal reports. -/
theorem rejectsPair {R A : Type} (decode : R → A) {r s : R} {a b : A}
    (same : r = s) (different : a ≠ b) (left : decode r = a) (right : decode s = b) : False :=
  different (left.symm.trans ((congrArg decode same).trans right))

/-- On the two supplied views, the report identifies a pair separated by the question. -/
theorem noDecoder {X R A : Type} (report : X → R) (question : X → A) {x y : X}
    (same : ZeroRel (kernelObs report) x y) (split : ¬ ZeroRel (kernelObs question) x y) :
    ¬ ∃ decode : R → A, ∀ z, decode (report z) = question z := by
  rintro ⟨decode, h⟩
  exact rejectsPair decode ((kernel_zeroRel report x y).mp same)
    (fun eq => split ((kernel_zeroRel question x y).mpr eq)) (h x) (h y)

/-- The local three-position relation cannot be exactly the inequality of a single
total view with decidable output equality. A new view therefore costs a genuine term. -/
theorem bystanderBlocksSingleView {V : Type} [DecidableEq V] (view : Fin 3 → V) :
    ¬ ∀ x y, edge3Sym x y ↔ view x ≠ view y := by
  intro presents
  apply edge3Sym_not_cotrans
  intro x y edge z
  rcases ne_cotrans (b := view z) ((presents x y).mp edge) with left | right
  · exact Or.inl ((presents x z).mpr left)
  · exact Or.inr ((presents z y).mpr right)

end Eschaton.ComputationDescent
