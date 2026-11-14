# S4 exact theorem audit

These are the actual Lean 4.33.0 #check declarations and #print axioms results, bound to the source hashes in [circuit_lean_receipt.json](circuit_lean_receipt.json). Engineering assumptions about physical GPIO are outside these Boolean statements.

## AtpuC5Circuit.faces_eq

~~~text
AtpuC5Circuit.faces_eq : ∀ (h : WitnessedDifference.EditableChordSquare.EdgeBits) (u : AtpuC5Circuit.Labels),
  Eq.{1} (Prod.mk.{0, 0} (AtpuC5Circuit.network h u).left (AtpuC5Circuit.network h u).right)
    (WitnessedDifference.EditableChordSquare.faceDefect h)
~~~

Axiom dependencies: none.

## AtpuC5Circuit.faces_independent

~~~text
AtpuC5Circuit.faces_independent : ∀ (h : WitnessedDifference.EditableChordSquare.EdgeBits) (u v : AtpuC5Circuit.Labels),
  Eq.{1} (Prod.mk.{0, 0} (AtpuC5Circuit.network h u).left (AtpuC5Circuit.network h u).right)
    (Prod.mk.{0, 0} (AtpuC5Circuit.network h v).left (AtpuC5Circuit.network h v).right)
~~~

Axiom dependencies: none.

## AtpuC5Circuit.flat_iff_assembles

~~~text
AtpuC5Circuit.flat_iff_assembles : ∀ (h : WitnessedDifference.EditableChordSquare.EdgeBits) (u : AtpuC5Circuit.Labels),
  Eq.{1} (Prod.mk.{0, 0} (AtpuC5Circuit.network h u).left (AtpuC5Circuit.network h u).right)
      (Prod.mk.{0, 0} Bool.false Bool.false) ↔
    WitnessedDifference.EditableChordSquare.Assembles h
~~~

Axiom dependencies: propext.

## AtpuC5Circuit.flat_iff_some_labels

~~~text
AtpuC5Circuit.flat_iff_some_labels : ∀ (h : WitnessedDifference.EditableChordSquare.EdgeBits)
  (u : AtpuC5Circuit.Labels),
  Eq.{1} (Prod.mk.{0, 0} (AtpuC5Circuit.network h u).left (AtpuC5Circuit.network h u).right)
      (Prod.mk.{0, 0} Bool.false Bool.false) ↔
    Exists.{1} fun θ =>
      ∀ (e : WitnessedDifference.ChordSquareRepairPrice.E5),
        Eq.{1} (h.at e)
          (WitnessedDifference.ChordSquareRepairPrice.d0 WitnessedDifference.EditableChordSquare.binaryGroup θ e)
~~~

Axiom dependencies: propext, Quot.sound.

## AtpuC5Circuit.outer_eq

~~~text
AtpuC5Circuit.outer_eq : ∀ (h : WitnessedDifference.EditableChordSquare.EdgeBits) (u : AtpuC5Circuit.Labels),
  Eq.{1} (AtpuC5Circuit.network h u).outer
    (Prod.fst.{0, 0} (WitnessedDifference.EditableChordSquare.faceDefect h) ^^
      Prod.snd.{0, 0} (WitnessedDifference.EditableChordSquare.faceDefect h))
~~~

Axiom dependencies: none.

## AtpuC5Circuit.residuals_eq

~~~text
AtpuC5Circuit.residuals_eq : ∀ (h : WitnessedDifference.EditableChordSquare.EdgeBits) (u : AtpuC5Circuit.Labels),
  Eq.{1} (AtpuC5Circuit.network h u).residual (AtpuC5Circuit.residualSpec h u)
~~~

Axiom dependencies: none.

## AtpuC5Circuit.supplied_labels_iff

~~~text
AtpuC5Circuit.supplied_labels_iff : ∀ (h : WitnessedDifference.EditableChordSquare.EdgeBits) (u : AtpuC5Circuit.Labels),
  Eq.{1} (AtpuC5Circuit.network h u).residual AtpuC5Circuit.zero ↔ AtpuC5Circuit.Fits h u
~~~

Axiom dependencies: none.

## Generated TSV equality

The gate translates the preserved TSV netlist into the generated function and checks this equality by rfl. This is an executed Lean check, not only agreement between two handwritten formulas.

~~~text
netlist_matches : ∀ (h : WitnessedDifference.EditableChordSquare.EdgeBits) (u : AtpuC5Circuit.Labels),
  generated h.e01 h.e13 h.e32 h.e20 h.e03 u.u0 u.u1 u.u2 u.u3 = AtpuC5Circuit.bits (AtpuC5Circuit.network h u)
~~~

Axiom dependencies: none. Three semantic wiring mutations fail at this equality, with independent finite counterexamples retained in the receipt.
