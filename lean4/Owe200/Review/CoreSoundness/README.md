# Typed equality and dependent empty elimination

OWE-200 asks about proofs in choice-free Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. This review proves soundness for all 13 constructors of the reference judgment `Lean4Lean.VEnv.IsDefEq` on the terms below. It also checks the dependent eliminator for the corrected kernel’s `False` declaration, including elimination into data at an arbitrary universe level. The reference judgment comes from Lean4Lean’s 4.33.0-rc2 source. Replaying it under 4.33.1 checks the proofs. Relating every permitted 4.33.1 derivation to that judgment remains open. [Soundness theorem](CoreSoundness.lean) · [Empty eliminator](EmptyElimination.lean) · [Verification receipt](receipt.json)

## What the induction proves

For an ordered environment `E`, take a well-formed telescope Γ, any assignment of natural numbers to the universe parameters, and a valuation ρ satisfying Γ. From a derivation of `E.IsDefEq U Γ t s A`, the theorem proves equality of the two values and membership in the interpreted type. Substitution acts on a dependent variable’s type in the valuation of the *older* variables. Reflexive equality gives the typing theorem. [Evaluator, telescope and substitution](CoreEvaluation.lean) · [Upstream judgment](https://github.com/digama0/lean4lean/blob/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3/Lean4Lean/Theory/Typing/Basic.lean#L18-L66)

```text
⟦t⟧ρ = ⟦s⟧ρ        ⟦t⟧ρ ∈ ⟦A⟧ρ
```

The model supplies a membership relation, universes, application, abstraction, and dependent products. The nine laws cover universe membership, proof irrelevance, congruence of product and abstraction on domain elements, impredicative product formation with `imax`, abstraction, application, β and η. Family arguments to these laws have finite presentations using the operations and individual values as parameters. Every source body under a binder has such a presentation. This limits the functions the abstraction rule must internalize, a distinction that matters for models with restricted sets of functions. [Finite presentations](FiniteFamilies.lean) · [Nine laws and induction](CoreSoundness.lean)

For each closed constant header the environment supplies membership at the declared type. For each registered closed computation it supplies equality of the two values. Both conditions quantify over the universe assignments of the declaration’s arity. The upstream strengthened judgment supplies the type premises needed for lambda and η. The proof then handles variable lookup, symmetry, transitivity, sort and constant conversion, application, lambda, product, change of type, β, η, proof irrelevance, and installed equations. The general soundness theorem reports `propext` and `Quot.sound`. [Strengthening](https://github.com/digama0/lean4lean/blob/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3/Lean4Lean/Theory/Typing/Strong.lean) · [Induction and reflexive case](CoreSoundness.lean)

## Declaration streams and the corrected source

Every finite stream of safe ordinary definitions, theorems, and opaque declarations with bodies typed in their preceding environments extends an existing model. The extension assigns each fresh name its body’s value and keeps the values of previously declared names at every universe assignment. Only transparent definitions install a computation equation. A single resulting valuation works for every typed equality in the final environment. The executable declaration certificate implies those premises for every stream it accepts. [Environment extension](EnvironmentSemantics.lean) · [Checked streams](../checked_environment/CertifiedStream.lean)

The source conversion certificate reads native expressions and an ordered telescope of free variables and local definitions. It checks variable scope, substitutes checked local definitions, and expresses a typed local let as a lambda application. It builds a reference derivation for paths using reflexivity, β, η, proof irrelevance, application congruence, and transparent unfolding by declaration index, in either direction. It also checks a β conversion of the assigned type. A successful certificate yields the membership and equality assertions above for the lowered source terms. [Certificate and semantic theorem](SourceConversions.lean)

The native replay starts at trust zero, installs the source declaration of `False` and three ordinary declarations, and checks the source terms separately. It tests unfolding beneath two applications, two subsequent β steps, a local definition beneath a later binder, proof irrelevance, and a universe-polymorphic empty elimination. A wrong declaration index is rejected even though the native endpoints are equal. An opaque declaration supplies no δ step. The soundness theorem covers every successful certificate. Totality of translation on the corrected kernel is still required for a host-level nonderivability claim. [Corrected observations and examples](SourceReplay.lean)

## A dependent eliminator with a realized signature

The corrected kernel generates one eliminator for `False`, with one universe parameter, one motive, zero minor premises and zero constructor equations. Its entire signature lowers to the checked virtual header.

```lean
False.rec.{u} {motive : False → Sort u} (z : False) : motive z
```

In any of the one-world algebras above where the code for `False` has no members, the eliminator receives a value at this dependent signature. Its inner binder ranges over the empty type. Congruence of motives and major premises gives equality at the left-hand result type `motive z` in every extending ordered presentation where the typed inputs are supplied. The congruence proof in fact needs only inclusion of the base environment. On the fork, an arbitrary dependent motive over the everywhere-empty type has a unique section. In the tracked interpretation the identity program tracks elimination for any ambient context and data motive, since no input realizes an element of the empty fibre. [Eliminator, congruence and three interpretations](EmptyElimination.lean)

In ConLeche’s classical sets, the existing point-or-graph definitions of lambda and product satisfy all nine model laws. Given any `V` carrying `ConLeche.SetTheory V`, there is no virtual proof term of `False` in any checked ordinary extension of the base containing `False` and its dependent recursor. This quantifies over *every* reference derivation in the final environment, including derivations outside the certificate search. It is a relative consistency result for those environments. The concrete set interpretation and this corollary report external `Classical.choice` along with `propext` and `Quot.sound`. The generic soundness, declaration extension, and generic recursor interpretation report only the latter two. [Classical interpretation](ClassicalSets.lean) · [Source header](EmptyProposition.lean) · [Relative consistency with the eliminator](EmptyElimination.lean)

## A missing rule in the five-formula environment

The corrected kernel accepts the bare constant `Bool.rec` at its dependent signature in the declaration stream used for the five principles. No reference derivation in the original `formulaEnv` can type that same constant at *any* type, alone or at the head of an application. A typed spine must name a declared head, and that environment contains only the type formers, constructors, and ordinary definitions. This rules out a forward translation that preserves the recursor name into that particular environment. [Proof of absence and corrected observation](PublishedBooleans.lean)

A new ordered extension supplies the full header and its two closed constructor equations. The native replay matches both complete redexes, the dependent result types, and the two branch terms actually stored by the kernel. At every scoped motive universe, both closed equations hold in the extension. Realizing the extension in a one-world model requires membership for the new header and equality for those two equations, in addition to a realization of the original environment. On the fork, a branch over each constant tag defines a natural dependent eliminator. The tracked Boolean eliminator executes the corresponding branch program. Both interpretations compute at each Boolean. [Extension and interpretation terms](PublishedBooleans.lean) · [Tracked Boolean case analysis](../../../../../lean4/Owe200/AssemblyLogic.lean)

## Why the fork needs future arguments

Consider the type with no elements at the root and one element at each leaf. In a one-world algebra, treating its root members as the entire domain makes the introduction premises vacuous. It would produce a function from that type to the everywhere-false proposition. At either leaf this function would have to send the new element to a proof of falsehood. Lean proves that no algebra can satisfy those one-world laws while preserving both root membership and this fork product. The obstruction theorem has no axiom dependencies. [Incompatibility proof](ForkAbstraction.lean)

The two constant Boolean bodies also agree on every argument currently at the root. Their root functions differ on a future argument. The checked fork abstraction congruence compares bodies on root arguments and on all arguments at both leaves, including those that have no root preimage. This gives the rule for actual fork families and identifies the missing premise in an attempted interpretation using root membership alone. [Abstraction and congruence](ForkAbstraction.lean) · [Dependent product on the fork](../../../../../lean4/Owe200/ForkDependentProduct.lean)

## Replay and remaining coverage

Supply the corrected Lean binaries and read-only checkouts of Lean4Lean at `67f63b0c818920dfaed2ad07ccff187a6a8fe1e3`, Batteries at `76e1c118b0700b4ceafe99532e887d6431625e1a`, and ConLeche at `cd2eceab2e9b10404c663b468639c8aa99d0d1f2`. From this directory run

```sh
python3 replay.py /path/to/lean-4.33.1/bin /path/to/lean4lean /path/to/batteries /path/to/con-leche
```

ConLeche pins Lean 4.36.0. To compile its 14 imported set-model modules with the corrected 4.33.1 compiler, the replay renames 17 uses of conditional proof lemmas in five source files. It verifies the original Git blobs and the SHA-256 of the exact compilation input for each module. The assertions and definitions of the operations keep their upstream statements. The replay includes seven negative controls for substitution, the value of a new declaration, abstraction, future arguments, the dependent motive, the index used for unfolding, and the two Boolean branches. [Replay driver](replay.py) · [Input hashes, controls and axiom census](receipt.json) · [Pinned ConLeche operations](https://github.com/leanprover/con-leche/blob/cd2eceab2e9b10404c663b468639c8aa99d0d1f2/ConLeche/SetModel/Ops.lean)

The outstanding implication is from an arbitrary permitted native typed equality to a derivation valid in the particular separating model. It includes declaration dependencies, arbitrary permitted inductives and their generated rules. The fork needs a world-indexed interpretation of the whole judgment. The tracked model needs interpretation preserving its permitted programs. The symmetric-set comparison requires its internal functions. The five logical principles retain the fragment-level verdicts recorded in the earlier reviews. OWE-200 stays open. [Published formulas and transfer premise](../checked_environment/CountermodelTransfer.lean)
