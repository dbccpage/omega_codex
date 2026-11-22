# Dependent record projections in corrected Lean 4.33.1

Let `Packed` have fields `carrier : Type` and `element : carrier`. Given a judgment `p ≡ q : Packed`, projecting the second field must give `p.element ≡ q.element : p.carrier`. Choosing the type requires projecting the first field of the same record. The corrected kernel reads preceding fields when forming that type. Its constructor computation returns the field argument, and its structure η rule reconstructs an arbitrary record from its fields. [Native record and five proofs by reflexivity](PackedRecord.lean) · [Kernel projection typing](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/kernel/type_checker.cpp#L247-L291) · [Constructor computation](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/kernel/type_checker.cpp#L435-L441) · [Structure η](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/kernel/type_checker.cpp#L889-L905)

## Forward translation

`Native.forward` takes every derivation in a ten-rule fragment over native `Lean.Expr` forms. Its terms include a well-formed context and a translation for judgments supplied at the leaves. It translates both endpoints and their type and proves their typed definitional equality in Lean4Lean's `recordEnv`. The rules cover input, symmetry, transitivity, conversion of small types, constructor congruence, both field congruences, both constructor computations and record η. [Source judgment and forward theorem](NativeProjection.lean) · [Target judgment](https://github.com/digama0/lean4lean/blob/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3/Lean4Lean/Theory/Typing/Basic.lean#L10-L66)

The translation expresses both fields with the record's dependent recursor. The finite target environment adds the type, constructor and recursor in that order. It then installs the recursor's computation equation and a separate η equation. Each constant's signature type-checks against its predecessors, and both endpoints of each equation type-check before installation. Native metadata agrees with all three signatures, the sole stored recursor rule and both projection bodies. The native η theorem holds by reflexivity even for a variable. [Recursor terms](PackedTranslation.lean) · [Opening the stored equation](InstalledRecordRule.lean) · [Environment and conversions](RecordEnvironment.lean) · [Metadata check](RecordMetadata.lean)

## Interpretation on the fork

In an arbitrary context on the two-leaf fork, a carrier denotes a small diagram and an element denotes a natural section of that diagram. For every derivation in the fragment, `fork_sound` proves that both endpoints denote the same element of the interpreted type whenever the input judgments are valid. Validity survives every context substitution that respects the input valuation. Pairing the carrier and its section validates η for an arbitrary record. [Soundness and substitution](ProjectionSoundness.lean) · [Fork record and dependent elimination](../../../../../lean4/Owe200/ForkPackedRecord.lean)

The model also interprets every valid field index in a finite sequence of dependent data fields in one small universe. Each field has a type over its own prefix. Reading the field after substitution agrees with substituting both its prefix and its value. [Telescope, field index and substitution proofs](../../../../../lean4/Owe200/ForkRecordTelescope.lean)

## Remaining obligation

The pinned Lean4Lean revision leaves the well-formedness test and installation of general inductive declarations, and the translation of primitive projections, as `sorry`. The finite environment above proves ordered introduction for `Packed`. A bridge for arbitrary permitted 4.33.1 environments must also account for indexed, recursive and nested declarations. Soundness of all permitted derivations in the particular models used for the five principles remains open. [Inductive declaration definitions](https://github.com/digama0/lean4lean/blob/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3/Lean4Lean/Theory/Inductive.lean#L5-L7) · [Declaration judgment](https://github.com/digama0/lean4lean/blob/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3/Lean4Lean/Theory/Typing/Env.lean#L43-L52) · [Projection translation](https://github.com/digama0/lean4lean/blob/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3/Lean4Lean/Verify/Typing/Expr.lean#L68-L104)

## Replay

Run this command from the directory containing this review. Supply the corrected Lean 4.33.1 release and the indicated source checkouts. The replay checks 28 pinned upstream files and 13 project sources in a fresh build directory, then runs `leanchecker --fresh`. Of the 47 dependency queries, 25 report no axioms, 6 report only `propext`, and 16 report `propext` and `Quot.sound`. Redirecting the second projection to the first breaks the forward theorem. Choosing the last valid field in place of an earlier one breaks the index theorem. [Replay script](replay.py) · [Receipt with commands and dependencies](receipt.json) · [Lean4Lean source](https://github.com/digama0/lean4lean/tree/67f63b0c818920dfaed2ad07ccff187a6a8fe1e3) · [Batteries source](https://github.com/leanprover-community/batteries/tree/76e1c118b0700b4ceafe99532e887d6431625e1a)

```sh
python3 replay.py /path/to/lean-4.33.1/bin /path/to/lean4lean /path/to/batteries
```
