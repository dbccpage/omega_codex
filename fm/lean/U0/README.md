# U0 — Metatheory Genesis

<!-- markdownlint-configure-file { "MD013": false } -->

New U0 Lean proofs belong directly in this directory. Register each module in the repository’s [`U0Studies` target](../../../lakefile.toml). The [running explanation](../../../atlas/archive/000_genesis/000_u0_eschaton/U0_CURRENT.md) follows the research in prose.

## Review U0 with U1 (Genesis)

Start with a pair of marks, one in each direction. Could both marks use the same name? Try the one-name and two-name examples in [U0Beginning.lean](U0Beginning.lean). Both accept the same positive mark. Then compare the terms in these two proofs.

| U0 · [`distinctIfNoSelfMark`](U0Beginning.lean) | U1 · [`ne_of_local_refusal`](../U1/FourStartingPoints.lean) |
| --- | --- |
| Given marks in both directions and a rule excluding self-marks at every name, the two names differ. | One mark from `a` to `b` and a refusal at `(a, a)` already force `a ≠ b`. If the names were equal, the accepted mark would be precisely the one refused. |

The two statements can be checked together. With U0’s reciprocal marks `both` and self-mark rule `noSelf`, Lean accepts `Eschaton.Relation.ne_of_local_refusal both.1 (noSelf i)` as a proof of `i ≠ you`. Both named theorems report an empty axiom list.

Now ask what each participant can tell happened. In the [U0 endorsement example](KeepEndorsement.lean), the same joint “no” fits two different answers about Tom’s recorded stance. At a [U1 contact grip](../U1/LocalContactWarrant.lean), given an accurate bit for its own contact, a party can warrant that both contacts are closed at this sample exactly when its supplementary reading distinguishes that case from the one in which only its own contact is closed. Even after comparing two returns, a [servo can reproduce the recorded cues](../U1/FixedCueResponse.lean). The formal endpoint, the recorded decision and who performed an act each have a different test. A participant can still tell us what mattered to them about the encounter. [Genesis proofs and receipts](../U1/README.md)

From the repository root, build the two groups in order with the pinned Lean toolchain:

```sh
lake build U0Studies
lake -d fm/lean build GenesisFoundations GenesisPrototype U1ContactChecks
```

## Adding or replacing Liv’s question

“I wasn’t following either cue. I was waiting for Tom to let me in.” Keep Liv’s words on her sheet. Tom can offer to hold the beat and leave the turn open, or decline the retake. Either can say the comparison misses the point. If Liv accepts the question “Did you experience an opening to come in?”, ask her privately before playback. Record her yes or no under her name. A pass stays blank. Separately, record whether the audience laughed. These are the two answers the proof compares. Whether either performer wants another take is a further question.

If Liv **adds** her question, a reader must be able to recover both answers. Two takes can both get a laugh while Liv answers yes on one and no on the other. Across the four possible answered takes, every adequate report must distinguish all four. Storing the pair suffices. If she **replaces** the laughter question, her answer alone suffices. A laughing and a silent audience can then get the same report. The earlier take can stay in the archive even when the new task has no use for its laughter field. The model takes Liv’s accepted wording and attributed answer as inputs. [QuestionRevision proofs in the retake module](ConcernRetake.lean) · [Earlier definition of adequacy](Participation.lean)

## U0 rehearsal examples

[U0Beginning.lean](U0Beginning.lean) gives small models of denial on an occasion, reciprocal marks and wetness. [Participation.lean](Participation.lean) tests how a participant’s question changes what a rehearsal can establish. [Try the rehearsal](../../../atlas/archive/000_genesis/000_u0_eschaton/participation/README.md).

[KeepEndorsement.lean](KeepEndorsement.lean) records each person’s dated endorsement for one take and use. Either can retract their own entry. Two different histories give the same joint answer and different answers about Tom. [Work through the example](../../../atlas/archive/000_genesis/000_u0_eschaton/participation/README.md#if-liv-withdraws-her-keep-tomorrow)

## Did “Who?” follow the lean or the beat?

Take the frame of each cue and add its agreed response delay. Suppose the lean predicts frame 104 and the beat predicts 106. Allow a one-frame error. A “Who?” at frame 105 fits both predictions. Move the beat one frame later, to 107, and the same response fits only the lean. Frame 110 fits neither. The theorem gives the general rule. The predictions can share a response frame exactly when their separation is at most twice the agreed error. If the delay can be chosen after playback, an entrance at 110 can fit a cue at 104 with a six-frame delay and a cue at 107 with a three-frame delay. Record the delay rule before the take. Count each person's pre-playback account in their own words. Two compatible timings leave open whether either cue mattered to the speaker.

[Timing theorem and three worked controls](CueWindows.lean)

Kernel dependencies for `possible_overlap` and `touching_windows` on Lean 4.33.0 are `propext`, `Classical.choice`, and `Quot.sound`.

The [one-retake proof](ConcernRetake.lean) imports `Participation`. After building `U0Studies`, run `lake env lean fm/lean/U0/ConcernRetake.lean` from the repository root. It checks when Liv’s choice of pause changes which offered trial separates two timing predictions. [Try the two retakes](../../../atlas/archive/000_genesis/000_u0_eschaton/participation/README.md#4-which-pause-did-liv-mean)

## What survives the next withdrawal?

Liv and Tom both kept take 7 for private review. Liv withdraws. If she keeps it again, both endorsements stand. If Tom also withdrew before Liv's new keep, his is still missing. A joint “no” fits both histories. Even two individual yes/no answers lose the ID that makes a later withdrawal valid.

[DecisionMemory.lean](DecisionMemory.lean) proves that retaining the next filing ID and the current keep ID for each question suffices for every finite sequence of these filings. The [Woland study and U1 review](../../../atlas/archive/000_genesis/000_u0_eschaton/decision_memory/README.md) follow an actual schema check through withdrawal, revision and a disposable test action.
