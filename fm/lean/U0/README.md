# U0 — Metatheory Genesis

This is the home of the Metatheory Genesis program. Its aim is to develop a new mathematics.

[U0Beginning.lean](U0Beginning.lean) gives small models of denial on an occasion, reciprocal marks and wetness. [Participation.lean](Participation.lean) tests how a participant’s question changes what a rehearsal can establish. Read the [running explanation](../../../experiments/u0/U0_CURRENT.md) or [try the rehearsal](../../../experiments/u0/participation/README.md).

[KeepEndorsement.lean](KeepEndorsement.lean) records each person’s dated endorsement for one take and use. Either can retract their own entry. Two different histories give the same joint answer and different answers about Tom. [Work through the example](../../../experiments/u0/participation/README.md#if-liv-withdraws-her-keep-tomorrow)

From the repository root run `lake build U0Studies`.

## Did “Who?” follow the lean or the beat?

Take the frame of each cue and add its agreed response delay. Suppose the lean predicts frame 104 and the beat predicts 106. Allow a one-frame error. A “Who?” at frame 105 fits both predictions. Move the beat one frame later, to 107, and the same response fits only the lean. Frame 110 fits neither. The theorem gives the general rule. The predictions can share a response frame exactly when their separation is at most twice the agreed error. If the delay can be chosen after playback, an entrance at 110 can fit a cue at 104 with a six-frame delay and a cue at 107 with a three-frame delay. Record the delay rule before the take. Count each person's pre-playback account in their own words. Two compatible timings leave open whether either cue mattered to the speaker.

Run `lake build U0Studies` from the repository root. [Timing theorem and three worked controls](CueWindows.lean)

Kernel dependencies for `possible_overlap` and `touching_windows` on Lean 4.33.0 are `propext`, `Classical.choice`, and `Quot.sound`.

The [one-retake proof](ConcernRetake.lean) imports `Participation`. After building `U0Studies`, run `lake env lean fm/lean/U0/ConcernRetake.lean` from the repository root. It checks when Liv’s choice of pause changes which offered trial separates two timing predictions. [Try the two retakes](../../../experiments/u0/participation/README.md#4-which-pause-did-liv-mean)
