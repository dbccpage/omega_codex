import analysis.mutually_unbiased.pair_semantics.Coordinates0
import analysis.mutually_unbiased.pair_semantics.Coordinates1
import analysis.mutually_unbiased.pair_semantics.Coordinates2
import analysis.mutually_unbiased.pair_semantics.Coordinates3
import analysis.mutually_unbiased.pair_semantics.Coordinates4
import analysis.mutually_unbiased.pair_semantics.Coordinates5
import analysis.mutually_unbiased.pair_semantics.Coordinates6
import analysis.mutually_unbiased.pair_semantics.Coordinates7
import analysis.mutually_unbiased.pair_semantics.Coordinates8
import analysis.mutually_unbiased.pair_semantics.Coordinates9
import analysis.mutually_unbiased.pair_semantics.Coordinates10
import analysis.mutually_unbiased.pair_semantics.Coordinates11
import analysis.mutually_unbiased.pair_semantics.Coordinates12
import analysis.mutually_unbiased.pair_semantics.Coordinates13
import analysis.mutually_unbiased.pair_semantics.Coordinates14

namespace OAI

namespace MUB6.Certificate.PairSemantics

def coordinates (i : Fin 909) : ExponentCode :=
  ((#[coordinateChunk0, coordinateChunk1, coordinateChunk2, coordinateChunk3, coordinateChunk4, coordinateChunk5, coordinateChunk6, coordinateChunk7, coordinateChunk8, coordinateChunk9, coordinateChunk10, coordinateChunk11, coordinateChunk12, coordinateChunk13, coordinateChunk14])[i.val / 64]!)[i.val % 64]!

noncomputable def momentVector (H : CMatrix) : Fin 909 → ℝ :=
  fun i => (coordinates i).moment H

end MUB6.Certificate.PairSemantics

end OAI
