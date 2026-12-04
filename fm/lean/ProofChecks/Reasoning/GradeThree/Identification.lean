namespace Reasoning.GradeThree.Identification

structure Minima where
  accepted : Nat
  withRule : Nat
  onlyRule : Nat
  withFreshForm : Nat

structure Branches where
  dataSize : Nat
  longest : Nat
  leaves : Nat
  badLeaves : Nat

structure Reversals where
  orbits : Nat
  leastCost : Nat
  greatestCost : Nat
  missingFresh : Nat
  onRuled : Nat

structure Persistent where
  nodes : Nat
  edgesFromRoot : Nat
  terminalRefusal : Nat
  freePairRefusals : Nat

structure Alternating where
  freshData : Nat
  fallingEdges : Nat
  hasFlatCycle : Nat
  flatWithoutNewSaturation : Nat

structure Run where
  genesis : String
  measure : String
  transitionDigest : String
  minima : Minima
  branches : Branches
  reversals : Reversals
  persistent : Persistent
  alternating : Alternating

/-- One row per genesis and measure, in g00/mu1 through g18/mu2 order.
The replay computes these fields from the pinned nodes, edges and pair probes. -/
def runs : List Run := [
  ⟨"g00", "mu1", "2e974b1864303112cf124a67da3546d2f9b151bd2bfb1263944862317401903a", ⟨24, 15, 10, 0⟩, ⟨3, 2, 13, 0⟩, ⟨29, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨"g00", "mu2", "2e974b1864303112cf124a67da3546d2f9b151bd2bfb1263944862317401903a", ⟨24, 15, 10, 0⟩, ⟨3, 2, 13, 0⟩, ⟨29, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨"g01", "mu1", "7306e6764ab2e1e6633a93e5fd40e10a8e0388d0411e74f06d66c938ffd3bea2", ⟨12, 9, 7, 0⟩, ⟨3, 2, 7, 0⟩, ⟨18, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨"g01", "mu2", "7306e6764ab2e1e6633a93e5fd40e10a8e0388d0411e74f06d66c938ffd3bea2", ⟨12, 9, 7, 0⟩, ⟨3, 2, 7, 0⟩, ⟨18, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨"g02", "mu1", "e822e8b59f3a29414a156c789f75ae13b4fd71894ce7a2e627dc47084547552f", ⟨19, 15, 9, 0⟩, ⟨3, 2, 14, 0⟩, ⟨40, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨"g02", "mu2", "e822e8b59f3a29414a156c789f75ae13b4fd71894ce7a2e627dc47084547552f", ⟨19, 15, 9, 0⟩, ⟨3, 2, 14, 0⟩, ⟨40, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨"g03", "mu1", "92d4537e3a22ce782d0f39c214f67b4500eb40a29b026adc17a5ae35db8aea14", ⟨17, 13, 6, 0⟩, ⟨3, 2, 13, 0⟩, ⟨36, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨"g03", "mu2", "92d4537e3a22ce782d0f39c214f67b4500eb40a29b026adc17a5ae35db8aea14", ⟨17, 13, 6, 0⟩, ⟨3, 2, 13, 0⟩, ⟨36, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨"g04", "mu1", "a6bda6d56386163bd4f9b0d0a576d649d24baa5c59ffdef8de27ff7d3f628214", ⟨17, 13, 6, 0⟩, ⟨3, 2, 13, 0⟩, ⟨36, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨"g04", "mu2", "a6bda6d56386163bd4f9b0d0a576d649d24baa5c59ffdef8de27ff7d3f628214", ⟨17, 13, 6, 0⟩, ⟨3, 2, 13, 0⟩, ⟨36, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨"g05", "mu1", "f46d47a9ac8d5f8c3658a6023ee90cf30f379616de3faf9d0a003c427816940f", ⟨5, 4, 4, 0⟩, ⟨3, 2, 4, 0⟩, ⟨11, 2, 2, 0, 0⟩, ⟨1, 0, 1, 1⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨"g05", "mu2", "f46d47a9ac8d5f8c3658a6023ee90cf30f379616de3faf9d0a003c427816940f", ⟨5, 4, 4, 0⟩, ⟨3, 2, 4, 0⟩, ⟨11, 2, 2, 0, 0⟩, ⟨1, 0, 1, 1⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨"g06", "mu1", "2e9ebaccd52d6741a0dd7cab07e3a4f6b8faeb041a5b663c47a588e5a1b3f3b0", ⟨5, 4, 4, 0⟩, ⟨3, 2, 4, 0⟩, ⟨11, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨"g06", "mu2", "2e9ebaccd52d6741a0dd7cab07e3a4f6b8faeb041a5b663c47a588e5a1b3f3b0", ⟨5, 4, 4, 0⟩, ⟨3, 2, 4, 0⟩, ⟨11, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨"g07", "mu1", "42303bf7afaf6c0a5bdba6a4001170c32c232b61f298038362c9a6055ae91e46", ⟨5, 4, 4, 0⟩, ⟨3, 2, 4, 0⟩, ⟨11, 2, 2, 0, 0⟩, ⟨1, 0, 1, 1⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨"g07", "mu2", "42303bf7afaf6c0a5bdba6a4001170c32c232b61f298038362c9a6055ae91e46", ⟨5, 4, 4, 0⟩, ⟨3, 2, 4, 0⟩, ⟨11, 2, 2, 0, 0⟩, ⟨1, 0, 1, 1⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨"g08", "mu1", "c91f780e21de3550f061a5cc9982f55626cfa80d61420509ffd9b4d95adacab0", ⟨5, 4, 4, 0⟩, ⟨3, 2, 4, 0⟩, ⟨11, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨"g08", "mu2", "c91f780e21de3550f061a5cc9982f55626cfa80d61420509ffd9b4d95adacab0", ⟨5, 4, 4, 0⟩, ⟨3, 2, 4, 0⟩, ⟨11, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨"g09", "mu1", "9e16bb254081b73fca69b61117907887bbea83ec25194715134433c34a7876d7", ⟨2, 2, 2, 0⟩, ⟨3, 1, 2, 0⟩, ⟨4, 2, 2, 0, 0⟩, ⟨1, 0, 1, 1⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨"g09", "mu2", "9e16bb254081b73fca69b61117907887bbea83ec25194715134433c34a7876d7", ⟨2, 2, 2, 0⟩, ⟨3, 1, 2, 0⟩, ⟨4, 2, 2, 0, 0⟩, ⟨1, 0, 1, 1⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨"g10", "mu1", "a08536514710b2c8658f90b43410e63963cc773b0cf15c1d0fe5c32094932d16", ⟨2, 2, 2, 0⟩, ⟨3, 1, 2, 0⟩, ⟨4, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨"g10", "mu2", "a08536514710b2c8658f90b43410e63963cc773b0cf15c1d0fe5c32094932d16", ⟨2, 2, 2, 0⟩, ⟨3, 1, 2, 0⟩, ⟨4, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨"g11", "mu1", "d4c5dc603e2c7ffc0480fec71d8d0ce857fd3d8645c3ba8f202e57cbfe3ab532", ⟨3, 3, 3, 0⟩, ⟨3, 1, 3, 0⟩, ⟨9, 2, 2, 0, 0⟩, ⟨1, 0, 1, 1⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨"g11", "mu2", "d4c5dc603e2c7ffc0480fec71d8d0ce857fd3d8645c3ba8f202e57cbfe3ab532", ⟨3, 3, 3, 0⟩, ⟨3, 1, 3, 0⟩, ⟨9, 2, 2, 0, 0⟩, ⟨1, 0, 1, 1⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨"g12", "mu1", "7eceaf404eb9b973fec1066dbf1fb38b78062fe17c2bf15e8461eb72e867c4fe", ⟨3, 3, 3, 0⟩, ⟨3, 1, 3, 0⟩, ⟨9, 2, 2, 0, 0⟩, ⟨1, 0, 1, 1⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨"g12", "mu2", "7eceaf404eb9b973fec1066dbf1fb38b78062fe17c2bf15e8461eb72e867c4fe", ⟨3, 3, 3, 0⟩, ⟨3, 1, 3, 0⟩, ⟨9, 2, 2, 0, 0⟩, ⟨1, 0, 1, 1⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨"g13", "mu1", "90e1cbf1280800a2cd6d5be586483b16a74242e6c2a4334e5653f8e6bf60b2a5", ⟨7, 5, 5, 0⟩, ⟨3, 2, 5, 0⟩, ⟨13, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨"g13", "mu2", "90e1cbf1280800a2cd6d5be586483b16a74242e6c2a4334e5653f8e6bf60b2a5", ⟨7, 5, 5, 0⟩, ⟨3, 2, 5, 0⟩, ⟨13, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨"g14", "mu1", "915f36f590679e3449cbd1600b01f0840f7c9d783042d999f875dcc7c1de9186", ⟨7, 5, 5, 0⟩, ⟨3, 2, 5, 0⟩, ⟨13, 2, 2, 0, 0⟩, ⟨1, 0, 1, 1⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨"g14", "mu2", "915f36f590679e3449cbd1600b01f0840f7c9d783042d999f875dcc7c1de9186", ⟨7, 5, 5, 0⟩, ⟨3, 2, 5, 0⟩, ⟨13, 2, 2, 0, 0⟩, ⟨1, 0, 1, 1⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨"g15", "mu1", "5583db79e2f6eb93504d021111013b052c03addb771e6974cc3129afe2afdb79", ⟨7, 5, 5, 0⟩, ⟨3, 2, 5, 0⟩, ⟨13, 2, 2, 0, 0⟩, ⟨1, 0, 1, 1⟩, ⟨0, 0, 0, 0⟩⟩,
  ⟨"g15", "mu2", "5583db79e2f6eb93504d021111013b052c03addb771e6974cc3129afe2afdb79", ⟨7, 5, 5, 0⟩, ⟨3, 2, 5, 0⟩, ⟨13, 2, 2, 0, 0⟩, ⟨1, 0, 1, 1⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨"g16", "mu1", "ca9e50ac7e2e5be76e72d711e3b8c8c744a090d395c8dff14b66c1c2688926aa", ⟨2, 1, 1, 0⟩, ⟨2, 1, 2, 0⟩, ⟨2, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨"g16", "mu2", "ca9e50ac7e2e5be76e72d711e3b8c8c744a090d395c8dff14b66c1c2688926aa", ⟨2, 1, 1, 0⟩, ⟨2, 1, 2, 0⟩, ⟨2, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨"g17", "mu1", "b27352fbbf2af89c8ca7a9155c26bc96bce412f33d277252605fa1cf51a6093c", ⟨1, 1, 1, 0⟩, ⟨2, 1, 1, 0⟩, ⟨1, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨"g17", "mu2", "b27352fbbf2af89c8ca7a9155c26bc96bce412f33d277252605fa1cf51a6093c", ⟨1, 1, 1, 0⟩, ⟨2, 1, 1, 0⟩, ⟨1, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨"g18", "mu1", "e6bc6ca663286595a56dd345c79868230b90b1e222bde1adf57fbb45365c5286", ⟨1, 1, 1, 0⟩, ⟨2, 1, 1, 0⟩, ⟨1, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩⟩,
  ⟨"g18", "mu2", "e6bc6ca663286595a56dd345c79868230b90b1e222bde1adf57fbb45365c5286", ⟨1, 1, 1, 0⟩, ⟨2, 1, 1, 0⟩, ⟨1, 2, 2, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, 0, 1, 0⟩⟩
]

private def total (f : Run → Nat) := (runs.map f).sum

private def graphs (measure : String) :=
  ((runs.filter (fun r => r.measure == measure)).map (fun r => (r.genesis, r.transitionDigest)))

theorem accepted_identifications :
    total (·.minima.accepted) = 288 ∧ total (·.minima.withRule) = 218 ∧
    total (·.minima.onlyRule) = 164 ∧ total (·.minima.withFreshForm) = 0 ∧
    graphs "mu1" = graphs "mu2" := by decide

theorem bounded_branches :
    runs.length = 38 ∧ total (·.branches.leaves) = 210 ∧
    runs.all (fun r => r.branches.badLeaves == 0 &&
      r.branches.longest < r.branches.dataSize) = true := by decide

theorem reversal_minima :
    total (·.reversals.orbits) = 544 ∧
    runs.all (fun r => r.reversals.leastCost == 2 && r.reversals.greatestCost == 2 &&
      r.reversals.missingFresh == 0 && r.reversals.onRuled == 0) = true := by decide

theorem preserved_separations :
    runs.length = 38 ∧ runs.all (fun r => r.persistent.nodes == 1 &&
      r.persistent.edgesFromRoot == 0 && r.persistent.terminalRefusal == 1) = true ∧
    total (·.persistent.freePairRefusals) = 14 := by decide

/-- Binary relation on g05's three original data. Index 3*i+j encodes (i,j). -/
private def g05 (cell : Nat) := cell == 4 || cell == 5

private def equalAt01 (r : Nat → Bool) := [0,1,2].all fun k =>
  (r k == r (3+k)) && (r (3*k) == r (3*k+1))

/-- Sentinel 9 gives a missing insertion, including the zero-insertion case. -/
theorem g05_two_insertions :
    (List.range 10).all (fun a => (List.range 10).all (fun b =>
      !equalAt01 (fun k => g05 k || k == a || k == b))) = true := by decide

theorem alternating_exhaustion :
    runs.length = 38 ∧ total (·.alternating.freshData) = 0 ∧
    total (·.alternating.fallingEdges) = 0 ∧ total (·.alternating.hasFlatCycle) = 18 ∧
    total (·.alternating.flatWithoutNewSaturation) = 0 := by decide

end Reasoning.GradeThree.Identification
