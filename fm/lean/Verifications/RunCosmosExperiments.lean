import Aleph.«0.5.0.0.0.QubitReadout»
import Aleph.«0.5.1.0.0.TorusReadoutCost»
import Aleph.«0.6.2.0.0.ZoneStationarity»
import Aleph.«0.4.1.2.0.RelativeClocks»
import Lean.Data.Json

open Lean Aleph

private def fraction (x : Rat) : Json := toJson (x.num, x.den)

private def prepare (p : QubitReadout.Preparation) : Json := Id.run do
  let (z0,z1) := QubitReadout.zReport p
  let outcomes := [false,true].flatMap fun oneZ =>
    [false,true].map fun minusX =>
      let z := if oneZ then QubitReadout.zOne else QubitReadout.zZero
      let state := QubitReadout.matrix p
      let x := if minusX then QubitReadout.matrix .minus else QubitReadout.matrix .plus
      fraction (QubitReadout.probability x ((z.mul state).mul z))
  return Json.mkObj [
    ("z", toJson [fraction z0,fraction z1]),
    ("x", fraction (QubitReadout.xNeed p)),
    ("afterZ", fraction (QubitReadout.probability (QubitReadout.matrix .plus)
      (QubitReadout.dephase (QubitReadout.matrix p)))),
    ("jointZX", toJson outcomes),
    ("unfunded", toJson (InstrumentReports.acquire QubitReadout.read (QubitReadout.plan 0) p).length),
    ("paid", toJson ((InstrumentReports.acquire QubitReadout.read (QubitReadout.plan 1) p).map fraction))]

private def torusRow (i : Nat) : Json :=
  let e := MajoranaReadoutObstructions.natToE8 i
  let syndrome := MajoranaReadoutObstructions.d1 e
  let label := MajoranaReadoutObstructions.loops e
  toJson [syndrome.b0, syndrome.b1, syndrome.b2, syndrome.b3, label.1, label.2]

def main : IO Unit := do
  let clock := CyclePeriod.threeValues 2 (-3) 1
  let flat := ZoneStationarity.hingeReadings ZoneStationarity.flatPair
  let mixed := ZoneStationarity.hingeReadings WitnessedDifference.BoxReggeAction.mixedTable
  let payload := Json.mkObj [
    ("qubits", toJson [prepare .plus, prepare .minus]),
    ("edgeRecords", toJson ((List.range 256).map torusRow)),
    ("hinges", toJson [flat,mixed]),
    ("clock", toJson [RelativeClocks.circuit clock 10,
      RelativeClocks.circuit CyclePeriod.twistedOneCochain 10])]
  IO.println payload.compress
