import AutoPFinite.Semantics
import AtpuC5Circuit
import Diagonalization

namespace Reasoning.FiniteProductObligations

-- OWE-4248. Each record has eight fields referring to the previous binding.
def expandedNodes : Nat → Nat
  | 0 => 1
  | n + 1 => 1 + 8 * expandedNodes n

theorem six_shared_records : expandedNodes 6 = 299593 := by decide

open AutoPFinite

-- OWE-4249
theorem sequential_sum_bounded (key : α → Result (Cell .nat)) (g : α → Cell .nat)
    (rows : List α) (acc v : Cell .nat)
    (hg : ∀ x ∈ rows, key x = .ok (g x)) (h : sumM key rows acc = .ok v) :
    v.val = acc.val + (rows.map fun x => (g x).val).sum ∧
      acc.val + (rows.map fun x => (g x).val).sum < 2^64 := by
  have eqn := sequential_sum_value key g rows acc v hg h
  exact ⟨eqn, eqn ▸ v.isLt⟩

theorem count_empty : type_of% @AutoPFinite.count_empty := @AutoPFinite.count_empty
theorem sum_empty : type_of% @AutoPFinite.sum_empty := @AutoPFinite.sum_empty
theorem minimum_empty : type_of% @AutoPFinite.minimum_empty := @AutoPFinite.minimum_empty
theorem minimum_success : type_of% @AutoPFinite.minimum_success := @AutoPFinite.minimum_success
theorem distinct_minimum_keys : type_of% @AutoPFinite.distinct_minimum_keys :=
  @AutoPFinite.distinct_minimum_keys

-- OWE-4250
theorem receiver_lowering : type_of% @AutoPFinite.receiver_lowering := @AutoPFinite.receiver_lowering
theorem receiver_value_preservation : type_of% @AutoPFinite.receiver_value_preservation :=
  @AutoPFinite.receiver_value_preservation

-- OWE-4255. The fixture runner compares this definition with fresh TSV translation.
open AtpuC5Circuit WitnessedDifference.EditableChordSquare

def generated (h01 h13 h32 h20 h03 u0 u1 u2 u3 : Bool) : List Bool :=
  let GND := false
  let g01 := u0 ^^ u1
  let g13 := u1 ^^ u3
  let g32 := u3 ^^ u2
  let g20 := u2 ^^ u0
  let g03 := u0 ^^ u3
  let r01 := h01 ^^ g01
  let r13 := h13 ^^ g13
  let r32 := h32 ^^ g32
  let r20 := h20 ^^ g20
  let r03 := h03 ^^ g03
  let tL := r01 ^^ r13
  let tR := r32 ^^ r20
  let sL := tL ^^ r03
  let sR := tR ^^ r03
  let sO := sL ^^ sR
  let NC := GND ^^ GND
  [r01, r13, r32, r20, r03, sL, sR, sO]

theorem netlist_matches (h : EdgeBits) (u : Labels) :
  generated h.e01 h.e13 h.e32 h.e20 h.e03 u.u0 u.u1 u.u2 u.u3 = bits (network h u) := by rfl

-- OWE-4256 through OWE-4259
theorem faces_independent : type_of% @AtpuC5Circuit.faces_independent := @AtpuC5Circuit.faces_independent
theorem outer_eq : type_of% @AtpuC5Circuit.outer_eq := @AtpuC5Circuit.outer_eq
theorem residuals_eq : type_of% @AtpuC5Circuit.residuals_eq := @AtpuC5Circuit.residuals_eq
theorem supplied_labels_iff : type_of% @AtpuC5Circuit.supplied_labels_iff := @AtpuC5Circuit.supplied_labels_iff

-- OWE-4263
theorem pigeonhole : type_of% @HigherOrderDiagonalization.pigeonhole := @HigherOrderDiagonalization.pigeonhole

-- OWE-4266. The interval and the table are part of the statement.
theorem missing_table_entries :
    ((List.range' 2 15).filter fun n => !([2,3,4,5,7,9,10,12,13,15,16] : List Nat).contains n) =
      [6,8,11,14] := by decide

end Reasoning.FiniteProductObligations
