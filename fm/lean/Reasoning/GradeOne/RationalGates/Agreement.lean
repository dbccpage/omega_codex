import Reasoning.GradeOne.RationalGates.Constructive

namespace Reasoning.GradeOne.RationalGates

open WitnessedDifference.FiniteHermitianization

private theorem q_normalize (n : Int) (d : Nat) (nz : d ≠ 0) :
    q (_root_.Rat.normalize n d nz) = Q.mk ⟨n, (d : Int), Int.natCast_pos.mpr (Nat.pos_of_ne_zero nz)⟩ := by
  let r := _root_.Rat.normalize n d nz
  obtain ⟨g, _, hn, hd⟩ := _root_.Rat.normalize_num_den' n d nz
  apply Quotient.sound
  change r.num * (d : Int) = n * r.den
  calc
    _ = r.num * ((r.den * g : Nat) : Int) := congrArg (fun k : Nat => r.num * (k : Int)) hd
    _ = (r.num * g) * r.den := by simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = _ := congrArg (fun k : Int => k * r.den) hn.symm

theorem q_add (a b : _root_.Rat) : q (a + b) = q a + q b := by
  rw [_root_.Rat.add_def, q_normalize]
  simp only [q, Q.mk_add, RawRat.add, Int.natCast_mul]

theorem q_sub (a b : _root_.Rat) : q (a - b) = q a - q b := by
  rw [_root_.Rat.sub_def, q_normalize]
  simp only [q, Q.mk_sub, RawRat.sub, Int.natCast_mul]

theorem q_mul (a b : _root_.Rat) : q (a * b) = q a * q b := by
  rw [_root_.Rat.mul_def, q_normalize]
  simp only [q, Q.mk_mul, RawRat.mul, Int.natCast_mul]

theorem q_half : q _root_.half = half := by decide +kernel

theorem scalars_eq_toList (s : String) : scalars s = s.toList := by
  apply scalars_of_encoding
  exact congrArg String.toByteArray (String.ofList_toList (s := s)).symm

theorem nameLT_iff (a b : String) : nameLT a b ↔ a < b := by
  simp only [nameLT, scalars_eq_toList, String.lt_iff]

theorem admits_agrees (rMax eps : _root_.Rat) (cur cand : Gate) :
    admits rMax eps cur cand = _root_.admits rMax eps cur cand := by
  simp only [admits, _root_.admits, ← q_sub, ← lt_q]

theorem ratioAdmits_agrees (geom curv rMax : _root_.Rat) :
    ratioAdmits geom curv rMax = _root_.ratioAdmits geom curv rMax := by
  simp only [ratioAdmits, _root_.ratioAdmits, ← q_mul, ← le_q]

theorem passesGuards_agrees (curGeom candGeom candCurv rMax : _root_.Rat) :
    passesGuards curGeom candGeom candCurv rMax = _root_.passesGuards curGeom candGeom candCurv rMax := by
  simp only [passesGuards, _root_.passesGuards, ratioAdmits_agrees]

theorem liftAdmitted_agrees (dGeom dSat penalty : _root_.Rat) :
    liftAdmitted dGeom dSat penalty = _root_.liftAdmitted dGeom dSat penalty := by
  simp only [liftAdmitted, _root_.liftAdmitted, ← q_half, ← q_mul, ← q_add, ← lt_q]

theorem better_agrees (a b : Scored) : better a b = _root_.better a b := by
  simp only [better, _root_.better, nameLT_iff]

theorem select2_agrees (eps : _root_.Rat) (a b : Scored) : select2 eps a b = _root_.select2 eps a b := by
  simp only [select2, _root_.select2, ← q_add, ← le_q, better_agrees]

end Reasoning.GradeOne.RationalGates
