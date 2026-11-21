import Std

namespace Reasoning.GradeOne.FrameIntegrity
abbrev W := BitVec 32

def step (x : W) := (x >>> (1 : Nat)) ^^^ (if x.getLsbD 0 then 0xedb88320 else 0)

private theorem lost_bit (x : W) : (step x).getLsbD 31 = x.getLsbD 0 := by
  have top : x.getLsbD 32 = false := BitVec.getLsbD_of_ge _ _ (Nat.le_refl _)
  unfold step
  cases x.getLsbD 0 <;> simp only [Bool.false_eq_true, if_false, if_true, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight] <;> rw [show 1+31=32 by decide,top] <;> rfl

private theorem injective_step {x y : W} (h : step x = step y) : x=y := by
  have low := (lost_bit x).symm.trans ((congrArg (fun z : W => z.getLsbD 31) h).trans (lost_bit y))
  unfold step at h
  rw [low] at h
  have shift := (BitVec.xor_left_inj _).mp h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  cases j with
  | zero => exact low
  | succ j => simpa [Nat.add_comm] using congrArg (fun z : W => z.getLsbD j) shift

private theorem injective_steps {x y : W} (n : Nat) (h : Nat.repeat step n x = Nat.repeat step n y) : x=y := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (injective_step h)

def feed (s : W) (b : BitVec 8) := Nat.repeat step 8 (s ^^^ b.setWidth 32)

private theorem injective_suffix (xs : List (BitVec 8)) {s t : W}
    (h : xs.foldl feed s = xs.foldl feed t) : s=t := by
  induction xs generalizing s t with
  | nil => exact h
  | cons b bs ih => exact (BitVec.xor_left_inj _).mp (injective_steps 8 (ih h))

-- OWE-4253
theorem frame_integrity (before afterBytes : List (BitVec 8)) (s : W) (a b : BitVec 8) (diff : a ≠ b) :
    (before ++ a::afterBytes).foldl feed s ≠ (before ++ b::afterBytes).foldl feed s ∧
    (∀ chunks : List (List (BitVec 8)),
        chunks.flatten.foldl feed s = chunks.foldl (fun z xs => xs.foldl feed z) s) ∧
    (∀ c : W, ∀ bit : Fin 32, c ^^^ (1#32 <<< bit.val) ≠ c) ∧
    124*8 + 4*8 = 1024 ∧ (List.range' 1 127).length = 127 := by
  refine ⟨?_,?_,?_,rfl,by simp⟩
  · intro h
    simp only [List.foldl_append,List.foldl_cons] at h
    have widened := (BitVec.xor_right_inj _).mp (injective_steps 8 (injective_suffix afterBytes h))
    apply diff
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have bound : j < 32 := Nat.lt_trans hj (by decide : 8 < 32)
    simpa [bound] using congrArg (fun t : W => t.getLsbD j) widened
  · intro chunks
    induction chunks generalizing s with
    | nil => rfl
    | cons c cs ih => simp only [List.flatten_cons,List.foldl_append,List.foldl_cons,ih]

  · intro c bit h
    have nonzero : ∀ i : Fin 32, (1#32 <<< i.val) ≠ 0 := by decide
    apply nonzero bit
    apply (BitVec.xor_right_inj c).mp
    simpa using h

end Reasoning.GradeOne.FrameIntegrity
