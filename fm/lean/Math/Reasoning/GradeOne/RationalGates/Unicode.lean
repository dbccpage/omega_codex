/-! Scalar order on Lean strings, read from their valid UTF-8 bytes. -/

namespace Reasoning.GradeOne.RationalGates

/-- Read the pending continuation bytes into a base-64 accumulator.
    The caller supplies a valid UTF-8 encoding. -/
private def decodeFrom (pending acc : Nat) : List UInt8 → List Char
  | [] => []
  | byte :: rest =>
    let n := byte.toNat
    if pending = 0 then
      if n < 128 then Char.ofNat n :: decodeFrom 0 0 rest
      else if n < 224 then decodeFrom 1 (n - 192) rest
      else if n < 240 then decodeFrom 2 (n - 224) rest
      else decodeFrom 3 (n - 240) rest
    else
      let value := acc * 64 + (n - 128)
      if pending = 1 then Char.ofNat value :: decodeFrom 0 0 rest
      else decodeFrom (pending - 1) value rest

private theorem decodeAscii (a : UInt8) (tail : List UInt8) (h : a.toNat < 128) :
    decodeFrom 0 0 (a :: tail) = Char.ofNat a.toNat :: decodeFrom 0 0 tail := by
  simp [decodeFrom, h]

private theorem decodeTwo (a b : UInt8) (tail : List UInt8) (h : 128 ≤ a.toNat) (h' : a.toNat < 224) :
    decodeFrom 0 0 (a :: b :: tail) =
      Char.ofNat ((a.toNat - 192) * 64 + (b.toNat - 128)) :: decodeFrom 0 0 tail := by
  simp [decodeFrom, Nat.not_lt.mpr h, h']

private theorem decodeThree (a b c : UInt8) (tail : List UInt8) (h : 224 ≤ a.toNat) (h' : a.toNat < 240) :
    decodeFrom 0 0 (a :: b :: c :: tail) = Char.ofNat
      (((a.toNat - 224) * 64 + (b.toNat - 128)) * 64 + (c.toNat - 128)) :: decodeFrom 0 0 tail := by
  simp [decodeFrom, show ¬a.toNat < 128 by omega, Nat.not_lt.mpr h, h']

private theorem decodeFour (a b c d : UInt8) (tail : List UInt8) (h : 240 ≤ a.toNat) :
    decodeFrom 0 0 (a :: b :: c :: d :: tail) = Char.ofNat
      ((((a.toNat - 240) * 64 + (b.toNat - 128)) * 64 + (c.toNat - 128)) * 64 + (d.toNat - 128)) ::
      decodeFrom 0 0 tail := by
  simp [decodeFrom, show ¬a.toNat < 128 by omega, show ¬a.toNat < 224 by omega, Nat.not_lt.mpr h]

local macro "utf8_arith" : tactic =>
  `(tactic| (simp only [UInt8.toNat_ofNat', Nat.reducePow]; omega))

private theorem decodeChar_append (c : Char) (tail : List UInt8) :
    decodeFrom 0 0 (String.utf8EncodeChar c ++ tail) = c :: decodeFrom 0 0 tail := by
  have valid : c.val.toNat < 0xd800 ∨ 0xdfff < c.val.toNat ∧ c.val.toNat < 0x110000 := c.valid
  simp only [String.utf8EncodeChar]
  split <;> (try split) <;> (try split) <;> simp only [List.cons_append, List.nil_append]
  all_goals
    first
    | rw [decodeAscii _ _ (by utf8_arith)]
    | rw [decodeTwo _ _ _ (by utf8_arith)
        (by utf8_arith)]
    | rw [decodeThree _ _ _ _ (by utf8_arith)
        (by utf8_arith)]
    | rw [decodeFour _ _ _ _ _ (by utf8_arith)]
    apply congrArg (fun x => x :: decodeFrom 0 0 tail)
    apply Eq.trans (b := Char.ofNat c.val.toNat) _ (Char.ofNat_toNat c)
    apply congrArg Char.ofNat
    utf8_arith

def scalars (s : String) : List Char := decodeFrom 0 0 s.toByteArray.data.toList

theorem scalars_of_encoding (s : String) (cs : List Char)
    (encoding : s.toByteArray = cs.utf8Encode) : scalars s = cs := by
  have decode (xs : List Char) : decodeFrom 0 0 (xs.flatMap String.utf8EncodeChar) = xs := by
    induction xs with
    | nil => rfl
    | cons c xs ih => simp only [List.flatMap_cons, decodeChar_append, ih]
  simpa [scalars, encoding, List.utf8Encode] using decode cs

theorem scalars_encode (s : String) : (scalars s).utf8Encode = s.toByteArray := by
  obtain ⟨cs, h⟩ := s.isValidUTF8
  rw [scalars_of_encoding s cs h, h]

def nameLT (a b : String) : Prop := scalars a < scalars b

theorem nameLT_of_encoding {a b : String} {xs ys : List Char}
    (ha : a.toByteArray = xs.utf8Encode) (hb : b.toByteArray = ys.utf8Encode) :
    nameLT a b ↔ xs < ys := by
  rw [nameLT, scalars_of_encoding a xs ha, scalars_of_encoding b ys hb]

instance (a b : String) : Decidable (nameLT a b) :=
  inferInstanceAs (Decidable (scalars a < scalars b))

end Reasoning.GradeOne.RationalGates
