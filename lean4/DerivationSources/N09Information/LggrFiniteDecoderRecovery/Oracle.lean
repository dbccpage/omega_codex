import DecoderRecovery
namespace LggrDecoderOracle
open LggrFiniteDecoderRecovery OmegaCodex.RetentionAndRefusal
 def observe (n code variant : Nat) : IO Unit := do
  let p := fun i : Nat => ((code / 6^i)%6)/2
  let q := fun i : Nat => (code / 6^i)%2
  let base := List.range n
  let H := match variant with | 0 => base | 1 => base.reverse | _ => base ++ base
  letI : Decidable (CollisionOn H p q) := inferInstanceAs (Decidable (∃ x ∈ H, ∃ y ∈ H, p x = p y ∧ q x ≠ q y))
  let bad := decide (CollisionOn H p q)
  let ds := (List.range 4).map (fun a => if bad then (-2 : Int) else match decodeFin H p (fun i => some (q i)) none a with | none => -1 | some v => Int.ofNat v)
  IO.println s!"{n} {code} {variant} {bad} {ds[0]!} {ds[1]!} {ds[2]!} {ds[3]!}"
 def run : IO Unit := do
  for n in List.range 6 do
   for code in List.range (6^n) do
    for v in List.range 3 do observe n code v
#eval run
end LggrDecoderOracle
