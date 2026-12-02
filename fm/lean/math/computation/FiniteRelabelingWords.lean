import WitnessedDifference.PresentationIdentity
import computation.ReachCertificate

/-! OWE-350: words of indexed transpositions on explicitly enumerated
finite carriers and readouts. The operation alphabet, enumeration and point
interpreter are supplied. Retain the distinction from a native R7 identity
judgment on arbitrary set-valued presentations. -/

namespace OmegaCodex.Computation.FiniteRelabelingWords

open WitnessedDifference.FamilyClosureNaturality
open OmegaCodex.Computation.Rewriting

def exchange {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

private theorem self_inverse {n : Nat} (a b x : Fin n) :
    exchange a b (exchange a b x) = x := by
  by_cases ha : x = a
  · subst x
    by_cases same : b = a <;> simp [exchange, same]
  · by_cases hb : x = b
    · subst x
      simp [exchange, ha]
    · simp [exchange, ha, hb]

def transposition {n : Nat} (a b : Fin n) : Bij (Fin n) (Fin n) :=
  ⟨exchange a b, exchange a b, self_inverse a b, self_inverse a b⟩

/-- Append a swap to a chronological instruction sequence. -/
inductive Word (n : Nat) where
  | empty
  | snoc (prior : Word n) (a b : Fin n)
  deriving DecidableEq

def decode {n : Nat} : Word n → Bij (Fin n) (Fin n)
  | .empty => Bij.rfl' _
  | .snoc prior a b => (decode prior).trans (transposition a b)

def size {n : Nat} : Word n → Nat
  | .empty => 0
  | .snoc w _ _ => size w + 1

/-- Install the point images one at a time. The previous word already gets
the tail right; exchange two output labels only if the head needs repair. -/
def encodeOn {n : Nat} (p : Bij (Fin n) (Fin n)) : List (Fin n) → Word n
  | [] => .empty
  | x :: xs =>
    let prior := encodeOn p xs
    let a := (decode prior).fwd x
    let b := p.fwd x
    if a = b then prior else .snoc prior a b

private theorem injective_fwd {A B : Type} (p : Bij A B) : Function.Injective p.fwd := by
  intro x y h
  simpa only [p.bwd_fwd] using congrArg p.bwd h

theorem encodeOn_correct {n : Nat} (p : Bij (Fin n) (Fin n)) (xs : List (Fin n)) :
    ∀ y ∈ xs, (decode (encodeOn p xs)).fwd y = p.fwd y := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    unfold encodeOn
    by_cases h : (decode (encodeOn p xs)).fwd x = p.fwd x
    · simp only [h, if_true]
      rcases List.mem_cons.mp hy with rfl | hm
      · exact h
      · exact ih _ hm
    · simp only [h, if_false, decode, Bij.trans, transposition]
      by_cases same : y = x
      · subst y; simp [exchange]
      · have hm := (List.mem_cons.mp hy).resolve_left same
        have left := (injective_fwd (decode (encodeOn p xs))).ne same
        have right := (injective_fwd p).ne same
        have left' : p.fwd y ≠ (decode (encodeOn p xs)).fwd x := (ih y hm) ▸ left
        simp [exchange, ih y hm, left', right]

theorem encodeOn_size {n : Nat} (p : Bij (Fin n) (Fin n)) (xs : List (Fin n)) :
    size (encodeOn p xs) ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [encodeOn, List.length_cons]
    split
    · omega
    · change size (encodeOn p xs) + 1 ≤ xs.length + 1; omega

def encode {n : Nat} (p : Bij (Fin n) (Fin n)) : Word n := encodeOn p (List.finRange n)

theorem decode_encode {n : Nat} (p : Bij (Fin n) (Fin n)) : decode (encode p) = p :=
  WitnessedDifference.PresentationIdentity.Bij.ext
    (funext fun x => encodeOn_correct p _ x (List.mem_finRange x))

theorem encode_size {n : Nat} (p : Bij (Fin n) (Fin n)) : size (encode p) ≤ n := by
  simpa [encode] using encodeOn_size p (List.finRange n)

/-- These two sorts may have different sizes. The same finite enumeration of
each sort is used at source and target. -/
structure Maps (n m : Nat) where
  carrier : Word n
  readout : Word m

def encodeIso {P Q : DiffObs (Fin n) (Fin m)} (K : PresIso P Q) : Maps n m :=
  ⟨encode K.car, encode K.res⟩

def Keeps (P Q : DiffObs (Fin n) (Fin m)) (w : Maps n m) : Prop :=
  (∀ x y, (decode w.readout).fwd (P.delta x y) =
    Q.delta ((decode w.carrier).fwd x) ((decode w.carrier).fwd y)) ∧
  (∀ r, P.Zero r ↔ Q.Zero ((decode w.readout).fwd r))

instance (P Q : DiffObs (Fin n) (Fin m)) [DecidablePred P.Zero] [DecidablePred Q.Zero]
    (w : Maps n m) : Decidable (Keeps P Q w) := by unfold Keeps; infer_instance

/-- The decoder checks binary outputs and zero preservation over *all* readout
symbols. Decidable zero tests are part of the supplied table interface. -/
def checkedDecode (P Q : DiffObs (Fin n) (Fin m)) [DecidablePred P.Zero] [DecidablePred Q.Zero]
    (w : Maps n m) : Option (PresIso P Q) :=
  if h : Keeps P Q w then some ⟨decode w.carrier, decode w.readout, h.1, h.2⟩ else none

theorem checkedDecode_encode {P Q : DiffObs (Fin n) (Fin m)}
    [DecidablePred P.Zero] [DecidablePred Q.Zero] (K : PresIso P Q) :
    checkedDecode P Q (encodeIso K) = some K := by
  have keep : Keeps P Q (encodeIso K) := by
    simpa only [Keeps, encodeIso, decode_encode] using And.intro K.delta_transport K.zero_transport
  unfold checkedDecode
  rw [dif_pos keep]
  congr 1
  apply WitnessedDifference.PresentationIdentity.PresIso.ext <;> simp [encodeIso, decode_encode]

/-- A point has the data marker 0 and a value. Each swap instruction has two
positive labels and precedes the point program for its operand. -/
def program {n : Nat} : Word n → Fin n → ReachCertificate.Word
  | .empty, x => [0, x.val]
  | .snoc w a b, x => [a.val+1,b.val+1] ++ program w x

/-- Uniform evaluated-point rule schema for a fixed alphabet size. Its finite
table is fixed before a presentation pair or a word is selected. -/
def pointRules (n : Nat) : ReachCertificate.Rules :=
  (List.finRange n).flatMap fun a => (List.finRange n).flatMap fun b =>
    (List.finRange n).map fun x => ([a.val+1,b.val+1,0,x.val],[0,(exchange a b x).val])

private theorem point_step (a b x : Fin n) :
    Step (inRules (pointRules n)) [a.val+1,b.val+1,0,x.val] [0,(exchange a b x).val] := by
  refine ⟨[],[],[a.val+1,b.val+1,0,x.val],[0,(exchange a b x).val],?_,rfl,rfl⟩
  exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
    List.mem_flatMap.mpr ⟨b, List.mem_finRange b, List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩⟩⟩

theorem program_reaches (w : Word n) (x : Fin n) :
    Reach (inRules (pointRules n)) (program w x) [0,((decode w).fwd x).val] := by
  induction w with
  | empty => exact .refl _
  | snoc w a b ih =>
    have underHeads := ih.context [a.val+1,b.val+1] []
    simp only [List.append_nil] at underHeads
    exact .tail underHeads (point_step a b ((decode w).fwd x))

theorem point_certificate (p : Bij (Fin n) (Fin n)) (x : Fin n) :
    ∃ c, ReachCertificate.checkWord (ReachCertificate.encodeInput (pointRules n)
      (program (encode p) x) [0,(p.fwd x).val] c) = true := by
  apply ReachCertificate.checkWord_complete
  simpa only [decode_encode] using program_reaches (encode p) x

private theorem rule_shape {l r : ReachCertificate.Word}
    (h : inRules (pointRules n) l r) :
    ∃ a b x : Fin n, l = [a.val+1,b.val+1,0,x.val] ∧ r = [0,(exchange a b x).val] := by
  rcases List.mem_flatMap.mp h with ⟨a,_,h⟩
  rcases List.mem_flatMap.mp h with ⟨b,_,h⟩
  rcases List.mem_map.mp h with ⟨x,_,h⟩
  cases h
  exact ⟨a,b,x,rfl,rfl⟩

/-- Preserve value for one rewrite at any offset in a well-formed compiled word. -/
private theorem replace_preserves {n : Nat} (w : Word n) (x : Fin n)
    (pre post : ReachCertificate.Word) (a b z : Fin n)
    (h : program w x = pre ++ [a.val+1,b.val+1,0,z.val] ++ post) :
    ∃ w' x', pre ++ [0,(exchange a b z).val] ++ post = program w' x' ∧
      (decode w').fwd x' = (decode w).fwd x := by
  induction w generalizing pre with
  | empty =>
    have lengths := congrArg List.length h
    exfalso
    simp only [program, List.length_append, List.length_cons, List.length_nil] at lengths
    omega
  | snoc w c d ih =>
    cases pre with
    | nil =>
      cases w with
      | empty =>
        simp [program] at h
        rcases h with ⟨hc,hd,hx,hs⟩
        cases Fin.ext hc
        cases Fin.ext hd
        cases Fin.ext hx
        subst post
        exact ⟨.empty,_,rfl,rfl⟩
      | snoc w e f =>
        simp [program] at h
    | cons e tail =>
      cases tail with
      | nil =>
        cases w with
        | empty =>
          have bad := congrArg (fun v => v[2]?) h
          change (some 0 : Option Nat) = some (b.val+1) at bad
          cases bad
        | snoc w g j =>
          have bad := congrArg (fun v => v[3]?) h
          change (some (j.val+1) : Option Nat) = some 0 at bad
          cases bad
      | cons f pre =>
        simp only [program, List.cons_append, List.nil_append, List.cons.injEq] at h
        rcases h with ⟨hc,hd,rest⟩
        rcases ih pre rest with ⟨v,y,hv,hy⟩
        refine ⟨.snoc v c d,y,?_,congrArg (exchange c d) hy⟩
        simp only [program, List.cons_append, List.nil_append, ←hc, ←hd, hv]

/-- Result of any rewrite of an encoded point computation. -/
private theorem step_preserves {w : Word n} {x : Fin n} {out : ReachCertificate.Word}
    (h : Step (inRules (pointRules n)) (program w x) out) :
    ∃ w' x', out = program w' x' ∧ (decode w').fwd x' = (decode w).fwd x := by
  rcases h with ⟨pre,post,l,r,rule,hs,rfl⟩
  rcases rule_shape rule with ⟨a,b,z,rfl,rfl⟩
  exact replace_preserves w x pre post a b z hs

private theorem reach_preserves {w : Word n} {x : Fin n} {out : ReachCertificate.Word}
    (h : Reach (inRules (pointRules n)) (program w x) out) :
    ∃ w' x', out = program w' x' ∧ (decode w').fwd x' = (decode w).fwd x := by
  induction h with
  | refl => exact ⟨w,x,rfl,rfl⟩
  | tail _ hs ih =>
    obtain ⟨v,y,rfl,hy⟩ := ih
    obtain ⟨v',y',hv',hy'⟩ := step_preserves hs
    exact ⟨v',y',hv',hy'.trans hy⟩

/-- For the entire fixed rule table, even a different certificate or a
different rewrite offset cannot send a compiled program to a wrong point. -/
theorem checked_point_iff (w : Word n) (x y : Fin n) :
    (∃ c, ReachCertificate.checkWord (ReachCertificate.encodeInput (pointRules n)
      (program w x) [0,y.val] c) = true) ↔ (decode w).fwd x = y := by
  constructor
  · rintro ⟨c,h⟩
    rcases reach_preserves (ReachCertificate.checkWord_sound h) with ⟨v,z,hv,hz⟩
    cases v with
    | empty =>
      have hy : y = z := Fin.ext (by simpa [program] using hv)
      exact hz.symm.trans hy.symm
    | snoc v a b =>
      have bad := congrArg List.head? hv
      change (some 0 : Option Nat) = some (a.val+1) at bad
      cases bad
  · rintro rfl
    exact ReachCertificate.checkWord_complete (program_reaches w x)

/-- The two noncommuting readout swaps from the S3 control compiled for a
single input point. Rule 25 acts at offset 2, then rule 46 at offset 0.
Reversing their replay order or changing the claimed output fails. -/
def spareSwaps : Word 4 := .snoc (.snoc .empty 1 2) 2 3

theorem spare_readout_replay :
    (decode spareSwaps).fwd 1 = 3 ∧
    ReachCertificate.checkWord (ReachCertificate.encodeInput (pointRules 4)
      (program spareSwaps 1) [0,3] [(25,2),(46,0)]) = true ∧
    ReachCertificate.checkWord (ReachCertificate.encodeInput (pointRules 4)
      (program spareSwaps 1) [0,3] [(46,0),(25,2)]) = false ∧
    ReachCertificate.checkWord (ReachCertificate.encodeInput (pointRules 4)
      (program spareSwaps 1) [0,2] [(25,2),(46,0)]) = false := by
  set_option maxRecDepth 50000 in decide

#print axioms checked_point_iff
#print axioms spare_readout_replay
#print axioms encodeOn_correct
#print axioms decode_encode
#print axioms encode_size
#print axioms checkedDecode_encode
#print axioms program_reaches
#print axioms point_certificate

end OmegaCodex.Computation.FiniteRelabelingWords
