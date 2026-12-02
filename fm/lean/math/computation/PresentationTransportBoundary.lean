import computation.ReachCertificate
import WitnessedDifference.WitnessedUnivalencePrice

/-! OWE-350. The input word retains its certificate. A fixed one-rule fragment
admits a unary certificate language. Two transport interpretations satisfy
concatenation on this language. Supplying the flip interpretation and the
two-step cancellation relation gives both round trips for the XOR fixture. -/

namespace OmegaCodex.Computation.PresentationTransportBoundary

open ReachCertificate
open WitnessedDifference.WitnessedIdentityGroupoid
open WitnessedDifference.WitnessedUnivalencePrice

/-- Recover all four fields before attempting to interpret the move indices. -/
def unpack (input : Word) : Option (Rules × Word × Word × List Move) := do
  let [er, s, t, ec] ← decodeWords input | none
  return (← decodeRules er, s, t, ← decodeCert ec)

theorem unpack_encode (rl : Rules) (s t : Word) (c : List Move) :
    unpack (encodeInput rl s t c) = some (rl, s, t, c) := by
  simp [unpack, encodeInput, decode_encodeWords, decode_encodeRules, decode_encodeCert]

/-- Changing the rule list after seeing the endpoints admits any requested pair. -/
theorem supplied_rule_accepts (s t : Word) :
    checkWord (encodeInput [(s, t)] s t [(0, 0)]) = true := by
  rw [checkWord_encodeInput, check_true_iff]
  have hp : stripPrefix s s = some [] :=
    (stripPrefix_eq_some_iff s s []).mpr (List.append_nil s).symm
  simp [run, applyMove, hp]

/-- The endpoints in these two receipts must match, as must the rule list. -/
theorem append_accepted {rl : Rules} {s m t : Word} {c d : List Move}
    (hc : check rl s m c = true) (hd : check rl m t d = true) :
    check rl s t (c ++ d) = true := by
  apply (check_true_iff ..).mpr
  rw [run_append, (check_true_iff ..).mp hc]
  exact (check_true_iff ..).mp hd

def token : Word := [0]
def loopRules : Rules := [(token, token)]
def generator : Move := (0, 0)

def spell : Nat → List Move
  | 0 => []
  | n + 1 => generator :: spell n

theorem spell_length (n : Nat) : (spell n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spell, ih]

theorem spell_append (m n : Nat) : spell m ++ spell n = spell (m + n) := by
  induction m with
  | zero => simp [spell]
  | succ m ih => simp [spell, ih, Nat.succ_add]

private theorem move_shape (m : Move) :
    applyMove loopRules token m = if m = generator then some token else none := by
  obtain ⟨i,k⟩ := m
  cases i with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [applyMove, loopRules, token, generator, stripPrefix]
  | succ i =>
    simp [applyMove, loopRules, generator]

theorem spell_runs (n : Nat) : run loopRules token (spell n) = some token := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [spell, run, move_shape] using ih

theorem accepted_iff_spell (c : List Move) :
    check loopRules token token c = true ↔ c = spell c.length := by
  rw [check_true_iff]
  constructor
  · induction c with
    | nil => intro _; rfl
    | cons m c ih =>
      simp only [run, move_shape]
      by_cases h : m = generator
      · subst m
        simpa [spell] using (fun h' => congrArg (List.cons generator) (ih h'))
      · simp [h]
  · intro h
    rw [h]
    exact spell_runs _

def parity : Nat → Bool
  | 0 => false
  | n + 1 => !(parity n)

def canonical : Bool → Nat
  | false => 0
  | true => 1

def action : Bool → WPath xorPres xorPres
  | false => idPath xorPres
  | true => xorNegPath

/-- The path classification owns the readout map as well as the carrier map. -/
theorem decode_encode_action (K : WPath xorPres xorPres) :
    action (parity (canonical (K.car.fwd false))) = K := by
  rcases xorPres_wpath_two_elements.2 K with h | h <;> rw [h] <;> rfl

/-- A syntactic congruence on the lengths of unary spellings. Cancellation is
an explicit extra path law, independent of the definition of action. -/
inductive Related : Nat → Nat → Prop where
  | refl (n) : Related n n
  | cancel (n) : Related (n+2) n
  | lift {n m} : Related n m → Related (n+1) (m+1)
  | symm {n m} : Related n m → Related m n
  | trans {n m k} : Related n m → Related m k → Related n k

theorem related_append {m n : Nat} (h : Related m n) (k : Nat) :
    Related (m+k) (n+k) ∧ Related (k+m) (k+n) := by
  have suffix : Related (m+k) (n+k) := by
    induction k with
    | zero => exact h
    | succ k ih => exact .lift ih
  exact ⟨suffix, by simpa [Nat.add_comm k] using suffix⟩

theorem normalize (n : Nat) : Related n (canonical (parity n)) := by
  induction n with
  | zero => exact .refl 0
  | succ n ih =>
    apply Related.trans (.lift ih)
    rw [parity]
    cases parity n with
    | false => exact .refl 1
    | true => exact .cancel 0

theorem related_preserves_parity {n m : Nat} (h : Related n m) : parity n = parity m := by
  induction h with
  | refl => rfl
  | cancel => simp [parity]
  | lift h ih => exact congrArg Bool.not ih
  | symm h ih => exact ih.symm
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Equal parity has a syntactic derivation via the two normal forms. -/
theorem related_iff_parity (m n : Nat) : Related m n ↔ parity m = parity n := by
  refine ⟨related_preserves_parity, fun h => ?_⟩
  have hm := normalize m
  rw [h] at hm
  exact hm.trans (normalize n).symm

theorem parity_add (m n : Nat) : parity (m+n) = (parity m ^^ parity n) := by
  induction m with
  | zero => simp [parity]
  | succ m ih =>
    rw [Nat.succ_add, parity, ih, parity]
    cases parity m <;> cases parity n <;> rfl

/-- A unary word reversed spells the same number of copies of its self-inverse
generator. Both concatenations with its inverse cancel to the empty word. -/
theorem cancel_with_reverse (n : Nat) :
    (spell n).reverse = spell n ∧ Related (n+n) 0 := by
  constructor
  · induction n with
    | zero => rfl
    | succ n ih =>
      rw [spell, List.reverse_cons, ih]
      change spell n ++ spell 1 = spell (n+1)
      exact spell_append n 1
  · apply (related_iff_parity ..).mpr
    rw [parity_add]
    cases parity n <;> rfl

theorem action_comp (a b : Bool) :
    action (a ^^ b) = compPath (action a) (action b) := by
  cases a <;> cases b <;>
    apply WitnessedDifference.PresentationIdentity.PresIso.ext <;>
    funext x <;> cases x <;> rfl

/-- Every accepted word carries its unique unary spelling. On that spelling
both interpretations compose; they disagree on the same accepted primitive.
The word checker alone has no term that chooses between them. -/
theorem two_interpretations :
    (∀ m n, action (parity (m+n)) = compPath (action (parity m)) (action (parity n))) ∧
    (∀ _m _n : Nat, action false = compPath (action false) (action false)) ∧
    check loopRules token token (spell 1) = true ∧ action (parity 1) ≠ action false := by
  refine ⟨fun m n => (congrArg action (parity_add m n)).trans (action_comp ..),
    fun _ _ => action_comp false false, (check_true_iff ..).mpr (spell_runs 1),
    xorPres_wpath_two_elements.1⟩

def encodeAction (K : WPath xorPres xorPres) : List Move := spell (canonical (K.car.fwd false))
def decodeAction (c : List Move) : WPath xorPres xorPres := action (parity c.length)

theorem encode_accepted (K : WPath xorPres xorPres) :
    check loopRules token token (encodeAction K) = true :=
  (check_true_iff ..).mpr (spell_runs _)

theorem decode_encode (K : WPath xorPres xorPres) : decodeAction (encodeAction K) = K := by
  simpa [encodeAction, decodeAction, spell_length] using decode_encode_action K

/-- The second round trip is a derivable cancellation on actual accepted
certificates. Unrelated move lists may have the same length; acceptance is
what excludes those lists from this statement. -/
theorem encode_decode {c : List Move} (hc : check loopRules token token c = true) :
    ∃ n m, c = spell n ∧ encodeAction (decodeAction c) = spell m ∧ Related m n := by
  refine ⟨c.length, canonical (parity c.length), (accepted_iff_spell c).mp hc, ?_,
    (normalize _).symm⟩
  unfold encodeAction decodeAction
  cases parity c.length <;> rfl

theorem bit_only_cannot_decode :
    ¬ ∃ D : Bool → WPath xorPres xorPres, ∀ K : WPath xorPres xorPres,
      D (check loopRules token token (encodeAction K)) = K := by
  rintro ⟨D, h⟩
  have hid := h (idPath xorPres)
  have hflip := h xorNegPath
  rw [encode_accepted] at hid hflip
  exact xorPres_wpath_two_elements.1 (hflip.symm.trans hid)

/-- Interpreter entry point on the fixed rule list and endpoints. Only an
accepted spelling can contribute its parity to the XOR interpretation. -/
def acceptedAction (c : List Move) : Option (WPath xorPres xorPres) :=
  if check loopRules token token c then some (decodeAction c) else none

theorem acceptedAction_some_iff (c : List Move) (K : WPath xorPres xorPres) :
    acceptedAction c = some K ↔ check loopRules token token c = true ∧ decodeAction c = K := by
  cases h : check loopRules token token c <;> simp [acceptedAction, h]

theorem acceptedAction_roundtrip (K : WPath xorPres xorPres) :
    acceptedAction (encodeAction K) = some K :=
  (acceptedAction_some_iff ..).mpr ⟨encode_accepted _, decode_encode _⟩

/-- Length alone assigns a flip to this malformed move. The checked
interpreter rejects it because there is no rule at index one. -/
theorem absent_rule_rejected :
    decodeAction [(1, 0)] = xorNegPath ∧ acceptedAction [(1, 0)] = none := by
  exact ⟨rfl, rfl⟩

#print axioms acceptedAction_some_iff
#print axioms acceptedAction_roundtrip
#print axioms absent_rule_rejected
#print axioms unpack_encode
#print axioms supplied_rule_accepts
#print axioms append_accepted
#print axioms accepted_iff_spell
#print axioms related_append
#print axioms related_iff_parity
#print axioms cancel_with_reverse
#print axioms related_preserves_parity
#print axioms two_interpretations
#print axioms encode_accepted
#print axioms decode_encode
#print axioms encode_decode
#print axioms bit_only_cannot_decode

end OmegaCodex.Computation.PresentationTransportBoundary
