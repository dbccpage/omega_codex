import computation.CheckSearchCost
import computation.PolyTimeClasses

/-!
# A counted certificate check as an NP verifier

Milestone 9 of `dag/derivations/08_spine/milestones/top_ten_milestones.md` (P versus NP:
search against checking), sub-derivation 2. New statements. Nothing is copied from a legacy
repository.

DER-191 (`Computation.PolyTimeClasses`) declares NP, relative to a cost model, as a language
with a polynomial witness bound and a polynomial verifier on pairs. DER-12900
(`Computation.CheckSearchCost`) counts the reach checker of DER-702: `checkC` returns the
Bool of `check` together with a unit count, at most `5 (N + 1)^3` when one `N` bounds the
rule count, the side lengths, the two words and the certificate.

This module puts that counted checker into one declared cost model on `List Bool`. A bit
string is a length-prefixed unary encoding of a rule list, a start, a target and a
certificate. The one program of the model runs `checkC` on a successful decode and returns
`[true]` exactly then. Its step count on an encoded input is the `checkC` count, so the
cubic budget of DER-12900 is a `PolyBounded` budget in the sense of DER-191, and the
checker language is in P of this model. The languages cut out by a supplied polynomial
witness bound are then in NP of this model, by the definition in DER-191.

The composition law of a cost model asks the one program to be a fixed point on its own
outputs. The bit string `[true]` is that fixed point: it is accepted at cost 1, and it is
not the encoding of any certificate (every encoding has length at least 4). It is not a
reach witness.

What this does not say. A reachable target need not have a certificate whose encoding is
at most the supplied polynomial of the instance; that length bound is OWE-10900. Nothing
here bears on P versus NP (OWE-51), on Cook–Levin (OWE-52), or on agreement with the
standard classes (OWE-62). The model is not a Turing-machine model (`tm_cost_model_laws`,
OWE-54).

Terms: Lean 4.33 core as host; the unit-cost model of DER-12900; the unary encoding below;
the composition token `[true]`. Rust replay: `code/rust/src/spine/certificate_verifier.rs`.
-/

namespace OmegaCodex.Computation.CertificateVerifier

open OmegaCodex.Computation.CheckSearchCost
open OmegaCodex.Computation.ReachCertificate
open OmegaCodex.Computation.Rewriting
open OmegaCodex.Computation.PolyTimeClasses hiding Word check

/-! ## 1. Unary encoding of the certificate input -/

/-- Self-delimiting unary: `n` is `n` times `false`, then `true`. -/
def encNat : Nat → List Bool
  | 0 => [true]
  | n + 1 => false :: encNat n

/-- Read one unary natural and leave the rest. -/
def decNat : List Bool → Option (Nat × List Bool)
  | [] => none
  | true :: rest => some (0, rest)
  | false :: rest =>
    match decNat rest with
    | none => none
    | some (n, r) => some (n + 1, r)

theorem decNat_enc : ∀ (n : Nat) (rest : List Bool), decNat (encNat n ++ rest) = some (n, rest)
  | 0, _ => rfl
  | n + 1, rest => by
    simp only [encNat, List.cons_append, decNat, decNat_enc n rest]

theorem encNat_length : ∀ n : Nat, (encNat n).length = n + 1
  | 0 => rfl
  | n + 1 => by simp only [encNat, List.length_cons, encNat_length n]

theorem decNat_len : ∀ {bits : List Bool} {n : Nat} {rest : List Bool},
    decNat bits = some (n, rest) → bits.length = n + 1 + rest.length
  | [], _, _, h => by cases h
  | true :: xs, n, rest, h => by
    simp only [decNat, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.length_cons, Nat.zero_add]
    exact Nat.add_comm _ _
  | false :: xs, n, rest, h => by
    simp only [decNat] at h
    cases hdec : decNat xs with
    | none => simp [hdec] at h
    | some p =>
      obtain ⟨m, r⟩ := p
      simp only [hdec, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ih := decNat_len hdec
      simp only [List.length_cons, ih]
      omega

/-- The marks of a word, each self-delimiting. -/
def encMarks : List Nat → List Bool
  | [] => []
  | a :: as => encNat a ++ encMarks as

/-- Read `n` unary naturals. -/
def decMarks : Nat → List Bool → Option (List Nat × List Bool)
  | 0, rest => some ([], rest)
  | n + 1, bits =>
    match decNat bits with
    | none => none
    | some (a, rest) =>
      match decMarks n rest with
      | none => none
      | some (as, rest') => some (a :: as, rest')

theorem decMarks_enc : ∀ (w : List Nat) (rest : List Bool),
    decMarks w.length (encMarks w ++ rest) = some (w, rest)
  | [], _ => rfl
  | a :: as, rest => by
    simp only [List.length_cons, encMarks, List.append_assoc, decMarks, decNat_enc,
      decMarks_enc as]

theorem decMarks_spec : ∀ (n : Nat) (bits : List Bool) (w : List Nat) (rest : List Bool),
    decMarks n bits = some (w, rest) → w.length = n ∧ rest.length ≤ bits.length
  | 0, _, w, rest, h => by
    simp only [decMarks, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | n + 1, bits, w, rest, h => by
    simp only [decMarks] at h
    cases h1 : decNat bits with
    | none => simp [h1] at h
    | some p =>
      obtain ⟨a, r1⟩ := p
      simp only [h1] at h
      cases h2 : decMarks n r1 with
      | none => simp [h2] at h
      | some q =>
        obtain ⟨as, r2⟩ := q
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ⟨hlen, hrest⟩ := decMarks_spec n r1 as r2 h2
        have hnat := decNat_len h1
        refine ⟨by simp [hlen], ?_⟩
        have : r1.length ≤ bits.length := by omega
        exact Nat.le_trans hrest this

/-- A word, as its length and then its marks. -/
def encList (w : List Nat) : List Bool := encNat w.length ++ encMarks w

/-- Read one word and leave the rest. -/
def decList (bits : List Bool) : Option (List Nat × List Bool) :=
  match decNat bits with
  | none => none
  | some (n, rest) => decMarks n rest

theorem decList_enc (w : List Nat) (rest : List Bool) :
    decList (encList w ++ rest) = some (w, rest) := by
  simp only [decList, encList, List.append_assoc, decNat_enc, decMarks_enc]

theorem decList_spec {bits : List Bool} {w : List Nat} {rest : List Bool}
    (h : decList bits = some (w, rest)) : w.length + rest.length ≤ bits.length := by
  unfold decList at h
  cases h1 : decNat bits with
  | none => simp [h1] at h
  | some p =>
    obtain ⟨n, r1⟩ := p
    simp only [h1] at h
    have ⟨hw, hr⟩ := decMarks_spec n r1 w rest h
    have hn := decNat_len h1
    omega

/-- Rule bodies: each rule is two words. -/
def encBodies : Rules → List Bool
  | [] => []
  | (l, r) :: rs => encList l ++ encList r ++ encBodies rs

/-- Read `n` rules. -/
def decBodies : Nat → List Bool → Option (Rules × List Bool)
  | 0, rest => some ([], rest)
  | n + 1, bits =>
    match decList bits with
    | none => none
    | some (l, r1) =>
      match decList r1 with
      | none => none
      | some (r, r2) =>
        match decBodies n r2 with
        | none => none
        | some (rs, r3) => some ((l, r) :: rs, r3)

theorem decBodies_enc : ∀ (RL : Rules) (extra : List Bool),
    decBodies RL.length (encBodies RL ++ extra) = some (RL, extra)
  | [], _ => rfl
  | (l, r) :: rs, extra => by
    simp only [List.length_cons, encBodies, List.append_assoc, decBodies, decList_enc,
      decBodies_enc rs]

theorem decBodies_spec : ∀ (n : Nat) (bits : List Bool) (RL : Rules) (rest : List Bool),
    decBodies n bits = some (RL, rest) →
      RL.length = n ∧ rest.length ≤ bits.length ∧
        ∀ p ∈ RL, p.1.length ≤ bits.length ∧ p.2.length ≤ bits.length
  | 0, _, RL, rest, h => by
    simp only [decBodies, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | n + 1, bits, RL, rest, h => by
    simp only [decBodies] at h
    cases hL : decList bits with
    | none => simp [hL] at h
    | some pL =>
      obtain ⟨l, r1⟩ := pL
      simp only [hL] at h
      cases hR : decList r1 with
      | none => simp [hR] at h
      | some pR =>
        obtain ⟨r, r2⟩ := pR
        simp only [hR] at h
        cases hB : decBodies n r2 with
        | none => simp [hB] at h
        | some pB =>
          obtain ⟨rs, r3⟩ := pB
          simp only [hB, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hls := decList_spec hL
          have hrs := decList_spec hR
          have ih := decBodies_spec n r2 rs r3 hB
          refine ⟨by simp [ih.1, List.length_cons], ?_, ?_⟩
          · have hr2 : r2.length ≤ bits.length := by omega
            exact Nat.le_trans ih.2.1 hr2
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · show l.length ≤ bits.length ∧ r.length ≤ bits.length
              exact ⟨by omega, by omega⟩
            · obtain ⟨a, b⟩ := ih.2.2 p hp
              have hr2 : r2.length ≤ bits.length := by omega
              exact ⟨Nat.le_trans a hr2, Nat.le_trans b hr2⟩

/-- A rule list, as its length and then its bodies. -/
def encRules (RL : Rules) : List Bool := encNat RL.length ++ encBodies RL

/-- Read a rule list and leave the rest. -/
def decRules (bits : List Bool) : Option (Rules × List Bool) :=
  match decNat bits with
  | none => none
  | some (n, rest) => decBodies n rest

theorem decRules_enc (RL : Rules) (extra : List Bool) :
    decRules (encRules RL ++ extra) = some (RL, extra) := by
  simp only [decRules, encRules, List.append_assoc, decNat_enc, decBodies_enc]

theorem decRules_spec {bits : List Bool} {RL : Rules} {rest : List Bool}
    (h : decRules bits = some (RL, rest)) :
    RL.length ≤ bits.length ∧ rest.length ≤ bits.length ∧
      ∀ p ∈ RL, p.1.length ≤ bits.length ∧ p.2.length ≤ bits.length := by
  unfold decRules at h
  cases h1 : decNat bits with
  | none => simp [h1] at h
  | some p =>
    obtain ⟨n, r1⟩ := p
    simp only [h1] at h
    have ih := decBodies_spec n r1 RL rest h
    have hn := decNat_len h1
    refine ⟨by omega, by omega, ?_⟩
    intro q hq
    obtain ⟨a, b⟩ := ih.2.2 q hq
    exact ⟨Nat.le_trans a (by omega), Nat.le_trans b (by omega)⟩

/-- The moves of a certificate, each two unary naturals. -/
def encPairs : List Move → List Bool
  | [] => []
  | (i, k) :: ms => encNat i ++ encNat k ++ encPairs ms

/-- Read `n` moves. -/
def decPairs : Nat → List Bool → Option (List Move × List Bool)
  | 0, rest => some ([], rest)
  | n + 1, bits =>
    match decNat bits with
    | none => none
    | some (i, r1) =>
      match decNat r1 with
      | none => none
      | some (k, r2) =>
        match decPairs n r2 with
        | none => none
        | some (ms, r3) => some ((i, k) :: ms, r3)

theorem decPairs_enc : ∀ (c : List Move) (extra : List Bool),
    decPairs c.length (encPairs c ++ extra) = some (c, extra)
  | [], _ => rfl
  | (i, k) :: ms, extra => by
    simp only [List.length_cons, encPairs, List.append_assoc, decPairs, decNat_enc,
      decPairs_enc ms]

theorem decPairs_spec : ∀ (n : Nat) (bits : List Bool) (ms : List Move) (rest : List Bool),
    decPairs n bits = some (ms, rest) → ms.length = n ∧ rest.length ≤ bits.length
  | 0, _, ms, rest, h => by
    simp only [decPairs, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | n + 1, bits, ms, rest, h => by
    simp only [decPairs] at h
    cases h1 : decNat bits with
    | none => simp [h1] at h
    | some p1 =>
      obtain ⟨i, r1⟩ := p1
      simp only [h1] at h
      cases h2 : decNat r1 with
      | none => simp [h2] at h
      | some p2 =>
        obtain ⟨k, r2⟩ := p2
        simp only [h2] at h
        cases h3 : decPairs n r2 with
        | none => simp [h3] at h
        | some p3 =>
          obtain ⟨tl, r3⟩ := p3
          simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have ⟨hlen, hrest⟩ := decPairs_spec n r2 tl r3 h3
          have hn1 := decNat_len h1
          have hn2 := decNat_len h2
          refine ⟨by simp [hlen], ?_⟩
          have : r2.length ≤ bits.length := by omega
          exact Nat.le_trans hrest this

/-- A certificate, as its length and then its moves, with nothing left over when read alone. -/
def encCert (c : List Move) : List Bool := encNat c.length ++ encPairs c

/-- Read a certificate that consumes the whole string. -/
def decCert (bits : List Bool) : Option (List Move) :=
  match decNat bits with
  | none => none
  | some (n, rest) =>
    match decPairs n rest with
    | none => none
    | some (ms, rest') => if rest' = [] then some ms else none

theorem decCert_enc (c : List Move) : decCert (encCert c) = some c := by
  simp only [decCert, encCert]
  rw [decNat_enc]
  have h := decPairs_enc c ([] : List Bool)
  rw [List.append_nil] at h
  simp [h]

theorem decCert_spec {bits : List Bool} {c : List Move} (h : decCert bits = some c) :
    c.length ≤ bits.length := by
  unfold decCert at h
  cases h1 : decNat bits with
  | none => simp [h1] at h
  | some p =>
    obtain ⟨n, r1⟩ := p
    simp only [h1] at h
    cases h2 : decPairs n r1 with
    | none => simp [h2] at h
    | some q =>
      obtain ⟨ms, r2⟩ := q
      simp only [h2] at h
      by_cases hempty : r2 = []
      · subst hempty
        simp only [ite_true] at h
        cases h
        have ⟨hlen, _⟩ := decPairs_spec n r1 c [] h2
        have hn := decNat_len h1
        omega
      · simp only [hempty, ite_false] at h
        cases h

/-- Rules, start, target and certificate, in that order. -/
def encInput (RL : Rules) (s t : Word) (c : List Move) : List Bool :=
  encRules RL ++ encList s ++ encList t ++ encCert c

/-- The instance alone: rules, start and target. The witness is `encCert`. -/
def encInstance (RL : Rules) (s t : Word) : List Bool :=
  encRules RL ++ encList s ++ encList t

/-- Read an encoded input that consumes the whole string. -/
def decInput (bits : List Bool) : Option (Rules × Word × Word × List Move) :=
  match decRules bits with
  | none => none
  | some (RL, r1) =>
    match decList r1 with
    | none => none
    | some (s, r2) =>
      match decList r2 with
      | none => none
      | some (t, r3) =>
        match decCert r3 with
        | none => none
        | some c => some (RL, s, t, c)

theorem decInput_enc (RL : Rules) (s t : Word) (c : List Move) :
    decInput (encInput RL s t c) = some (RL, s, t, c) := by
  simp only [decInput, encInput, List.append_assoc, decRules_enc, decList_enc, decCert_enc]

theorem decInput_bounds {bits : List Bool} {RL : Rules} {s t : Word} {c : List Move}
    (h : decInput bits = some (RL, s, t, c)) :
    RL.length ≤ bits.length ∧ SidesLe RL bits.length ∧ s.length ≤ bits.length ∧
      t.length ≤ bits.length ∧ c.length ≤ bits.length := by
  unfold decInput at h
  cases hR : decRules bits with
  | none => simp [hR] at h
  | some pR =>
    obtain ⟨RL', r1⟩ := pR
    simp only [hR] at h
    cases hS : decList r1 with
    | none => simp [hS] at h
    | some pS =>
      obtain ⟨s', r2⟩ := pS
      simp only [hS] at h
      cases hT : decList r2 with
      | none => simp [hT] at h
      | some pT =>
        obtain ⟨t', r3⟩ := pT
        simp only [hT] at h
        cases hC : decCert r3 with
        | none => simp [hC] at h
        | some c' =>
          simp only [hC, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          have hRules := decRules_spec hR
          have hs := decList_spec hS
          have ht := decList_spec hT
          have hc := decCert_spec hC
          refine ⟨hRules.1, ?_, by omega, by omega, Nat.le_trans hc (by omega)⟩
          intro p hp
          obtain ⟨a, b⟩ := hRules.2.2 p hp
          exact ⟨a, b⟩

/-! ## 2. The counted verifier -/

/-- The checker on bits. `[true]` is the composition token, accepted at cost 1.
Every other string is `checkC` on a full decode, or a refusal at cost 1. -/
def verifyCounted (bits : List Bool) : Bool × Nat :=
  if bits = [true] then (true, 1)
  else
    match decInput bits with
    | some (RL, s, t, c) => checkC RL s t c
    | none => (false, 1)

theorem eqC_cost_pos : ∀ (x y : Word), 1 ≤ (eqC x y).2
  | [], [] => by simp [eqC]
  | [], _ :: _ => by simp [eqC]
  | _ :: _, [] => by simp [eqC]
  | a :: x, b :: y => by
    by_cases h : a = b
    · simp only [eqC, h, ite_true]
      exact Nat.le_trans (eqC_cost_pos x y) (Nat.le_succ _)
    · simp [eqC, h]

theorem getC_cost_pos : ∀ (RL : Rules) (i : Nat), 1 ≤ (getC RL i).2
  | [], _ => by simp [getC]
  | _ :: _, 0 => by simp [getC]
  | _ :: xs, i + 1 => by
    simp only [getC]
    exact Nat.le_trans (getC_cost_pos xs i) (Nat.le_succ _)

theorem applyMoveC_cost_pos (RL : Rules) (w : Word) (m : Move) : 1 ≤ (applyMoveC RL w m).2 := by
  have hg := getC_cost_pos RL m.1
  unfold applyMoveC
  generalize hget : (getC RL m.1).1 = got
  cases got with
  | none =>
    simpa [hget] using hg
  | some lr =>
    obtain ⟨l, r⟩ := lr
    generalize hstrip : (stripC l (dropC m.2 w).1).1 = sgot
    cases sgot with
    | none =>
      simp only [hstrip]
      exact Nat.le_trans hg (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    | some _ =>
      simp only [hstrip]
      exact Nat.le_trans hg
        (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

theorem runC_none_pos (RL : Rules) : ∀ (w : Word) (ms : List Move),
    (runC RL w ms).1 = none → 1 ≤ (runC RL w ms).2
  | _, [] => by simp [runC]
  | w, m :: ms => by
    simp only [runC]
    cases ha : (applyMoveC RL w m).1 with
    | none =>
      intro _
      exact applyMoveC_cost_pos RL w m
    | some w' =>
      intro h
      exact Nat.le_trans (runC_none_pos RL w' ms h) (Nat.le_add_left _ _)

theorem checkC_cost_pos (RL : Rules) (s t : Word) (c : List Move) : 1 ≤ (checkC RL s t c).2 := by
  unfold checkC
  cases hr : (runC RL s c).1 with
  | none =>
    simp only []
    exact runC_none_pos RL s c hr
  | some x =>
    simp only []
    exact Nat.le_trans (eqC_cost_pos x t) (Nat.le_add_left _ _)

theorem encPiece_pos (RL : Rules) (s t : Word) (c : List Move) :
    1 ≤ (encRules RL).length ∧ 1 ≤ (encList s).length ∧ 1 ≤ (encList t).length ∧
      1 ≤ (encCert c).length := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := encNat_length RL.length
    simp only [encRules, List.length_append, h]; omega
  · have h := encNat_length s.length
    simp only [encList, List.length_append, h]; omega
  · have h := encNat_length t.length
    simp only [encList, List.length_append, h]; omega
  · have h := encNat_length c.length
    simp only [encCert, List.length_append, h]; omega

theorem encInput_min (RL : Rules) (s t : Word) (c : List Move) : 4 ≤ (encInput RL s t c).length := by
  obtain ⟨h1, h2, h3, h4⟩ := encPiece_pos RL s t c
  simp only [encInput, List.length_append]
  omega

theorem token_not_encoded (RL : Rules) (s t : Word) (c : List Move) : encInput RL s t c ≠ [true] := by
  intro h
  have hlen := encInput_min RL s t c
  have := congrArg List.length h
  simp only [List.length_cons, List.length_nil] at this
  omega

/-- On an encoded input the verifier is `checkC`, count included. -/
theorem verify_encoded (RL : Rules) (s t : Word) (c : List Move) :
    verifyCounted (encInput RL s t c) = checkC RL s t c := by
  have hne := token_not_encoded RL s t c
  simp only [verifyCounted, hne, ite_false, decInput_enc]

theorem verify_cost_pos (bits : List Bool) : 1 ≤ (verifyCounted bits).2 := by
  by_cases h : bits = [true]
  · simp [verifyCounted, h]
  · simp only [verifyCounted, h, ite_false]
    cases hd : decInput bits with
    | none => simp
    | some v =>
      obtain ⟨RL, s, t, c⟩ := v
      exact checkC_cost_pos RL s t c

theorem cube_mul (n : Nat) : (n + 1) * (n + 1) * (n + 1) = (n + 1) ^ 3 := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]

theorem one_le_cubic (n : Nat) : 1 ≤ 5 * (n + 1) ^ 3 := by
  have h1 : 1 ≤ n + 1 := Nat.le_add_left _ _
  have h2 : 1 ≤ (n + 1) * (n + 1) := Nat.mul_le_mul h1 h1
  have h3 : 1 ≤ (n + 1) * (n + 1) * (n + 1) := Nat.mul_le_mul h2 h1
  have h4 : (n + 1) * (n + 1) * (n + 1) ≤ 5 * ((n + 1) * (n + 1) * (n + 1)) :=
    Nat.le_mul_of_pos_left _ (by decide : 0 < 5)
  rw [cube_mul] at h3 h4
  exact Nat.le_trans h3 h4

/-- Every run stays inside the cubic budget of `checkC_cost_cubic`, with `N` the bit length. -/
theorem verify_cost_le (bits : List Bool) :
    (verifyCounted bits).2 ≤ 5 * (bits.length + 1) ^ 3 := by
  by_cases htok : bits = [true]
  · simp only [verifyCounted, htok, ite_true]
    exact one_le_cubic _
  · simp only [verifyCounted, htok, ite_false]
    cases hd : decInput bits with
    | none =>
      exact one_le_cubic _
    | some v =>
      obtain ⟨RL, s, t, c⟩ := v
      have hb := decInput_bounds hd
      have hcost := checkC_cost_cubic hb.2.1 s t c hb.1 (Nat.le_refl _) hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2
      rw [cube_mul] at hcost
      exact hcost

/-! ## 3. The declared cost model, and NP for a supplied witness bound -/

/-- Output of the one program: `[true]` when the counted check accepts. -/
def certOut (bits : List Bool) : List Bool :=
  if (verifyCounted bits).1 then [true] else []

/-- Step count of the one program: the `checkC` count, or 1 on the token and on a refusal. -/
def certSteps (bits : List Bool) : Nat := (verifyCounted bits).2

theorem verify_nil : (verifyCounted []).1 = false := by
  have hne : ([] : List Bool) ≠ [true] := fun h => by cases h
  simp only [verifyCounted, hne, ite_false, decInput, decRules, decNat]

theorem verify_token : (verifyCounted [true]).1 = true := by
  simp [verifyCounted]

theorem certOut_idem (x : List Bool) : certOut (certOut x) = certOut x := by
  cases hv : (verifyCounted x).1
  · have hx : certOut x = [] := by unfold certOut; simp [hv]
    rw [hx]
    unfold certOut
    simp [verify_nil]
  · have hx : certOut x = [true] := by unfold certOut; simp [hv]
    rw [hx]
    unfold certOut
    simp [verify_token]

theorem certOut_length (x : List Bool) : (certOut x).length ≤ certSteps x := by
  have hpos := verify_cost_pos x
  unfold certOut certSteps
  split
  · simpa using hpos
  · simp

/-- One program. Its run on an encoded input is the counted certificate check. -/
def certModel : CostModel where
  Prog := Unit
  run _ bits := (certOut bits, certSteps bits)
  comp _ _ := ()
  κ := 1
  comp_out := by
    intro _ _ x
    show certOut x = certOut (certOut x)
    exact (certOut_idem x).symm
  comp_cost := by
    intro _ _ x
    show certSteps x ≤ 1 * (certSteps x + certSteps (certOut x) + x.length + 1)
    omega
  size_law := by
    intro _ x
    show (certOut x).length ≤ certSteps x + x.length
    exact Nat.le_trans (certOut_length x) (Nat.le_add_right _ _)

/-- The language the one program accepts. -/
def Accepts (w : List Bool) : Prop := (verifyCounted w).1 = true

theorem checker_poly : PolyProg certModel () := by
  refine ⟨5, 3, ?_⟩
  intro w
  show certSteps w ≤ 5 * (w.length + 1) ^ 3
  exact verify_cost_le w

theorem decides_accepts : Decides certModel () Accepts := by
  intro w
  show Accepts w ↔ certOut w = [true]
  unfold Accepts certOut
  cases hv : (verifyCounted w).1 <;> simp

theorem accepts_inP : InP certModel Accepts :=
  ⟨(), checker_poly, decides_accepts⟩

/-- The cubic budget is a polynomial budget in the sense of DER-191. -/
theorem verifier_budget_poly : PolyBounded (fun n => 5 * (n + 1) ^ 3) :=
  polyBounded_powBound 5 3

/-- Instances that have an accepted witness inside the cubic bit bound.
This is the witness bound supplied here. It is not a bound for every reachable target. -/
def HasShortWitness (x : List Bool) : Prop :=
  ∃ y, y.length ≤ 5 * (x.length + 1) ^ 3 ∧ Accepts (x ++ y)

theorem short_witness_np : NP certModel (fun x y => x ++ y) HasShortWitness := by
  refine ⟨5, 3, Accepts, accepts_inP, ?_⟩
  intro x
  rfl

theorem verify_iff_check (RL : Rules) (s t : Word) (c : List Move) :
    (verifyCounted (encInput RL s t c)).1 = true ↔ check RL s t c = true := by
  rw [verify_encoded, checkC_fst]

theorem verify_sound {RL : Rules} {s t : Word} {c : List Move}
    (h : (verifyCounted (encInput RL s t c)).1 = true) : Reach (inRules RL) s t :=
  check_sound ((verify_iff_check RL s t c).mp h)

theorem swap3_verifier_cost :
    verifyCounted (encInput swapRules [1, 2, 2, 2] [2, 2, 2, 1] [(0, 0), (0, 1), (0, 2)]) =
      (true, 29) := by
  rw [verify_encoded]
  exact swap3_check_cost

theorem swap_wrong_refused :
    (verifyCounted (encInput swapRules [1, 2, 2, 2] [2, 1, 2, 2] [(0, 0), (0, 1), (0, 2)])).1 =
      false := by
  rw [verify_encoded, checkC_fst]
  decide

theorem swap3_has_short_witness :
    HasShortWitness (encInstance swapRules [1, 2, 2, 2] [2, 2, 2, 1]) := by
  refine ⟨encCert [(0, 0), (0, 1), (0, 2)], ?_, ?_⟩
  · decide
  · unfold Accepts
    rw [show encInstance swapRules [1, 2, 2, 2] [2, 2, 2, 1] ++
        encCert [(0, 0), (0, 1), (0, 2)] =
        encInput swapRules [1, 2, 2, 2] [2, 2, 2, 1] [(0, 0), (0, 1), (0, 2)] by
      rfl]
    rw [swap3_verifier_cost]

/-- The composition token is accepted, and no certificate encoding is that token. -/
theorem token_is_not_a_certificate :
    Accepts [true] ∧ ∀ (RL : Rules) (s t : Word) (c : List Move), encInput RL s t c ≠ [true] := by
  refine ⟨?_, token_not_encoded⟩
  unfold Accepts verifyCounted
  simp

end OmegaCodex.Computation.CertificateVerifier
