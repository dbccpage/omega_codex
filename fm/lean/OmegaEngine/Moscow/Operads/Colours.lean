import Init

/-!
# Canonical Operad Colours, DDC Alphabet, Wings, and Non-Authority Terms

AuthorityEffect: None.
GenesisEffect: None.
authorized_by: None.

Canonical Stratum-1 foundations for `OmegaEngine.Moscow.Operads`:
- Closed 10-colour universe `C_10` (`Audit`, `Code`, `Contract`, `Diagram`,
  `Ledger`, `Paper`, `Post`, `Proof`, `Receipt`, `State`)
- Binary polarity core (`plus` = constructive `O^+`, `minus` = interrogative `O^-`)
- Canonical 4-valued residual effect (`unknown`, `contractive`, `neutral`, `dilative`)
- Four orthogonal `SwarmWing`s (`techne`, `panepistimion`, `ooutwire`, `thanatos`)
- Eight-letter DDC alphabet `{E, R, C, I, Λ, D, M, T}` (`DdcOp`, rejecting `"CP"`)
- Four active estate host seats (`agents`, `claude`, `codex`, `grok`)
- Sovereign non-authority `Terms`, `holds_on`, `supplies_terms`, `AuthorityEffect.none`,
  `AuthorizedBy.none`, and `Receipt`.
-/

namespace OmegaEngine.Moscow.Operads

/-- Sovereign authority effect: all Moscow operad kernels carry strictly `AuthorityEffect.none`. -/
inductive AuthorityEffect where
  | none : AuthorityEffect
  deriving Repr, DecidableEq

/-- Canonical string representation of `AuthorityEffect`. -/
def AuthorityEffect.toString : AuthorityEffect → String
  | .none => "None"

/-- Sovereign authorization tag: operad computations carry `AuthorizedBy.none`. -/
inductive AuthorizedBy where
  | none : AuthorizedBy
  deriving Repr, DecidableEq

/-- Canonical string representation of `AuthorizedBy`. -/
def AuthorizedBy.toString : AuthorizedBy → String
  | .none => "None"

/-- Closed canonical 10-colour universe `C_10` reconciled across
    `omega_operad_canon`, `experiments/pfp/operads`, and `002_oeop`. -/
inductive Colour where
  | audit    : Colour
  | code     : Colour
  | contract : Colour
  | diagram  : Colour
  | ledger   : Colour
  | paper    : Colour
  | post     : Colour
  | proof    : Colour
  | receipt  : Colour
  | state    : Colour
  deriving Repr, DecidableEq

/-- Exhaustive canonical list of all 10 colours in `C_10`. -/
def allColours : List Colour :=
  [ .audit, .code, .contract, .diagram, .ledger
  , .paper, .post, .proof, .receipt, .state ]

theorem allColours_length : allColours.length = 10 := rfl

theorem allColours_nodup : allColours.Nodup := by decide

theorem colour_mem_allColours (c : Colour) : c ∈ allColours := by
  cases c <;> simp [allColours]

/-- Canonical PascalCase wire name of a `Colour` in `C_10`. -/
def Colour.toString : Colour → String
  | .audit    => "Audit"
  | .code     => "Code"
  | .contract => "Contract"
  | .diagram  => "Diagram"
  | .ledger   => "Ledger"
  | .paper    => "Paper"
  | .post     => "Post"
  | .proof    => "Proof"
  | .receipt  => "Receipt"
  | .state    => "State"

/-- Fail-closed parser for `C_10` wire names. -/
def Colour.fromString? : String → Option Colour
  | "Audit"    => some .audit
  | "Code"     => some .code
  | "Contract" => some .contract
  | "Diagram"  => some .diagram
  | "Ledger"   => some .ledger
  | "Paper"    => some .paper
  | "Post"     => some .post
  | "Proof"    => some .proof
  | "Receipt"  => some .receipt
  | "State"    => some .state
  | _          => none

theorem colour_string_roundtrip (c : Colour) : Colour.fromString? c.toString = some c := by
  cases c <;> rfl

theorem colour_fromString_rejects_open :
    Colour.fromString? "Spec" = none ∧
    Colour.fromString? "Claim" = none ∧
    Colour.fromString? "Open" = none ∧
    Colour.fromString? "Closed" = none := by
  decide

/-- Binary polarity core: `plus` = constructive (`O^+`), `minus` = interrogative (`O^-`). -/
inductive Polarity where
  | plus  : Polarity
  | minus : Polarity
  deriving Repr, DecidableEq

/-- Canonical 4-valued residual effect classification. -/
inductive ResidualEffect where
  | unknown     : ResidualEffect
  | contractive : ResidualEffect
  | neutral     : ResidualEffect
  | dilative    : ResidualEffect
  deriving Repr, DecidableEq

/-- Four canonical orthogonal swarm capability wings. -/
inductive SwarmWing where
  | techne        : SwarmWing
  | panepistimion : SwarmWing
  | ooutwire      : SwarmWing
  | thanatos      : SwarmWing
  deriving Repr, DecidableEq

def allSwarmWings : List SwarmWing :=
  [.techne, .panepistimion, .ooutwire, .thanatos]

theorem allSwarmWings_length : allSwarmWings.length = 4 := rfl

theorem allSwarmWings_nodup : allSwarmWings.Nodup := by decide

theorem swarmWing_mem_all (w : SwarmWing) : w ∈ allSwarmWings := by
  cases w <;> simp [allSwarmWings]

/-- Eight-letter Discrete Deformation Calculus (DDC) transition alphabet
    `{E, R, C, I, Λ, D, M, T}` matching `core::types::ddc_op::DdcOp`. -/
inductive DdcOp where
  | exactRepair        : DdcOp
  | residualProjection : DdcOp
  | contextExposure    : DdcOp
  | integration        : DdcOp
  | lift               : DdcOp
  | descent            : DdcOp
  | refusal            : DdcOp
  | terminalize        : DdcOp
  deriving Repr, DecidableEq

/-- Canonical spine letter of a `DdcOp`. -/
def DdcOp.letter : DdcOp → String
  | .exactRepair        => "E"
  | .residualProjection => "R"
  | .contextExposure    => "C"
  | .integration        => "I"
  | .lift               => "Λ"
  | .descent            => "D"
  | .refusal            => "M"
  | .terminalize        => "T"

/-- Fail-closed canonical parser for the 8-letter DDC alphabet. -/
def DdcOp.fromCanonicalLetter? : String → Option DdcOp
  | "E" => some .exactRepair
  | "R" => some .residualProjection
  | "C" => some .contextExposure
  | "I" => some .integration
  | "Λ" => some .lift
  | "D" => some .descent
  | "M" => some .refusal
  | "T" => some .terminalize
  | _   => none

def allDdcOps : List DdcOp :=
  [ .exactRepair, .residualProjection, .contextExposure, .integration
  , .lift, .descent, .refusal, .terminalize ]

theorem allDdcOps_length : allDdcOps.length = 8 := rfl

theorem allDdcOps_nodup : allDdcOps.Nodup := by decide

theorem ddcOp_mem_all (d : DdcOp) : d ∈ allDdcOps := by
  cases d <;> simp [allDdcOps]

theorem ddcOp_letter_roundtrip (d : DdcOp) : DdcOp.fromCanonicalLetter? d.letter = some d := by
  cases d <;> rfl

/-- Legacy motif `"CP"` is outside the 8-letter DDC alphabet (`OBS-04`). -/
theorem ddcOp_rejects_cp : DdcOp.fromCanonicalLetter? "CP" = none := rfl

/-- Active canonical estate host seats (from `WasOperads`). -/
inductive EstateHostSeat where
  | agents : EstateHostSeat
  | claude : EstateHostSeat
  | codex  : EstateHostSeat
  | grok   : EstateHostSeat
  deriving Repr, DecidableEq

def estateHostSeatList : List EstateHostSeat :=
  [.agents, .claude, .codex, .grok]

theorem estateHostSeatList_length : estateHostSeatList.length = 4 := rfl

theorem estateHostSeat_mem_all (s : EstateHostSeat) : s ∈ estateHostSeatList := by
  cases s <;> simp [estateHostSeatList]

/-- Declared `Terms` (`holds_on`) under which an operation, derivation, or receipt has force. -/
structure Terms where
  holdsOn : List String
  deriving Repr, DecidableEq

/-- Empty `Terms` carrier. -/
def Terms.empty : Terms :=
  { holdsOn := [] }

/-- Combine terms across operadic composition. -/
def Terms.combine (a b : Terms) : Terms :=
  { holdsOn := a.holdsOn ++ b.holdsOn }

theorem terms_combine_assoc (a b c : Terms) :
    Terms.combine (Terms.combine a b) c = Terms.combine a (Terms.combine b c) := by
  simp [Terms.combine, List.append_assoc]

/-- Canonical non-authoritative `Receipt` binding `holds_on` and `supplies_terms`
    with `AuthorityEffect.none` and `AuthorizedBy.none`. -/
structure Receipt where
  receiptId       : Nat
  holdsOn         : Terms
  suppliesTerms   : Terms
  authorityEffect : AuthorityEffect
  authorizedBy    : AuthorizedBy
  deriving Repr, DecidableEq

/-- Predicate recording that `r` holds on `t` with zero authority and zero authorization. -/
def holds_on (r : Receipt) (t : Terms) : Prop :=
  r.holdsOn = t ∧
  r.authorizedBy = AuthorizedBy.none ∧
  r.authorityEffect = AuthorityEffect.none

/-- Predicate recording that `r` supplies `t` with zero authority and zero authorization. -/
def supplies_terms (r : Receipt) (t : Terms) : Prop :=
  r.suppliesTerms = t ∧
  r.authorizedBy = AuthorizedBy.none ∧
  r.authorityEffect = AuthorityEffect.none

/-- Construct a sovereign non-authority `Receipt`. -/
def mkReceipt (receiptId : Nat) (holdsOn suppliesTerms : Terms) : Receipt :=
  { receiptId := receiptId
  , holdsOn := holdsOn
  , suppliesTerms := suppliesTerms
  , authorityEffect := AuthorityEffect.none
  , authorizedBy := AuthorizedBy.none
  }

theorem mkReceipt_on_terms (receiptId : Nat) (h s : Terms) :
    holds_on (mkReceipt receiptId h s) h ∧
    supplies_terms (mkReceipt receiptId h s) s :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

theorem receipt_non_authority (r : Receipt) :
    r.authorityEffect = AuthorityEffect.none ∧
    r.authorizedBy = AuthorizedBy.none ∧
    r.authorityEffect.toString = "None" ∧
    r.authorizedBy.toString = "None" := by
  cases r.authorityEffect
  cases r.authorizedBy
  exact ⟨rfl, rfl, rfl, rfl⟩

end OmegaEngine.Moscow.Operads
