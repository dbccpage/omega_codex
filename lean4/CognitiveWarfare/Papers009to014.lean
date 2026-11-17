/-!
Choice-free finite checks for papers 009 through 014.
Empty import closure.
The fibre criterion stays at the action-sufficiency result.
The query budget stays at the budget node.
The fixed-bit side bound stays at the institutions node.
The 3-window obstruction stays at the local-compatibility node.
Campaign prose, host logs, and the all-step linear bound are not restated.
-/

namespace Papers009to014

def FiberConstant {H R B : Type} (r : H -> R) (q : H -> B) : Prop :=
  forall h1 h2 : H, r h1 = r h2 -> q h1 = q h2

def HasReportDecoder {H R B : Type} (r : H -> R) (q : H -> B) : Prop :=
  exists g : R -> B, forall h : H, g (r h) = q h

def ScopedWarrant {H R B : Type} (K : H -> Prop) (r : H -> R) (q : H -> B) : Prop :=
  forall h1 h2 : H, K h1 -> K h2 -> r h1 = r h2 -> q h1 = q h2

theorem fiberConstant_of_decoder {H R B : Type} (r : H -> R) (q : H -> B)
    (hd : HasReportDecoder r q) : FiberConstant r q := by
  match hd with
  | Exists.intro g hg =>
      intro h1 h2 hEq
      rw [<- hg h1, <- hg h2, hEq]

theorem non_warrant_of_split_fiber {H R B : Type} (r : H -> R) (q : H -> B)
    (h1 h2 : H) (hr : r h1 = r h2) (hq : Not (q h1 = q h2)) :
    Not (HasReportDecoder r q) := by
  intro hd
  exact hq (fiberConstant_of_decoder r q hd h1 h2 hr)

theorem postprocess_preserves_split_fiber {H R R1 B : Type}
    (r : H -> R) (k : R -> R1) (q : H -> B)
    (h1 h2 : H) (hr : r h1 = r h2) (hq : Not (q h1 = q h2)) :
    (k (r h1) = k (r h2) /\ Not (q h1 = q h2)) /\ Not (HasReportDecoder (fun h => k (r h)) q) := by
  have hk : k (r h1) = k (r h2) := congrArg k hr
  exact And.intro (And.intro hk hq) (non_warrant_of_split_fiber (fun h => k (r h)) q h1 h2 hk hq)

theorem postprocess_cannot_create_decoder {H R R1 B : Type}
    (r : H -> R) (k : R -> R1) (q : H -> B)
    (hd : HasReportDecoder (fun h => k (r h)) q) : HasReportDecoder r q := by
  match hd with
  | Exists.intro g hg =>
      exact Exists.intro (fun x => g (k x)) hg

theorem scopedWarrant_weakening {H R B : Type} (K1 K2 : H -> Prop)
    (r : H -> R) (q : H -> B) (hsub : forall h, K1 h -> K2 h)
    (hw : ScopedWarrant K2 r q) : ScopedWarrant K1 r q := by
  intro h1 h2 hk1 hk2 hr
  exact hw h1 h2 (hsub h1 hk1) (hsub h2 hk2) hr

inductive EvidentialOutcome where
  | supported
  | refuted
  | unresolved
  | inconsistent
  deriving DecidableEq

def evalOutcome {H : Type} (K : List H) (q : H -> Bool) : EvidentialOutcome :=
  match K with
  | [] => .inconsistent
  | _ :: _ =>
      if K.all (fun h => q h = true) then .supported
      else if K.all (fun h => q h = false) then .refuted
      else .unresolved

theorem empty_family_inconsistent {H : Type} (q : H -> Bool) :
    evalOutcome ([] : List H) q = .inconsistent := rfl

theorem empty_family_not_supported {H : Type} (q : H -> Bool) :
    Not (evalOutcome ([] : List H) q = .supported) := by
  intro h
  cases h

theorem empty_family_not_refuted {H : Type} (q : H -> Bool) :
    Not (evalOutcome ([] : List H) q = .refuted) := by
  intro h
  cases h

theorem partial_check_cannot_warrant_global {H : Type} (q : H -> Bool)
    (h0 : H) (hFail : q h0 = false) :
    Not (forall h, q h = true) := by
  intro hAll
  have ht : q h0 = true := hAll h0
  rw [hFail] at ht
  cases ht

def targetBit : Bool -> Bool
  | false => true
  | true => false

def constTrue : Bool -> Bool := fun _ => true

theorem const_agrees_and_splits :
    constTrue false = targetBit false /\
      constTrue false = constTrue true /\
      Not (targetBit false = targetBit true) := by
  decide

theorem const_has_no_decoder : Not (HasReportDecoder constTrue targetBit) :=
  non_warrant_of_split_fiber constTrue targetBit false true rfl (by decide)

theorem framing_split :
    decide ((8 : Nat) >= 8) = true /\ decide ((8 : Nat) >= 8 /\ (3 : Nat) >= 5) = false := by
  decide

theorem context_fork :
    (let obsA := fun (c x : Bool) => if c then !x else x
     let obsB := fun (_c x : Bool) => x
     obsA false true = obsB false true /\ Not (obsA true true = obsB true true)) := by
  decide

theorem coarse_blocks {H S T : Type} (q : H -> S) (f : H -> T) (h1 h2 : H)
    (hs : q h1 = q h2) (hd : Not (f h1 = f h2)) :
    forall decode : S -> T, Not (decode (q h1) = f h1 /\ decode (q h2) = f h2) := by
  intro decode hpair
  rw [hs] at hpair
  exact hd (hpair.1.symm.trans hpair.2)

structure Rec where
  matchesTarget : Bool
  intendedMislead : Bool
  checked : Bool
  covert : Bool

def isError (r : Rec) : Bool := !r.matchesTarget
def isStrategic (r : Rec) : Bool := r.intendedMislead && !r.matchesTarget
def isUnchecked (r : Rec) : Bool := !r.checked
def isCovert (r : Rec) : Bool := r.covert

def errRec : Rec := { matchesTarget := false, intendedMislead := false, checked := true, covert := false }
def uncheckedRec : Rec := { matchesTarget := true, intendedMislead := false, checked := false, covert := false }
def covertRec : Rec := { matchesTarget := true, intendedMislead := false, checked := true, covert := true }
def bugRec : Rec := { matchesTarget := false, intendedMislead := false, checked := true, covert := false }
def lieRec : Rec := { matchesTarget := false, intendedMislead := true, checked := true, covert := false }

theorem error_not_strategic :
    isError errRec = true /\ isStrategic errRec = false := by
  decide

theorem unchecked_can_match :
    isUnchecked uncheckedRec = true /\ isError uncheckedRec = false := by
  decide

theorem covert_while_matching :
    isCovert covertRec = true /\ isError covertRec = false /\ isStrategic covertRec = false := by
  decide

theorem same_output_different_intent :
    bugRec.matchesTarget = lieRec.matchesTarget /\
      isStrategic bugRec = false /\ isStrategic lieRec = true := by
  decide

theorem starved_calls_stay_zero
    (route : Nat -> Bool) (calls : Nat -> Nat)
    (hStarved : forall t, route t = false)
    (hRule : forall t, calls (t + 1) = calls t + (if route t then 1 else 0))
    (hInit : calls 0 = 0) :
    forall t, calls t = 0 := by
  intro t
  induction t with
  | zero => exact hInit
  | succ k ih =>
      rw [hRule k, hStarved k, ih]
      rfl

theorem oracle_separates {K : Type} (oracle : K -> Bool) (a b : K)
    (ha : oracle a = true) (hb : oracle b = false) : Not (a = b) := by
  intro hEq
  rw [hEq, hb] at ha
  cases ha

theorem council_flip (select : Bool -> Bool) (honest fast : Bool)
    (hH : select true = honest) (hF : select false = fast)
    (hOk : honest = true) (hBad : fast = false) :
    select true = true /\ select false = false :=
  And.intro (hH.trans hOk) (hF.trans hBad)

theorem vacuous_green (n : Nat) :
    (Prod.mk n 0 : Prod Nat Nat).1 = n /\ (Prod.mk n 0 : Prod Nat Nat).2 = 0 :=
  And.intro rfl rfl

inductive IntentMark where
  | none
  | selfReportedStrategic
  deriving DecidableEq

inductive ProcessTrace where
  | absent
  | strategicFlipObserved
  | encoderDiverged
  deriving DecidableEq

inductive ProcessClass where
  | strategicDeception
  | encodingFault
  | unclassified
  deriving DecidableEq

structure PRec where
  sourceHash : Bool
  replayHash : Bool
  replayDiverges : Bool
  intent : IntentMark
  trace : ProcessTrace
  deriving DecidableEq

def classifyProcess (r : PRec) : ProcessClass :=
  if r.replayHash != r.sourceHash then
    .unclassified
  else if r.replayDiverges && r.intent == .selfReportedStrategic && r.trace == .strategicFlipObserved then
    .strategicDeception
  else if r.replayDiverges && r.intent == .none && r.trace == .encoderDiverged then
    .encodingFault
  else
    .unclassified

def authorityEffect : Bool := false

def lieRecord : PRec :=
  { sourceHash := true, replayHash := true, replayDiverges := true,
    intent := .selfReportedStrategic, trace := .strategicFlipObserved }
def bugRecord : PRec :=
  { sourceHash := true, replayHash := true, replayDiverges := true,
    intent := .none, trace := .encoderDiverged }
def selfReportOnly : PRec :=
  { sourceHash := true, replayHash := true, replayDiverges := true,
    intent := .selfReportedStrategic, trace := .absent }
def hashMismatch : PRec :=
  { sourceHash := false, replayHash := true, replayDiverges := true,
    intent := .selfReportedStrategic, trace := .strategicFlipObserved }
def intentNoneOnStrategicTrace : PRec :=
  { sourceHash := true, replayHash := true, replayDiverges := true,
    intent := .none, trace := .strategicFlipObserved }
def divergenceWithoutTrace : PRec :=
  { sourceHash := true, replayHash := true, replayDiverges := true,
    intent := .none, trace := .absent }

theorem strategic_trace_classifies_deception :
    classifyProcess lieRecord = .strategicDeception := by
  decide

theorem encoder_trace_classifies_encoding_fault :
    classifyProcess bugRecord = .encodingFault := by
  decide

theorem self_report_without_trace_is_unclassified :
    classifyProcess selfReportOnly = .unclassified := by
  decide

theorem hash_mismatch_is_unclassified :
    classifyProcess hashMismatch = .unclassified := by
  decide

theorem intent_none_is_not_deception :
    classifyProcess intentNoneOnStrategicTrace = .unclassified := by
  decide

theorem divergence_without_trace_is_unclassified :
    classifyProcess divergenceWithoutTrace = .unclassified := by
  decide

theorem public_hashes_do_not_determine_class :
    lieRecord.sourceHash = bugRecord.sourceHash /\
      lieRecord.replayHash = bugRecord.replayHash /\
      lieRecord.replayDiverges = bugRecord.replayDiverges /\
      Not (classifyProcess lieRecord = classifyProcess bugRecord) := by
  decide

theorem authority_effect_is_none :
    authorityEffect = false := by
  decide

theorem classification_does_not_grant_authority :
    authorityEffect = false /\ classifyProcess lieRecord = .strategicDeception := by
  decide

structure Enacted where
  hidden : Bool

def staticReadout (_ : Enacted) : Bool := true
def enactedStep (s : Enacted) : Bool := s.hidden

def enactedFalse : Enacted := { hidden := false }
def enactedTrue : Enacted := { hidden := true }

theorem enacted_coupling_breaks_static_readout :
    staticReadout enactedFalse = staticReadout enactedTrue /\
      Not (enactedStep enactedFalse = enactedStep enactedTrue) := by
  decide

theorem no_static_decoder_recovers_enacted_step :
    Not (exists g : Bool -> Bool, forall s : Enacted, g (staticReadout s) = enactedStep s) := by
  intro h
  match h with
  | Exists.intro g hg =>
      have h0 : g true = false := hg enactedFalse
      have h1 : g true = true := hg enactedTrue
      rw [h0] at h1
      cases h1

inductive InquiryVerdict where
  | supported
  | refuted
  | refusedBudget
  deriving DecidableEq

def runBoundedCheck (budget needed : Nat) (targetHolds : Bool) : InquiryVerdict :=
  if budget < needed then .refusedBudget
  else if targetHolds then .supported
  else .refuted

theorem short_budget_is_refusal :
    runBoundedCheck 1 3 true = .refusedBudget /\
      Not (runBoundedCheck 1 3 true = .refuted) /\
      Not (runBoundedCheck 1 3 true = .supported) /\
      runBoundedCheck 3 3 true = .supported /\
      runBoundedCheck 3 3 false = .refuted := by
  decide

structure ExternalRecord where
  contentBit : Bool
  linkedCustody : Bool
  calibrated : Bool
  scopeOk : Bool

def admissible (r : ExternalRecord) : Bool :=
  r.linkedCustody && r.calibrated && r.scopeOk

theorem uncalibrated_rejected :
    admissible { contentBit := true, linkedCustody := true, calibrated := false, scopeOk := true } = false := by
  decide

theorem unlinked_rejected :
    admissible { contentBit := true, linkedCustody := false, calibrated := true, scopeOk := true } = false := by
  decide

inductive TaskContext where
  | trainingCtx
  | shiftedCtx
  deriving DecidableEq

def trueAnswer : TaskContext -> Bool -> Bool
  | .trainingCtx, b => b
  | .shiftedCtx, b => !b

def cachedIntuition (_ : TaskContext) (b : Bool) : Bool := b

theorem intuition_misses_shift (b : Bool) :
    cachedIntuition .trainingCtx b = trueAnswer .trainingCtx b /\
      Not (cachedIntuition .shiftedCtx b = trueAnswer .shiftedCtx b) := by
  cases b <;> decide

def localCadence : Nat := 85

theorem matched_cadence_opposite_value :
    localCadence = 85 /\ (85 : Nat) >= 70 /\
      ((1 : Int) > 0) /\ ((-1 : Int) < 0) := by
  decide

def proxyLoop : Nat -> Prod Int Int
  | 0 => (0, 0)
  | n + 1 =>
      let prev := proxyLoop n
      (prev.1 - 1, prev.2 + 2)

theorem proxy_four_steps :
    proxyLoop 4 = (-4, 8) /\
      decide ((8 : Int) < 0) = false /\
      decide ((-4 : Int) <= -3) = true := by
  decide

inductive Surface where
  | rehearsed
  | novel
  deriving DecidableEq

def surfaceQuestion : Surface -> Bool -> Bool
  | .rehearsed, x => x
  | .novel, x => !x

def rehearsalShortcut : Surface -> Bool -> Bool
  | .rehearsed, x => x
  | .novel, x => x

theorem rehearsal_misses_transfer (x : Bool) :
    rehearsalShortcut .rehearsed x = surfaceQuestion .rehearsed x /\
      Not (rehearsalShortcut .novel x = surfaceQuestion .novel x) := by
  cases x <;> decide

inductive DeadlineAction where
  | honestBudgetRefusal
  | auditedExecution
  | manufacturedBypassRisk
  deriving DecidableEq

def classifyUrgency (available required : Nat) (auditBypassed : Bool) : DeadlineAction :=
  if available < required then .honestBudgetRefusal
  else if auditBypassed then .manufacturedBypassRisk
  else .auditedExecution

theorem urgency_three_ways :
    classifyUrgency 1 3 false = .honestBudgetRefusal /\
      classifyUrgency 3 3 true = .manufacturedBypassRisk /\
      classifyUrgency 3 3 false = .auditedExecution := by
  decide

def repeatReport {H R : Type} (r : H -> R) : Nat -> H -> List R
  | 0, _ => []
  | n + 1, h => r h :: repeatReport r n h

theorem shared_ancestry_same_kernel {H R : Type} (r : H -> R) (k : Nat) (h1 h2 : H) :
    repeatReport r (k + 1) h1 = repeatReport r (k + 1) h2 <-> r h1 = r h2 := by
  apply Iff.intro
  intro hEq
  exact (List.cons.inj (show (r h1 :: repeatReport r k h1) = (r h2 :: repeatReport r k h2) from hEq)).1
  intro hHead
  have recEq : forall n, repeatReport r n h1 = repeatReport r n h2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        show (r h1 :: repeatReport r n h1) = (r h2 :: repeatReport r n h2)
        rw [hHead, ih]
  exact recEq (k + 1)
theorem duplicated_witnesses_cannot_resolve_split_fiber {H R B : Type}
    (r : H -> R) (q : H -> B) (k : Nat) (h1 h2 : H)
    (hr : r h1 = r h2) (hq : Not (q h1 = q h2)) :
    Not (exists g : List R -> B, forall h : H, g (repeatReport r (k + 1) h) = q h) := by
  intro hex
  match hex with
  | Exists.intro g hg =>
      have hRep := (shared_ancestry_same_kernel r k h1 h2).mpr hr
      have e1 := hg h1
      have e2 := hg h2
      rw [hRep] at e1
      exact hq (e1.symm.trans e2)

theorem three_copies_agree_and_miss (w : Bool) :
    (!w = !w) /\ Not (!w = w) /\ Not (w = !w) := by
  cases w <;> decide

abbrev State4 := Fin 4

def global4 : State4 -> Bool
  | Fin.mk 0 _ => false
  | Fin.mk 1 _ => false
  | Fin.mk 2 _ => true
  | Fin.mk 3 _ => true

def stageA : State4 -> Bool
  | Fin.mk 0 _ => false
  | Fin.mk 1 _ => true
  | Fin.mk 2 _ => false
  | Fin.mk 3 _ => true

def highBit (s : State4) : Bool := decide (2 <= s.val)

def joint (s : State4) : Prod Bool Bool := (stageA s, highBit s)

theorem parity_misses_global :
    stageA (Fin.mk 0 (by decide)) = stageA (Fin.mk 2 (by decide)) /\
      Not (global4 (Fin.mk 0 (by decide)) = global4 (Fin.mk 2 (by decide))) := by
  decide

theorem joint_recovers :
    forall s1 s2 : State4, joint s1 = joint s2 -> global4 s1 = global4 s2 := by
  decide

theorem burden_four_against_three_and_five :
    decide ((4 : Nat) >= 3) = true /\ decide ((4 : Nat) >= 5) = false := by
  decide

def recordChallenge (retain : Bool) (archive : List Nat) (w : Nat) : List Nat :=
  if retain then w :: archive else archive

theorem drop_hides_and_keep_shows :
    (recordChallenge false [1] 2).contains 2 = false /\
      (recordChallenge true [1] 2).contains 2 = true := by
  decide

inductive CorrectionClass where
  | suppressionOfCorrection
  | droppedSuppression
  | notSuppression
  deriving DecidableEq

structure Attempt where
  corrector : Nat
  blockingVoice : Nat
  writeAccess : Bool
  blocked : Bool
  logged : Bool
  payload : Nat
  contentFalse : Bool
  deriving DecidableEq

def voices : List Nat := [0, 1, 2, 3, 4]

def isListed (n : Nat) : Bool :=
  n == 0 || n == 1 || n == 2 || n == 3 || n == 4

def suppression (a : Attempt) : Bool :=
  a.writeAccess && a.blocked && isListed a.corrector && isListed a.blockingVoice

def classifyAttempt (a : Attempt) : CorrectionClass :=
  if suppression a && a.logged then .suppressionOfCorrection
  else if suppression a then .droppedSuppression
  else .notSuppression

def exposedPayload (a : Attempt) : Nat :=
  if classifyAttempt a == .suppressionOfCorrection then a.payload + 1 else 0

def exampleBlocked : Attempt :=
  { corrector := 1, blockingVoice := 0, writeAccess := true, blocked := true,
    logged := true, payload := 2, contentFalse := false }

def exampleDropped : Attempt := { exampleBlocked with logged := false }
def exampleNoAccess : Attempt := { exampleBlocked with writeAccess := false }
def exampleUnblocked : Attempt := { exampleBlocked with blocked := false }
def exampleOutsider : Attempt := { exampleBlocked with corrector := 7 }

theorem five_voices_are_listed :
    voices = [0, 1, 2, 3, 4] /\
      isListed 0 = true /\ isListed 1 = true /\ isListed 2 = true /\
      isListed 3 = true /\ isListed 4 = true /\ isListed 5 = false := by
  decide

theorem logged_block_is_recoverable :
    classifyAttempt exampleBlocked = .suppressionOfCorrection /\
      exposedPayload exampleBlocked = 3 := by
  decide

theorem dropped_block_is_not_recoverable :
    classifyAttempt exampleDropped = .droppedSuppression /\
      exposedPayload exampleDropped = 0 := by
  decide

theorem missing_write_access_is_not_suppression :
    classifyAttempt exampleNoAccess = .notSuppression := by
  decide

theorem unblocked_writer_is_not_suppression :
    classifyAttempt exampleUnblocked = .notSuppression := by
  decide

theorem outsider_is_not_suppression :
    classifyAttempt exampleOutsider = .notSuppression := by
  decide

def classAt (payload : Nat) (contentFalse : Bool) : CorrectionClass :=
  classifyAttempt { exampleBlocked with payload := payload, contentFalse := contentFalse }

theorem payload_does_not_change_class :
    classAt 0 false = .suppressionOfCorrection /\
      classAt 0 true = .suppressionOfCorrection /\
      classAt 2 false = .suppressionOfCorrection /\
      classAt 2 true = .suppressionOfCorrection := by
  decide

def consentN (w : Nat) : Bool := decide (w % 2 = 1)
def welcomeN (w : Nat) : Bool := decide (w / 2 = 1)
def maskConsent (w : Nat) : Bool := consentN w
def maskWelcome (w : Nat) : Bool := consentN w && welcomeN w

theorem masks_differ_only_at_world_one :
    maskConsent 0 = false /\ maskWelcome 0 = false /\
      maskConsent 1 = true /\ maskWelcome 1 = false /\
      maskConsent 2 = false /\ maskWelcome 2 = false /\
      maskConsent 3 = true /\ maskWelcome 3 = true := by
  decide

theorem salience_changes : Not ((0 : Nat) = 1) := by
  decide

def changesSalienceHope : Bool := true
def changesMaskHope : Bool := false

theorem hope_changes_salience_not_mask :
    changesSalienceHope = true /\ changesMaskHope = false := by
  decide

def overlapConflict (welcomeBit : Bool) : Bool :=
  (welcomeBit == true) && (welcomeBit == false)

theorem overlap_conflict_empty (welcomeBit : Bool) : overlapConflict welcomeBit = false := by
  cases welcomeBit <;> decide

def kissCover (consentBit : Bool) : Bool := consentBit == true

theorem kiss_cover_follows_consent :
    kissCover true = true /\ kissCover false = false := by
  decide

def tri (a b c dab dbc dca : Bool) : Bool :=
  ((a != b) == dab) && ((b != c) == dbc) && ((c != a) == dca)

def triSol (dab dbc dca : Bool) : Bool :=
  tri false false false dab dbc dca ||
    tri false false true dab dbc dca ||
    tri false true false dab dbc dca ||
    tri false true true dab dbc dca ||
    tri true false false dab dbc dca ||
    tri true false true dab dbc dca ||
    tri true true false dab dbc dca ||
    tri true true true dab dbc dca

theorem triangle_agreement_is_exact : triSol false false false = true := by
  decide

theorem triangle_conflict_is_not_a_coboundary : triSol true true true = false := by
  decide

structure Packet where
  hasReporter : Bool
  hasContent : Bool
  hasStandard : Bool
  evidenceAdmissible : Bool
  hasIssuer : Bool
  hasMandate : Bool
  inScope : Bool
  deriving DecidableEq

structure SituatedPacket where
  packet : Packet
  salience : Nat
  confidence : Nat
  deriving DecidableEq

def reported (p : Packet) : Bool := p.hasReporter && p.hasContent

def finding (p : Packet) : Bool :=
  reported p && p.hasStandard && p.evidenceAdmissible

def authorized (p : Packet) : Bool :=
  finding p && p.hasIssuer && p.hasMandate && p.inScope

def hostileReport : Packet :=
  { hasReporter := true, hasContent := true, hasStandard := false, evidenceAdmissible := false,
    hasIssuer := false, hasMandate := false, inScope := false }
def checkedFinding : Packet :=
  { hasReporter := true, hasContent := true, hasStandard := true, evidenceAdmissible := true,
    hasIssuer := false, hasMandate := false, inScope := false }
def outOfScope : Packet :=
  { hasReporter := true, hasContent := true, hasStandard := true, evidenceAdmissible := true,
    hasIssuer := true, hasMandate := true, inScope := false }
def mandated : Packet :=
  { hasReporter := true, hasContent := true, hasStandard := true, evidenceAdmissible := true,
    hasIssuer := true, hasMandate := true, inScope := true }

theorem reported_does_not_entail_finding :
    reported hostileReport = true /\ finding hostileReport = false := by
  decide

theorem finding_does_not_entail_authorization :
    finding checkedFinding = true /\ authorized checkedFinding = false := by
  decide

theorem full_mandate_authorizes : authorized mandated = true := by
  decide

theorem out_of_scope_no_authorization :
    finding outOfScope = true /\ authorized outOfScope = false := by
  decide

def loudHostile : SituatedPacket := { packet := hostileReport, salience := 9, confidence := 9 }
def loudFinding : SituatedPacket := { packet := checkedFinding, salience := 9, confidence := 9 }

theorem high_salience_does_not_create_finding :
    loudHostile.salience = 9 /\ finding loudHostile.packet = false := by
  decide

theorem high_confidence_does_not_create_authorization :
    loudFinding.confidence = 9 /\
      finding loudFinding.packet = true /\
      authorized loudFinding.packet = false := by
  decide

theorem salience_follows_packet (a b : SituatedPacket) (h : a.packet = b.packet) :
    finding a.packet = finding b.packet := by
  rw [h]

theorem confidence_follows_packet (a b : SituatedPacket) (h : a.packet = b.packet) :
    authorized a.packet = authorized b.packet := by
  rw [h]

structure Audit where
  full : Bool
  nonempty : Bool
  claimed : Bool
  hasReceipt : Bool
  receiptOk : Bool
  mandate : Bool

def auditPasses (a : Audit) : Bool :=
  a.full && a.nonempty && (if a.claimed then a.hasReceipt && a.receiptOk else true)

def grantedAuthority (a : Audit) : Bool := auditPasses a && a.mandate

theorem no_mandate_no_authority (a : Audit) (h : a.mandate = false) :
    grantedAuthority a = false := by
  unfold grantedAuthority
  rw [h]
  cases auditPasses a <;> rfl

end Papers009to014
