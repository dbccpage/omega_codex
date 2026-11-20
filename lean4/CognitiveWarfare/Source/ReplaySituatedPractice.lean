namespace ReplaySituatedPractice

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

-- Paths are relative to the dated attempts/replay directory.
def suffixes : List String :=
  ["01", "02", "03", "04", "05", "06", "07", "08",
   "09", "10", "11", "12", "13", "14", "15"]

def dirs (series : String) : List String :=
  suffixes.map (fun s => series ++ "-SIT-" ++ s)

def attempts : List String := dirs "N" ++ dirs "U"

def leaves : List String := ["manuscript.md", "positive.json", "negative.json"]

def filesIn (d : String) : List (String × String) :=
  leaves.map (fun f => (d, f))

def manifest : List (String × String) := attempts.flatMap filesIn

theorem manifest_partition :
    (dirs "N").length = 15 ∧ (dirs "U").length = 15 ∧
    attempts.length = 30 ∧ leaves.length = 3 ∧
    ((dirs "N").flatMap filesIn).length = 45 ∧
    ((dirs "U").flatMap filesIn).length = 45 ∧
    manifest.length = attempts.length * leaves.length ∧
    manifest.length = 90 ∧ attempts.Nodup ∧ manifest.Nodup := by
  decide
#print axioms manifest_partition

theorem manifest_iff (d f : String) :
    (d, f) ∈ manifest ↔
      (d ∈ dirs "N" ∨ d ∈ dirs "U") ∧ f ∈ leaves := by
  change (d, f) ∈ attempts.flatMap filesIn ↔ _
  constructor
  · intro h
    obtain ⟨a, ha, hfile⟩ := List.mem_flatMap.mp h
    change (d, f) ∈ leaves.map (fun g => (a, g)) at hfile
    obtain ⟨g, hg, he⟩ := List.mem_map.mp hfile
    have hd : a = d := congrArg (fun p : String × String => p.1) he
    have hf : g = f := congrArg (fun p : String × String => p.2) he
    subst d
    subst f
    exact ⟨List.mem_append.mp ha, hg⟩
  · intro h
    refine List.mem_flatMap.mpr ⟨d, List.mem_append.mpr h.1, ?_⟩
    exact List.mem_map.mpr ⟨f, h.2, rfl⟩
#print axioms manifest_iff

-- Matched/unmatched is a comparison of beats, not a value judgment.
structure Frame where
  actualBeat : Bool
  taskBeat : Bool
  highValue : Bool

def matched (s : Frame) : Bool := s.actualBeat == s.taskBeat

theorem cadence_value_square (m v : Bool) :
    ∃ s : Frame, matched s = m ∧ s.highValue = v := by
  cases m with
  | false => exact ⟨⟨false, true, v⟩, rfl, rfl⟩
  | true  => exact ⟨⟨true, true, v⟩, rfl, rfl⟩
#print axioms cadence_value_square

theorem hidden_sign {X O : Type} (obs : X → O) (sign : X → Bool)
    (x y : X) (same : obs x = obs y) (split : sign x ≠ sign y) :
    ¬ ∃ predict : O → Bool, ∀ z, predict (obs z) = sign z := by
  intro hex
  obtain ⟨predict, h⟩ := hex
  exact split ((h x).symm.trans ((congrArg predict same).trans (h y)))
#print axioms hidden_sign

theorem proxy_exit_blind :
    ¬ ∃ predict : Bool → Bool, ∀ z : Bool × Bool, predict z.1 = z.2 :=
  hidden_sign (fun z : Bool × Bool => z.1) (fun z => z.2)
    (true, false) (true, true) rfl (by decide)
#print axioms proxy_exit_blind

theorem disclosed_sign_control :
    ∃ predict : Bool × Bool → Bool, ∀ z, predict z = z.2 :=
  ⟨fun z => z.2, fun _ => rfl⟩
#print axioms disclosed_sign_control

-- A question set is given by its membership bits, one set per domain.
structure Book where
  question : Bool → Nat → Bool
  exposures : Bool → Nat

def rehearse (s : Book) (trained : Bool) (epochs : Nat) : Book :=
  { s with exposures := fun d =>
      if d = trained then s.exposures d + epochs else s.exposures d }

theorem rehearsal_frame (s : Book) (t d : Bool) (n : Nat) (h : d ≠ t) :
    (rehearse s t n).question = s.question ∧
    (rehearse s t n).exposures d = s.exposures d ∧
    (rehearse s t n).exposures t = s.exposures t + n := by
  simp [rehearse, h]
#print axioms rehearsal_frame

def markQuestion (inScope : Bool → Bool) (k : Nat) (s : Book) : Book :=
  { s with question := fun d q =>
      if inScope d && (q == k) then true else s.question d q }

theorem context_leak (s : Book) (k : Nat) (old : s.question true k = false) :
    (markQuestion (fun d => d) k (rehearse s false 100)).question true k ≠
      s.question true k := by
  simp [markQuestion, rehearse, old]
#print axioms context_leak

theorem shared_question (s : Book) (k : Nat) :
    (markQuestion (fun _ => true) k s).question false k = true ∧
    (markQuestion (fun _ => true) k s).question true k = true := by
  simp [markQuestion]
#print axioms shared_question

abbrev Item := Bool × Bool × Bool
def bits : List Bool := [false, true]
def items : List Item :=
  bits.flatMap (fun x => bits.flatMap (fun y => bits.map (fun z => (x, y, z))))

def correctCount (label predict : Item → Bool) : Nat :=
  (items.filter (fun w => predict w == label w)).length

-- Swap the position of the named feature on the second task.
theorem positional_transfer_control :
    correctCount (fun w => w.1) (fun w => w.1) = 8 ∧
    correctCount (fun w => w.2.1) (fun w => w.1) = 4 ∧
    correctCount (fun w => w.2.1) (fun w => w.2.1) = 8 := by
  decide
#print axioms positional_transfer_control

inductive Role where
  | enacted | embodied | extended | embedded
  deriving DecidableEq

inductive Account where
  | validity | support | obligations | authority

def accountRole : Account → Role
  | .validity => .enacted
  | .support => .embedded
  | .obligations => .extended
  | .authority => .embodied

def roleAccount : Role → Account
  | .enacted => .validity
  | .embedded => .support
  | .extended => .obligations
  | .embodied => .authority

theorem account_table (a : Account) (r : Role) :
    roleAccount (accountRole a) = a ∧ accountRole (roleAccount r) = r := by
  constructor
  · cases a <;> rfl
  · cases r <;> rfl
#print axioms account_table

def SingleRole (needs : Role → Prop) : Prop :=
  ∃ r, ∀ t, needs t ↔ t = r

theorem singleton_role (r : Role) : SingleRole (fun t => t = r) :=
  ⟨r, fun _ => Iff.rfl⟩
#print axioms singleton_role

theorem joint_not_single (needs : Role → Prop) (a b : Role)
    (ha : needs a) (hb : needs b) (hab : a ≠ b) : ¬ SingleRole needs := by
  intro h
  obtain ⟨r, hr⟩ := h
  exact hab (((hr a).mp ha).trans ((hr b).mp hb).symm)
#print axioms joint_not_single

-- Disjunctive acceptance: deleting r loses x iff r alone accepts x.
theorem removal_iff_private {X : Type} (accepts : Role → X → Prop)
    (r : Role) (x : X) :
    ((∃ t, accepts t x) ∧ ¬ (∃ t, t ≠ r ∧ accepts t x)) ↔
    (accepts r x ∧ ∀ t, t ≠ r → ¬ accepts t x) := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h.1
    have others : ∀ k, k ≠ r → ¬ accepts k x :=
      fun k hkr hk => h.2 ⟨k, hkr, hk⟩
    by_cases e : t = r
    · exact ⟨e ▸ ht, others⟩
    · exact (others t e ht).elim
  · intro h
    refine ⟨⟨r, h.1⟩, ?_⟩
    intro ex
    obtain ⟨t, ne, ht⟩ := ex
    exact h.2 t ne ht
#print axioms removal_iff_private

-- Inclusion of the intersection of the kernels, versus inclusion of EACH kernel.
def JointKernel {X Y : Type} (v : Role → X → Bool) (e : X → Y) : Prop :=
  ∀ x y, (∀ r, v r x = v r y) → e x = e y

def EachKernel {X Y : Type} (v : Role → X → Bool) (e : X → Y) : Prop :=
  ∀ r x y, v r x = v r y → e x = e y

theorem each_implies_joint {X Y : Type} (v : Role → X → Bool) (e : X → Y) :
    EachKernel v e → JointKernel v e :=
  fun h x y eqs => h .enacted x y (eqs .enacted)
#print axioms each_implies_joint

inductive Point where
  | base | left | right
  deriving DecidableEq

def view : Role → Point → Bool
  | .enacted, .left => true
  | .extended, .right => true
  | _, _ => false

theorem triangle_kernel_gap :
    JointKernel view (fun p => p) ∧ ¬ EachKernel view (fun p => p) := by
  constructor
  · intro x y h
    have a := h .enacted
    have b := h .extended
    cases x <;> cases y <;> simp_all [view]
  · intro h
    have bad : Point.base = Point.right := h .enacted .base .right rfl
    cases bad
#print axioms triangle_kernel_gap

def SoleSeparator (r : Role) (p q : Point) : Prop :=
  view r p ≠ view r q ∧ ∀ t, t ≠ r → view t p = view t q

theorem nonredundant_pairs :
    SoleSeparator .enacted .base .left ∧ SoleSeparator .extended .base .right := by
  constructor
  · refine ⟨by decide, ?_⟩
    intro t ht
    cases t <;> simp_all [view]
  · refine ⟨by decide, ?_⟩
    intro t ht
    cases t <;> simp_all [view]
#print axioms nonredundant_pairs

-- Context (x,y) contains Alice's setting x and Bob's setting y.
-- Integer weights in each context measure mass in halves.
abbrev Box := Bool → Bool → Bool → Bool → Int

def pickBit (z o i : Bool) : Bool := if i then o else z

def detBox (a0 a1 b0 b1 : Bool) : Box :=
  fun x y a b =>
    if a = pickBit a0 a1 x ∧ b = pickBit b0 b1 y then 2 else 0

def localZero : Box := detBox false false false false

def prBox : Box :=
  fun x y a b => if (a != b) = (x && y) then 1 else 0

def alice (w : Box) (x y a : Bool) : Int := w x y a false + w x y a true
def bob (w : Box) (x y b : Bool) : Int := w x y false b + w x y true b

abbrev CompatibleAt (w : Box) (x y u : Bool) : Prop :=
  alice w x y false + alice w x y true = 2 ∧
  alice w x false u = alice w x true u ∧
  bob w false y u = bob w true y u

theorem normalized_overlaps (x y u : Bool) :
    CompatibleAt localZero x y u ∧ CompatibleAt prBox x y u := by
  cases x <;> cases y <;> cases u <;> decide
#print axioms normalized_overlaps

def twiceCorr (w : Box) (x y : Bool) : Int :=
  w x y false false + w x y true true - w x y false true - w x y true false

def twiceS (w : Box) : Int :=
  twiceCorr w false false + twiceCorr w false true +
  twiceCorr w true false - twiceCorr w true true

-- Equality at scale two avoids rounding a half-integer score.
abbrev HasScore (w : Box) (s : Int) : Prop := twiceS w = 2 * s
abbrev HasDefect (w : Box) (d : Nat) : Prop := (twiceS w).natAbs - 4 = 2 * d

theorem deterministic_corners (a0 a1 b0 b1 : Bool) :
    (twiceS (detBox a0 a1 b0 b1)).natAbs = 4 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide
#print axioms deterministic_corners

theorem chsh_gap :
    HasScore localZero 2 ∧ HasDefect localZero 0 ∧
    HasScore prBox 4 ∧ HasDefect prBox 2 := by
  decide
#print axioms chsh_gap

abbrev SectionAt (w : Box) (a0 a1 b0 b1 : Bool) : Prop :=
  0 < w false false a0 b0 ∧ 0 < w false true a0 b1 ∧
  0 < w true false a1 b0 ∧ 0 < w true true a1 b1

theorem support_test (a0 a1 b0 b1 : Bool) :
    SectionAt localZero false false false false ∧
    ¬ SectionAt prBox a0 a1 b0 b1 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide
#print axioms support_test

-- Separate finite forcing control; not a statement about Bell measurements.
def frictionlessStep (x : Nat) (force : Int) : Nat :=
  min 3 ((Int.ofNat x + 1 + force).toNat)

theorem forcing_control :
    frictionlessStep 0 0 = 1 ∧ frictionlessStep 0 (-1) = 0 ∧
    frictionlessStep (frictionlessStep 0 0) 0 ≠
      frictionlessStep (frictionlessStep 0 (-1)) 0 := by
  decide
#print axioms forcing_control

-- A catalogue is supplied data, not a file-system operation.
def resolve {K : Type} [DecidableEq K] (stock : List K) : List K → Bool
  | [] => true
  | c :: cs => if c ∈ stock then resolve stock cs else false

theorem citations_grounded {K : Type} [DecidableEq K] (stock cs : List K) :
    resolve stock cs = true ↔ ∀ c, c ∈ cs → c ∈ stock := by
  induction cs with
  | nil => simp [resolve]
  | cons a tail ih =>
    constructor
    · intro h
      by_cases ha : a ∈ stock
      · have ht : resolve stock tail = true := by simpa [resolve, ha] using h
        intro c hc
        rcases List.mem_cons.mp hc with e | m
        · simpa [e] using ha
        · exact ih.mp ht c m
      · simp [resolve, ha] at h
    · intro h
      have ha : a ∈ stock := h a (by simp)
      have ht : resolve stock tail = true :=
        ih.mpr (fun k hk => h k (by simp [hk]))
      simp [resolve, ha, ht]
#print axioms citations_grounded

inductive ReceiptLevel where
  | finite | higher
  deriving DecidableEq

theorem finite_receipt_not_higher (name : String) :
    resolve [(name, ReceiptLevel.finite)] [(name, ReceiptLevel.higher)] = false := by
  simp [resolve]
#print axioms finite_receipt_not_higher

inductive Job where
  | replayObserverContext | readSituatedCopies | der10525

inductive Target where
  | editionFixtures | copiedFile (p : String × String) | paperWarrantNumerals

def InScope : Job → Target → Prop
  | .replayObserverContext, .editionFixtures => True
  | .readSituatedCopies, .copiedFile p => p ∈ manifest
  | .der10525, .paperWarrantNumerals => True
  | _, _ => False

-- A theorem about the declared jobs, not about effects of arbitrary Rust programs.
theorem scope_separation (p : String × String) (hp : p ∈ manifest) :
    InScope .readSituatedCopies (.copiedFile p) ∧
    ¬ InScope .replayObserverContext (.copiedFile p) ∧
    ¬ InScope .der10525 (.copiedFile p) ∧
    InScope .replayObserverContext .editionFixtures ∧
    InScope .der10525 .paperWarrantNumerals ∧
    ¬ InScope .readSituatedCopies .paperWarrantNumerals :=
  ⟨hp, fun h => h, fun h => h, True.intro, True.intro, fun h => h⟩
#print axioms scope_separation

end ReplaySituatedPractice
