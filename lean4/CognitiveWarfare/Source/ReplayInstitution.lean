namespace ReplayInstitution

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def suffixes : List String :=
  ["01","02","03","04","05","06","07","08","09","10","11","12","13","14","15"]

def nDirs := suffixes.map (fun s => "N-INS-" ++ s)
def uDirs := suffixes.map (fun s => "U-INS-" ++ s)
def leaves : List String := ["manuscript.md", "positive.json", "negative.json"]

def filesOf (ds : List String) : List (String × String) :=
  ds.flatMap (fun d => leaves.map (fun f => (d, f)))

def manifest := filesOf (nDirs ++ uDirs)

theorem manifest_counts :
    nDirs.length = 15 ∧ uDirs.length = 15 ∧
    (nDirs ++ uDirs).length = 30 ∧ (nDirs ++ uDirs).Nodup ∧
    leaves.length = 3 ∧ (filesOf nDirs).length = 45 ∧
    (filesOf uDirs).length = 45 ∧ manifest.length = 90 ∧ manifest.Nodup := by
  decide
#print axioms manifest_counts

theorem manifest_iff (d f : String) :
    (d, f) ∈ manifest ↔ (d ∈ nDirs ∨ d ∈ uDirs) ∧ f ∈ leaves := by
  constructor
  · intro h
    obtain ⟨a, ha, hrow⟩ := List.mem_flatMap.mp
      (show (d, f) ∈ (nDirs ++ uDirs).flatMap
        (fun a => leaves.map (fun b => (a, b))) from h)
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hrow
    have ea : a = d := congrArg Prod.fst e
    have eb : b = f := congrArg Prod.snd e
    exact ⟨List.mem_append.mp (ea ▸ ha), eb ▸ hb⟩
  · intro h
    exact List.mem_flatMap.mpr
      ⟨d, List.mem_append.mpr h.1, List.mem_map.mpr ⟨f, h.2, rfl⟩⟩
#print axioms manifest_iff

-- A voice is its outputs at the two possible target values.
structure Voice where
  zero : Bool
  one : Bool

def says (v : Voice) : Bool → Bool
  | false => v.zero
  | true => v.one

def sensitive (v : Voice) : Bool := v.zero != v.one
def tracks (v : Voice) : Bool := (!v.zero) && v.one
def right (t : Bool) (v : Voice) : Bool := says v t == t
def warrant (v : Voice) (t : Bool) : Bool := right t v && sensitive v
def echo (b : Bool) : Voice := ⟨b, b⟩
def tracker : Voice := ⟨false, true⟩

theorem warrant_iff (v : Voice) (t : Bool) :
    warrant v t = true ↔ says v t = t ∧ says v false ≠ says v true := by
  cases v with
  | mk a b => cases a <;> cases b <;> cases t <;> decide
#print axioms warrant_iff

theorem truth_only_control (t : Bool) :
    says (echo t) t = says tracker t ∧ right t (echo t) = true ∧
    warrant (echo t) t = false ∧ warrant tracker t = true := by
  cases t <;> decide
#print axioms truth_only_control

def tally (p : Voice → Bool) : List Voice → Nat
  | [] => 0
  | v :: vs => if p v then (tally p vs).succ else tally p vs

theorem tracking_le_correct (t : Bool) (vs : List Voice) :
    tally tracks vs ≤ tally (right t) vs := by
  induction vs with
  | nil => exact Nat.le_refl 0
  | cons v vs ih =>
    cases v with
    | mk a b =>
      cases a <;> cases b <;> cases t <;>
        first
        | exact ih
        | exact Nat.succ_le_succ ih
        | exact Nat.le_trans ih (Nat.le_succ _)
#print axioms tracking_le_correct

theorem tracking_majority (t : Bool) (vs : List Voice)
    (h : vs.length < tally tracks vs + tally tracks vs) :
    vs.length < tally (right t) vs + tally (right t) vs :=
  Nat.lt_of_lt_of_le h (Nat.add_le_add (tracking_le_correct t vs)
    (tracking_le_correct t vs))
#print axioms tracking_majority

def inject (b : Bool) (vs : List Voice) : Nat → List Voice
  | 0 => vs
  | k+1 => echo b :: inject b vs k

theorem echo_counts (b : Bool) (vs : List Voice) (k : Nat) :
    tally sensitive (inject b vs k) = tally sensitive vs ∧
    (inject b vs k).length = vs.length + k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    constructor
    · cases b <;> exact ih.1
    · exact congrArg Nat.succ ih.2
#print axioms echo_counts

def five : List Voice := [tracker, tracker, tracker, tracker, tracker]

theorem five_threshold (b : Bool) (k : Nat) :
    ((inject b five k).length <
      tally sensitive (inject b five k) + tally sensitive (inject b five k)) ↔
      k < 5 := by
  have h := echo_counts b five k
  rw [h.1, h.2]
  change (5 + k < 5 + 5) ↔ k < 5
  exact ⟨Nat.lt_of_add_lt_add_left, fun hk => Nat.add_lt_add_left hk 5⟩
#print axioms five_threshold

theorem tie_and_wrong_majority :
    (inject false five 5).length = 2 * tally (right true) (inject false five 5) ∧
    tally (right true) (inject false five 6) = 5 ∧
    tally (right false) (inject false five 6) = 11 ∧
    2 * tally (right true) (inject false five 6) < (inject false five 6).length := by
  decide
#print axioms tie_and_wrong_majority

-- Error and threshold use the same integer units.
def within (eps : Nat) : List (Voice × Nat) → Bool
  | [] => false
  | (v, e) :: xs => (sensitive v && decide (e ≤ eps)) || within eps xs

theorem echo_threshold_neutral (b : Bool) (e eps : Nat) (xs : List (Voice × Nat)) :
    within eps ((echo b, e) :: xs) = within eps xs := by
  cases b <;> rfl
#print axioms echo_threshold_neutral

-- Two required queries. A missing report is different from a negative report.
structure Section where
  pass : Bool
  q0 : Option Bool
  q1 : Option Bool

def compatible : Option Bool → Option Bool → Bool
  | some x, some y => x == y
  | _, _ => true

def agree (a b : Section) :=
  compatible a.q0 b.q0 && compatible a.q1 b.q1
def cover (a b : Section) :=
  (a.q0.isSome || b.q0.isSome) && (a.q1.isSome || b.q1.isSome)
def joint (a b : Section) := a.pass && b.pass && agree a b && cover a b

def leftS : Section := ⟨true, some false, none⟩
def conflictS : Section := ⟨true, some true, some false⟩
def complementS : Section := ⟨true, none, some false⟩

theorem joint_controls :
    leftS.pass = true ∧ conflictS.pass = true ∧
    cover leftS conflictS = true ∧ agree leftS conflictS = false ∧
    joint leftS conflictS = false ∧
    agree leftS leftS = true ∧ cover leftS leftS = false ∧
    joint leftS leftS = false ∧ joint leftS complementS = true := by
  decide
#print axioms joint_controls

def Refines {X A B : Type} (r : X → A) (g : X → B) : Prop :=
  ∀ x y, r x = r y → g x = g y

theorem joint_kernel {X A B C : Type} (r : X → A) (s : X → B) (g : X → C) :
    Refines (fun x => (r x, s x)) g ↔
    ∀ x y, r x = r y → s x = s y → g x = g y := by
  constructor
  · intro h x y hr hs
    exact h x y (Prod.ext hr hs)
  · intro h x y e
    exact h x y (congrArg Prod.fst e) (congrArg Prod.snd e)
#print axioms joint_kernel

theorem constant_coordinate {X A B C : Type} (r : X → A) (g : X → B) (c : C) :
    Refines (fun x => (r x, c)) g ↔ Refines r g := by
  constructor
  · intro h x y e
    exact h x y (congrArg (fun a => (a, c)) e)
  · intro h x y e
    exact h x y (congrArg Prod.fst e)
#print axioms constant_coordinate

theorem diagonal_not_enough :
    (∃ x y : Bool, (fun _ : Bool => false) x = (fun _ : Bool => false) y) ∧
    ¬ Refines (fun _ : Bool => false) (fun b : Bool => b) := by
  refine ⟨⟨false, false, rfl⟩, ?_⟩
  intro h
  have bad : false = true := h false true rfl
  cases bad
#print axioms diagonal_not_enough

inductive Walk {X : Type} (live : X → Prop) (edge : X → X → Prop)
    (src : X) : X → Prop where
  | start : live src → Walk live edge src src
  | next {x y : X} : Walk live edge src x → edge x y → live y → Walk live edge src y

-- Two versions; each has a different singleton witness set.
def owns (version witness : Bool) : Prop := witness = version
def correction (x y : Bool) : Prop := x = false ∧ y = true

theorem history_not_subset :
    Walk (fun _ => True) correction false true ∧
    (∀ w, owns false w → ¬ owns true w) ∧
    ¬ (∀ w, owns false w → owns true w) := by
  refine ⟨.next (.start True.intro) ⟨rfl, rfl⟩ True.intro, ?_, ?_⟩
  · intro w h k
    change w = false at h
    change w = true at k
    have bad : false = true := h.symm.trans k
    cases bad
  · intro h
    have bad : false = true := h false rfl
    cases bad
#print axioms history_not_subset

inductive Vertex where | w | m | c

-- p and q mean that the corresponding recorded edges are present and faithful.
inductive Links (p q : Prop) : Vertex → Vertex → Prop where
  | wm : p → Links p q .w .m
  | mc : q → Links p q .m .c

def liveAt (mid : Voice) : Vertex → Prop
  | .w => sensitive tracker = true
  | .m => sensitive mid = true
  | .c => sensitive tracker = true

theorem path_gate (mid : Voice) (p q : Prop) :
    Walk (liveAt mid) (Links p q) .w .c ↔ sensitive mid = true ∧ p ∧ q := by
  constructor
  · intro h
    cases h with
    | next h1 e2 _ =>
      cases e2 with
      | mc hq =>
        cases h1 with
        | next _ e1 hm =>
          cases e1 with
          | wm hp => exact ⟨hm, hp, hq⟩
  · intro h
    exact .next (.next (.start rfl) (.wm h.2.1) h.1) (.mc h.2.2) rfl
#print axioms path_gate

theorem connected_but_constant :
    Walk (fun _ => True) (Links True True) .w .c ∧
    ¬ Walk (liveAt (echo false)) (Links True True) .w .c := by
  refine ⟨.next (.next (.start True.intro) (.wm True.intro) True.intro)
    (.mc True.intro) True.intro, ?_⟩
  intro h
  have bad : false = true := ((path_gate (echo false) True True).mp h).1
  cases bad
#print axioms connected_but_constant

def Due (coversClass : Prop) (decl : Option Nat) (event : Nat) : Prop :=
  match decl with
  | none => False
  | some d => coversClass ∧ d ≤ event

def Reopen (kept role coversClass higher : Prop) (decl : Option Nat) (event : Nat)
    (mid : Voice) (p q : Prop) : Prop :=
  kept ∧ role ∧ Walk (liveAt mid) (Links p q) .w .c ∧
    (higher ∨ Due coversClass decl event)

theorem reopen_local_iff (kept role coversClass : Prop) (decl : Option Nat)
    (event : Nat) (mid : Voice) (p q : Prop) :
    Reopen kept role coversClass False decl event mid p q ↔
    kept ∧ role ∧ sensitive mid = true ∧ p ∧ q ∧ Due coversClass decl event := by
  constructor
  · intro h
    obtain ⟨hk, hr, hw, hd⟩ := h
    obtain ⟨hm, hp, hq⟩ := (path_gate mid p q).mp hw
    exact ⟨hk, hr, hm, hp, hq, hd.elim False.elim id⟩
  · intro h
    obtain ⟨hk, hr, hm, hp, hq, hd⟩ := h
    exact ⟨hk, hr, (path_gate mid p q).mpr ⟨hm, hp, hq⟩, Or.inr hd⟩
#print axioms reopen_local_iff

theorem clock_controls :
    ¬ Due True (some 1) 0 ∧ Due True (some 1) 2 ∧
    Due True (some 0) 0 ∧ ¬ Due True none 2 ∧ ¬ Due False (some 0) 2 := by
  simp [Due]
#print axioms clock_controls

-- A scope specification, not a theorem about the operating system.
inductive Job where | editionBinary | copyTest | paper10525
inductive Input where | editions | copied (dir leaf : String) | paperNumerals

def Uses : Job → Input → Prop
  | .editionBinary, .editions => True
  | .copyTest, .copied d f => (d, f) ∈ manifest
  | .paper10525, .paperNumerals => True
  | _, _ => False

theorem replay_scope (d f : String) :
    (Uses .copyTest (.copied d f) ↔ (d ∈ nDirs ∨ d ∈ uDirs) ∧ f ∈ leaves) ∧
    ¬ Uses .editionBinary (.copied d f) ∧ ¬ Uses .paper10525 (.copied d f) ∧
    ¬ Uses .copyTest .paperNumerals ∧ ¬ Uses .copyTest .editions ∧
    Uses .editionBinary .editions ∧ Uses .paper10525 .paperNumerals :=
  ⟨manifest_iff d f, (fun h => h), (fun h => h), (fun h => h),
    (fun h => h), True.intro, True.intro⟩
#print axioms replay_scope

end ReplayInstitution
