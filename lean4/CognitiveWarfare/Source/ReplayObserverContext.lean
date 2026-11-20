namespace ReplayObserverContext

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def suffixes : List String :=
  ["01", "02", "03", "04", "05", "06", "07", "08",
   "09", "10", "11", "12", "13", "14", "15"]

def nIds : List String := suffixes.map (fun s => "N-OBS-" ++ s)
def uIds : List String := suffixes.map (fun s => "U-OBS-" ++ s)
def attempts : List String := nIds ++ uIds

def filenames : List String :=
  ["manuscript.md", "positive.json", "negative.json"]

def expand (ids : List String) : List (String × String) :=
  ids.flatMap (fun a => filenames.map (fun f => (a, f)))

def manifest : List (String × String) := expand attempts

theorem manifest_partition :
    nIds.length = 15 ∧ uIds.length = 15 ∧
    attempts.Nodup ∧ attempts.length = 30 ∧ filenames.length = 3 ∧
    (expand nIds).length = 45 ∧ (expand uIds).length = 45 ∧
    manifest = expand nIds ++ expand uIds ∧ manifest.Nodup ∧
    manifest.length = 30 * 3 ∧ manifest.length = 90 := by
  decide

theorem mem_manifest (a f : String) :
    (a, f) ∈ manifest ↔ a ∈ attempts ∧ f ∈ filenames := by
  unfold manifest expand
  constructor
  · intro h
    obtain ⟨b, hb, hrow⟩ := List.mem_flatMap.mp h
    obtain ⟨g, hg, he⟩ := List.mem_map.mp hrow
    have hba : b = a := congrArg (fun z : String × String => z.1) he
    have hgf : g = f := congrArg (fun z : String × String => z.2) he
    exact ⟨hba ▸ hb, hgf ▸ hg⟩
  · intro h
    exact List.mem_flatMap.mpr
      ⟨a, h.1, List.mem_map.mpr ⟨f, h.2, rfl⟩⟩

def payloadKey (a f : String) : Option String :=
  if f = "positive.json" then some "mechanism"
  else if f = "negative.json" then
    if a = "N-OBS-07" then some "mutation" else some "mechanism"
  else none

theorem key_partition :
    attempts.filter (fun a =>
      decide (payloadKey a "negative.json" = some "mutation")) = ["N-OBS-07"] ∧
    (attempts.filter (fun a =>
      decide (payloadKey a "negative.json" = some "mechanism"))).length = 29 ∧
    (attempts.filter (fun a =>
      decide (payloadKey a "positive.json" = some "mechanism"))).length = 30 := by
  decide

variable {W R T I V S : Type}

def HasDecoder (Q : W → R) (target : W → T) : Prop :=
  ∃ d : R → T, ∀ w, d (Q w) = target w

theorem collision_blocks_decoder {Q : W → R} {t : W → T} {x y : W}
    (hq : Q x = Q y) (ht : t x ≠ t y) : ¬ HasDecoder Q t := by
  intro h
  obtain ⟨d, hd⟩ := h
  exact ht ((hd x).symm.trans ((congrArg d hq).trans (hd y)))

-- The first coordinate is observable in both models. The second coordinate
-- of the first model is fixed; that of the second model retains the world.
theorem same_reports_distinct_models (Q : W → R)
    (h : ∃ x y, x ≠ y ∧ Q x = Q y) :
    ∃ m₀ m₁ : W → R × W,
      m₀ ≠ m₁ ∧
      (∀ w, (m₀ w).1 = Q w ∧ (m₁ w).1 = Q w) ∧
      HasDecoder Q m₀ ∧ ¬ HasDecoder Q m₁ := by
  obtain ⟨x, y, hxy, hq⟩ := h
  refine ⟨fun w => (Q w, x), fun w => (Q w, w), ?_, ?_, ?_, ?_⟩
  · intro he
    exact hxy (congrArg (fun m : W → R × W => (m y).2) he)
  · intro w
    exact ⟨rfl, rfl⟩
  · exact ⟨fun r => (r, x), fun _ => rfl⟩
  · exact collision_blocks_decoder (t := fun w => (Q w, w)) hq
      (fun he => hxy (congrArg (fun p : R × W => p.2) he))

theorem injective_no_split (Q : W → R)
    (inj : ∀ x y, Q x = Q y → x = y) (latent : W → T) :
    (¬ ∃ x y, x ≠ y ∧ Q x = Q y) ∧
    (∀ x y, Q x = Q y → latent x = latent y) := by
  constructor
  · intro h
    obtain ⟨x, y, hn, he⟩ := h
    exact hn (inj x y he)
  · exact fun x y he => congrArg latent (inj x y he)

structure Context (I S : Type) where
  evidence : List I
  salience : S

def rescore (c : Context I S) (s : S) : Context I S :=
  { c with salience := s }

def addItem (c : Context I S) (i : I) : Context I S :=
  { c with evidence := i :: c.evidence }

-- Evidence IDs select observation coordinates, not attention weights.
def packet (Q : W → R) (obs : I → W → V) (c : Context I S) (w : W) :
    R × List V :=
  (Q w, c.evidence.map (fun i => obs i w))

def Cell (Q : W → R) (obs : I → W → V) (c : Context I S)
    (actual candidate : W) : Prop :=
  packet Q obs c candidate = packet Q obs c actual

theorem caseA (Q : W → R) (obs : I → W → V) (c : Context I S)
    (s : S) (hs : s ≠ c.salience) (t : W → T) :
    (rescore c s).salience ≠ c.salience ∧
    (rescore c s).evidence = c.evidence ∧
    (∀ a w, Cell Q obs (rescore c s) a w ↔ Cell Q obs c a w) ∧
    (HasDecoder (packet Q obs (rescore c s)) t ↔
     HasDecoder (packet Q obs c) t) :=
  ⟨hs, rfl, fun _ _ => Iff.rfl, Iff.rfl⟩

theorem cell_add (Q : W → R) (obs : I → W → V) (c : Context I S)
    (i : I) (a w : W) :
    Cell Q obs (addItem c i) a w ↔
      Cell Q obs c a w ∧ obs i w = obs i a := by
  simp only [Cell, packet, addItem, List.map_cons, Prod.mk.injEq, List.cons.injEq]
  exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩,
         fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

structure Rule (I : Type) where
  permits : I → Bool
  declaredAt : Nat

structure Event (I : Type) where
  item : I
  external : Bool
  seenAt : Nat

def submit (r : Rule I) (e : Event I) (c : Context I S) :
    Option (Context I S) :=
  if e.external = true ∧ r.permits e.item = true ∧ r.declaredAt < e.seenAt
  then some (addItem c e.item)
  else none

theorem caseB (Q : W → R) (obs : I → W → V) (c : Context I S)
    (r : Rule I) (e : Event I) (a b : W)
    (ok : e.external = true ∧ r.permits e.item = true ∧
          r.declaredAt < e.seenAt)
    (fresh : e.item ∉ c.evidence)
    (old : Cell Q obs c a b) (sep : obs e.item b ≠ obs e.item a) :
    submit r e c = some (addItem c e.item) ∧
    (∀ j, j ∈ c.evidence → j ∈ (addItem c e.item).evidence) ∧
    (e.item ∈ (addItem c e.item).evidence ∧ e.item ∉ c.evidence) ∧
    (∀ w, Cell Q obs (addItem c e.item) a w → Cell Q obs c a w) ∧
    Cell Q obs (addItem c e.item) a a ∧
    (Cell Q obs c a b ∧ ¬ Cell Q obs (addItem c e.item) a b) := by
  refine ⟨?_, ?_, ⟨?_, fresh⟩, ?_, rfl, old, ?_⟩
  · simp [submit, ok.1, ok.2.1, ok.2.2]
  · intro j hj
    exact List.mem_cons.mpr (Or.inr hj)
  · exact List.mem_cons.mpr (Or.inl rfl)
  · intro w hw
    exact ((cell_add Q obs c e.item a w).mp hw).1
  · intro hb
    exact sep ((cell_add Q obs c e.item a b).mp hb).2

theorem refused_update (r : Rule I) (e : Event I) (c : Context I S)
    (bad : e.external ≠ true ∨ r.permits e.item ≠ true ∨
           e.seenAt ≤ r.declaredAt) :
    submit r e c = none := by
  have hn : ¬ (e.external = true ∧ r.permits e.item = true ∧
               r.declaredAt < e.seenAt) := by
    intro h
    rcases bad with hx | hp | hlate
    · exact hx h.1
    · exact hp h.2.1
    · exact (Nat.not_lt_of_ge hlate) h.2.2
  simp [submit, hn]

theorem decoder_after_add (Q : W → R) (obs : I → W → V)
    (c : Context I S) (i : I) (t : W → T)
    (h : HasDecoder (packet Q obs c) t) :
    HasDecoder (packet Q obs (addItem c i)) t := by
  obtain ⟨d, hd⟩ := h
  exact ⟨fun p => d (p.1, p.2.tail), fun w => hd w⟩

-- Four-world instance, with w3 = (true,false) and w4 = (true,true).
def fourBase : Context Unit Bool := ⟨[], false⟩
def fourQ (w : Bool × Bool) : Bool := w.1
def fourObs (_ : Unit) (w : Bool × Bool) : Bool := w.2

theorem four_world_support (w : Bool × Bool) :
    (Cell fourQ fourObs fourBase (true, false) w ↔ w.1 = true) ∧
    (Cell fourQ fourObs (addItem fourBase ()) (true, false) w ↔
      w = (true, false)) := by
  rcases w with ⟨b, c⟩
  cases b <;> cases c <;> simp [Cell, packet, fourBase, fourQ, fourObs, addItem]

-- Given a report, these bits concern its certification; none is a decoder.
def certified (standard admissible finding : Bool) : Bool :=
  standard && admissible && finding

def authorized (standard admissible finding mandate issuer scope : Bool) : Bool :=
  certified standard admissible finding && mandate && issuer && scope

theorem certified_iff (s e f : Bool) :
    certified s e f = true ↔ s = true ∧ e = true ∧ f = true := by
  cases s <;> cases e <;> cases f <;> decide

theorem gates_independent :
    certified true true true = true ∧
    certified false true true = false ∧
    certified true false true = false ∧
    certified true true false = false := by
  decide

theorem decoder_vs_authority :
    HasDecoder (fun _ : Bool => ()) (fun _ : Bool => true) ∧
    authorized true true true false true true = false ∧
    authorized true true true true false true = false ∧
    authorized true true true true true false = false ∧
    authorized true true false true true true = false ∧
    authorized true true true true true true = true :=
  ⟨⟨fun _ => true, fun _ => rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

-- A specification of check ownership, not a theorem about filesystem I/O.
inductive Check where
  | editionBin    -- replay_observer_context.rs
  | m30Test       -- m30_replay_observer_context.rs
  | der10525

inductive Subject where
  | editions
  | copied (attempt filename : String)
  | warrantNumerals

def Covers : Check → Subject → Prop
  | .editionBin, .editions => True
  | .m30Test, .copied a f => (a, f) ∈ manifest
  | .der10525, .warrantNumerals => True
  | _, _ => False

theorem scope_exact (k : Check) (a f : String) :
    (Covers k .editions ↔ k = .editionBin) ∧
    (Covers k (.copied a f) ↔ k = .m30Test ∧ (a, f) ∈ manifest) ∧
    (Covers k .warrantNumerals ↔ k = .der10525) := by
  cases k <;> simp [Covers]

#print axioms manifest_partition
#print axioms mem_manifest
#print axioms key_partition
#print axioms collision_blocks_decoder
#print axioms same_reports_distinct_models
#print axioms injective_no_split
#print axioms caseA
#print axioms cell_add
#print axioms caseB
#print axioms refused_update
#print axioms decoder_after_add
#print axioms four_world_support
#print axioms certified_iff
#print axioms gates_independent
#print axioms decoder_vs_authority
#print axioms scope_exact

end ReplayObserverContext
