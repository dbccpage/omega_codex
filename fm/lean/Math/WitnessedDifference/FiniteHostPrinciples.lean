import WitnessedDifference.LocatedCellPrices

namespace WitnessedDifference.FiniteHostPrinciples
open WitnessedDifference.LocatedCellPrices (EM)

/-- Finite domains allow repeated propositional elimination of totality.
No decision procedure on the relation or uniqueness of its output is needed. -/
theorem finite_selection {Y : Type} (n : Nat) (R : Fin n → Y → Prop)
    (total : ∀ i, ∃ y, R i y) : ∃ f : Fin n → Y, ∀ i, R i (f i) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨first,hfirst⟩ := total 0
    obtain ⟨tail,htail⟩ := ih (fun i => R i.succ) (fun i => total i.succ)
    exact ⟨Fin.cases first tail, Fin.cases hfirst htail⟩

def FiniteBoolComp := ∀ n (p : Fin n → Prop), ∃ f : Fin n → Bool, ∀ i, p i ↔ f i=true

theorem finite_comprehension_iff_em : FiniteBoolComp ↔ EM := by
  constructor
  · intro h P
    obtain ⟨f,hf⟩ := h 1 (fun _ => P)
    cases e : f 0 with
    | true => exact Or.inl ((hf 0).2 e)
    | false => exact Or.inr fun hp => Bool.noConfusion (e.symm.trans ((hf 0).1 hp))
  · intro em n p
    exact finite_selection n (fun i b => p i ↔ b=true) (fun i => by
      rcases em (p i) with yes | no
      · exact ⟨true, fun _ => rfl, fun _ => yes⟩
      · exact ⟨false, fun hp => (no hp).elim, fun e => Bool.noConfusion e⟩)

inductive World where | root | left | right deriving DecidableEq

def Access (w v : World) := w = .root ∨ w = v
def Atom (w : World) := w = .left
def Neg (p : World → Prop) (w : World) := ∀ v, Access w v → ¬ p v

theorem access_refl (w : World) : Access w w := Or.inr rfl

theorem access_trans {u v w : World} (uv : Access u v) (vw : Access v w) : Access u w := by
  rcases uv with e | e
  · exact Or.inl e
  · exact e ▸ vw

theorem atom_monotone {w v : World} (h : Access w v) (a : Atom w) : Atom v := by
  rcases h with e | e
  · cases a.symm.trans e
  · exact e ▸ a

theorem fork_root_em_fails : ¬ (Atom .root ∨ Neg Atom .root) := by
  rintro (yes | no)
  · cases yes
  · exact no .left (Or.inl rfl) rfl

theorem fork_root_wlem_fails : ¬ (Neg Atom .root ∨ Neg (Neg Atom) .root) := by
  rintro (no | nn)
  · exact no .left (Or.inl rfl) rfl
  · apply nn .right (Or.inl rfl)
    intro v h e
    rcases h with impossible | eq
    · cases impossible
    · cases eq.trans e

/-- A Boolean chosen at the root on a constant singleton must persist at both leaves. -/
theorem fork_no_characteristic_bool :
    ¬ ∃ b : Bool, ∀ v, Access .root v → (Atom v ↔ b=true) := by
  rintro ⟨b,h⟩
  have yes := (h .left (Or.inl rfl)).1 rfl
  have no := (h .right (Or.inl rfl)).2 yes
  cases no

/-- The relation gives the programs which return true at an input. A Boolean
function is tracked if some one program recognizes its true values. -/
def Tracked (returnsTrue : Nat → Nat → Prop) (f : Nat → Bool) :=
  ∃ e, ∀ n, returnsTrue e n ↔ f n = true

def Diagonal (returnsTrue : Nat → Nat → Prop) (n : Nat) (b : Bool) :=
  (¬ returnsTrue n n) ↔ b = true

theorem diagonal_untracked (returnsTrue : Nat → Nat → Prop) :
    ¬ ∃ f, Tracked returnsTrue f ∧ ∀ n, Diagonal returnsTrue n (f n) := by
  rintro ⟨f,⟨e,tracker⟩,graph⟩
  have self : (¬ returnsTrue e e) ↔ returnsTrue e e := (graph e).trans (tracker e).symm
  have no : ¬ returnsTrue e e := fun yes => (self.mpr yes) yes
  exact no (self.mp no)

theorem diagonal_total_unique (returnsTrue : Nat → Nat → Prop) (em : EM) (n : Nat) :
    ∃ b, Diagonal returnsTrue n b ∧ ∀ c, Diagonal returnsTrue n c → c=b := by
  rcases em (returnsTrue n n) with yes | no
  · refine ⟨false, ⟨fun h => (h yes).elim, fun e => Bool.noConfusion e⟩, ?_⟩
    intro c hc
    cases c with
    | false => rfl
    | true => exact ((hc.mpr rfl) yes).elim
  · exact ⟨true, ⟨fun _ => rfl, fun _ => no⟩, fun _ hc => hc.mp no⟩

end WitnessedDifference.FiniteHostPrinciples
