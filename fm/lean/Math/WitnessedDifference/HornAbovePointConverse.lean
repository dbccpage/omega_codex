import HornSoundnessTransfer

/-!
# HornAbovePointConverse: the above-point converse on every carrier

New statements, core only. HornSoundnessTransfer (DER-112) carries: a clause set all of
whose models satisfy `r x x -> x = y` transfers above the point, on every type; and the
converse with an explicit `DecidableEq` instance on the carrier. It records the converse
without that instance as neither carried nor refuted (OWE-45). This module carries it: the
converse holds on every carrier `α : Type`, with no instance argument.

Layer: formal distinction throughout, about the two-variable Horn grammar of
HornSoundnessTransfer and nothing wider.

Prior work this module leans on and does not restate: `Atom`, `Head`, `Clause`,
`ClauseSet`, `Atom.eval`, `Head.eval`, `ClauseHolds`, `Holds`, `TransfersAbovePoint`,
`forcesSingleton`, `forcesSingleton_holds_iff` and
`transfers_above_point_of_entails_forces_singleton` of HornSoundnessTransfer.

How the instance is avoided. A case split on `x = y` in the carrier is replaced by a search
in the grammar, which is decidable. Fix a model `r` on `α`, points `x`, `y` and `r x x`.
A Boolean table `g` on `Bool` is kept below the pullback of `r` along `false ↦ x`,
`true ↦ y` (`Below`), starting from the table with the single entry at `(false, false)`.
Because the clause set transfers above the point and `Bool` has two distinct points, the
table is not a model, and since truth of a clause on a table is decidable some clause is
violated at some pair of `Bool` (`exists_violation`). Its body holds on the table, hence
on `r`; so its head holds on `r`. If the head is falsum this is absurd. If the head is the
identity atom, the pair is off the diagonal and the head is `x = y`. Otherwise the head is
a relation atom false on the table and true on `r`, and the table grows by one entry
(`one_round`). A table on `Bool` has four entries, so the search ends
(`falseCount_upd_lt`, `search_ends`).

Result: `transfers_above_point_imp_entails_forces_singleton` with no instance, and the
equivalence `transfers_above_point_iff_entails_forces_singleton` on every type.

Supplied, not derived: the host (Lean core) and the grammar of HornSoundnessTransfer
(two variables, five atoms, falsum, carriers in `Type`).

Not claimed. Nothing about clause grammars with more variables, other atoms or carriers in
other universes. No minimum or lower bound is claimed.
-/

namespace WitnessedDifference.HornAbovePointConverse

open OmegaCodex.HornSoundnessTransfer

/-- The relation of a Boolean table on `Bool`. -/
def tbl (g : Bool → Bool → Bool) : Bool → Bool → Prop := fun u v => g u v = true

instance atomDec (g : Bool → Bool → Bool) (u v : Bool) :
    (a : Atom) → Decidable (a.eval (tbl g) u v)
  | .xx => inferInstanceAs (Decidable (g u u = true))
  | .xy => inferInstanceAs (Decidable (g u v = true))
  | .yx => inferInstanceAs (Decidable (g v u = true))
  | .yy => inferInstanceAs (Decidable (g v v = true))
  | .ident => inferInstanceAs (Decidable (u = v))

instance headDec (g : Bool → Bool → Bool) (u v : Bool) :
    (h : Head) → Decidable (h.eval (tbl g) u v)
  | .atom a => atomDec g u v a
  | .falsum => inferInstanceAs (Decidable False)

/-- The clause is violated on the table at the pair `(u, v)`. -/
def Viol (g : Bool → Bool → Bool) (c : Clause) (u v : Bool) : Prop :=
  (∀ a ∈ c.body, a.eval (tbl g) u v) ∧ ¬ c.head.eval (tbl g) u v

instance violDec (g : Bool → Bool → Bool) (c : Clause) (u v : Bool) :
    Decidable (Viol g c u v) := by
  unfold Viol
  exact inferInstance

/-! ## Search in the grammar -/

theorem bool_pair_search (P : Bool → Bool → Prop) (d : ∀ u v, Decidable (P u v)) :
    (∃ u v, P u v) ∨ ∀ u v, ¬ P u v := by
  cases d false false with
  | isTrue h => exact Or.inl ⟨_, _, h⟩
  | isFalse h00 =>
    cases d false true with
    | isTrue h => exact Or.inl ⟨_, _, h⟩
    | isFalse h01 =>
      cases d true false with
      | isTrue h => exact Or.inl ⟨_, _, h⟩
      | isFalse h10 =>
        cases d true true with
        | isTrue h => exact Or.inl ⟨_, _, h⟩
        | isFalse h11 =>
          exact Or.inr fun u v => by cases u <;> cases v <;> assumption

theorem clause_search (g : Bool → Bool → Bool) (c : Clause) :
    (∃ u v, Viol g c u v) ∨ ClauseHolds (tbl g) c := by
  rcases bool_pair_search (Viol g c) (fun u v => violDec g c u v) with h | h
  · exact Or.inl h
  · exact Or.inr fun u v hb => Decidable.byContradiction fun hn => h u v ⟨hb, hn⟩

theorem set_search (g : Bool → Bool → Bool) :
    ∀ phi : ClauseSet, (∃ c ∈ phi, ∃ u v, Viol g c u v) ∨ Holds (tbl g) phi
  | [] => Or.inr fun _ hc => absurd hc List.not_mem_nil
  | c :: cs => by
    rcases clause_search g c with h | h
    · exact Or.inl ⟨c, List.mem_cons_self, h⟩
    · rcases set_search g cs with h' | h'
      · obtain ⟨d, hd, hv⟩ := h'
        exact Or.inl ⟨d, List.mem_cons_of_mem _ hd, hv⟩
      · refine Or.inr fun d hd => ?_
        rcases List.mem_cons.mp hd with e | e
        · rw [e]
          exact h
        · exact h' d e

/-- A table that is not a model has a violated clause at some pair. -/
theorem exists_violation (phi : ClauseSet) (g : Bool → Bool → Bool)
    (h : ¬ Holds (tbl g) phi) : ∃ c ∈ phi, ∃ u v, Viol g c u v :=
  (set_search g phi).elim (fun h' => h') (fun h' => absurd h' h)

/-! ## Tables below a model -/

/-- The map `false ↦ x`, `true ↦ y`. -/
def emb {α : Type} (x y : α) : Bool → α := fun u => cond u y x

/-- Every entry of the table is an assertion of `r` along `emb`. -/
def Below {α : Type} (r : α → α → Prop) (x y : α) (g : Bool → Bool → Bool) : Prop :=
  ∀ u v, g u v = true → r (emb x y u) (emb x y v)

theorem atom_transfer {α : Type} (r : α → α → Prop) (x y : α) (g : Bool → Bool → Bool)
    (hb : Below r x y g) (u v : Bool) (a : Atom) :
    a.eval (tbl g) u v → a.eval r (emb x y u) (emb x y v) := by
  cases a with
  | xx => exact hb u u
  | xy => exact hb u v
  | yx => exact hb v u
  | yy => exact hb v v
  | ident => exact fun h => congrArg (emb x y) h

/-- The table with one more entry. -/
def upd (g : Bool → Bool → Bool) (u' v' : Bool) : Bool → Bool → Bool :=
  fun u v => g u v || (u == u' && v == v')

/-- The number of `false` entries of a table. -/
def falseCount (g : Bool → Bool → Bool) : Nat :=
  cond (g false false) 0 1 + cond (g false true) 0 1 + cond (g true false) 0 1 +
    cond (g true true) 0 1

theorem upd_keeps (g : Bool → Bool → Bool) (u' v' u v : Bool) (h : g u v = true) :
    upd g u' v' u v = true := by
  show (g u v || (u == u' && v == v')) = true
  rw [h]
  rfl

theorem falseCount_upd_lt (g : Bool → Bool → Bool) (u' v' : Bool) (h : ¬ g u' v' = true) :
    falseCount (upd g u' v') < falseCount g := by
  cases u' <;> cases v' <;>
    cases h00 : g false false <;> cases h01 : g false true <;>
    cases h10 : g true false <;> cases h11 : g true true <;>
    simp [falseCount, upd, h00, h01, h10, h11] at h ⊢

theorem below_upd {α : Type} (r : α → α → Prop) (x y : α) (g : Bool → Bool → Bool)
    (hb : Below r x y g) (u' v' : Bool) (hr : r (emb x y u') (emb x y v')) :
    Below r x y (upd g u' v') := by
  intro u v h
  cases hg : g u v with
  | true => exact hb u v hg
  | false =>
    have h' : (g u v || (u == u' && v == v')) = true := h
    rw [hg] at h'
    cases u <;> cases v <;> cases u' <;> cases v' <;>
      first
        | exact hr
        | exact absurd h' (by decide)

/-! ## The search ends -/

theorem one_round (phi : ClauseSet) (hT : TransfersAbovePoint phi) {α : Type}
    (r : α → α → Prop) (hphi : Holds r phi) (x y : α) (g : Bool → Bool → Bool)
    (hg : g false false = true) (hb : Below r x y g)
    (next : ∀ g' : Bool → Bool → Bool, falseCount g' < falseCount g →
      g' false false = true → Below r x y g' → x = y) : x = y := by
  have hnot : ¬ Holds (tbl g) phi := fun hm =>
    hT Bool (tbl g) false false ⟨false, true, fun e => Bool.noConfusion e⟩ hm hg rfl
  obtain ⟨c, hc, u, v, hbody, hhead⟩ := exists_violation phi g hnot
  have hr : c.head.eval r (emb x y u) (emb x y v) :=
    hphi c hc (emb x y u) (emb x y v) (fun a ha => atom_transfer r x y g hb u v a (hbody a ha))
  have adv : ∀ u' v' : Bool, r (emb x y u') (emb x y v') → ¬ g u' v' = true → x = y :=
    fun u' v' h1 h2 => next (upd g u' v') (falseCount_upd_lt g u' v' h2)
      (upd_keeps g u' v' false false hg) (below_upd r x y g hb u' v' h1)
  cases hh : c.head with
  | falsum =>
    rw [hh] at hr
    exact False.elim hr
  | atom a =>
    rw [hh] at hr hhead
    cases a with
    | xx => exact adv u u hr hhead
    | xy => exact adv u v hr hhead
    | yx => exact adv v u hr hhead
    | yy => exact adv v v hr hhead
    | ident =>
      cases u <;> cases v
      · exact absurd rfl hhead
      · exact hr
      · exact Eq.symm hr
      · exact absurd rfl hhead

theorem search_ends (phi : ClauseSet) (hT : TransfersAbovePoint phi) {α : Type}
    (r : α → α → Prop) (hphi : Holds r phi) (x y : α) :
    ∀ (n : Nat) (g : Bool → Bool → Bool), falseCount g < n → g false false = true →
      Below r x y g → x = y
  | 0, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, g, hn, hg, hb =>
    one_round phi hT r hphi x y g hg hb fun g' hlt hg' hb' =>
      search_ends phi hT r hphi x y n g' (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hn)) hg' hb'

/-- The table with the single entry at `(false, false)`. -/
def seed : Bool → Bool → Bool := fun u v => !u && !v

theorem seed_below {α : Type} (r : α → α → Prop) (x y : α) (hx : r x x) :
    Below r x y seed := by
  intro u v h
  cases u <;> cases v
  · exact hx
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-! ## The converse on every carrier -/

/-- **Converse of `transfers_above_point_of_entails_forces_singleton` on every carrier.**
No `DecidableEq` instance is taken. -/
theorem transfers_above_point_imp_entails_forces_singleton
    (phi : ClauseSet) (h : TransfersAbovePoint phi) (α : Type)
    (r : α → α → Prop) (hphi : Holds r phi) : ClauseHolds r forcesSingleton :=
  (forcesSingleton_holds_iff r).mpr fun x y hx =>
    search_ends phi h r hphi x y (falseCount seed + 1) seed (Nat.lt_succ_self _) rfl
      (seed_below r x y hx)

/-- **Transfer above the point is entailment of `r x x -> x = y`, on every type.** -/
theorem transfers_above_point_iff_entails_forces_singleton (phi : ClauseSet) :
    TransfersAbovePoint phi ↔
      ∀ (α : Type) (r : α → α → Prop), Holds r phi → ClauseHolds r forcesSingleton :=
  ⟨fun h α r hphi => transfers_above_point_imp_entails_forces_singleton phi h α r hphi,
    transfers_above_point_of_entails_forces_singleton phi⟩

/-- The converse at a carrier with no decidable equality in the host: predicates on the
naturals. -/
theorem predicate_carrier_instance (phi : ClauseSet) (h : TransfersAbovePoint phi)
    (r : (Nat → Prop) → (Nat → Prop) → Prop) (hphi : Holds r phi) (p q : Nat → Prop)
    (hp : r p p) : p = q :=
  (forcesSingleton_holds_iff r).mp
    (transfers_above_point_imp_entails_forces_singleton phi h (Nat → Prop) r hphi) p q hp

end WitnessedDifference.HornAbovePointConverse
