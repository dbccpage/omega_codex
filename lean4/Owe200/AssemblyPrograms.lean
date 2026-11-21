import Init

namespace Owe200.Assembly

/-- Finite program syntax. Values, including closures and Boolean outputs,
    may themselves be passed as inputs. -/
inductive Program where
  | identity
  | constant (value : Program)
  | compose (outer inner : Program)
  | bit (value : Bool)
  | pair (left right : Program)
  | first
  | second
  | pairWith (left right : Program)
  | curry (body : Program)
  | closure (body env : Program)
  | applyPair
  | casesBit (onFalse onTrue : Program)
  deriving DecidableEq

namespace Program

inductive Runs : Program → Program → Program → Prop where
  | identity : Runs .identity x x
  | constant : Runs (.constant y) x y
  | compose : Runs f x y → Runs g y z → Runs (.compose g f) x z
  | first : Runs .first (.pair a b) a
  | second : Runs .second (.pair a b) b
  | pairWith : Runs f x a → Runs g x b → Runs (.pairWith f g) x (.pair a b)
  | curry : Runs (.curry e) r (.closure e r)
  | closure : Runs e (.pair r a) b → Runs (.closure e r) a b
  | applyPair : Runs e a b → Runs .applyPair (.pair e a) b
  | falseCase : Runs f r y → Runs (.casesBit f t) (.pair r (.bit false)) y
  | trueCase : Runs t r y → Runs (.casesBit f t) (.pair r (.bit true)) y

/-- Fuel bounds the height of the finite evaluation tree. A larger bound
    preserves every completed evaluation. -/
def eval : Nat → Program → Program → Option Program
  | 0, _, _ => none
  | _+1, .identity, x => some x
  | _+1, .constant y, _ => some y
  | n+1, .compose g f, x => do eval n g (← eval n f x)
  | _+1, .first, .pair a _ => some a
  | _+1, .second, .pair _ b => some b
  | n+1, .pairWith f g, x => do return .pair (← eval n f x) (← eval n g x)
  | _+1, .curry e, r => some (.closure e r)
  | n+1, .closure e r, a => eval n e (.pair r a)
  | n+1, .applyPair, .pair e a => eval n e a
  | n+1, .casesBit f _, .pair r (.bit false) => eval n f r
  | n+1, .casesBit _ t, .pair r (.bit true) => eval n t r
  | _, _, _ => none

theorem runs_of_eval {e x y : Program} {n : Nat} (h : eval n e x = some y) : Runs e x y := by
  induction n generalizing e x y with
  | zero => simp [eval] at h
  | succ n ih =>
    cases e with
    | identity | constant | curry => simp [eval] at h; subst_vars; constructor
    | first | second =>
      cases x <;> simp [eval] at h
      subst_vars; constructor
    | bit | pair => simp [eval] at h
    | compose =>
      obtain ⟨_, a, b⟩ := Option.bind_eq_some_iff.mp h
      exact .compose (ih a) (ih b)
    | pairWith =>
      simp [eval, Option.bind_eq_some_iff] at h
      obtain ⟨_, a, _, b, rfl⟩ := h
      exact .pairWith (ih a) (ih b)
    | closure => exact .closure (ih h)
    | applyPair =>
      cases x <;> simp [eval] at h
      exact .applyPair (ih h)
    | casesBit =>
      cases x <;> try simp [eval] at h
      rename_i r flag
      cases flag <;> try simp [eval] at h
      rename_i b
      cases b
      · exact .falseCase (ih h)
      · exact .trueCase (ih h)

private theorem eventually {e x y} (h : Runs e x y) :
    ∃ k, ∀ n ≥ k, eval n e x = some y := by
  induction h with
  | identity | constant | first | second | curry =>
    exact ⟨1, fun n hn => by cases n <;> simp_all [eval]⟩
  | compose _ _ ih jh | pairWith _ _ ih jh =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := jh
    refine ⟨max a b + 1, fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n =>
      have h₁ : a ≤ n := by omega
      have h₂ : b ≤ n := by omega
      simp [eval, ha n h₁, hb n h₂]
  | closure _ ih | applyPair _ ih | falseCase _ ih | trueCase _ ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k+1, fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ n => exact hk n (by omega)

theorem runs_iff_eval {e x y} : Runs e x y ↔ ∃ n, eval n e x = some y := by
  constructor
  · intro h; obtain ⟨k, hk⟩ := eventually h; exact ⟨k, hk k (Nat.le_refl _)⟩
  · rintro ⟨_, h⟩; exact runs_of_eval h

theorem Runs.deterministic {e x y z} (h : Runs e x y) (k : Runs e x z) : y = z := by
  obtain ⟨a, ha⟩ := eventually h
  obtain ⟨b, hb⟩ := eventually k
  exact Option.some.inj ((ha (max a b) (Nat.le_max_left ..)).symm.trans
    (hb (max a b) (Nat.le_max_right ..)))

#print axioms runs_iff_eval
#print axioms Runs.deterministic

end Program
end Owe200.Assembly
