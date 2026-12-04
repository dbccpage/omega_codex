import WitnessedDifference.SuccessionNaturals

/-! OWE-251. Decidable equality on the abstract carrier suffices for an executable
rank, even though the surjectivity witness lives in Prop. Search terminates using that
witness only in the accessibility proof. A rank conversely decides equality. -/
namespace WitnessedDifference.AbstractSuccessionRecursion
open WitnessedDifference.SuccessionNaturals
universe u v

def Next (p : Nat → Prop) (j i : Nat) : Prop := j = i + 1 ∧ ¬ p i

theorem search_accessible {p : Nat → Prop} {m : Nat} (hm : p m) (d i : Nat)
    (e : i + d = m) : Acc (Next p) i := by
  induction d generalizing i with
  | zero =>
    have eq : i = m := by omega
    exact .intro i fun _ h => False.elim (h.2 (eq ▸ hm))
  | succ d ih =>
    exact .intro i fun j h => ih j (by have := h.1; omega)

local instance searchOrder (p : Nat → Prop) : WellFoundedRelation {n // Acc (Next p) n} where
  rel a b := Next p a.val b.val
  wf := by
    constructor
    rintro ⟨n,hn⟩
    induction hn with
    | intro n down ih =>
      exact .intro _ fun ⟨j,_⟩ hj => ih j hj

def search (p : Nat → Prop) [DecidablePred p] (i : Nat) (acc : Acc (Next p) i) :
    {n // p n} :=
  if hi : p i then ⟨i, hi⟩ else search p (i+1) (acc.inv ⟨rfl,hi⟩)
termination_by (⟨i, acc⟩ : {n // Acc (Next p) n})
decreasing_by exact ⟨rfl, hi⟩

structure Rank {α : Type u} (S : Pointed α) where
  index : α → Nat
  correct (a : α) : iter S (index a) = a

def findRank {α : Type u} [DecidableEq α] {S : Pointed α} (h : Minimal S) : Rank S := by
  let find (a : α) := search (fun n => iter S n = a) 0 (by
    obtain ⟨m,hm⟩ := iter_surjective h a
    exact search_accessible hm m 0 (Nat.zero_add m))
  exact ⟨fun a => (find a).val, fun a => (find a).property⟩

def rankDecEq {α : Type u} {S : Pointed α} (r : Rank S) : DecidableEq α := fun a b =>
  decidable_of_iff (r.index a = r.index b)
    ⟨fun e => (r.correct a).symm.trans ((congrArg (iter S) e).trans (r.correct b)),
     congrArg r.index⟩

theorem rank_iff_decidable_equality {α : Type u} {S : Pointed α} (h : Minimal S) :
    Nonempty (Rank S) ↔ Nonempty (DecidableEq α) :=
  ⟨fun ⟨r⟩ => ⟨rankDecEq r⟩, fun ⟨d⟩ => ⟨@findRank α d S h⟩⟩

section
variable {α : Type u} {S : Pointed α} (r : Rank S) (h : IsSuccession S)

include h

theorem rank_iter (n : Nat) : r.index (iter S n) = n :=
  iter_injective h.inj h.fresh _ _ (r.correct _)

variable (P : α → Type v) (z : P S.origin) (step : ∀ a, P a → P (S.step a))

def along : (n : Nat) → P (iter S n)
  | 0 => z
  | n+1 => step _ (along n)

def eliminate (a : α) : P a := r.correct a ▸ along P z step (r.index a)

theorem eliminate_iter (n : Nat) : eliminate r P z step (iter S n) = along P z step n := by
  have transport {m : Nat} (em : m = n) (e : iter S m = iter S n) :
      (e ▸ along P z step m) = along P z step n := by subst m; rfl
  exact transport (rank_iter r h n) _

theorem eliminate_origin : eliminate r P z step S.origin = z := eliminate_iter r h P z step 0

theorem eliminate_step (a : α) :
    eliminate r P z step (S.step a) = step a (eliminate r P z step a) := by
  obtain ⟨n,rfl⟩ := iter_surjective h.minimal a
  exact (eliminate_iter r h P z step (n+1)).trans
    (congrArg (step _) (eliminate_iter r h P z step n).symm)

def sum (a b : α) : α := stepN S (r.index b) a

theorem sum_graph (a b c : α) : Plus S a b c ↔ sum r a b = c := by
  have graph : Plus S a b (sum r a b) := ⟨_, r.correct b, rfl⟩
  exact ⟨fun hp => plus_functional (coherent_of_minimal h.minimal) graph hp,
         fun eq => eq ▸ graph⟩

def translate {β : Type v} (T : Pointed β) (a : α) : β := iter T (r.index a)

theorem translate_graph {β : Type v} (T : Pointed β) (a : α) (b : β) :
    Corr S T a b ↔ translate r T a = b := by
  constructor
  · rintro ⟨n, hn, hb⟩
    have en := iter_injective h.inj h.fresh _ _ ((r.correct a).trans hn.symm)
    simpa [translate, en] using hb
  · exact fun eq => ⟨_,r.correct _,eq⟩

end
end WitnessedDifference.AbstractSuccessionRecursion
