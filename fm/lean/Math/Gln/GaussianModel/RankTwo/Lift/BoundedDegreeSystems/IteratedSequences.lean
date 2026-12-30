import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Map

namespace RankTwoForms.Lift
open Filter Function

variable {α : Type*} {f : Filter α} {g n : ℕ}

def iteratedUpdateFilter (f : Filter α) : ℕ → Filter (ℕ → α)
  | 0 => ⊤
  | n + 1 => (iteratedUpdateFilter f n).bind fun O => f.map (update O n)

theorem eventually_iteratedFilter_succ {p : (ℕ → α) → Prop} : (∀ᶠ O in iteratedUpdateFilter f (n + 1), p O) ↔ ∀ᶠ O in iteratedUpdateFilter f n, ∀ᶠ x in f, p (update O n x) :=
  eventually_bind

instance [f.NeBot] : (iteratedUpdateFilter f n).NeBot := by
  have := nonempty_of_neBot f
  induction n with
  | zero => exact (inferInstance : NeBot (⊤ : Filter (ℕ → α)))
  | succ n _ => exact ⟨fun h => (eventually_iteratedFilter_succ.1 (eventually_false_iff_eq_bot.2 h)).exists.elim fun _ h => h.exists.elim fun _ => id⟩

theorem eventually_iterated_sequence {p : (ℕ → α) → α → Prop} (l : g < n) (d : ∀ O O' x, (∀ k < g, O k = O' k) → p O x → p O' x)
    (h : ∀ O, ∀ᶠ x in f, p O x) : ∀ᶠ O in iteratedUpdateFilter f n, p O (O g) := by
  induction n, l using Nat.le_induction with
  | base =>
    exact eventually_iteratedFilter_succ.2 <| .of_forall fun O => (h O).mono fun x k =>
      d O _ _ (fun _ l => (update_of_ne l.ne ..).symm) (by rwa [update_self])
  | succ n l ih =>
    exact eventually_iteratedFilter_succ.2 <| ih.mono fun O k => .of_forall fun x =>
      d O _ _ (fun _ _ => (update_of_ne (by omega) ..).symm) (by rwa [update_of_ne (by omega)])

theorem tendsto_apply_iteratedFilter (l : g < n) : Tendsto (· g) (iteratedUpdateFilter f n) f := fun s h => eventually_iterated_sequence (p := fun _ => (· ∈ s)) l (fun _ _ _ _ => id) fun _ => h

end RankTwoForms.Lift
