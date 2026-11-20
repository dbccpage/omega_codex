/-! Finite product observations, token verdicts and incidence counting. -/
namespace Reasoning.ReadyFollowup

inductive Move (α β : Type) where
  | left (f : α → α)
  | right (g : β → β)

def act (m : Move α β) (p : α × β) : α × β :=
  match m with
  | .left f => (f p.1, p.2)
  | .right g => (p.1, g p.2)

def trace (p : α × β) : List (Move α β) → List (α × β)
  | [] => [p]
  | m :: ms => p :: trace (act m p) ms

def adjacent : List (α × β) → Prop
  | p :: q :: rest => (p.1 = q.1 ∨ p.2 = q.2) ∧ adjacent (q :: rest)
  | _ => True

theorem one_locus (p : α × β) (ms : List (Move α β)) : adjacent (trace p ms) := by
  induction ms generalizing p with
  | nil => trivial
  | cons m ms ih =>
    have step : p.1 = (act m p).1 ∨ p.2 = (act m p).2 := by
      cases m with
      | left => exact Or.inr rfl
      | right => exact Or.inl rfl
    cases ms <;> exact ⟨step, ih _⟩

theorem square_tapes :
    let l : Move Bool Bool := .left (!·)
    let r : Move Bool Bool := .right (!·)
    let p := (false,false)
    act r (act l p) = act l (act r p) ∧ trace p [l,r] ≠ trace p [r,l] := by decide

/-- The only transition flips the state. Every invariant charge takes equal values on the pair. -/
theorem token_verdict (charge : Bool → α) (conserved : ∀ b, charge (!b) = charge b) :
    (∀ b, charge b = charge false) ∧
    ([true].head? == some true) ≠ (([true].map (!·)).head? == some true) := by
  constructor
  · intro b
    cases b with
    | false => rfl
    | true => exact conserved false
  · decide

-- Rows of the incidence matrix may count multiplicities. Zero/one incidence is a special case.
def total (f : α → Nat) (xs : List α) : Nat := (xs.map f).sum

private theorem total_add (f g : α → Nat) (xs : List α) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total, List.map_cons, List.sum_cons] at *; omega

private theorem total_zero (xs : List α) : total (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [total] using ih

theorem count_by_ray (inc : κ → α → Nat) (v : α → Nat) (cs : List κ) (rs : List α) :
    total (fun c => total (fun r => inc c r * v r) rs) cs =
      total (fun r => total (fun c => inc c r) cs * v r) rs := by
  induction cs with
  | nil =>
    change 0 = total (fun r => 0 * v r) rs
    simp only [Nat.zero_mul, total_zero]
  | cons c cs ih =>
    change total (fun r => inc c r * v r) rs + _ =
      total (fun r => (inc c r + total (fun a => inc a r) cs) * v r) rs
    simp only [Nat.add_mul, total_add]
    exact congrArg (fun z => total (fun r => inc c r * v r) rs + z) ih

private theorem sum_ones (cs : List κ) (f : κ → Nat) (h : ∀ c ∈ cs, f c = 1) :
    total f cs = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have a := h c (by simp)
    have b := ih (fun x hx => h x (by simp [hx]))
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at *; omega

private theorem divides_total (d : Nat) (f : α → Nat) (rs : List α)
    (h : ∀ r ∈ rs, d ∣ f r) : d ∣ total f rs := by
  induction rs with
  | nil => exact Nat.dvd_zero _
  | cons r rs ih =>
    exact Nat.dvd_add (h r (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem degree_obstruction (inc : κ → α → Nat) (rs : List α) (cs : List κ) (d : Nat)
    (degrees : ∀ r ∈ rs, d ∣ total (fun c => inc c r) cs) (fails : ¬ d ∣ cs.length) :
    ¬ ∃ v : α → Nat, ∀ c ∈ cs, total (fun r => inc c r * v r) rs = 1 := by
  rintro ⟨v,h⟩
  apply fails
  rw [← sum_ones cs _ h, count_by_ray]
  exact divides_total d _ rs (fun r hr => Nat.dvd_mul_right_of_dvd (degrees r hr) _)

end Reasoning.ReadyFollowup
