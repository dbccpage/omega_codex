import WitnessedDifference.CancellationCertificate

namespace Reasoning.GradeOneCensus

open WitnessedDifference.CancellationCertificate

def balance (l : List Int) (k : Int) : Int := (cnt k l : Int) - cnt (-k) l

def accepts (a b : Int) : Bool := decide ((0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0))

theorem count_absent (l : List Int) (x : Int) (outside : x ∉ l) : cnt x l = 0 := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [List.mem_cons, not_or] at outside
    simp [cnt, Ne.symm outside.1, ih outside.2]

theorem census_decision (l : List Int) (bounds : ∀ x ∈ l, -2 ≤ x ∧ x ≤ 2) :
    accepts (balance l 1) (balance l 2) = true ↔ Certificate l := by
  unfold accepts
  rw [show ∀ p : Prop, ∀ [Decidable p], (decide p = true) ↔ p from fun _ _ => ⟨of_decide_eq_true, decide_eq_true⟩, certificate_iff_dominated]
  simp only [balance, Dominated, DominatedPos, DominatedNeg]
  have hz (k : Int) (h : 2 < k) : cnt k l = 0 ∧ cnt (-k) l = 0 :=
    ⟨count_absent l k (fun hx => by have := bounds _ hx; omega),
     count_absent l (-k) (fun hx => by have := bounds _ hx; omega)⟩
  constructor
  · rintro (pos | neg)
    · left; intro k hk
      by_cases h1 : k = 1
      · subst k; omega
      by_cases h2 : k = 2
      · subst k; omega
      have h := hz k (by omega)
      omega
    · right; intro k hk
      by_cases h1 : k = 1
      · subst k; omega
      by_cases h2 : k = 2
      · subst k; omega
      have h := hz k (by omega)
      omega
  · rintro (pos | neg)
    · left; have := pos 1 (by decide); have := pos 2 (by decide); exact ⟨by omega, by omega⟩
    · right; have := neg 1 (by decide); have := neg 2 (by decide); exact ⟨by omega, by omega⟩

/-- Sum one decision per path of length n, with a branch for each of the five letters. -/
def tally (leaf : Int → Int → Nat) : Nat → Int → Int → Nat
  | 0, a, b => leaf a b
  | n+1, a, b =>
    tally leaf n a (b-1) + tally leaf n (a-1) b + tally leaf n a b +
    tally leaf n (a+1) b + tally leaf n a (b+1)

theorem balances_step (x : Int) (xs : List Int) (hx : x ∈ [-2,-1,0,1,2]) :
    (balance (x::xs) 1, balance (x::xs) 2) =
      (balance xs 1 + (if x = 1 then 1 else if x = -1 then -1 else 0),
       balance xs 2 + (if x = 2 then 1 else if x = -2 then -1 else 0)) := by
  simp at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    simp [balance, cnt] <;> omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem length_six_census :
    tally (fun _ _ => 1) 6 0 0 = 15625 ∧
    tally (fun a b => if accepts a b then 1 else 0) 6 0 0 = 11301 ∧
    tally (fun a b => if accepts a b then 0 else 1) 6 0 0 = 4324 := by decide +kernel

end Reasoning.GradeOneCensus
