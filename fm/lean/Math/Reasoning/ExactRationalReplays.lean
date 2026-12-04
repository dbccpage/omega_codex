import WitnessedDifference.RationalLorentzBoost
import WitnessedDifference.ConstructiveRationalHost
import WitnessedDifference.LocalCalculus

namespace Reasoning.ExactRationalReplays
open WitnessedDifference FiniteHermitianization RationalLorentzBoost
open Lean.Grind Std
open ConstructiveOrderedField LocalCalculus

theorem clock_witness :
    (∀ t x : Q, squaredInterval (threeFifthsBoost t x).1 (threeFifthsBoost t x).2 = squaredInterval t x) ∧
    squaredInterval 10 0 = 10*10 ∧ squaredInterval 5 3 = 4*4 ∧ squaredInterval 5 (-3) = 4*4 ∧
    (4+4:Q) < 10 ∧ threeFifthsBoost 0 4 = (-3,5) :=
  ⟨three_fifths_boost_preserves_interval,by decide +kernel⟩

def nodes : List Q := [1/16,1/36,1/64]
def cubic (x : Q) := (x-1/16)*(x-1/36)*(x-1/64)
def neville (a b c : Q) := (4/15)*a + (-81/35)*b + (64/21)*c

/-- The ledger's rational extrapolate differs from its own three samples. -/
theorem neville_moments :
    neville 1 1 1 = 1 ∧ neville (1/16) (1/36) (1/64) = 0 ∧
    neville ((1/16)*(1/16)) ((1/36)*(1/36)) ((1/64)*(1/64)) = 0 ∧
    (4/15+81/35+64/21 : Q) = 197/35 ∧ nodes.map cubic = [0,0,0] ∧ cubic 0 = -1/36864 ∧
    neville 912 33012 973824 = 20241820/7 ∧ neville 912 33012 973824 ≠ 99562368/35 := by decide +kernel

structure Stage where
  a : Q
  b : Q
  alpha : Q
  beta : Q
  eta : Q

def update (s : Stage) (xr : Q × Q) : Q × Q :=
  (s.a*xr.1+s.b,(mag s.a+s.alpha)*xr.2+s.alpha*mag xr.1+s.beta+s.eta)

def calibrate (ss : List Stage) (xr : Q × Q) := ss.foldl (fun z s => update s z) xr

theorem affine_stages (s : Stage) (ss : List Stage) (x r : Q) :
    calibrate (s::ss) (x,r) = calibrate ss
      (s.a*x+s.b,(mag s.a+s.alpha)*r+s.alpha*mag x+s.beta+s.eta) ∧
    calibrate [⟨2,1,1/10,1/20,1/20⟩,⟨3,0,1/10,1/10,0⟩] (1,0) = (9,51/50) :=
  ⟨rfl,by decide +kernel⟩

theorem weighted_sum_zero (xs : List Q) (h : ∀ x ∈ xs, 0 ≤ x) :
    xs.foldr (·+·) 0 = 0 ↔ ∀ x ∈ xs, x = 0 := by
  have nonneg (l : List Q) (hl : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.foldr (·+·) 0 := by
    induction l with
    | nil => exact Std.le_refl 0
    | cons a l ih => exact Q.add_nonneg (hl a (.head _)) (ih fun x hx => hl x (.tail _ hx))
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (.head _)
    have ht : ∀ x ∈ xs, 0 ≤ x := fun x hx => h x (.tail _ hx)
    have hs := nonneg xs ht
    change a + xs.foldr (·+·) 0 = 0 ↔ _
    constructor
    · intro he
      have hle := OrderedAdd.add_le_add (Std.le_refl a) hs
      rw [Q.add_zero,he] at hle
      have az := Std.le_antisymm hle ha
      rw [az,Q.zero_add] at he
      exact List.forall_mem_cons.mpr ⟨az,(ih ht).mp he⟩
    · intro all
      obtain ⟨az,rest⟩ := List.forall_mem_cons.mp all
      rw [az,(ih ht).mpr rest,Q.add_zero]

/-- Supplied metric terms and the checked pairwise Lipschitz premise yield
the rearranged reverse triangle bound for an arbitrary map. -/
theorem transfer {X : Type} (d : X → X → Q) (P : X → X)
    (symm : ∀ a b, d a b = d b a) (triangle : ∀ a b c, d a c ≤ d a b+d b c)
    (rho sigma : X) (L : Q) (premise : d (P rho) (P sigma) ≤ L*d rho sigma) :
    d sigma (P sigma) ≤ d rho (P rho)+(1+L)*d rho sigma := by
  calc
    _ ≤ d sigma rho + d rho (P sigma) := triangle _ _ _
    _ ≤ d sigma rho + (d rho (P rho) + d (P rho) (P sigma)) :=
      OrderedAdd.add_le_add (Std.le_refl _) (triangle _ _ _)
    _ ≤ d sigma rho + (d rho (P rho) + L*d rho sigma) :=
      OrderedAdd.add_le_add (Std.le_refl _) (OrderedAdd.add_le_add (Std.le_refl _) premise)
    _ = _ := by rw [symm sigma rho]; rat_ring

def boundGate (rho sigma cSigma L : Q) :=
  if sigma ≤ L*rho then some (cSigma-(1+L)*rho) else none

theorem transfer_control : boundGate 2 0 0 (1/2) = some (-3) ∧
    boundGate 2 2 0 (1/2) = none ∧ (2:Q) ≥ -3 := by decide +kernel

def l1 (a b : Q × Q) := mag (a.1-b.1)+mag (a.2-b.2)
def project (x : Q × Q) : Q × Q := (x.1,0)

theorem projected_distances :
    let rho : Q × Q := (1,2)
    let sigma : Q × Q := (1,0)
    l1 rho sigma = 2 ∧ l1 (project rho) (project sigma) = 0 ∧
    l1 rho (project rho) = 2 ∧ l1 sigma (project sigma) = 0 ∧
    boundGate (l1 rho sigma) (l1 (project rho) (project sigma)) (l1 sigma (project sigma)) (1/2)
      = some (-3) := by decide +kernel

theorem unequal_component_totals :
    let original := ((1:Q)*1+(1:Q)*0)/(1+1)
    let normalized := ((1:Q)*1*1+(1:Q)*3*0)/(1*1+1*3)
    original = 1/2 ∧ normalized = 1/4 ∧ normalized ≠ original := by decide +kernel

end Reasoning.ExactRationalReplays
