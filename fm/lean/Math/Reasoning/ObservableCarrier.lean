/-! Canonical observations and the two-token sign test.

Adapted from dbccpage/19L57G1 at 217130a61a1c591d42f746f7508ffa27b6f7b03b,
research/sign_tower/lean/Carrier.lean. -/

namespace Reasoning.ObservableCarrier

inductive Sign : Type where
  | pos : Sign
  | neg : Sign
  deriving DecidableEq, Repr

namespace Sign

def mul : Sign → Sign → Sign
  | pos, s => s
  | neg, pos => neg
  | neg, neg => pos

instance : Mul Sign := ⟨mul⟩

def toInt : Sign → Int
  | pos => 1
  | neg => -1

end Sign

inductive Perm2 where
  | id : Perm2
  | tau : Perm2
  deriving DecidableEq, Repr

def sgn2 : Perm2 → Sign
  | Perm2.id => Sign.pos
  | Perm2.tau => Sign.neg

structure Regime (n : Nat) where
  tokens : Fin n → Nat
  structureKey : Nat

structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n

def rename {n : Nat} (r : Regime n) (pi : Perm n) : Regime n :=
  { tokens := r.tokens ∘ pi.invFun,
    structureKey := r.structureKey }

def CanonicalKey (_n : Nat) := Nat

def canonical {n : Nat} (r : Regime n) : CanonicalKey n :=
  r.structureKey

theorem canonical_orbit_invariance {n : Nat} (r : Regime n) (pi : Perm n) :
    canonical (rename r pi) = canonical r := rfl

def MachineObservable {n : Nat} (f : Regime n → Int) : Prop :=
  ∃ (g : CanonicalKey n → Int), ∀ r, f r = g (canonical r)

theorem observable_orbit_invariance {n : Nat} (f : Regime n → Int)
    (h_obs : MachineObservable f) (r : Regime n) (pi : Perm n) :
    f (rename r pi) = f r := by
  rcases h_obs with ⟨g, hg⟩
  rw [hg, hg, canonical_orbit_invariance]

theorem carrier_parity_blind {n : Nat} (f : Regime n → Int)
    (h_obs : MachineObservable f) (pi : Perm n)
    (h_inv : ∀ r, f (rename r pi) = - f r) :
    ∀ r, f r = 0 := by
  intro r
  have h1 : f (rename r pi) = f r := observable_orbit_invariance f h_obs r pi
  have h2 : f (rename r pi) = - f r := h_inv r
  omega

structure Witness2 where
  key : Nat
  piOpt : Perm2
  deriving DecidableEq

def projWitness (w : Witness2) : Nat := w.key

def rigid2 : Regime 2 := ⟨fun | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 20, 42⟩

def solveWitness (r : Regime 2) : Witness2 :=
  if r.tokens ⟨0, by decide⟩ ≤ r.tokens ⟨1, by decide⟩ then
    ⟨canonical r, Perm2.id⟩
  else
    ⟨canonical r, Perm2.tau⟩

theorem witness_projected_out (r : Regime 2) :
    projWitness (solveWitness r) = canonical r := by
  unfold solveWitness projWitness
  split <;> rfl

def tau2Perm : Perm 2 :=
  ⟨fun | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩,
   fun | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩⟩

theorem rigid_witness_inverts :
    (solveWitness (rename rigid2 tau2Perm)).piOpt = Perm2.tau ∧
    (solveWitness rigid2).piOpt = Perm2.id := by
  dsimp [solveWitness, rename, rigid2, tau2Perm]
  decide

theorem rigid_witness_sign_inverts :
    sgn2 (solveWitness (rename rigid2 tau2Perm)).piOpt = Sign.neg ∧
    sgn2 (solveWitness rigid2).piOpt = Sign.pos := by
  dsimp [solveWitness, rename, rigid2, tau2Perm, sgn2]
  decide

def symm2 : Regime 2 := ⟨fun _ => 0, 99⟩

theorem symm_witness_preserved :
    (solveWitness (rename symm2 tau2Perm)).piOpt = Perm2.id ∧
    (solveWitness symm2).piOpt = Perm2.id := by
  dsimp [solveWitness, rename, symm2, tau2Perm]
  decide

theorem symm_witness_sign_product :
    Sign.mul (sgn2 (solveWitness (rename symm2 tau2Perm)).piOpt)
             (sgn2 (solveWitness symm2).piOpt) = Sign.pos := by
  dsimp [solveWitness, rename, symm2, tau2Perm, sgn2]
  decide

end Reasoning.ObservableCarrier
