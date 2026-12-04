namespace Reasoning.FinitePauliSpread

/-- One Pauli label is its X and Z bits. Phases have been quotiented out. -/
abbrev Site := Bool × Bool
abbrev Label := Site × Site

def identity : Site := (false, false)
def x : Site := (true, false)
def z : Site := (false, true)
def y : Site := (true, true)

def pair (a b : Site) : Bool := (a.1 && b.2) ^^ (a.2 && b.1)
def symplectic (a b : Label) : Bool := pair a.1 b.1 ^^ pair a.2 b.2

def addSite (a b : Site) : Site := (a.1 ^^ b.1, a.2 ^^ b.2)
def add (a b : Label) : Label := (addSite a.1 b.1, addSite a.2 b.2)

def lines : List (List Label) := [
  [(x,identity),(identity,x),(x,x)], [(y,identity),(identity,y),(y,y)],
  [(z,identity),(identity,z),(z,z)], [(x,y),(y,z),(z,x)], [(x,z),(y,x),(z,y)]]

theorem isotropic_line_partition :
    lines.length = 5 ∧ lines.flatten.length = 15 ∧ lines.flatten.Nodup ∧
    (∀ p : Label, p ∈ lines.flatten ↔ p ≠ (identity, identity)) ∧
    (lines.all fun l => l.length == 3 && l.all fun a => l.all fun b =>
      !symplectic a b && (a == b || l.contains (add a b))) = true := by
  simp only [Prod.forall]
  decide

end Reasoning.FinitePauliSpread
