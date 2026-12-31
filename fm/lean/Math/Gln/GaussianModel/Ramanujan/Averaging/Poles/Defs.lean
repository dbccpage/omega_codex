import Gln.GaussianModel.Ramanujan.Variety.Koszul.Defs

namespace RamanujanBound.Variety

variable {k : Type} [CommRing k] {X : Variety k}

structure Mod.SmallPoles (N : X.Mod) (h : X.G) (σ : X.A) (m : ℕ) (ε : ℝ) (D C : ℕ) : Prop where
  poles (b j : ℕ) : ε * b + C ≤ j * m → ∀ x ∈ N.deg (b • h), σ ^ j • x ∈ N.spanDeg {D • h}
  higher (i b : ℕ) : ∀ x ∈ ((N.sub (N.spanDeg {D • h})).H (i + 1)).deg (b • h), σ ^ C • x = 0

variable (X) in
structure PoleBound (T : Set X.Point) (h : X.G) where
  (r m D C : ℕ)
  σ : Fin r → X.A
  pos : 0 < m
  mem (i) : σ i ∈ X.deg (m • h)
  avoids : ∀ w ∈ T, ∃ i, σ i ∉ w.ideal

def PoleBound.Holds {T : Set X.Point} {h : X.G} (b : X.PoleBound T h) (ε : ℝ) (N : X.Mod) : Prop := ∀ i, N.SmallPoles h (b.σ i) b.m ε b.D b.C

end RamanujanBound.Variety
