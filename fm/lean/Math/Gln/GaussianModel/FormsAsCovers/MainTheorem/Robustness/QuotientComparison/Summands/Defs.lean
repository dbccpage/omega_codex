import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Fractions.TupleGenerators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Functor.OddSubmodule

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Inner.Folding

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open Ground.Cell (limit)
open Robustness.Compare (Wish Facts)

variable {B : Ground} {P J : Type} [Limit.Divisors P] {d N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter}
  {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]

variable (N W H A h f) in
structure Bundle where
  {ν : Type}
  [finite : Fintype ν]
  [decidable : DecidableEq ν]
  {𝔸 : ν → Window 𝕏.self H d}
  {R Q : Inner 𝕏.self H A}
  {g : ν → Deg H}
  {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h}
  {p : Q.Poles h}
  {Θ : Ray 𝕏.self H N}
  S : F.Term p R f Θ W

attribute [instance] Bundle.finite Bundle.decidable

variable {I κ : Type} [Fintype κ] [DecidableEq κ] {𝒰 : Ultrafilter I} {c : B.Cell 𝒰}

variable (κ N W H A h f c) in
structure Summands where
  term : κ ⊕ κ → Bundle N W H A h f
  {π : κ ⊕ κ → I → ℕ × ℕ × ℕ}
  on (l : κ ⊕ κ) : 𝒰.map (π l) = tripleUltrafilter
  {first : κ ⊕ κ}
  O : CellChoice f (c.along (π first) (on first))
  V (l : κ ⊕ κ) : (c.along (π l) (on l)).Cover
  plain (l m : _) : letI : Consts 𝕏.self.C (Op ((V l).cell.Λ m).L) := O.consts m; (V l).cell.IsEven f m
  (X Y : κ ⊕ κ → c.Sub)
  low (l : κ ⊕ κ) : (term l).S.tuple.IsTrue (c.along (π l) (on l)) (X l)
  high (l : κ ⊕ κ) : (term l).S.tuple.IsTrue (c.along (π l) (on l)) (Y l)
  le (l : κ ⊕ κ) : X l ≤ Y l

namespace Summands

variable (s : Summands N W H A h f κ c)

noncomputable abbrev cell (l) := c.along (s.π l) (s.on l)

noncomputable abbrev outlet (l) : CellChoice f (s.cell l) := { V := s.V l, consts := s.O.consts, plain := s.plain l, C := s.O.C }

noncomputable abbrev summandsFromRow (t : ℕ) : Summands N 0 H A h f κ c := { s with term l := ⟨(s.term l).S.termFromRow t⟩ }

noncomputable abbrev leaf (m : ℕ) (l : κ ⊕ κ) : Leaf H (s.O.𝕋 m) (s.O.χ m) := (s.term l).S.leaf m (s.outlet l) (s.le l)

noncomputable def values (Q : Inner 𝕏.self H A) (R : c.Sub (κ ⊕ κ)) (m : ℕ) :=
  Robustness.Values.grow ((s.O.φ m).comp (moveHom (exists_siteMap_odd_even Q).choose)) (columns (FormsAsCovers.Tuples.Stable.box (s.X · m) ⊔ R m ⊓ FormsAsCovers.Tuples.Stable.box (s.Y · m)))

noncomputable abbrev beyond {u : κ ⊕ κ → Deg H} (cv : ∀ l, Robustness.Covers.Cvx (u l)) : Summands N 0 H A h f κ c := { s with term l := ⟨(s.term l).S.beyond (cv l)⟩ }

end Summands

end FormsAsCovers.Summit.Prime.Inner.Folding
