import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.WideLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.SubmoduleClosure

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Along
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Summit.Model.Over
open Grand.Limit (Divisors IsConvex)
open Weak (Rows ample)
variable {P K : Type} [Divisors P] [OpField K] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {n : Deg H → ℕ} {a b : Deg H}

variable (K) in
abbrev Power := UltraPower (UltraPower (UltraPower K late) late) late

abbrev diag : K →+* Power K := mk₃.comp (Pi.constRingHom ..)

def limits (S : Submonoid Y.Fn) (D : P → ℝ) : Set Y.flat.Fn := mk₃ '' {f | Tendsto f tripleUltrafilter (Y.nearby D) ∧ ∀ q, f q ∈ S}

variable (S : Submonoid Y.Fn) (W : Rows (Power K) (ample H) n Y.wideSec) (U : Submodule Kᵐᵒᵖ (Fin (n a) → K))

abbrev image (b : Deg H) (x : Y.flat.Fn) := (Values.grow diag U).map (Mx.lin (W.act a b x))

structure IsLinear (b : Deg H) : Prop where
  fg : U.FG
  le : Values.grow diag U ≤ Mx.img (W.act a a 1)
  pair : ∀ x ∈ limits S ↑(b - a), ∀ y ∈ limits S ↑(b - a), Rk (image W U b x ⊔ image W U b y) ⊥ ≤ Rk U ⊥

def HasInjective (a b : Deg H) : Prop := ∀ T : Set Site, T.Countable → ∃ g ∈ limits S ↑(b - a), Lies Tᶜ g ∧ W.dim a ≤ Mx.rk (W.act a b g)

structure Carries (V : Submodule Kᵐᵒᵖ (Fin (n b) → K)) : Prop where
  fg : U.FG ∧ V.FG
  le : Values.grow diag U ≤ Mx.img (W.act a a 1)
  size : Rk V ⊥ ≤ Rk U ⊥
  takes : ∀ x ∈ limits S ↑(b - a), Rk (image W U b x) (Values.grow diag V) = 0

end FormsAsCovers.Summit.Robustness.Along
