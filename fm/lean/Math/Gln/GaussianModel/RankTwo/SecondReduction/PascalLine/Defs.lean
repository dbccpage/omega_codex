import Gln.GaussianModel.RankTwo.Square.Defs
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Defs
import Gln.GaussianModel.RankTwo.Planes.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Defs
import Gln.GaussianModel.Foundations.Statement.Germs

noncomputable section
namespace RankTwoForms.Integers.Pascal
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs Maass Planes Filter MeasureTheory Set
open GaussianFoundations.Moduli (Rough)
open Maass.Reduction.ValuationRanks.Valuations (ord)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {W : AllFields τ L} {ι : Type} [Finite ι]

@[simp] def step {M : Width τ} (F : Frame W M) : Option Fld → ℝ → L.Sub Unit
  | none, t => F.polys Unit t
  | some b, t => F.kernel Unit 1 (datum.emb b) t

def IsUnitAt (v : L.Place) (U : L.Map Unit Unit) : Prop := ∃ u : (Lin.Map _ Unit Unit)ˣ, val v U.graph = u.1.graph

variable (Q : Square Θ) [Q.Crossings] (W)

def _root_.RankTwoForms.Square.Models (s : Finset (Option Fld)) : Prop := ∀ ε > 0, ∃ (A : Option Fld → ℝ → L.Sub Unit) (S : Set Site),
  S.Countable ∧ (∀ b t, Θ.field (A b t) ∧ On S (A b t)) ∧
    ∀ (M : Width τ) [M.Linear] (F : Frame W M) (T : Set Site), 0 < M.scale → T.Infinite → [S, F.sites, T].Pairwise Disjoint →
      ∀ p v, 0 < Q.unit (p, v) → 0 < ord (power W p 1) v → ∀ ξ : Posn, ξ.1 = Real.log M.scale →
      ∃ U : (L.Map Unit Unit)ˣ, (On (S ∪ F.sites ∪ T)).HasMap U.1 ∧ IsUnitAt v U.1 ∧
        ∀ b ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, dist (U.1.image (step F b t)) (Θ.tr ξ (A b t)) ≤ ε

def coord (i : ι) : Mat Unit ι := .extend fun _ => i

structure Starts (V : Rough L ι) (i : ι) : Prop where
  zero : V.zero = ⊥
  unit : V.unit = 1
  one : V.A 1 = (⊤ : L.Sub Unit).map (coord i)

variable (L) in
class HasUnits : Prop where
  out : ∀ ε > 0, ∃ δ > 0, ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] ⦃V : Rough L ι⦄ ⦃V' : Rough L κ⦄ ⦃i j⦄ ⦃S T : Set Site⦄ ⦃v : L.Place⦄,
    Starts V i → Starts V' j → S.Countable → T.Infinite → Disjoint S T → V.In (On S) → V'.In (On S) → V.Close δ V' →
    (V.map (val v ·)).Near δ → (V'.map (val v ·)).Near δ → ∃ U : (L.Map Unit Unit)ˣ, (On (S ∪ T)).HasMap U.1 ∧ IsUnitAt v U.1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ X ∈ [(V.A t, V'.A t), (V.x t, V'.x t), (V.m t, V'.m t)], dist (U.1.image (X.1.comap (coord i))) (X.2.comap (coord j)) ≤ ε

end RankTwoForms.Integers.Pascal
