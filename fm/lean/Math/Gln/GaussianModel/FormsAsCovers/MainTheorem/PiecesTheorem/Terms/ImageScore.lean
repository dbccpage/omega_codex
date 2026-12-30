import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TermStructure
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.OperatorImages

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Term
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers Model Model.Over
open Products.Lat (Stage Mult Presented Leg Dir Margins)
open Products.Steps (tick)
open Yoneda (Sites ClosureSquareData Decides)
open FormsAsCovers.Summit.Prime.Ends (Ready StepScaleParameters corner generic)
open UltraPower (diag)
open Closed

local notation "Cv" => Grand.Limit.IsConvex

open Products.Generic (relations)
open Products.Lat (grid)
open Products (xs)

variable {P ι : Type} [Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F}

variable (E) in
structure Side (q : ℕ) where
  σ (n : ι) : Interior.Sect (E.Y n) H
  e : ℕ
  near : F.Near (grid q 0 e 0) (σ · |>.e)
  row : Fin (d + 1) → ℕ
  lt (k) : row k + e < q

namespace Side
variable {q : ℕ} (S : Side E q) (h : Ready E) (ν ν' : Mult ι)

abbrev low : h.stage.Endo (grid q 0 S.e 0) := ⟨_, S.near, fun n => Prime.Ends.oddMap (h.flat n) (h.taut n).space (steady_mem (S.σ n).mem)⟩

def endo := ((S.low h).pow ν').pow ν

theorem commutes {t} (u : ((E.pow ν').pow ν).Endo t) (n) : ((S.endo h ν ν').u n).Commutes ((((h.copy.pow ν').pow ν).endo u).u n) := h.op_commutes ν ν' n (steady_mem (S.σ n).mem) u

theorem pull_eq (N : ((h.stage.pow ν').pow ν).Sub) (n a) :
    ((S.endo h ν ν').pull N n).1 a = ((N n).1 (a + (S.σ n).e)).comap (Prime.Ends.nearSectionMul (h.all ν ν' n) a (a + (S.σ n).e) (od ((E.Y n).steady (S.σ n).s))) := rfl

theorem le_pull (r : Presented ((E.pow ν').pow ν)) (s t) : letI N := relations (r.copy ((h.copy.pow ν').pow ν)) s t; N ≤ (S.endo h ν ν').pull N :=
  Products.Generic.le_pull_relations (σ := S.endo h ν ν') (r := r.copy ((h.copy.pow ν').pow ν)) (fun t => S.commutes h ν ν' (r.u t)) s t

end Side

structure Neutral (S : Products.Generic.Site E) (M : Margins) (Z : E.Sub) (m : ℝ) where
  (γ κ μ : ℝ)
  Q (n : ι) : (E.Y n).Cx H
  small : |γ| ≤ M.C * M.ε * m
  growth : letI size (a n i) := xs ⊤ ((S.row M a).space (fun _ => Z) n i); ∀ r > 0, S.GenericLengthLe (fun n i => |size M.q n i - M.l * size 0 n i - γ * S.unit n i|) r
  model : ∃ 𝒯 v, S.IsModel M 𝒯 (fun _ _ => Z) v (M.C * M.ε * m)
  pos : 0 < κ
  rounds : ∀ᶠ n in F.𝒰, Products.Rough.IsTame (F.deg 1 n) κ (μ * E.unit n) (Q n) ∧ S.Rounds (fun a : Finset.Iic M.q => tick .one M.q a) (fun _ _ => Z) (M.C * M.ε * m) n (Q n)

theorem exists_neutral {S : Products.Generic.Site E} {M 𝒯 Z m} (h : S.IsNeutral M 𝒯 Z m) :
    ∃ N : Neutral S M Z m, ∀ᶠ n in F.𝒰, ∀ τ ∈ 𝒯, |S.label τ n (N.Q n) - -N.γ / M.ε| ≤ M.C * M.ε * m := by
  obtain ⟨γ, small, model, growth⟩ := h
  obtain ⟨κ, pos, μ, k⟩ := model.rounds
  obtain ⟨Q, k⟩ := skolem.1 k
  exact ⟨⟨γ, κ, μ, Q, small, growth, ⟨_, _, model⟩, pos, k.mono fun _ => .imp_right And.left⟩, k.mono fun _ => (·.2.2)⟩

end FormsAsCovers.Summit.Prime.Term
