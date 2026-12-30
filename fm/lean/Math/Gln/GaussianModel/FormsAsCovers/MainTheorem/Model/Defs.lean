import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Tower
import Gln.GaussianModel.FormsAsCovers.PresentedModules.Heart.Basic
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Ambient.CompleteLength

noncomputable section
namespace FormsAsCovers.Summit
open CategoryTheory Limits GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology MulOpposite

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' : ℕ}

abbrev Deg (H : (convex P).Convex) : Submodule ℝ (P → ℝ) := Tests.Space.under H

namespace Model.Over
variable {X : Model P d} (Y : X.Over) (H : (convex P).Convex)

abbrev C : Type := UltraPower (UltraPower Y.K late) late

def const : (ℕ → UltraPower Y.K late) →+* Y.Ring := (emb (UltraPower Y.K late) (UltraPower Y.F late)).toRingHom.compLeft ℕ

abbrev Mod := GrMod (Y.all.deg H) (ModuleCat.{0} Y.Cᵐᵒᵖ)

abbrev Cx := (Y.all.axes H).Mod Y.Cᵐᵒᵖ

variable {Y H} (M : Y.Mod H)

abbrev mul (a b : Deg H) (s : Y.Ring) : M.obj a ⟶ M.obj b := M.act a b (Y.all.of (b - a) s)

def IsOver (a : Deg H) : Prop := ∃ (n : ℕ) (ι : M.obj a →ₗ[Y.Cᵐᵒᵖ] Fin n → Y.C), Rk ι.ker ⊥ = 0 ∧
  ∀ c v, ι (mul M a a (Y.const c) v) = ev (UltraPower.mk late c) • ι v

structure IsPlain : Prop where
  space (a) : IsLat Y.C (M.obj a)
  isOver (a) : IsOver M a

def loss (a b : Deg H) (s : Y.Ring) : ℝ := (Rk (mul M a b s).hom.ker ⊥).toReal + (Rk ⊤ (mul M a b s).hom.range).toReal

def thin (a v : Deg H) : ℝ := ⨆ s : {s // s ∈ Y.all.sec v ∧ IsUnit s}, loss M a (a + v) s

def IsRegular : Prop := ∀ g : Deg H, IsConvex g.1 → (Y.all.axes H).Good M g

def Kills (D : P → ℝ) : Prop := ∀ a b : Deg H, a.1 + D ≤ b.1 → mul M a b 1 = 0

variable (Y H) in
structure Sheaf where
  M : Y.Mod H
  plain : IsPlain M
  regular : IsRegular M
  thick : Tendsto (fun θ : ℝ => thin M ((convex P).polar H) (θ • (convex P).polar H)) (𝓝[>] 0) (𝓝 0)

namespace Sheaf
variable (E : Y.Sheaf H)

def size (h : Deg H) : ℝ := (elen (E.M.obj h)).toReal

abbrev thin (h : Deg H) (θ : ℝ) : ℝ := Over.thin E.M h (θ • h)

def cx : Y.Cx H := ⟨((Y.all.axes H).of _).obj E.M, Grand.GradedComplexes.fin_of_good (g := 0) fun n => ⟨E.regular _ (by rw [zero_add]; exact nsmul_mem H.2 n),
  Rk_ne_top (E.plain.space _).fg_top _⟩⟩

def hilbert [NeZero d] : PolyFun (Deg H) := Grand.GradedComplexes.hilbert E.cx

theorem hilbert_eq [NeZero d] {g : Deg H} (c : IsConvex g.1) : E.hilbert g = E.size g := Grand.GradedComplexes.chi_of_good (E.regular g c)

structure IsFree (r : ℝ) : Prop where
  injective {a b : Deg H} {s} : s ∈ Y.all.sec ↑(b - a) → IsUnit s → Function.Injective (mul E.M a b s)
  size {g : Deg H} : IsConvex g.1 → E.size g = r * X.vol g

end Sheaf
end Model.Over

def Model.NearlyContainsPolytopes (X : Model P d) : Prop := ∀ ⦃D : P → ℝ⦄, IsConvex D → ∀ ε > 0, ∃ n Q, IsPolytope Q ∧
  ∀ p, Q (X.val n p) - ε * majorant p ≤ D p ∧ D p ≤ Q (X.val n p) + ε * X.weak p

structure IsPull (pull : (P → ℝ) → P' → ℝ) : Prop where
  apply (p : P') : (∃ q, ∀ u, pull u p = u q) ∨ ∀ u, pull u p = 0
  convex {u : P → ℝ} : IsConvex u → IsConvex (pull u)

structure Model.Hom (X : Model P d) (X' : Model P' d') (pull : (P → ℝ) → P' → ℝ) where
  isPull : IsPull pull
  change : Change X.k X.F X'.k X'.F
  exp (n : ℕ) : X.E n →+ X'.E n
  maps (n : ℕ) : (X.chart n).Maps (X'.chart n) change.hom (exp n)
  val (n φ) : (X'.val n · (exp n φ)) = pull (X.val n · φ)
  weak : ∃ C > 0, ∀ p, pull X.weak p ≤ C * X'.weak p

abbrev Model.Hom.under {X : Model P d} {X' : Model P' d'} {π} (f : X.Hom X' π) (Y : X'.Over) : X.Over := ⟨Y.K, Y.F, f.change.trans Y.change⟩

end FormsAsCovers.Summit
