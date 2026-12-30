import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.TermQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.ScalarsPreserveTorsion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Summands.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open Robustness.Along (Obeys Stem IsMatrixImage)
local notation "Cvx" => Grand.Limit.IsConvex
variable {B : Ground} {P P₀ I κ F : Type} [Limit.Divisors P] [Limit.Divisors P₀] [Fintype κ] [DecidableEq κ] {d d₀ N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕏₀ : Model P₀ d₀}
  {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter} {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]
  {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} {a Z : Deg H} {𝓑 : ∀ n, Submodule ℚ (𝕏.E n)}

structure Bundle.IsAlong (t : Bundle N W H A h f) (𝓑 : ∀ n, Submodule ℚ (𝕏.E n)) (Z : Deg H) : Prop where
  lean : t.R.IsLeanOnExtension 𝓑
  pole : ∃ x > (0 : ℝ), ∃ y, t.p.Mem (x • Z) y

namespace Summands
variable (s : Summands N W H A h f κ c) (m : ℕ)

abbrev stem (along : ∀ l, (s.term l).IsAlong 𝓑 Z) (l) :
    Stem (s.leaf m l) (Robustness.Along.summand h s.on (fun l => (s.term l).R.twist (s.term l).S.cv) (s.O.φ m) l) := (s.term l).S.stem m (s.outlet l) (s.le l)

def down (a : Deg H) : (total (s.leaf m)).obj a →ₗ[(s.O.𝕋 m).base.Cᵐᵒᵖ] Fin (Fintype.card (Σ l, Fin ((s.term l).R.n (a + (s.term l).S.o)))) → (s.O.𝕋 m).base.C :=
  flatten ∘ₗ .piMap fun l => (((s.term l).S.stem m (s.outlet l) (s.le l)).app a) ∘ₗ ((s.leaf m l).Y.row a).subtype

def IsStableUnderFixedScalars (Q : Inner 𝕏.self H A) (U : Submodule (s.O.𝕋 m).base.Cᵐᵒᵖ ((total (s.leaf m)).obj a)) : Prop :=
  Robustness.Along.IsScalar (Robustness.Along.scalars m c ((s.O.φ m).comp Q.hide)) (Q.site ⁻¹' B.sites) (U.map (s.down m a))

variable {s m} {Q : Inner 𝕏.self H A} {U V : Submodule (s.O.𝕋 m).base.Cᵐᵒᵖ ((total (s.leaf m)).obj a)}

theorem IsStableUnderFixedScalars.bot : s.IsStableUnderFixedScalars (a := a) m Q ⊥ := by rw [IsStableUnderFixedScalars, Submodule.map_bot]; exact .bot

theorem IsStableUnderFixedScalars.sup (x : s.IsStableUnderFixedScalars m Q U) (y : s.IsStableUnderFixedScalars m Q V) : s.IsStableUnderFixedScalars m Q (U ⊔ V) := by rw [IsStableUnderFixedScalars, Submodule.map_sup]; exact .sup x y

theorem IsStableUnderFixedScalars.iSup {J : Type} [Fintype J] {U : J → _} (x : ∀ j, s.IsStableUnderFixedScalars (a := a) m Q (U j)) : s.IsStableUnderFixedScalars m Q (⨆ j, U j) :=
  Finset.sup_univ_eq_iSup U ▸ Finset.sup_induction .bot (fun _ x _ => x.sup) fun j _ => x j

section
variable (site : ∀ l, (s.term l).Q.site = Q.site)
include site

theorem hide_eq (l) : (s.O.φ m).comp (s.term l).Q.hide = (s.O.φ m).comp Q.hide :=
  congrArg (fun J : Site ↪ Site => (s.O.φ m).comp (moveHom (exists_back (J.trans TestsBoundedBy.even)).choose)) (site l)

theorem IsStableUnderFixedScalars.map (x : s.IsStableUnderFixedScalars m Q U) (along : ∀ l, (s.term l).IsAlong 𝓑 Z) {b : Deg H} (p : Cvx a.1) (q : Cvx b.1) (y : Subring.center 𝕏.self.Ring)
    (mem : y.1 ∈ 𝕏.self.all.sec ↑(b - a)) : s.IsStableUnderFixedScalars m Q (U.map (Robustness.Compare.hit _ a b y)) :=
  Robustness.Along.IsScalar.hit (s.stem m along) x mem fun l => by rw [← hide_eq site l]; exact Term.exists_matrix_app_eq_mulVec m (s.outlet l) (s.le l) p q y mem
end

end Summands
end FormsAsCovers.Summit.Prime.Inner.Folding
