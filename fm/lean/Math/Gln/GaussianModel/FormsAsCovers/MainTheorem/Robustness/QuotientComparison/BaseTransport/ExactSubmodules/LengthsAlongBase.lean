import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.TransportableSubspaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.ScalarTransport

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open Robustness.Along (Obeys Stem IsMatrixImage)
local notation "Cvx" => Grand.Limit.IsConvex
variable {B : Ground} {P P₀ I κ F : Type} [Limit.Divisors P] [Limit.Divisors P₀] [Fintype κ] [DecidableEq κ] {d d₀ N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕏₀ : Model P₀ d₀}
  {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter} {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]
  {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} {a Z : Deg H} {𝓑 : ∀ n, Submodule ℚ (𝕏.E n)}

namespace Summands
variable {s : Summands N W H A h f κ c} {m : ℕ} {Q : Inner 𝕏.self H A} {𝒯 : κ ⊕ κ → Set (Deg H)}

variable (s m 𝒯) in
abbrev pure (l) := (s.leaf m l).clean (𝒯 l)

variable (s m 𝒯) in
def Inverts : Prop := ∀ l, ∀ u ∈ (s.term l).p.degrees, ∃ y, IsInverted u ((s.leaf m l).Y.mod ((s.leaf m l).torsion (𝒯 l))) y

variable (big : 𝕏.IsBig H) (along : ∀ l, (s.term l).IsAlong 𝓑 Z) (filled : Robustness.Along.IsFilled Z 𝓑) (cZ : Cvx Z.1) (inv : s.Inverts m 𝒯)
include big along filled cZ inv

theorem isLevel (am : Weak.ample H a) (l) : ∀ x ≥ (0 : ℝ), ((s.stem m along l).clean (𝒯 l)).IsLevel a (a + x • Z) :=
  Term.isLevel_clean m (s.outlet l) (s.le l) am big (along l).lean filled cZ (along l).pole (inv l)

theorem level (am : Weak.ample H a) {x : ℝ} (x0 : 0 ≤ x) (j) : Rk (⊤ : Submodule (s.O.𝕋 m).base.Cᵐᵒᵖ ((half (s.pure m 𝒯) Sum.isLeft j).obj (a + x • Z))) ⊥ =
    Rk (⊤ : Submodule (s.O.𝕋 m).base.Cᵐᵒᵖ ((half (s.pure m 𝒯) Sum.isLeft j).obj a)) ⊥ :=
  Robustness.Along.side_level (fun l => (s.stem m along l).clean (𝒯 l)) _ (isLevel big along filled cZ inv am · x x0) am ((Weak.ample H).add am (Limit.Divisors.smul_mem x0 cZ)) j

theorem exists_step {rows : Finset (Deg H)} (am : ∀ a ∈ rows, Weak.ample H a) {x ε : ℝ} (x0 : 0 ≤ x) (z : 0 < ε) : ∃ y ∈ Robustness.Link.monomials 𝕏 ↑(x • Z), ∀ a ∈ rows, ∀ t ≥ (0 : ℝ),
    Robustness.Exact.off Rk (Robustness.Compare.hit (total (s.pure m 𝒯)) (a + t • Z) (a + t • Z + x • Z) (Transport.fixed _ y)) ≤ .ofReal ε :=
  Robustness.Along.exists_moves (fun l => (s.stem m along l).clean (𝒯 l)) big filled cZ (fun l => (along l).lean.isFlat (s.term l).S.cv h (s.cell l) m (s.O.φ m))
    (fun a i => ⟨am a i, isLevel big along filled cZ inv (am a i)⟩) x0 z

end Summands
end FormsAsCovers.Summit.Prime.Inner.Folding
