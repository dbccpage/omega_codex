import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Bridge
open Grand.Variety (ev od)
open scoped ENNReal NNReal Grand.Volume
variable {P : Type} [Divisors P] {d N : ℕ} {X X₁ : Summit.Model P d}

abbrev Join.Lattice {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (H : (convex P).Convex) (y : X₁.self.Fn →+* Module.End R V) :=
  Sub (X₁.self.all.deg H) (y.comp (X₁.self.fn.comp X₁.self.all.value))

variable (X₁) in
structure Join.Side (H : (convex P).Convex) (R : Type) [Ring R] where
  {V : Type}
  [group : AddCommGroup V]
  [module : Module R V]
  y : X₁.self.Fn →+* Module.End R V
  (G N : Lattice H y)

attribute [instance] Join.Side.group Join.Side.module

namespace Middle.Input
variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} [Variety.Consts (Legs c) X.self.Fn] {far : Bool}
  {E : Scene c X N far} {T : ℚ} {m : ℝ≥0} (D : Input E T m)

def acts (q : E.I × ℕ) : X.self.Fn →+* Module.End (E.R q) (D.V q) :=
  (D.times q).y.comp ((QuaternionForms.moveHom (TestsBoundedBy.even.trans TestsBoundedBy.even)).comp ((E.S q.1).ι.toRingHom.comp (od.comp ev)))

structure Shows (j : Bool) (a t : ℚ) (b : E.β) (η : ℝ≥0) (G K : ∀ q, Submodule (E.R q) (D.V q)) : Prop where
  top : ∃ θ ∈ E.terms.good.sec a, E.terms.limit θ = c.Θ a ∧ letI A q := (D.row t b q).map (onValues E.S E.R D.V q (E.letter θ q))
    E.T.len A G ≤ η ∧ E.T.len G (fun q => A q ⊔ K q) ≤ η ∧ E.T.len (fun q => K q ⊓ A q) (D.Z j (t + a) b) ≤ η
  ge : E.T.len (fun q => G q ⊓ D.Z j (t + a) b q) K ≤ η

end Middle.Input
end FormsAsCovers.Summit.Robustness
