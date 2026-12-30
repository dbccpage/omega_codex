import Mathlib.Algebra.Group.AddChar
import Gln.GaussianModel.Ramanujan.Primitive.FramesIrreducible
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Defs

noncomputable section
namespace RamanujanBound
variable {k Φ : Type} [Field k] {m r r' : ℕ} {I : Finset (Fin (m + 1))}

structure Variety.Placing (X : Variety k) (R : Subalgebra k (Φ → k)) where
  val : Φ → X.A →ₐ[k] k
  pt : Φ → X.Point
  scale : Φ → Φ → AddChar X.G k
  regular (a : X.A) : (val · a) ∈ R
  mem_pt (w) (s : X.Form) : s.val ∈ (pt w).ideal ↔ val w s.val = 0
  val_scale {w w'} (s : X.Form) : pt w = pt w' → val w' s.val = scale w w' s.deg * val w s.val

structure Variety.Placing.IsSection {X : Variety k} {R : Subalgebra k (Φ → k)} (U : X.Placing R) (s : X.Form) (σ : Φ → Φ) : Prop where
  pt {w} : U.val w s.val ≠ 0 → U.pt (σ w) = U.pt w
  regular {φ} : φ ∈ R → ∃ n : ℕ, ∃ f ∈ X.deg (n • s.deg), ∀ w, U.val w s.val ≠ 0 → φ (σ w) * U.val w s.val ^ n = U.val w f

def Variety.Placing.IsAtlas {X : Variety k} {R : Subalgebra k (Φ → k)} (U : X.Placing R) : Prop :=
  ∀ w, ∃ s σ, U.IsSection s σ ∧ U.val w s.val ≠ 0 ∧ σ w = w

namespace Gram
open Tube

structure Excess {W : Variety k} (U : W.Placing (Frame.funs k r r' I)) (E : W.Mod) where
  coord : Frame k r r' I → Fin (m + 1) → E →ₗ[k] k
  bundle : W.BundleOfRank E m
  smul (w i) (a : W.A) (e : E) : coord w i (a • e) = U.val w a * coord w i e
  regular (i) (e : E) : (coord · i e) ∈ Frame.funs k r r' I
  onto (w) (v : Fin (m + 1) → k) : ∃ e, ∀ i ≠ 0, coord w i e = v i
  left {w w' : Frame k r r' I} {g e j} : w.Same w' → e ∈ E.deg g → j ∈ I →
    coord w' j e = U.scale w w' g * ((∑ i ∈ I, coord w i e * (w.A⁻¹ * w'.A).1 i j) / (w.A⁻¹ * w'.A).1 0 0)
  right {w w' : Frame k r r' I} {g e j} : w.Same w' → e ∈ E.deg g → j ∉ insert 0 I →
    coord w' j e = U.scale w w' g * ((w.B⁻¹ * w'.B).1 0 0 * ∑ i ∈ (insert 0 I)ᶜ, (w'.B⁻¹ * w.B).1 j i * coord w i e)
end Gram
end RamanujanBound
