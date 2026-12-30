import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset GenericFibreTheory.Rational Robustness.Ranks

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {R : Type} [Ring R] [BigLength R]

variable (𝒜) in
structure Halves where
  (od ev : B →+* B)
  auxMap_mem {g x} : x ∈ 𝒜 g → od x ∈ 𝒜 g
  ev_mem {g x} : x ∈ 𝒜 g → ev x ∈ 𝒜 g
  comm (x y) : Commute (od x) (ev y)
  central (x : Subring.center B) : od x = x ∧ ev x = x

abbrev Halves.part (T : Halves 𝒜) (M : GrMod 𝒜 (Spaces R)) (a : G) : GrMod 𝒜 (Spaces R) where
  obj g := M.obj (g + a)
  act _ _ := (M.act _ _).comp T.od.toAddMonoidHom
  act_of_ne m h := (M.twist a).act_of_ne (T.auxMap_mem m) h
  act_one _ := by simp
  act_mul c y m h := (congrArg (M.act _ _) (T.od.map_mul ..)).trans ((M.twist a).act_mul c (T.od y) (T.auxMap_mem m) h)

variable (R) in
def Away (κ : Kind 𝒜) : ObjectProperty (GrMod 𝒜 (Spaces R)) := fun M => ∀ a, κ.Inverts M a

variable [Module ℝ G]

structure Lifter (T : Halves 𝒜) (κ : Kind 𝒜) (h : G) (N : ℕ) (ν : 𝔸.Mod R → ℝ) (L : Type) [Ring L] [BigLength L] where
  Λ : (Away R κ).FullSubcategory ⥤ Spaces L
  [additive : Λ.Additive]
  rank_eq {M M'} (f : M ⟶ M') (p) : rank (Λ.map f) = len (Λ.obj M') - len (Λ.obj ⟨cokernel f.hom, p⟩)
  le (M) : len (Λ.obj M) ≤ ∑ n ∈ Icc 1 N, len (M.obj.obj (n • h))
  near {M : GrMod 𝒜 (Spaces R)} {a Q e} (p) : Away R κ M → Generic.IsNear κ h N (M.twist a) Q e → len (Λ.obj ⟨T.part M a, p⟩) ≤ ν Q + N * e
  rows {M : GrMod 𝒜 (Spaces R)} {a} {Q : 𝔸.Mod R} {e} (p) (v : M.twist a ⟶ Language.Thick.coh 0 Q) : Away R κ M → κ.Has h Q →
    (∀ n ∈ Icc 1 N, isoError (v.app (n • h)) ≤ e ∧ Transport.Frame.irreg Q (n • h) ≤ e) → |len (Λ.obj ⟨T.part M a, p⟩) - ν Q| ≤ N * e

attribute [instance] Lifter.additive

end FormsAsCovers.Summit.Prime.Lift
