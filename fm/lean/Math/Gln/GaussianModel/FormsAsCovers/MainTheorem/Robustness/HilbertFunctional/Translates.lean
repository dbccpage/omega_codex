import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.FullNorm

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.ExactTestTheory
open Filter Topology Transport Exact Fibres FormsAsCovers.Tests
open Grand.Limit (Divisors IsConvex majorant majorant_pos)
open FormsAsCovers.Near (thickSheaves thickObject mass_thickObject)
open MvPolynomial (rename)

variable {Q : Type} [Divisors Q] {d : ℕ} [NeZero d] {H : (Summit.convex Q).Convex} {ρ : Q → Q}

theorem derive_relabel (keeps : ∀ u, u ∘ ρ ∈ Deg H ↔ u ∈ Deg H) (C θ) (F : Deg H → ℝ) :
    Fibres.derive H C θ (F ∘ relabel ρ) = Fibres.derive H C (rename (· ∘ ρ) θ) F ∘ relabel ρ := by
  let S : Subalgebra ℝ (AddMonoidAlgebra ℝ (Deg H) × AddMonoidAlgebra ℝ (Deg H)) :=
    { carrier := {x | ∀ F, Fibres.translate H x.1 (F ∘ relabel ρ) = Fibres.translate H x.2 F ∘ relabel ρ}
      mul_mem' a b F := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Module.End.mul_apply]; rw [b, a]
      add_mem' a b F := by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; rw [b, a]; rfl
      algebraMap_mem' c F := by simp only [Prod.algebraMap_apply, AlgHom.commutes]; rfl }
  have one (u) : (difference H u, difference H (u ∘ ρ)) ∈ S := by
    intro F
    change Fibres.translate H (difference H u) _ = Fibres.translate H (difference H (u ∘ ρ)) F ∘ _
    by_cases m : -u ∈ Deg H
    · rw [difference, difference, dite_eq_left m, dite_eq_left (show -(u ∘ ρ) ∈ Deg H from (keeps _).2 m)]
      simp only [map_sub, map_one, Fibres.translate, AddMonoidAlgebra.lift_single, one_smul]
      refine funext fun g => congrArg (F (relabel ρ g) - F ·) ?_
      simp only [relabel, keeps, SetLike.coe_mem, dite_true]; rfl
    · rw [difference, difference, dite_eq_right m, dite_eq_right (show -(u ∘ ρ) ∉ Deg H from mt (keeps (-u)).1 m), sub_self, map_zero]; rfl
  have mem (u) := Algebra.adjoin_le (Set.singleton_subset_iff.2 (one u)) (Polynomial.aeval_mem_adjoin_singleton ℝ _ (p := .X * (exists_logPoly (2 * C)).choose))
  simp only [Polynomial.aeval_prod_apply] at mem
  induction θ using MvPolynomial.induction_on generalizing F with
  | C c => simp only [MvPolynomial.algHom_C, AlgHom.commutes]; rfl
  | add p q a b => simp only [map_add, LinearMap.add_apply, a, b]; rfl
  | mul_X p u a => simp only [map_mul, Module.End.mul_apply, ← a]; exact congrArg _ (by simpa only [Fibres.derive, MvPolynomial.rename_X, AlgHom.comp_apply, MvPolynomial.aeval_X] using mem u F)

theorem abs_sub_moved_le (keeps : ∀ u, u ∘ ρ ∈ Deg H ↔ u ∈ Deg H) {ζ : Exact.Class Q} {D F c}
    (l : ∀ᶠ j in atTop, |Fibres.derive H (Cox.const d 0) (ζ.poly D j - rename (· ∘ ρ) (ζ.poly D j)) F 0| ≤ c) :
    |(hilbertTest H d ζ D - ExactTestTheory.moved ρ (hilbertTest H d ζ D)) F| ≤ c := by
  obtain ⟨x, m, t⟩ := (isCompact_Icc (a := -c) (b := c)).ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun j => Fibres.derive H (Cox.const d 0) (ζ.poly D j - rename (· ∘ ρ) (ζ.poly D j)) F 0)
    (le_principal_iff.2 (Nat.hyperfilter_le_atTop (l.mono fun _ => abs_le.1)))
  refine le_of_eq_of_le (congrArg _ ((map_sub exists_linearLimit.choose ..).symm.trans (exists_linearLimit.choose_spec (Tendsto.congr (fun j => ?_) t)))) (abs_le.2 m)
  have e := congrFun (derive_relabel keeps (Cox.const d 0) (ζ.poly D j) F) 0
  rw [Function.comp_apply, show relabel ρ (0 : Deg H) = 0 from dite_eq_left (Deg H).zero_mem] at e
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, ← e]; rfl

end FormsAsCovers.Summit.Robustness.ExactTestTheory
