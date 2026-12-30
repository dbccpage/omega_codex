import Gln.GaussianModel.Varieties.BlockProducts
import Gln.GaussianModel.Cohomology.Variety.Cubic
import Gln.GaussianModel.Cohomology.Weil.Examples

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Weil
open MvPolynomial GaussianCohomology RamanujanBound Variety

def weierstrass : WeierstrassCurve Qbar := ⟨0, 0, 0, 0, 1⟩

open WeierstrassCurve in
instance : weierstrass.IsElliptic := ⟨by norm_num [weierstrass, Δ, b₂, b₄, b₆, b₈]⟩

abbrev curve : Factor where
  d := 1
  c := 1
  eqs := {(X 1 ^ 2 * X 2 - (X 0 ^ 3 + X 2 ^ 3) : MvPolynomial (Fin 3) ℤ)}
  finite := Set.finite_singleton _
  smooth := by
    have x := isHomogeneous_X (σ := Fin 3) ℤ
    rw [Set.image_singleton]
    refine GaussianCohomology.Weil.smoothEquations_hypersurface (.map ((((x 1).pow 2).mul (x 2)).sub (((x 0).pow 3).add ((x 2).pow 3))) _) fun x _ h => ?_
    have a : x 0 = 0 := by simpa using h 0
    have b : x 2 = 0 ∨ x 1 = 0 := by simpa using h 1
    have c := h 2
    funext i; obtain b | b := b <;> simp [b] at c <;> fin_cases i <;> assumption
  regular j f h := by
    rw [Set.image_singleton, Ideal.mem_span_singleton] at h ⊢
    refine (X_prime.left_dvd_or_dvd_right_of_dvd_mul h).resolve_left fun d => ?_
    have := map_dvd (eval (Function.update ![1, 2, (1 : ℚ)] j 0)) d
    fin_cases j <;> simp at this; norm_num at this

instance : Embedded (cubic weierstrass) (curve.blocks false) :=
  let e := renameEquiv Qbar (Equiv.uniqueSigma fun _ : Unit => Fin 3)
  { degree := .funUnique Unit ℤ
    reduce := (Cubic.res _).comp e.toAlgHom
    reduce_eq_zero {f} := (Cubic.res_eq_zero _).trans <| by
      rw [Blocks.ideal, Set.iUnion_eq_const (s := {e.symm weierstrass.toProjective.polynomial}), Ideal.mem_span_singleton, ← map_dvd_iff e, e.apply_symm_apply]
      · rfl
      · simp [e, weierstrass, WeierstrassCurve.Projective.polynomial]
    deg_eq g := by
      refine le_antisymm ?_ ?_ <;> rintro _ ⟨f, m, rfl⟩
      · refine ⟨e.symm f, ?_, congrArg (Cubic.res _) (e.apply_symm_apply f)⟩
        rw [renameEquiv_symm, renameEquiv_apply, rename_eq_aeval]
        exact ((curve.blocks false).space Qbar).aeval_mem (AddEquiv.funUnique Unit ℤ).symm.toAddMonoidHom (fun _ => isWeightedHomogeneous_X ..) m
      · refine ⟨e f, ?_, rfl⟩
        rw [renameEquiv_apply, rename_eq_aeval]
        exact (space Qbar (Fin 3)).aeval_mem (AddEquiv.funUnique Unit ℤ).toAddMonoidHom (fun _ => isWeightedHomogeneous_X ..) m
    irr_eq := by
      change Ideal.map (Cubic.res _) (∏ _ : Unit, Ideal.span (X '' .univ)) = _
      simp [Ideal.map_span, ← Set.range_comp, e, Function.comp_def, renameEquiv]; rfl }

end GaussianVarieties.Weil
