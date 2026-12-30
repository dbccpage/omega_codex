import Gln.Results.AllFields.LanglandsGroupUniqueness.OverRationals
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.Main

set_option autoImplicit false

noncomputable section

open NumberField Filter Function Topology
open GeneralLinearForms.Langlands (Compact)
open GeneralLinearForms.Unique (incl)

namespace SectionsAndComplements.Close.Gr.Two
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open Transfer (Grp)

variable {D : Datum} (S : Splitting D)
def pos (z : D.Z) : ℝ := (S.f z).1.toAdd
theorem pos_mul (y z) : pos S (y * z) = pos S y + pos S z := congrArg (fun a : Multiplicative ℝ × S.G => a.1.toAdd) (map_mul S.f y z)
theorem continuous_pos : Continuous (pos S) := continuous_toAdd.comp S.f.continuous.fst
def normChar (t : ℝ) : D.Z →ₜ* Circle :=
  ⟨.mk' (fun z => Circle.exp (t * pos S z)) fun y z => by rw [pos_mul, mul_add, Circle.exp_add], Circle.exp.continuous.comp (continuous_const.mul (continuous_pos S))⟩

theorem normChar_frobenius (t) {p z} (f : (primes D).Fr p z) : normChar S t z.1 = Circle.exp (t * ((-1 : ℤ) * Real.log p)) := by
  obtain ⟨σ, c, x, d, e⟩ := (frobenius_iff p z).1 f
  rw [e, map_mul, map_mul, map_inv, inv_mul_cancel_comm]
  exact congrArg (fun a => Circle.exp (t * a)) (S.modulus p σ _ c d)

theorem eq_of_exp {a b : ℝ} (h : ∀ t, Circle.exp (t * a) = Circle.exp (t * b)) : a = b := by
  by_contra ne
  refine Circle.exp_pi_ne_one ?_
  rw [← div_mul_cancel₀ Real.pi (sub_ne_zero.2 ne), mul_sub, Circle.exp_sub, h, div_self']

theorem exists_splitting (c : Compact D) : ∃ S : Splitting D, ∀ u : ℂˣ, pos S (D.ι u) = Real.log (‖(u : ℂ)‖ ^ 2) := by
  obtain ⟨G, _, _, _, _, _, _, f, hw, hι, -⟩ := c
  let g : Multiplicative ℝ × G →ₜ* GQ := ContinuousMonoidHom.comp ⟨D.gal, WeilAux.gal_cont D⟩ (f.symm : Multiplicative ℝ × G →ₜ* D.Z)
  have := WeilAux.galoisQ
  have line (t : ℝ) : g (.ofAdd t, 1) = 1 :=
    ((isPreconnected_range (g.continuous.comp (continuous_ofAdd.prodMk continuous_const))).subsingleton ⟨t, rfl⟩ ⟨0, rfl⟩).trans (map_one g)
  refine ⟨⟨G, f, hw, g.comp (.inr _ _), fun z => ?_⟩, hι⟩
  refine (one_mul _).symm.trans ((congrArg (· * _) (line (f z).1.toAdd).symm).trans ((map_mul g _ (1, (f z).2)).symm.trans (congrArg D.gal (f.symm_apply_eq.2 ?_))))
  exact Prod.ext (mul_one _) (one_mul _)

theorem pos_infinity (l : D.IsLanglands) (u : ℂˣ) : pos S (D.ι u) = Real.log (‖(u : ℂ)‖ ^ 2) := by
  obtain ⟨-, -, -, -, D₀, -, -, -, -, -, l₀, c, -⟩ := langlandsGroupDefinitionsAgree_holds
  obtain ⟨S₀, h⟩ := exists_splitting c
  exact (eq_of_exp fun t => at_infinity l l₀ (η := (normChar S t).comp (incl _)) (η' := (normChar S₀ t).comp (incl _))
    (.of_forall fun p z z' f f' => (normChar_frobenius S t f).trans (normChar_frobenius S₀ t f').symm) u).trans (h u)

theorem s_split : St_split := fun D l => by
  refine ⟨fun c => (exists_splitting c).nonempty, fun ⟨S⟩ => ⟨S.G, _, _, inferInstance, inferInstance, inferInstance, inferInstance, S.f, S.modulus, pos_infinity S l, ?_⟩⟩
  have := pos_mul S D.j D.j
  rw [D.j_sq, pos_infinity S l] at this
  exact add_self_eq_zero.1 (this.symm.trans (by simp))

end SectionsAndComplements.Close.Gr.Two
