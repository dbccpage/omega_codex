import Gln.GaussianModel.FormsAsCovers.SheafTests.Defs
import Gln.GaussianModel.AllRanks.Complexes.HilbertPolynomialAction

noncomputable section
namespace FormsAsCovers.Tests
open Grand.GradedComplexes
variable {P : Type}

open Polynomial in
theorem exists_logPoly (n : ℕ) :
    ∃ L : ℝ[X], ∀ (A : Type) [CommRing A] [Algebra ℝ A] [Algebra ℚ A] (x : A), x ^ n = 0 → nilLog (1 - x) = -(x * aeval x L) := by
  have r : AdjoinRoot.root (X ^ n : ℝ[X]) ^ n = 0 := by simpa using AdjoinRoot.eval₂_root (X ^ n : ℝ[X])
  have u : IsNilpotent (1 - AdjoinRoot.root (X ^ n : ℝ[X]) - 1) := by simpa using ⟨n, r⟩
  obtain ⟨a, e⟩ := nilLog_spec u
  obtain ⟨c, hc⟩ := exists_exp_eq a
  obtain ⟨v, hv⟩ := ((Commute.all _ c).isNilpotent_mul_right a).isUnit_one_add.exists_right_inv
  obtain ⟨L, rfl⟩ := AdjoinRoot.mk_surjective v
  refine ⟨L, fun A _ _ _ x h => ?_⟩
  have k : nilLog (1 - AdjoinRoot.root (X ^ n : ℝ[X])) = -(AdjoinRoot.root _ * AdjoinRoot.mk _ L) := by
    linear_combination AdjoinRoot.mk _ L * (e - hc) - nilLog (1 - AdjoinRoot.root (X ^ n : ℝ[X])) * hv
  have := congrArg (AdjoinRoot.lift (f := X ^ n) (algebraMap ℝ A) x (by simpa using h)) k
  rw [map_nilLog _ u] at this
  simpa [aeval_def] using this

abbrev Poly (P : Type) := MvPolynomial (P → ℝ) ℝ

namespace Sheaves
variable (T : Sheaves P)

abbrev Ring : Type := AddMonoidAlgebra ℝ T.Div

def act : T.Ring →ₐ[ℝ] Module.End ℝ (T.Ob → ℝ) :=
  AddMonoidAlgebra.lift _ _ _
    { toFun u := .funLeft ℝ ℝ (T.twist u.toAdd.1)
      map_one' := by ext; simp [T.twist_zero]
      map_mul' u v := by ext; simp [← T.twist_add v.toAdd.2 u.toAdd.2, add_comm] }

open Classical in
def shift (u : P → ℝ) : T.Ring := if h : u ∈ T.Div then .single ⟨u, h⟩ 1 else 1

def todd (u : P → ℝ) : T.Ring := Polynomial.aeval (1 - T.shift (-u)) (exists_logPoly (2 * T.C)).choose

def log (u : P → ℝ) : T.Ring := (1 - T.shift (-u)) * T.todd u

def op : Poly P →ₐ[ℝ] Module.End ℝ (T.Ob → ℝ) := T.act.comp (MvPolynomial.aeval T.log)

def Null (D : P → ℝ) (ζ : Poly P) : Prop := ∀ ⦃c χ⦄, T.IsTest (T.LiesOn D) c χ → ∀ ⦃M⦄, T.LiesOn D M → T.op ζ χ M = 0

end Sheaves
end FormsAsCovers.Tests
