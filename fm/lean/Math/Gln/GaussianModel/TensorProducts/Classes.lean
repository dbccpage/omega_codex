import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
namespace GaussianTensorProducts
open Grand.Limit MvPolynomial
export FormsAsCovers.Graph (IsDivisor)

variable {P : Type} [Divisors P]

inductive Relation : MvPolynomial (P → ℝ) ℂ → Prop
  | add (u v : P → ℝ) : Relation (X (u + v) - X u - X v)
  | smul (c : ℝ) (u : P → ℝ) : Relation (X (c • u) - c • X u)
  | unit {u} : u ∈ units P → Relation (X u)
  | apart {k : ℕ} {u : Fin k → P → ℝ} : (∀ i, IsDivisor (u i)) → (∀ i, 0 ≤ u i) → (∀ p, ∃ i, u i p = 0) → Relation (∏ i, X (u i))

variable (P) in
def Cls : Type := MvPolynomial (P → ℝ) ℂ ⧸ Ideal.span {p | Relation (P := P) p}

instance : CommRing (Cls P) := inferInstanceAs (CommRing (_ ⧸ _))
instance : Algebra ℂ (Cls P) := inferInstanceAs (Algebra ℂ (_ ⧸ _))

def Cls.mk : MvPolynomial (P → ℝ) ℂ →ₐ[ℂ] Cls P := Ideal.Quotient.mkₐ ℂ _

theorem Cls.mk_surjective : Function.Surjective (Cls.mk (P := P)) := Ideal.Quotient.mk_surjective

theorem Relation.mk_eq {p : MvPolynomial (P → ℝ) ℂ} (h : Relation p) : Cls.mk p = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span h)

def cl : (P → ℝ) →ₗ[ℝ] Cls P where
  toFun u := Cls.mk (X u)
  map_add' u v := by have := (Relation.add u v).mk_eq; simp only [map_sub] at this; linear_combination this
  map_smul' c u := by
    have := (Relation.smul c u).mk_eq
    rw [map_sub, sub_eq_zero, ← Complex.coe_smul, map_smul] at this; exact this

theorem cl_unit {u : P → ℝ} (h : u ∈ units P) : cl u = 0 := (Relation.unit h).mk_eq

theorem cl_apart {k : ℕ} {u : Fin k → P → ℝ} (d : ∀ i, IsDivisor (u i)) (z : ∀ i, 0 ≤ u i) (h : ∀ p, ∃ i, u i p = 0) : ∏ i, cl (u i) = 0 :=
  (map_prod Cls.mk _ _).symm.trans (Relation.apart d z h).mk_eq

end GaussianTensorProducts
