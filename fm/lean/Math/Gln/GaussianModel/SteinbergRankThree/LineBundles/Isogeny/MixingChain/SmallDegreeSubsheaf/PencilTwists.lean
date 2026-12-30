import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.Mixture
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.TateCurve.ComplexPoints
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds.Place
open Matrix Sheaf
open scoped UpperHalfPlane
variable {ν : Type} [Fintype ν] [DecidableEq ν] (τ : Bool → ℍ) {b : ℕ}

def matrixOf (f : Bool) : Twist τ ν →+ Matrix ν ν ℤ := .mk' (·.M f) fun _ _ => rfl

def square (f : Bool) (u : ν → ℤ) : Twist τ ν :=
  .mk (Pi.single f ((2 : ℤ) • vecMulVec u u)) (Pi.single f fun i => u i * ((1 + τ f) / 2)) fun g => by
    by_cases e : g = f
    · subst e; rw [Pi.single_eq_same]; exact IsSymm.smul (transpose_vecMulVec ..) _
    · simp [e]

theorem has_square (f) (u : ν → ℤ) {φ} (h : φ ∈ Sec (τ f) 2 ((1 + τ f) / 2)) : (square τ f u).Has fun x => φ (∑ i, u i * x f i) := by
  have k := Sec.linear h u
  refine ⟨k.1.comp (differentiable_apply f), fun g s x => ?_⟩
  by_cases e : g = f
  · subst e; simpa only [Twist.deg, Twist.par, square, Twist.mk, Twist.M, Twist.c, ray, Pi.single_eq_same, Pi.add_apply] using k.2 (x g) s
  · simp [Twist.deg, Twist.par, square, Twist.mk, Twist.M, Twist.c, ray, e, Ne.symm e, lineTwist, Automorphic, multiplier]

def diagonalTwist (d : Bool → ν → ℤ) : Twist τ ν := .mk (fun f => diagonal (d f)) 0 fun _ => isSymm_diagonal _

def reflect (s : Bool → ν → ℤˣ) : Affine ν ν := ⟨fun f => diagonal fun i => s f i, 0⟩

theorem reflect_apply (s : Bool → ν → ℤˣ) : (reflect s).toFun = fun (x : Point ν) f i => (s f i : ℤ) * x f i := by
  ext; simp [reflect, Affine.toFun, diagonal_apply]

theorem differentiable_reflect (s : Bool → ν → ℤˣ) : Differentiable ℂ (reflect s) := by rw [reflect_apply]; fun_prop

theorem surjective_reflect (s : Bool → ν → ℤˣ) : Function.Surjective (reflect s) := fun x =>
  ⟨reflect s x, by ext f i; rcases Int.units_eq_one_or (s f i) with e | e <;> simp [reflect_apply, e]⟩

theorem deg_reflect (s : Bool → ν → ℤˣ) (M : Cls ν) :
    Cls.deg (fun f => (((reflect s).R f).map ((↑) : ℤ → ℝ))ᵀ * M f * ((reflect s).R f).map ((↑) : ℤ → ℝ)) 1 = M.deg 1 :=
  Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun i _ => by rcases Int.units_eq_one_or (s f i) with e | e <;> simp [reflect, e]

variable (Λ : ℕ) (ω : Matrix (Fin b) (Fin b) ℤ) (ε : Bool × Fin b → ℤˣ)

def vector (i : Fin b) : Fin b ⊕ Fin b → ℤ := Sum.elim (Pi.single i Λ) (ω i)

def correction : Twist τ (Fin b ⊕ Fin b) := diagonalTwist τ fun f => Sum.elim (fun i => -2 * Λ ^ 2 * ε (f, i)) fun _ => -2 * ∑ i, (ε (f, i) : ℤ)

def turning (f : Bool) : Fin b ⊕ Fin b → ℤˣ := Sum.elim (fun i => bif f then ε (f, i) else -ε (f, i)) 1

theorem deg_correction : (correction τ Λ ε).cls.deg 1 = -(2 * (Λ ^ 2 + b) * ∑ p, ((ε p : ℤ) : ℝ)) := by
  simp [Cls.deg, Twist.cls, correction, diagonalTwist, Twist.mk, Twist.M, Fintype.sum_prod_type, ← Finset.mul_sum]; ring

theorem spells (h : ∀ i j, ω i j ^ 2 = 1) :
    Spells Λ ω ((∑ p, (ε p : ℤ) • square τ p.1 (vector Λ ω p.2) + correction τ Λ ε).comp (reflect (turning ε))) := fun f => by
  refine ⟨fun i => ε (f, i), ?_⟩
  have : matrixOf τ f (∑ p, (ε p : ℤ) • square τ p.1 (vector Λ ω p.2)) = of fun j k => 2 * ∑ i, ε (f, i) * vector Λ ω i j * vector Λ ω i k := by
    simp only [map_sum, map_zsmul]
    ext j k; simp only [Matrix.sum_apply, Matrix.smul_apply, Fintype.sum_prod_type]
    cases f <;> simp [matrixOf, square, Twist.mk, Twist.M, vecMulVec_apply, Finset.mul_sum, -zsmul_eq_mul] <;> congr! 1 <;> ring
  change (diagonal _)ᵀ * (matrixOf τ f _ + diagonal _) * diagonal _ = _
  rw [this]; ext j k
  simp only [diagonal_transpose, mul_diagonal, diagonal_mul, Matrix.smul_apply, Matrix.add_apply, of_apply]
  rcases j with j | j <;> rcases k with k | k
  · by_cases e : j = k
    · simp [vector, Pi.single_apply, e]; ring
    · simp [vector, Pi.single_apply, e]
  · rcases Int.units_eq_one_or (ε (f, j)) with e | e <;> cases f <;> simp [vector, turning, Pi.single_apply, e, -zsmul_eq_mul, -nsmul_eq_mul]
  · rcases Int.units_eq_one_or (ε (f, k)) with e | e <;> cases f <;> simp [vector, turning, Pi.single_apply, e, mul_comm, -zsmul_eq_mul, -nsmul_eq_mul]
  · by_cases e : j = k
    · simp [vector, turning, e, mul_assoc, ← sq, h]
    · simp [vector, turning, e]
