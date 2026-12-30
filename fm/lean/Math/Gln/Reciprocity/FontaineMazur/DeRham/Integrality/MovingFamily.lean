import Gln.Reciprocity.FontaineMazur.Traces.Readings.BarycentreFibres
import Gln.Reciprocity.FontaineMazur.Traces.Boxes.Defs
import Gln.Reciprocity.FontaineMazur.Traces.Representation

noncomputable section

open Real Filter Set FontaineMazurTheory.Traces CatZeroCone EuclideanCone

namespace FontaineMazurTheory.DeRham.Integral

variable {Ω B : Type} [AddCommGroup Ω]

@[simps] def shearBy (f : B → Ω) : Equiv.Perm (Ω × B) where
  toFun v := (v.1 + f v.2, v.2)
  invFun v := (v.1 - f v.2, v.2)
  left_inv v := by simp
  right_inv v := by simp

variable [Finite Ω]

def Contains (P : Points) (x : P.Point Ω) (S : Set Ω) (η : ℝ) : Prop :=
  ∀ {B α κ : Type} [Finite B] [Nonempty B] {W : B → α}, IsUniform W → ∀ (f : B → Ω) (c : B → κ),
    (∀ s s', W s = W s' → c s = c s' → f s - f s' ∈ S) →
    P.move (shearBy f) (P.sum x (P.noise W)) ≤ η + 4 * √(logRange c)

structure IsMoving (M : Model) (F : ∀ q, M.Place q → Equiv.Perm Ω) (C θ d x D : ℝ)
    (Θ : ℝ → M.Point Ω) : Prop where
  pos : 0 < d
  norm_le : ∀ μ ∈ Icc 1 (exp (4 * x)), ‖Θ μ‖ ≤ C * √D
  height : ∀ μ ∈ Icc 1 (exp (4 * x)), M.HeightLE (Θ μ) (θ * x * D * (d * μ))
  shear : ∀ μ ∈ Icc 1 (exp (4 * x)), M.move (shear id) (M.sum (Θ μ) (Θ μ)) ≤ θ * √D
  congruent : ∀ X ∈ Icc (exp (2 * x)) (exp (4 * x)), (M.integral (window x (exp x)) fun q v =>
    (M.atDepth v (d * X / q)).dis (Θ X) (M.relabel (F q v) (Θ (X / q)))) ≤ θ * x * √D

def IsFibreOver (M : Model) (σ : ∀ q, M.Place q → Equiv.Perm Ω) (S : Set Ω) (L η : ℝ)
    (h : M.Point Ω) : Prop :=
  ∃ (mark : M.Point Ω) (b ν : ℝ), 0 < b ∧ |log ν| ≤ L ∧ Contains M.toPoints mark S η ∧
    M.IsFibre σ (M.eta σ mark 1 b) η ν h

def seeds {ι : Type} [Fintype ι] (ξ : ι → Ω) (T : ℝ) : Set Ω :=
  {v | ∃ e : ι → ℤ, (∀ i, |(e i : ℝ)| ≤ T) ∧ v = ∑ i, e i • ξ i}

def HasMoving (R : Rep) (w : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (τ : R.Γ →* Matrix ι ι ℤ_[R.ℓ]) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ c : ℝ, 0 < c ∧ ∀ a > (1 : ℝ), ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
    ∀ n, n = ⌈exp (3 * x)⌉₊ → ∀ ξ : Fin m → ZMod (R.ℓ ^ n),
    ∃ (γ : ℝ) (M : R.Level (R.level n) γ) (A : Type) (_ : AddCommGroup A) (_ : Finite A) (s : Fin m → A)
      (σ F : ∀ q, M.Place q → Equiv.Perm (Matrix ι ι (ZMod (R.ℓ ^ n)) × A)) (d : ℝ)
      (Θ : ℝ → M.Point (Matrix ι ι (ZMod (R.ℓ ^ n)) × A)), γ ≤ exp (C * x) ∧
      (∀ q v ω, σ q v ω = (matrixMod τ n (M.φ q v) * ω.1, ω.2)) ∧
      (∀ q ∈ window x (exp x), ∀ v ω, (F q v ω).1 = q ^ w • (ω.1 * matrixMod τ n (M.φ q v)⁻¹)) ∧
      IsMoving M.toModel F C (x ^ (-c)) d x (x ^ a) Θ ∧ ∀ μ ∈ Icc 1 (exp (4 * x)),
        IsFibreOver M.toModel σ (seeds (fun i => (ξ i • 1, s i)) (exp (x ^ a))) (C * x) (ε * √(x ^ a)) (Θ μ)

def IsEntry (R : Rep) (f : R.Γ → ℤ_[R.ℓ]) : Prop :=
  ∃ (k : ℕ) (A : Matrix (Fin R.r) (Fin R.r) ℤ_[R.ℓ]), ∀ g, (R.ℓ : ℤ_[R.ℓ]) ^ k * f g = (A * R.ρ g).trace

def Moves (R : Rep) (w : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (τ : R.Γ →* Matrix ι ι ℤ_[R.ℓ]),
    (∀ i j, IsEntry R (τ · i j)) → HasMoving R w τ

end FontaineMazurTheory.DeRham.Integral
