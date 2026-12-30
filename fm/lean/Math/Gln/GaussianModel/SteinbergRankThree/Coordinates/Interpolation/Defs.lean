import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Defs
import Gln.GaussianModel.MaassForms.AdicConstants.Scale

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology Maass Maass.Adic

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] {σ : Scale}

abbrev Row := Fin 3 → ℚ_[ℓ]

def dot (z : Fin 3 → F) : Row →ₗ[ℚ_[ℓ]] F := Fintype.linearCombination _ z

theorem dot_apply (z : Fin 3 → F) (x) : dot z x = ∑ i, x i • z i := rfl

def site (z : Fin 3 → F) : Matrix (Fin 3) (Fin 3) ℚ_[ℓ] →ₗ[ℚ_[ℓ]] Fin 3 → F where
  toFun a j := dot z (a j)
  map_add' a b := funext fun j => map_add (dot z) (a j) (b j)
  map_smul' c a := funext fun j => map_smul (dot z) c (a j)

theorem site_apply (z : Fin 3 → F) (a j) : site z a j = dot z (a j) := rfl

def HasBoundedDistortion (z : Fin 3 → F) (B : ℝ) : Prop := ∀ x, ‖dot z x‖ ≤ B * ‖x‖ ∧ ‖x‖ ≤ B * ‖dot z x‖

def levelSubgroup₈ (m : ℕ) : AddSubgroup Row where
  carrier := {x | ‖x‖ ≤ (ℓ : ℝ) ^ m}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' a b := (IsUltrametricDist.norm_add_le_max ..).trans (max_le a b)

theorem mem_rowBall_iff_norm_le {m : ℕ} {x : Row} : x ∈ levelSubgroup₈ m ↔ ‖x‖ ≤ (ℓ : ℝ) ^ m := Iff.rfl

def matricesWithRowsInSubgroup (m : ℕ) : AddSubgroup (Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) where
  carrier := {a | ∀ j, a j ∈ levelSubgroup₈ m}
  zero_mem' _ := zero_mem _
  neg_mem' h j := neg_mem (h j)
  add_mem' a b j := add_mem (a j) (b j)

theorem mem_matricesWithRowsInSubgroup {m : ℕ} {a} : a ∈ matricesWithRowsInSubgroup m ↔ ∀ j, a j ∈ levelSubgroup₈ m := Iff.rfl

def node (m k : ℕ) : Row := fun j => ((∑ t ∈ Finset.range k, k / ℓ ^ (3 * t + j) % ℓ * ℓ ^ t : ℕ) : ℚ_[ℓ]) / ℓ ^ m

def binom (z : Fin 3 → F) (m k : ℕ) : Polynomial F :=
  ∏ i ∈ Finset.range k, Polynomial.C (dot z (node m k - node m i))⁻¹ * (.X - .C (dot z (node m i)))

abbrev Pol (F : Type) [CommRing F] := MvPolynomial (Fin 3) F

def shifted {R : Type} [CommRing R] (v : Fin 3 → R) : Pol R →ₐ[R] Pol R := MvPolynomial.aeval fun j => .X j + .C (v j)

def below (R : Type) [CommRing R] (d : ℝ) : Submodule R (Pol R) := MvPolynomial.restrictSupport R {n | ∀ j, (n j : ℝ) < d}

def binom₃ (z : Fin 3 → F) (m : ℕ) (k : Fin 3 → ℕ) : Pol F := ∏ j, Polynomial.aeval (.X j : Pol F) (binom z m (k j))

structure IsLevel (m : σ → ℕ) : Prop where
  tendsto : Tendsto m σ.𝒰 atTop
  poly : σ.Poly fun i => ℓ ^ m i

variable (σ) in
def stdLevel (i : σ) : ℕ := Nat.log ℓ (σ.N i)

def unitDeg (m : σ → ℕ) (i : σ) : ℕ := σ.N i * ℓ ^ (3 * m i)

abbrev Idx (m : σ → ℕ) (w : ℝ) (i : σ) : Type := Fin 3 → Fin ⌈w * unitDeg m i⌉₊

def poly (z : Fin 3 → F) {m : σ → ℕ} {w : ℝ} (i : σ) : (Idx m w i → F) →ₗ[F] Pol F :=
  Fintype.linearCombination F fun k => binom₃ z (m i) fun j => k j

def Tame (z : Fin 3 → F) (m : σ → ℕ) (f : σ → Pol F) : Prop :=
  Moderate fun i (p : matricesWithRowsInSubgroup (m i) × (Fin 3 →₀ ℕ)) => (shifted (site z p.1) (f i)).coeff p.2

def jetsOf (m N : ℕ) (A : Addr → ℝ) : Set (D × (Fin 3 →₀ ℕ)) := {p | matL p.1 ∈ matricesWithRowsInSubgroup m ∧ (p.2.degree : ℝ) < A (addr p.1) * N}

def Vanishes (z : Fin 3 → F) (m : σ → ℕ) (ζ : Fin 3 → F) (A : Addr → ℝ) (f : σ → Pol F) : Prop :=
  Null fun i (p : jetsOf (m i) (σ.N i) A) => (shifted (site z (matL p.1.1) + ζ) (f i)).coeff p.1.2

structure IsThickness (A : Addr → ℝ) : Prop where
  continuous : Continuous A
  compact : ∃ C, IsCompact C ∧ ∀ u ∉ C, A u ≤ 0

def thinThicknessFilter : Filter (Addr → ℝ) := ⨅ (V ∈ 𝓝 (0 : Addr)) (η > (0 : ℝ)), 𝓟 {β | IsThickness β ∧ 0 < β 0 ∧ (∀ u, β u ≤ η) ∧ ∀ u ∉ V, β u ≤ 0}

@[irreducible] def density : ℝ := Classical.epsilon fun c : ℝ => ∀ f : Addr → ℝ, Continuous f → HasCompactSupport f →
  Tendsto (fun m : ℕ => (∑ᶠ (a : D) (_ : matL a ∈ matricesWithRowsInSubgroup m), f (addr a)) / (ℓ : ℝ) ^ (9 * m)) atTop (𝓝 (c * ∫ u, f u))

def mass (A : Addr → ℝ) : ℝ := density * ∫ u, max (A u) 0 ^ 3 / 6

end SteinbergRankThree.Coordinates
