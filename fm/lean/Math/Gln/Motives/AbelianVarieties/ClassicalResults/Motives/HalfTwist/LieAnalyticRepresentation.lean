import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.LieTrace
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.HomomorphismLatticeLinear
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.LieTangentSpace

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open CategoryTheory AlgebraicGeometry MonObj Matrix
open MainClauses.AbelianCuspForms LieAux
open ShtukaTheory.Abelian (intMat)

theorem LieAux.trace_real {V : Type} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] (L : V →ₗ[ℂ] V) :
    LinearMap.trace ℝ V (L.restrictScalars ℝ) = 2 * (LinearMap.trace ℂ V L).re := by
  let b := Module.finBasis ℂ V
  rw [LinearMap.trace_eq_matrix_trace ℝ (Complex.basisOneI.smulTower b), LinearMap.trace_eq_matrix_trace ℂ b]
  simp [Matrix.trace, LinearMap.toMatrix_apply, Fintype.sum_prod_type, Module.Basis.smulTower_repr, Module.Basis.smulTower_apply, two_mul]

theorem LieAux.trace_of {n V : Type} [Fintype n] [DecidableEq n] [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
    (π : (n → ℝ) ≃ₗ[ℝ] V) (L : V →ₗ[ℂ] V) (m : Matrix n n ℝ) (h : ∀ a, π (m *ᵥ a) = L (π a)) : m.trace = 2 * (LinearMap.trace ℂ V L).re := by
  have e : L.restrictScalars ℝ = π.conj (toLin' m) := LinearMap.ext fun v => by
    obtain ⟨a, rfl⟩ := π.surjective v
    simp [LinearEquiv.conj_apply, h]
  rw [← trace_real, e, LinearMap.trace_conj', Matrix.trace_toLin'_eq]

theorem stLieAn : LieAlgebraIsAnalyticRep := by
  intro n _ _ j T φ f ⟨hφ, hf⟩ g' 𝔈 E hE
  obtain ⟨𝔇⟩ := lie_free ℂ T.Y.X T.g T.dim
  obtain ⟨D, hD⟩ := exists_matrix 𝔇 φ
  obtain ⟨-, L, -, he⟩ := VersalFamily.linear T.g T.g T.Y T.Y T.u T.u φ T.dim T.dim hφ
  have hc := ComplexMultiplication.lLie T.g T.Y T.u φ L.toLinearMap 𝔇 D T.dim hφ he hD
  have ht : D.trace = LinearMap.trace ℂ _ L.toLinearMap := by
    let b := Module.finBasis ℂ (VersalFamily.E T.g)
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace_eq_neg_charpoly_nextCoeff, Matrix.trace_eq_neg_charpoly_nextCoeff, hc,
      LinearMap.charpoly_toMatrix]
  have hp : ∀ a, T.u.period (intMat ℝ f *ᵥ a) = L (T.u.period a) := fun a => by
    refine sub_eq_zero.1 (VersalFamily.AbelianHomLatticeLinearLift.eq_zero_of_line T.u _ fun t => ?_)
    rw [smul_sub, ofAdd_sub, map_div, ← map_smul, ← mulVec_smul, ← L.map_smul_of_tower, ← map_smul, he, div_eq_one]
    exact hf _
  have mul : ∀ {a b c : Type} [Fintype b] (x : Matrix a b ℚ) (y : Matrix b c ℚ), rat ℝ (x * y) = rat ℝ x * rat ℝ y :=
    fun x y => Matrix.map_mul (f := Rat.castHom ℝ)
  have l : rat ℝ T.b' * rat ℝ T.b = 1 := by rw [← mul, T.left]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have r : rat ℝ T.b * rat ℝ T.b' = 1 := by rw [← mul, T.right]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  let π : (n → ℝ) ≃ₗ[ℝ] VersalFamily.E T.g := (Matrix.toLin'OfInv l r).trans T.u.period
  have hπ : ∀ a, π a = T.u.period (rat ℝ T.b *ᵥ a) := fun a => rfl
  have hi : rat ℝ (intMat ℚ f) = intMat ℝ f := Matrix.ext fun _ _ => Rat.cast_intCast _
  set m := T.b' * intMat ℚ f * T.b with hm
  have h1 : ∀ a, π (rat ℝ m *ᵥ a) = L (π a) := fun a => by
    rw [hπ, hπ, ← hp, hm, mul, mul, hi, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, r, Matrix.one_mul]
  have t1 := trace_of π L.toLinearMap _ h1
  have t2 := trace_of π (Complex.I • L.toLinearMap) (j * rat ℝ m) fun a => by
    rw [← mulVec_mulVec, hπ, T.cx, ← hπ, h1]; rfl
  have t3 : ((m.trace : ℚ) : ℂ) = ((rat ℝ m).trace : ℝ) := by
    simp [Matrix.trace]
  rw [RingHom.id_apply, trace_eq 𝔈 𝔇 φ hE hD, ht, complexTrace₂, t3, t1, t2, map_smul]
  generalize LinearMap.trace ℂ _ L.toLinearMap = t
  apply Complex.ext <;> simp

end AbelianMotives.ClassicalResults₂.HalfTwist₂
