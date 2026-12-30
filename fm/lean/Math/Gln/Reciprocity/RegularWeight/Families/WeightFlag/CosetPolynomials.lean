import Gln.Reciprocity.RegularWeight.Families.WeightFlag.PieceWeights
import Gln.Reciprocity.RegularWeight.Families.DeRhamComplex.ExteriorDerivative
import Mathlib.LinearAlgebra.Matrix.Kronecker

noncomputable section
namespace PhiModuleTheory.O.DominanceOrderJacobianMinor
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.LoFn PhiModuleTheory.D PhiModuleTheory.O.TwistedExponentWeight

section
variable {O : Type} [CommRing O] {B : Type} [CommRing B] [Algebra O B] {J : Type} [Fintype J]

theorem kap_map (f : J → ℤ) (u : J → Oˣ) :
    algebraMap O B (kapPow (A := O) f u : O) = (kapPow (A := B) f u : B) := by
  have h : Units.map (algebraMap O B).toMonoidHom (kapPow (A := O) f u) = kapPow (A := B) f u := by
    show Units.map _ (∏ j, Units.map (algebraMap O O).toMonoidHom (u j) ^ f j) =
      ∏ j, Units.map (algebraMap O B).toMonoidHom (u j) ^ f j
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_zpow]
    congr 1
  rw [← h, Units.coe_map]
  rfl
end

section
variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] (L : LocalDataAtP O) (s : ℕ)
  {B : Type} [CommRing B] [Algebra O B]

theorem algebraMap_twistedWeight (S' : Finset L.Emb) (lam μ : L.Emb → Fin L.m → ℤ) (γ : L.IntegralMatrix₂) (p : Pt L s S') :
    algebraMap O B (twW L s S' O lam μ γ p) = twW L s S' B lam μ γ p := by
  rw [twistedWeight_eq_kappaPow, twistedWeight_eq_kappaPow, map_mul, map_prod, kap_map]
  congr 1
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [map_pow]
  simp

theorem clMat_map (hh : Hyp L s) (lam : L.Emb → Fin L.m → ℤ) (hlam : ∀ e, Antitone (lam e))
    (S' : Finset L.Emb) (hU : LowUp L s S') {β : Type} (bs : Module.Basis β O (ChangeOfWeight.LoCm.classicalSpace lam s S'))
    (γ : L.IntegralMatrix₂) : clMat L s hh lam hlam S' hU bs B γ = (clMat L s hh lam hlam S' hU bs O γ).map (algebraMap O B) := by
  ext b' b
  rw [Matrix.map_apply]
  unfold clMat
  split_ifs <;> simp
end

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)
  {B : Type} [CommRing B] [Algebra O B]

theorem cosetPolynomial_of_const (b : B) : IsPolynomialOnCosets L s S (fun _ => b) :=
  fun _ => ⟨MvPolynomial.C b, fun _ _ => by simp⟩

theorem cosetPolynomial_mul_of {f g : Pt L s S → B} (hf : IsPolynomialOnCosets L s S f) (hg : IsPolynomialOnCosets L s S g) :
    IsPolynomialOnCosets L s S (fun p => f p * g p) := by
  intro c
  obtain ⟨q, hq⟩ := hf c
  obtain ⟨q', hq'⟩ := hg c
  exact ⟨q * q', fun p hp => by simp only [hq p hp, hq' p hp, map_mul]⟩

theorem cosetPolynomial_det_of {n : ℕ} (f : Fin n → Fin n → Pt L s S → B) (hf : ∀ i j, IsPolynomialOnCosets L s S (f i j)) :
    IsPolynomialOnCosets L s S (fun p => (Matrix.of fun i j => f i j p).det) := by
  intro c
  choose q hq using fun i j => hf i j c
  refine ⟨(Matrix.of q).det, fun p hp => ?_⟩
  show (Matrix.of fun i j => f i j p).det = _
  rw [RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  simp [hq i j p hp]

theorem polyC_finsetMinor {ι : Type} [LinearOrder ι] (X : Pt L s S → ι → ι → B)
    (hX : ∀ v w, IsPolynomialOnCosets L s S (fun p => X p v w)) (K K' : Finset ι) :
    IsPolynomialOnCosets L s S (fun p => ChangeOfWeight.RestrictedSeriesDerivative.finsetMinor (X p) K K') := by
  unfold ChangeOfWeight.RestrictedSeriesDerivative.finsetMinor
  by_cases h : K.card = K'.card
  · simp only [dif_pos h]
    exact cosetPolynomial_det_of L s S _ fun i j => hX _ _
  · simp only [dif_neg h]
    exact cosetPolynomial_of_const L s S 0

theorem cosetPolynomial_restrictPoint {D : Finset L.Emb} (hD : D ⊆ S) {f : Pt L s D → O} (hf : IsPolynomialOnCosets L s D f) :
    IsPolynomialOnCosets L s S (fun p => algebraMap O B (f (resP L s S hD p))) := by
  intro c
  obtain ⟨q, hq⟩ := hf c
  refine ⟨MvPolynomial.map (algebraMap O B)
    (MvPolynomial.rename (fun w : PositiveRootVariables L D => ((⟨w.1.1, hD w.1.2⟩ : S), w.2)) q), fun p hp => ?_⟩
  show algebraMap O B (f (resP L s S hD p)) = _
  rw [hq (resP L s S hD p) hp, MvPolynomial.eval_map, MvPolynomial.eval₂_rename,
    MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
  congr 1
end

theorem sortEquiv {X Λ : Type} [Fintype X] [LinearOrder Λ] (key : X → Λ) (hk : Function.Injective key) :
    ∃ (n : ℕ) (σ : Fin n ≃ X), ∀ a a', a' < a → key (σ a') < key (σ a) := by
  classical
  set T := Finset.univ.image key
  let σ₀ := T.orderIsoOfFin rfl
  have hT : ∀ t : T, ∃ x, key x = t.1 := fun t => by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp t.2
    exact ⟨x, hx⟩
  let e₂ : T ≃ X :=
    { toFun := fun t => (hT t).choose
      invFun := fun x => ⟨key x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      left_inv := fun t => Subtype.ext (hT t).choose_spec
      right_inv := fun x => hk (hT ⟨key x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩).choose_spec }
  refine ⟨T.card, σ₀.toEquiv.trans e₂, fun a a' h => ?_⟩
  have h1 : ∀ b, key ((σ₀.toEquiv.trans e₂) b) = (σ₀ b).1 := fun b => (hT (σ₀ b)).choose_spec
  rw [h1, h1]
  exact Subtype.coe_lt_coe.mpr (σ₀.lt_iff_lt.mpr h)

end PhiModuleTheory.O.DominanceOrderJacobianMinor

namespace PhiModuleTheory.O.DominanceOrderJacobianMinor
open ChangeOfWeight.RestrictedSeriesDerivative Matrix
open scoped Kronecker

section
variable {B : Type} [CommRing B] {ι : Type} [LinearOrder ι] [Fintype ι] (P : Finset ι → Prop)

def subtypeMinorMatrix (X : Matrix ι ι B) : Matrix (Subtype P) (Subtype P) B := Matrix.of fun K L => finsetMinor X K.1 L.1

theorem subtypeMinorMatrix_mul [Fintype (Subtype P)] (X Y : Matrix ι ι B)
    (h : ∀ K L : Subtype P, ∀ M, finsetMinor X K.1 M * finsetMinor Y M L.1 ≠ 0 → P M) :
    subtypeMinorMatrix P X * subtypeMinorMatrix P Y = subtypeMinorMatrix P (X * Y) := by
  ext K L
  rw [Matrix.mul_apply]
  simp only [subtypeMinorMatrix, Matrix.of_apply]
  rw [cauchyBinet_subtype P X Y K.1 L.1 (h K L)]
  rfl

omit [Fintype ι] in
theorem subtypeMinorMatrix_one [Fintype (Subtype P)] [DecidableEq (Subtype P)] [DecidableEq ι] :
    subtypeMinorMatrix P (1 : Matrix ι ι B) = 1 := by
  have ha : ∀ v w, (1 : Matrix ι ι B) v w ≠ 0 → v = w ∨ (fun _ => 0 : ι → ℕ) v < (fun _ => 0 : ι → ℕ) w := by
    intro v w h
    left
    by_contra hvw
    exact h (Matrix.one_apply_ne hvw)
  ext K L
  simp only [subtypeMinorMatrix, Matrix.of_apply]
  by_cases hKL : K = L
  · subst hKL
    rw [finsetMinor_diag _ ha, Matrix.one_apply_eq]
    exact Finset.prod_eq_one fun v _ => Matrix.one_apply_eq v
  · rw [Matrix.one_apply_ne hKL]
    by_contra h0
    rcases finsetMinor_tri _ ha h0 with h1 | h1
    · exact hKL (Subtype.ext h1)
    · simp at h1
end

section
variable {B : Type} [CommRing B] {ν ν' β₁ β κ : Type} [Fintype β₁] [Fintype β] [Fintype κ]
  [DecidableEq β]

theorem kron_three (g : B) (A : Matrix ν β₁ B) (C : Matrix β₁ β₁ B) (A' : Matrix β₁ ν' B)
    (R : Matrix β β B) (X Y Z : Matrix κ κ B) :
    (A ⊗ₖ (1 : Matrix β β B)) ⊗ₖ Xᵀ * (g • (C ⊗ₖ R) ⊗ₖ Yᵀ) * (A' ⊗ₖ (1 : Matrix β β B)) ⊗ₖ Zᵀ =
      g • ((A * C * A') ⊗ₖ R) ⊗ₖ (Z * Y * X)ᵀ := by
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc Xᵀ]

theorem kron_two [Fintype ν] [DecidableEq ν] (A : Matrix ν β₁ B) (A' : Matrix β₁ ν B) (X Z : Matrix κ κ B)
    [DecidableEq κ] (hA : A * A' = 1) (hXZ : Z * X = 1) :
    (A ⊗ₖ (1 : Matrix β β B)) ⊗ₖ Xᵀ * (A' ⊗ₖ (1 : Matrix β β B)) ⊗ₖ Zᵀ = 1 := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hA,
    ← Matrix.transpose_mul, hXZ, Matrix.transpose_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one]

theorem submatrix_mul_mul_submatrix {l l' m n m' : Type} [Fintype n] [Fintype m] (M : Matrix l m B) (W : Matrix m n B)
    (N : Matrix n m' B) (r : l' → l) (r' : l' → m') :
    M.submatrix r id * W * N.submatrix id r' = (M * W * N).submatrix r r' := by
  ext i j
  rfl

theorem submatrix_mul_submatrix_id {l l' m m' : Type} [Fintype m] (M : Matrix l m B) (N : Matrix m m' B) (r : l' → l)
    (r' : l' → m') : M.submatrix r id * N.submatrix id r' = (M * N).submatrix r r' := by
  ext i j
  rfl
end

end PhiModuleTheory.O.DominanceOrderJacobianMinor
