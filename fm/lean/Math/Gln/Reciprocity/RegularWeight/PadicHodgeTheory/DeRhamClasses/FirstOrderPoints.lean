import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.AverageBounds
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenTraceBound
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
section

open scoped Matrix Topology
open PadicHodge Matrix Filter PowerSeries

namespace PhiModuleTheory.T
noncomputable section
def upperBlockMatrix {R : Type} [CommRing R] {n : ℕ} (X₀ X₁ : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + n)) (Fin (n + n)) R := reindex finSumFinEquiv finSumFinEquiv (fromBlocks X₀ X₁ 0 X₀)
def dualNumberBlockMatrix {R : Type} [CommRing R] {n : ℕ} (Y : Matrix (Fin n) (Fin n) (DualNumber R)) :
    Matrix (Fin (n + n)) (Fin (n + n)) R := upperBlockMatrix (Y.map TrivSqZeroExt.fst) (Y.map TrivSqZeroExt.snd)
def dualSeriesBlockMatrix {R : Type} [CommRing R] {n : ℕ} (Y : Matrix (Fin n) (Fin n) (DualNumber R)⟦X⟧) :
    Matrix (Fin (n + n)) (Fin (n + n)) R⟦X⟧ :=
  upperBlockMatrix (Y.map fun f => mk fun k => (coeff k f).fst) (Y.map fun f => mk fun k => (coeff k f).snd)
structure DualNumberBlockProperties : Prop where
  mulD : ∀ (R : Type) [CommRing R] (n : ℕ) (Y Z : Matrix (Fin n) (Fin n) (DualNumber R)),
    dualNumberBlockMatrix (Y * Z) = dualNumberBlockMatrix Y * dualNumberBlockMatrix Z
  oneD : ∀ (R : Type) [CommRing R] (n : ℕ), dualNumberBlockMatrix (1 : Matrix (Fin n) (Fin n) (DualNumber R)) = 1
  mulP : ∀ (R : Type) [CommRing R] (n : ℕ) (Y Z : Matrix (Fin n) (Fin n) (DualNumber R)⟦X⟧),
    dualSeriesBlockMatrix (Y * Z) = dualSeriesBlockMatrix Y * dualSeriesBlockMatrix Z
  oneP : ∀ (R : Type) [CommRing R] (n : ℕ), dualSeriesBlockMatrix (1 : Matrix (Fin n) (Fin n) (DualNumber R)⟦X⟧) = 1
  res : ∀ (R : Type) [CommRing R] (n : ℕ) (Y : Matrix (Fin n) (Fin n) (DualNumber R)⟦X⟧) (u : R),
    dualSeriesBlockMatrix (Y.map (rescale (TrivSqZeroExt.inl u : DualNumber R))) = (dualSeriesBlockMatrix Y).map (rescale u)
  eqn : ∀ (R : Type) [CommRing R] (n : ℕ) (Y : Matrix (Fin n) (Fin n) (DualNumber R)⟦X⟧) (u : Rˣ) (a : ℤ) (k : ℕ),
    (∀ z, eqn Y (Units.map (algebraMap R (DualNumber R)).toMonoidHom u) a k z = 0) →
    ∀ z, eqn (dualSeriesBlockMatrix Y) u a k z = 0

variable (p : ℕ) [Fact p.Prime]
def FirstOrderSpecialization₂ : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], Coef p A →
  ∃ (Λ : Type) (_ : NormedCommRing Λ) (_ : NormedAlgebra ℂ_[p] Λ) (_ : CompleteSpace Λ)
    (_ : IsUltrametricDist Λ) (_ : TopologicalSpace (BdRPlusWithCoefficients p A)) (σ : Γ p → Λ →+* Λ) (I : Type)
    (c : Λ →ₗ[ℂ_[p]] I → ℂ_[p]) (θ : BdRPlusWithCoefficients p A →+* Λ) (ℓ : Λ → BdRPlusWithCoefficients p A),
    IsIsometricSemilinearAction σ ∧ IsFixedOrthonormalBasis σ I c ∧ IsAdicThickening (BdRPlusWithCoefficients p A) σ (gD A) θ (jD p A (W.tD p)) ((jD p A).comp (G.fD p)) ℓ ∧
    (∀ g a, gD A g (coeffAinfToBdRPlus p A (aR p A a)) = coeffAinfToBdRPlus p A (aR p A a)) ∧
    (∀ a, ‖θ (coeffAinfToBdRPlus p A (aR p A a))‖ ≤ 1) ∧
    (∀ y, Fxd σ ⊤ y → ∃ (k : ℕ) (a : A), (p : Λ) ^ k * y = θ (coeffAinfToBdRPlus p A (aR p A a))) ∧
    (∀ (f : Γ p → A) (S : Set (Γ p)), (∀ g ∈ S, ∀ k : ℕ, ∀ᶠ h in 𝓝[S] g, (p : A) ^ k ∣ f h - f g) →
      ContinuousOn (fun g => coeffAinfToBdRPlus p A (aR p A (f g))) S) ∧
    (∀ (E : PadicCoeffField p) (x : A →ₐ[ℤ_[p]] OE E) (δ : Γ p), FiniteDimensional ℚ_[p] E →
      ∃ (ev : BdRPlusWithCoefficients p A →+* BdRPlus p) (eL : Λ →+* ℂ_[p]), (∀ y, thD p (ev y) = eL (θ y)) ∧
        (∀ b, ev (jD p A b) = b) ∧ (∀ a, ev (coeffAinfToBdRPlus p A (aR p A a)) = G.fD p (δ⁻¹ (x a))) ∧
        (∀ y, ‖eL y‖ ≤ ‖y‖) ∧ (∀ z : ℂ_[p], eL (algebraMap _ _ z) = z) ∧
        ∀ g : Γ p, (∀ a ∈ E, g (δ⁻¹ a) = δ⁻¹ a) → ∀ y, ev (gD A g y) = σDp g (ev y)) ∧
    ∀ (E : PadicCoeffField p) (x : A →ₐ[ℤ_[p]] DualNumber (OE E)) (δ : Γ p), FiniteDimensional ℚ_[p] E →
      ∃ (ev : BdRPlusWithCoefficients p A →+* DualNumber (BdRPlus p)) (eL : Λ →+* DualNumber ℂ_[p]),
        (∀ y, thD p (ev y).fst = (eL (θ y)).fst ∧ thD p (ev y).snd = (eL (θ y)).snd) ∧
        (∀ b, ev (jD p A b) = TrivSqZeroExt.inl b) ∧
        (∀ a, (ev (coeffAinfToBdRPlus p A (aR p A a))).fst = G.fD p (δ⁻¹ ((x a).fst : OE E)) ∧
          (ev (coeffAinfToBdRPlus p A (aR p A a))).snd = G.fD p (δ⁻¹ ((x a).snd : OE E))) ∧
        (∀ y, ‖(eL y).fst‖ ≤ ‖y‖ ∧ ‖(eL y).snd‖ ≤ ‖y‖) ∧
        (∀ z : ℂ_[p], eL (algebraMap _ _ z) = TrivSqZeroExt.inl z) ∧
        ∀ g : Γ p, (∀ a ∈ E, g (δ⁻¹ a) = δ⁻¹ a) → ∀ y,
          (ev (gD A g y)).fst = σDp g (ev y).fst ∧ (ev (gD A g y)).snd = σDp g (ev y).snd

end
end PhiModuleTheory.T
end
section

open scoped Matrix
open PadicHodge Matrix PowerSeries

namespace PhiModuleTheory.T
namespace BlockMatrixOperators
noncomputable section
variable {S T : Type} [CommRing S] [CommRing T] {n : ℕ}

theorem blk_mul (F : S →+* T) (G : S →+ T) (hG : ∀ x y, G (x * y) = F x * G y + G x * F y)
    (Y Z : Matrix (Fin n) (Fin n) S) :
    upperBlockMatrix ((Y * Z).map F) ((Y * Z).map G) = upperBlockMatrix (Y.map F) (Y.map G) * upperBlockMatrix (Z.map F) (Z.map G) := by
  have h1 : (Y * Z).map F = Y.map F * Z.map F := Matrix.map_mul
  have h2 : (Y * Z).map G = Y.map F * Z.map G + Y.map G * Z.map F := by
    ext i j
    simp [Matrix.mul_apply, map_sum, hG, Finset.sum_add_distrib]
  unfold upperBlockMatrix
  rw [reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, h1, h2]
  simp

theorem blk_one (F : S →+* T) (G : S →+ T) (hG : G 1 = 0) :
    upperBlockMatrix ((1 : Matrix (Fin n) (Fin n) S).map F) ((1 : Matrix (Fin n) (Fin n) S).map G) = 1 := by
  have h1 : (1 : Matrix (Fin n) (Fin n) S).map F = 1 := Matrix.map_one _ (map_zero F) (map_one F)
  have h2 : (1 : Matrix (Fin n) (Fin n) S).map G = 0 := by
    ext i j
    by_cases h : i = j <;> simp [h, hG]
  unfold upperBlockMatrix
  rw [h1, h2, reindex_apply, fromBlocks_one, submatrix_one_equiv]

section
variable (R : Type) [CommRing R]
def dualSeriesFst : (DualNumber R)⟦X⟧ →+* R⟦X⟧ := PowerSeries.map (TrivSqZeroExt.fstHom R R R).toRingHom
def dualSeriesSnd : (DualNumber R)⟦X⟧ →+ R⟦X⟧ where
  toFun f := mk fun k => (coeff k f).snd
  map_zero' := by ext; simp
  map_add' f g := by ext; simp
def dualNumberSndHom : DualNumber R →+ R where
  toFun x := x.snd
  map_zero' := rfl
  map_add' _ _ := rfl
variable {R}

theorem dualSeriesFst_apply (f : (DualNumber R)⟦X⟧) : dualSeriesFst R f = mk fun k => (coeff k f).fst := by
  ext k; simp [dualSeriesFst, coeff_map]

theorem dualSeriesSnd_apply (f : (DualNumber R)⟦X⟧) : dualSeriesSnd R f = mk fun k => (coeff k f).snd := rfl

theorem coeff_dualSeriesFst (f : (DualNumber R)⟦X⟧) (k : ℕ) : coeff k (dualSeriesFst R f) = (coeff k f).fst := by
  rw [dualSeriesFst_apply, coeff_mk]

theorem coeff_dualSeriesSnd (f : (DualNumber R)⟦X⟧) (k : ℕ) : coeff k (dualSeriesSnd R f) = (coeff k f).snd := by
  rw [dualSeriesSnd_apply, coeff_mk]

theorem dualSeriesSnd_mul (f g : (DualNumber R)⟦X⟧) :
    dualSeriesSnd R (f * g) = dualSeriesFst R f * dualSeriesSnd R g + dualSeriesSnd R f * dualSeriesFst R g := by
  ext k
  simp [coeff_dualSeriesSnd, coeff_dualSeriesFst, coeff_mul, TrivSqZeroExt.snd_sum, Finset.sum_add_distrib]

theorem sDh_mul (x y : DualNumber R) : dualNumberSndHom R (x * y) = x.fst * dualNumberSndHom R y + dualNumberSndHom R x * y.fst := by
  show (x * y).snd = x.fst * y.snd + x.snd * y.fst
  simp [TrivSqZeroExt.snd_mul]

theorem dualSeriesSnd_one : dualSeriesSnd R 1 = 0 := by
  ext k; rw [coeff_dualSeriesSnd, coeff_one]; split_ifs <;> simp

theorem dualSeriesBlockMatrix_eq {n : ℕ} (Y : Matrix (Fin n) (Fin n) (DualNumber R)⟦X⟧) :
    dualSeriesBlockMatrix Y = upperBlockMatrix (Y.map (dualSeriesFst R)) (Y.map (dualSeriesSnd R)) := by
  unfold dualSeriesBlockMatrix
  congr 2
  funext f
  rw [dualSeriesFst_apply]

theorem dualNumberBlockMatrix_eq {n : ℕ} (Y : Matrix (Fin n) (Fin n) (DualNumber R)) :
    dualNumberBlockMatrix Y = upperBlockMatrix (Y.map (TrivSqZeroExt.fstHom R R R).toRingHom) (Y.map (dualNumberSndHom R)) := rfl
end

section
variable {R : Type} [CommRing R]

theorem blk_map (h : S → T) (h0 : h 0 = 0) (A B : Matrix (Fin n) (Fin n) S) :
    (upperBlockMatrix A B).map h = upperBlockMatrix (A.map h) (B.map h) := by
  unfold upperBlockMatrix
  rw [reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ h0]

theorem dualSeriesFst_rescale (u : R) (f : (DualNumber R)⟦X⟧) :
    dualSeriesFst R (rescale (TrivSqZeroExt.inl u : DualNumber R) f) = rescale u (dualSeriesFst R f) := by
  ext k
  simp [coeff_dualSeriesFst, coeff_rescale]

theorem dualSeriesSnd_rescale (u : R) (f : (DualNumber R)⟦X⟧) :
    dualSeriesSnd R (rescale (TrivSqZeroExt.inl u : DualNumber R) f) = rescale u (dualSeriesSnd R f) := by
  ext k
  simp [coeff_dualSeriesSnd, coeff_rescale]

theorem dualNumberBlockMatrix_mul (Y Z : Matrix (Fin n) (Fin n) (DualNumber R)) : dualNumberBlockMatrix (Y * Z) = dualNumberBlockMatrix Y * dualNumberBlockMatrix Z := by
  rw [dualNumberBlockMatrix_eq, dualNumberBlockMatrix_eq, dualNumberBlockMatrix_eq]
  exact blk_mul _ _ (fun x y => sDh_mul x y) Y Z

theorem dualNumberBlockMatrix_one : dualNumberBlockMatrix (1 : Matrix (Fin n) (Fin n) (DualNumber R)) = 1 := by
  rw [dualNumberBlockMatrix_eq]
  exact blk_one _ _ (show (1 : DualNumber R).snd = 0 from TrivSqZeroExt.snd_one)

theorem dualSeriesBlockMatrix_mul (Y Z : Matrix (Fin n) (Fin n) (DualNumber R)⟦X⟧) : dualSeriesBlockMatrix (Y * Z) = dualSeriesBlockMatrix Y * dualSeriesBlockMatrix Z := by
  rw [dualSeriesBlockMatrix_eq, dualSeriesBlockMatrix_eq, dualSeriesBlockMatrix_eq]
  exact blk_mul _ _ dualSeriesSnd_mul Y Z

theorem dualSeriesBlockMatrix_one : dualSeriesBlockMatrix (1 : Matrix (Fin n) (Fin n) (DualNumber R)⟦X⟧) = 1 := by
  rw [dualSeriesBlockMatrix_eq]
  exact blk_one _ _ dualSeriesSnd_one

theorem dualSeriesBlockMatrix_map_rescale (Y : Matrix (Fin n) (Fin n) (DualNumber R)⟦X⟧) (u : R) :
    dualSeriesBlockMatrix (Y.map (rescale (TrivSqZeroExt.inl u : DualNumber R))) = (dualSeriesBlockMatrix Y).map (rescale u) := by
  rw [dualSeriesBlockMatrix_eq, dualSeriesBlockMatrix_eq, blk_map _ (map_zero _), Matrix.map_map, Matrix.map_map, Matrix.map_map,
    Matrix.map_map]
  congr 2
  funext f
  exact dualSeriesSnd_rescale u f
end

theorem blk_mulVec (A B : Matrix (Fin n) (Fin n) S) (a b : Fin n → S) :
    upperBlockMatrix A B *ᵥ (fun i => Sum.elim a b (finSumFinEquiv.symm i)) =
      fun i => Sum.elim (A *ᵥ a + B *ᵥ b) (A *ᵥ b) (finSumFinEquiv.symm i) := by
  unfold upperBlockMatrix
  rw [reindex_apply, submatrix_mulVec_equiv]
  funext i
  rcases h : finSumFinEquiv.symm i with l | l <;> simp [fromBlocks_mulVec, Function.comp_def, h]

section
variable {R : Type} [CommRing R]
def stackV (v : Fin n → (DualNumber R)⟦X⟧) : Fin (n + n) → R⟦X⟧ :=
  fun i => Sum.elim (fun l => dualSeriesSnd R (v l)) (fun l => dualSeriesFst R (v l)) (finSumFinEquiv.symm i)

abbrev dualNumberUnit (u : Rˣ) : (DualNumber R)ˣ := Units.map (algebraMap R (DualNumber R)).toMonoidHom u

theorem dualNumberUnit_zpow (u : Rˣ) (m : ℤ) :
    (((dualNumberUnit u) ^ m : (DualNumber R)ˣ) : DualNumber R) = TrivSqZeroExt.inl ((u ^ m : Rˣ) : R) := by
  rw [← map_zpow]
  rfl

theorem dualSeriesFst_inl_smul (c : R) (f : (DualNumber R)⟦X⟧) :
    dualSeriesFst R ((TrivSqZeroExt.inl c : DualNumber R) • f) = c • dualSeriesFst R f := by
  ext k
  simp [coeff_dualSeriesFst]

theorem dualSeriesSnd_inl_smul (c : R) (f : (DualNumber R)⟦X⟧) :
    dualSeriesSnd R ((TrivSqZeroExt.inl c : DualNumber R) • f) = c • dualSeriesSnd R f := by
  ext k
  simp [coeff_dualSeriesSnd]

theorem phi_st (Y : Matrix (Fin n) (Fin n) (DualNumber R)⟦X⟧) (u : Rˣ) (v : Fin n → (DualNumber R)⟦X⟧) :
    Phi (dualSeriesBlockMatrix Y) u (stackV v) = stackV (Phi Y (dualNumberUnit u) v) := by
  have h1 : (fun l => rescale (u : R) (stackV v l)) =
      stackV (fun l => rescale (TrivSqZeroExt.inl (u : R) : DualNumber R) (v l)) := by
    funext i
    rcases h : finSumFinEquiv.symm i with l | l <;> simp [stackV, h, dualSeriesFst_rescale, dualSeriesSnd_rescale]
  unfold Phi
  rw [h1, dualSeriesBlockMatrix_eq]
  unfold stackV
  rw [blk_mulVec]
  funext i
  rcases h : finSumFinEquiv.symm i with l | l <;>
    simp [mulVec, dotProduct, map_sum, dualSeriesSnd_mul, Finset.sum_add_distrib,
      TrivSqZeroExt.algebraMap_eq_inl]
end

theorem phi_smul (W : Matrix (Fin n) (Fin n) S⟦X⟧) (u : Sˣ) (c : S) (v : Fin n → S⟦X⟧) :
    Phi W u (c • v) = c • Phi W u v := by
  have h : (fun l => rescale (u : S) ((c • v) l)) = c • fun l => rescale (u : S) (v l) := by
    funext l
    ext k
    simp [coeff_rescale]
    ring
  unfold Phi
  rw [h, mulVec_smul]

theorem iteratedOperatorProduct_smul (W : Matrix (Fin n) (Fin n) S⟦X⟧) (u : Sˣ) (a : ℤ) (c : S) :
    ∀ (N : ℕ) (v : Fin n → S⟦X⟧), opQ W u a N (c • v) = c • opQ W u a N v
  | 0, _ => rfl
  | N + 1, v => by
    simp only [opQ]
    rw [iteratedOperatorProduct_smul W u a c N v, phi_smul, smul_sub, smul_comm c]

section
variable {R : Type} [CommRing R]

theorem st_sub_smul (x y : Fin n → (DualNumber R)⟦X⟧) (c : R) :
    stackV (x - (TrivSqZeroExt.inl c : DualNumber R) • y) = stackV x - c • stackV y := by
  funext i
  rcases h : finSumFinEquiv.symm i with l | l <;> simp [stackV, h, dualSeriesFst_inl_smul, dualSeriesSnd_inl_smul]

theorem iteratedOperatorProduct_stackVector (Y : Matrix (Fin n) (Fin n) (DualNumber R)⟦X⟧) (u : Rˣ) (a : ℤ) :
    ∀ (N : ℕ) (v : Fin n → (DualNumber R)⟦X⟧), opQ (dualSeriesBlockMatrix Y) u a N (stackV v) = stackV (opQ Y (dualNumberUnit u) a N v)
  | 0, _ => rfl
  | N + 1, v => by
    simp only [opQ]
    rw [iteratedOperatorProduct_stackVector Y u a N v, phi_st, dualNumberUnit_zpow, st_sub_smul]
end

end
end BlockMatrixOperators
end PhiModuleTheory.T
end
section

open scoped Matrix
open PadicHodge Matrix PowerSeries

namespace PhiModuleTheory.T
namespace DualNumberSeriesComponents
open BlockMatrixOperators
noncomputable section
variable {R : Type} [CommRing R] {n : ℕ}

theorem dualSeriesFst_eps_smul (f : (DualNumber R)⟦X⟧) : dualSeriesFst R ((DualNumber.eps : DualNumber R) • f) = 0 := by
  ext k
  simp [coeff_dualSeriesFst]

theorem dualSeriesSnd_eps_smul (f : (DualNumber R)⟦X⟧) : dualSeriesSnd R ((DualNumber.eps : DualNumber R) • f) = dualSeriesFst R f := by
  ext k
  simp [coeff_dualSeriesFst, coeff_dualSeriesSnd]

theorem st_inl (w : Fin n → (DualNumber R)⟦X⟧) (m : Fin n) :
    stackV w (finSumFinEquiv (Sum.inl m)) = dualSeriesSnd R (w m) := by
  unfold stackV; rw [Equiv.symm_apply_apply]; rfl

theorem st_inr (w : Fin n → (DualNumber R)⟦X⟧) (m : Fin n) :
    stackV w (finSumFinEquiv (Sum.inr m)) = dualSeriesFst R (w m) := by
  unfold stackV; rw [Equiv.symm_apply_apply]; rfl

theorem single_e (x y : Fin n ⊕ Fin n) (f : R⟦X⟧) :
    (Pi.single (finSumFinEquiv x) f : Fin (n + n) → R⟦X⟧) (finSumFinEquiv y) = if y = x then f else 0 := by
  by_cases h : y = x
  · subst h; simp
  · rw [Pi.single_eq_of_ne (fun e => h (finSumFinEquiv.injective e)), if_neg h]

theorem single_inr (l : Fin n) (b : (DualNumber R)⟦X⟧) (hb : dualSeriesSnd R b = 0) :
    Pi.single (finSumFinEquiv (Sum.inr l)) (dualSeriesFst R b) = stackV (Pi.single l b) := by
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  rcases j with m | m
  · rw [single_e, st_inl]
    by_cases h : m = l
    · subst h; simp [hb]
    · simp [h]
  · rw [single_e, st_inr]
    by_cases h : m = l
    · subst h; simp
    · simp [h]

theorem single_inl (l : Fin n) (b : (DualNumber R)⟦X⟧) :
    Pi.single (finSumFinEquiv (Sum.inl l)) (dualSeriesFst R b) =
      stackV ((DualNumber.eps : DualNumber R) • Pi.single l b) := by
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  rcases j with m | m
  · rw [single_e, st_inl]
    by_cases h : m = l
    · subst h; simp [dualSeriesSnd_eps_smul]
    · simp [h]
  · rw [single_e, st_inr]
    by_cases h : m = l
    · subst h; simp [dualSeriesFst_eps_smul]
    · simp [h]

theorem coeff_st (w : Fin n → (DualNumber R)⟦X⟧) (c : ℕ) (h : ∀ m, coeff c (w m) = 0) (i : Fin (n + n)) :
    coeff c (stackV w i) = 0 := by
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  rcases j with m | m
  · rw [st_inl, coeff_dualSeriesSnd, h m]; rfl
  · rw [st_inr, coeff_dualSeriesFst, h m]; rfl

theorem dualSeriesFst_X_pow (c : ℕ) : dualSeriesFst R (X ^ c) = X ^ c := by
  simp [dualSeriesFst]

theorem dualSeriesSnd_X_pow (c : ℕ) : dualSeriesSnd R (X ^ c) = 0 := by
  ext k
  rw [coeff_dualSeriesSnd, coeff_X_pow]
  split_ifs <;> simp

theorem keyVan (Y : Matrix (Fin n) (Fin n) (DualNumber R)⟦X⟧) (u : Rˣ) (a : ℤ) (N c : ℕ)
    (b : (DualNumber R)⟦X⟧) (hb : dualSeriesSnd R b = 0) (j : Fin n ⊕ Fin n)
    (h : ∀ m, coeff c (opQ Y (dualNumberUnit u) a N (Pi.single (Sum.elim id id j) b) m) = 0) (i : Fin (n + n)) :
    coeff c (opQ (dualSeriesBlockMatrix Y) u a N (Pi.single (finSumFinEquiv j) (dualSeriesFst R b)) i) = 0 := by
  rcases j with l | l
  · rw [single_inl, iteratedOperatorProduct_stackVector, iteratedOperatorProduct_smul]
    refine coeff_st _ c (fun m => ?_) i
    have hm := h m
    simp only [Sum.elim_inl, id] at hm
    rw [Pi.smul_apply, coeff_smul, hm, smul_zero]
  · rw [single_inr l b hb, iteratedOperatorProduct_stackVector]
    refine coeff_st _ c (fun m => ?_) i
    have hm := h m
    simp only [Sum.elim_inr, id] at hm
    exact hm

end
end DualNumberSeriesComponents

open BlockMatrixOperators DualNumberSeriesComponents in
theorem dualNumberBlockProperties₂ (p : ℕ) [Fact p.Prime] : DualNumberBlockProperties where
  mulD _ _ _ Y Z := dualNumberBlockMatrix_mul Y Z
  oneD _ _ _ := dualNumberBlockMatrix_one
  mulP _ _ _ Y Z := dualSeriesBlockMatrix_mul Y Z
  oneP _ _ _ := dualSeriesBlockMatrix_one
  res _ _ _ Y u := dualSeriesBlockMatrix_map_rescale Y u
  eqn R _ n Y u a k h z := by
    rcases z with ⟨j, i⟩ | ⟨j, i, c1, c2⟩
    · show coeff 0 (opQ (dualSeriesBlockMatrix Y) u a k (Pi.single j 1) i) = 0
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
      rw [← map_one (dualSeriesFst R)]
      exact keyVan Y u a k 0 1 dualSeriesSnd_one j (fun m => h (.inl (Sum.elim id id j, m))) i
    · show coeff (c1 : ℕ) (opQ (dualSeriesBlockMatrix Y) u (a - k) (2 * k) (Pi.single j (X ^ (c2 : ℕ))) i) = 0
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
      rw [← dualSeriesFst_X_pow]
      exact keyVan Y u (a - k) (2 * k) c1 (X ^ (c2 : ℕ)) (dualSeriesSnd_X_pow _) j
        (fun m => h (.inr (Sum.elim id id j, m, c1, c2))) i

end PhiModuleTheory.T
end
section

open scoped Matrix Classical

namespace PhiModuleTheory.X
open PadicHodge NormedDualRepresentation
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def permutingGaloisAction (E : PadicCoeffField p) (g : Γ p) : DDr E →+* DDr E :=
  (RingHom.pi fun σ : Sg E => (σDp g).comp
    (Pi.evalRingHom (fun _ : Sg E => BdRPlus p) (((g⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp σ)) :
      (Sg E → BdRPlus p) →+* (Sg E → BdRPlus p))
def deRhamTensorPeriodT (E : PadicCoeffField p) : DDr E := fun _ : Sg E => W.tD p

structure GeneralPeriodData (E : PadicCoeffField p) (B : Type) [CommRing B] [Algebra E B] where
  s : Γ p → B →ₐ[E] B
  φ : B →ₐ[E] B
  ι : B →ₐ[E] DDr E
  t : B
structure GeneralPeriodData.Ok {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] (R : GeneralPeriodData E B) : Prop where
  fd : FiniteDimensional ℚ_[p] E
  s_one : ∀ x, R.s 1 x = x
  s_mul : ∀ g h x, R.s (g * h) x = R.s g (R.s h x)
  φ_s : ∀ g x, R.φ (R.s g x) = R.s g (R.φ x)
  inj : Function.Injective R.ι
  ι_s : ∀ g x, R.ι (R.s g x) = permutingGaloisAction E g (R.ι x)
  t_s : ∀ g, R.s g R.t = cyclotomicCharacterCoeffField E g • R.t
  t_φ : R.φ R.t = (p : B) * R.t
  t_ι : R.ι R.t = deRhamTensorPeriodT E
  surj : ∀ (h : ℕ) (b : DDr E), ∃ x, R.φ x = (p : B) ^ h * x ∧ deRhamTensorPeriodT E ^ h ∣ R.ι x - b
  ker : ∀ (h : ℕ) x, R.φ x = (p : B) ^ h * x → deRhamTensorPeriodT E ^ h ∣ R.ι x → ∃ a : E, x = a • R.t ^ h

section
variable {E : PadicCoeffField p} {B : Type} [CommRing B] [Algebra E B] {J : Type} [Fintype J]
def GeneralPeriodData.ac (R : GeneralPeriodData E B) (U : Γ p → Matrix J J E) (g : Γ p) (x : J → B) : J → B :=
  (U g).map (algebraMap E B) *ᵥ fun i => R.s g (x i)
def firstOrderDeRhamAction (U : Γ p → Matrix J J E) (g : Γ p) (x : J → DDr E) : J → DDr E :=
  (U g).map (algebraMap E (DDr E)) *ᵥ fun i => permutingGaloisAction E g (x i)
end
section
variable {E : PadicCoeffField p} {ι : Type} [Fintype ι] [DecidableEq ι]
def dExt {s : ℕ} (V : Γ p → Matrix ι ι E) (y : Fin s → Γ p → ι → E) : Γ p → Matrix (ι ⊕ Fin s) (ι ⊕ Fin s) E :=
  twistAux₂ (cyclotomicCharacterCoeffField E) (dualMatrixRep₃ (extensionRep V y))
def HasDeRhamEigenbasis (V : Γ p → Matrix ι ι E) (σ : Sg E) (w : ι → ℤ) : Prop :=
  ∃ (U : Subgroup (Γ p)) (M : GL ι (BdRPlus p)), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U,
    (V g).map (fun a => G.fD p (σ a)) * M.val.map (σDp g) *
      Matrix.diagonal (fun l => G.fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) = M.val
def CocycleDiesInBdRPlus (H : Subgroup (Γ p)) (V : Γ p → Matrix ι ι E) (σ : Sg E) (z : Γ p → ι → E) : Prop :=
  ∃ (U : Subgroup (Γ p)) (Z : ι → BdRPlus p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ H, g ∈ U →
    (fun i => G.fD p (σ (z g i))) = (V g).map (fun a => G.fD p (σ a)) *ᵥ (fun i => σDp g (Z i)) - Z
def Fam {s : ℕ} (H : Subgroup (Γ p)) (V : Γ p → Matrix ι ι E) (y : Fin s → Γ p → ι → E) (h N : ℕ) : Prop :=
  ∃ x : Fin N → ι ⊕ Fin s → DDr E, (∀ k, ∀ g ∈ H, firstOrderDeRhamAction (dExt V y) g (x k) = cyclotomicCharacterCoeffField E g ^ h • x k) ∧
    ∀ a : Fin N → ℚ_[p], (∀ i, deRhamTensorPeriodT E ^ h ∣ ∑ k, algebraMap ℚ_[p] E (a k) • x k (.inl i)) → a = 0
def NoPer {B : Type} [CommRing B] [Algebra E B] (R : GeneralPeriodData E B) (H : Subgroup (Γ p)) (V : Γ p → Matrix ι ι E) : Prop :=
  ∀ (h : ℕ) (x : ι → B), (∀ i, R.φ (x i) = (p : B) ^ h * x i) →
    (∀ g ∈ H, R.ac (twistAux₂ (cyclotomicCharacterCoeffField E) (dualMatrixRep₃ V)) g x = cyclotomicCharacterCoeffField E g ^ h • x) → x = 0
end

variable (p)
def GEx : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E], ∃ (_ : Algebra E (BmaxPlusWithCoefficients p (OE E)))
  (R : GeneralPeriodData E (BmaxPlusWithCoefficients p (OE E))), R.Ok ∧ (∀ a : OE E, algebraMap E _ (⟨a, a.2.1⟩ : E) = BreuilKisin.aB (p := p) (OE E) a) ∧
    (∀ g x, R.s g x = BreuilKisin.gB (OE E) g x) ∧ (∀ x, R.φ x = BreuilKisin.fB (OE E) x) ∧
    ∀ g, algebraMap E _ (cyclotomicCharacterCoeffField E g) = W.zB p (OE E) (chi g)
def GeneralExponentialMap : Prop := ∀ (E : PadicCoeffField p) (B : Type) [CommRing B] [Algebra E B] (R : GeneralPeriodData E B), R.Ok →
  ∀ (J : Type) [Fintype J] [DecidableEq J] (H : Subgroup (Γ p)) (U : Γ p → Matrix J J E) (h : ℕ) (x : J → DDr E),
  IsContinuousRepOn H U → (∀ g ∈ H, firstOrderDeRhamAction U g x = cyclotomicCharacterCoeffField E g ^ h • x) → ∃ (u : J → B) (y : Γ p → J → E),
    (∀ i, R.φ (u i) = (p : B) ^ h * u i) ∧ (∀ i, deRhamTensorPeriodT E ^ h ∣ R.ι (u i) - x i) ∧ IsContinuousCocycleOn H U y ∧
    ∀ g ∈ H, ∀ i, R.ac U g u i - cyclotomicCharacterCoeffField E g ^ h • u i = (cyclotomicCharacterCoeffField E g ^ h * y g i) • R.t ^ h
def KummerCocycleLowerBound : Prop := ∀ (E : PadicCoeffField p) (H : Subgroup (Γ p)), IsOpen (H : Set (Γ p)) →
  (∀ g ∈ H, ‖(cyclotomicCharacterCoeffField E g - 1 : E).1‖ ≤ ‖(p : Qp p)‖) → ∃ z : Fin (H.index + 2) → Γ p → Unit → E,
    LinearIndependent E z ∧ ∀ k, IsContinuousCocycleOn H (twistAux₂ (cyclotomicCharacterCoeffField E) fun _ => 1) (z k)
def GeneralCocycleCount : Prop := ∀ (E : PadicCoeffField p) (B : Type) [CommRing B] [Algebra E B] (R : GeneralPeriodData E B), R.Ok →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p)) (V : Γ p → Matrix ι ι E) (s h N : ℕ)
  (y : Fin s → Γ p → ι → E), IsContinuousRepOn H V → IsCongruentOneModP H V → (∀ g ∈ H, ‖(cyclotomicCharacterCoeffField E g - 1 : E).1‖ ≤ ‖(p : Qp p)‖) →
  (∀ l, IsContinuousCocycleOn H V (y l)) → (∀ l, ∀ g ∈ H, ∀ i, ‖(y l g i : Qp p)‖ ≤ ‖(p : Qp p)‖) →
  (∀ (c : Fin s → E) (v : ι → E), (∀ g ∈ H, ∑ l, c l • y l g = V g *ᵥ v - v) → c = 0) →
  NoPer R H V → Fam H V y h N →
  Module.finrank ℚ_[p] E * s + N ≤ Module.finrank ℚ_[p] E * (Fintype.card ι * H.index + Module.finrank E (rInv H V))
def GeneralPeriodExistence : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (ι : Type) [Fintype ι] [DecidableEq ι]
  (H : Subgroup (Γ p)) (V : Γ p → Matrix ι ι E) (s : ℕ) (y : Fin s → Γ p → ι → E) (w : Sg E → ι → ℤ),
  IsContinuousRepOn H V → (∀ l, IsContinuousCocycleOn H V (y l)) → (∀ σ, HasDeRhamEigenbasis V σ (w σ)) → (∀ l σ, CocycleDiesInBdRPlus H V σ (y l)) →
  ∃ h, Fam H V y h (H.index * Nat.card {z : Sg E × ι // 0 ≤ w z.1 z.2})
def GeneralCocycleBound₂ : Prop := ∀ (E : PadicCoeffField p) (B : Type) [CommRing B] [Algebra E B] (R : GeneralPeriodData E B), R.Ok →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Subgroup (Γ p)) (V : Γ p → Matrix ι ι E) (w : Sg E → ι → ℤ) (c : ℕ)
  (κ : Type) [Fintype κ] (y : κ → Γ p → ι → E), IsContinuousRepOn H V → IsCongruentOneModP H V →
  (∀ g ∈ H, ‖(cyclotomicCharacterCoeffField E g - 1 : E).1‖ ≤ ‖(p : Qp p)‖) → NoPer R H V → (∀ σ, HasDeRhamEigenbasis V σ (w σ)) →
  (∀ σ, c ≤ Nat.card {i // 0 ≤ w σ i}) → (∀ l, IsContinuousCocycleOn H V (y l)) → (∀ l σ, CocycleDiesInBdRPlus H V σ (y l)) →
  LinearIndependent E y → Fintype.card κ + H.index * c ≤ Fintype.card ι * (H.index + 1)

end
end PhiModuleTheory.X
end
section

open scoped Matrix Kronecker Classical

namespace PhiModuleTheory.X.AdjointMatrixRepresentation
open PadicHodge
section
variable {R S : Type} [CommRing R] [CommRing S] {m : ℕ}
def adM (A : GL (Fin m) R) : Matrix (Fin m × Fin m) (Fin m × Fin m) R := A.val ⊗ₖ (A⁻¹.val)ᵀ
theorem adjointMatrix_one : adM (1 : GL (Fin m) R) = 1 := by simp [adM]
theorem adjointMatrix_mul₂ (A B : GL (Fin m) R) : adM (A * B) = adM A * adM B := by
  rw [adM, adM, adM, ← Matrix.mul_kronecker_mul, mul_inv_rev, Units.val_mul, Units.val_mul, Matrix.transpose_mul]
theorem adjointMatrix_map (f : R →+* S) (A : GL (Fin m) R) :
    adM (Matrix.GeneralLinearGroup.map f A) = (adM A).map f := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [adM, ← map_inv]
  exact (map_mul f _ _).symm
def matrixToVec (X : Matrix (Fin m) (Fin m) R) : Fin m × Fin m → R := fun z => X z.1 z.2
theorem adjointMatrix_mulVec_matrixToVec (A : GL (Fin m) R) (X) : adM A *ᵥ matrixToVec X = matrixToVec (A.val * X * A⁻¹.val) := by
  ext ⟨a, b⟩
  simp only [adM, matrixToVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem dvd_inv_sub_one_entry {π : R} {A : GL (Fin m) R} (h : ∀ i j, π ∣ (A.val - 1) i j) (i j) : π ∣ (A⁻¹.val - 1) i j := by
  rw [show A⁻¹.val - 1 = -(A⁻¹.val * (A.val - 1)) by rw [mul_sub, Units.inv_mul]; noncomm_ring,
    Matrix.neg_apply, Matrix.mul_apply]
  exact (Finset.dvd_sum fun l _ => (h l j).mul_left _).neg_right
theorem dvd_adjointMatrix_sub_one_entry {π : R} {A : GL (Fin m) R} (h : ∀ i j, π ∣ (A.val - 1) i j) (i j) : π ∣ (adM A - 1) i j := by
  have : (adM A - 1) i j = A.val i.1 j.1 * (A⁻¹.val - 1) j.2 i.2 +
      (A.val - 1) i.1 j.1 * (1 : Matrix _ _ R) j.2 i.2 := by
    rw [← Matrix.one_kronecker_one (m := Fin m) (n := Fin m)]
    simp only [adM, Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply,
      eq_comm (a := j.2)]
    ring
  rw [this]
  exact dvd_add ((dvd_inv_sub_one_entry h _ _).mul_left _) ((h _ _).mul_right _)
def dgU (d : Fin m → Rˣ) : GL (Fin m) R :=
  ⟨Matrix.diagonal fun l => (d l : R), Matrix.diagonal fun l => ((d l)⁻¹ : Rˣ), by simp, by simp⟩
theorem adjointMatrix_diagonal (d : Fin m → Rˣ) : adM (dgU d) = Matrix.diagonal fun z => ((d z.1 * (d z.2)⁻¹ : Rˣ) : R) := by
  rw [adM, show (dgU d)⁻¹.val = Matrix.diagonal fun l => (((d l)⁻¹ : Rˣ) : R) from rfl, Matrix.diagonal_transpose]
  exact Matrix.diagonal_kronecker_diagonal _ _
def adU (A : GL (Fin m) R) : GL (Fin m × Fin m) R :=
  ⟨adM A, adM A⁻¹, by rw [← adjointMatrix_mul₂, mul_inv_cancel, adjointMatrix_one], by rw [← adjointMatrix_mul₂, inv_mul_cancel, adjointMatrix_one]⟩
end

theorem count {m : ℕ} {w : Fin m → ℤ} (h : StrictMono w) :
    Nat.card {z : Fin m × Fin m // 0 ≤ w z.1 - w z.2} + m * (m - 1) / 2 = m ^ 2 := by
  have := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin m)))
  rw [Finset.card_univ, Fintype.card_fin, Nat.choose_two_right, Finset.univ_product_univ] at this
  rw [← this, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.filter_congr (q := fun z : Fin m × Fin m => ¬ z.1 < z.2) fun z _ => by
      rw [sub_nonneg, h.le_iff_le, not_lt], add_comm, Finset.card_filter_add_card_filter_not]
  simp [sq]

variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}
noncomputable def vE (E : PadicCoeffField p) : OE E →+* E := (OE E).val.toRingHom.codRestrict E fun a => a.2.1
theorem vE_injective : Function.Injective (vE E) := fun _ _ c => Subtype.ext (congrArg (fun x : E => x.1) c)
theorem norm_vE_le_of_pow_dvd {k : ℕ} {a : OE E} (h : (p : OE E) ^ k ∣ a) : ‖(vE E a : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ k := by
  obtain ⟨b, rfl⟩ := h
  change ‖(((p : OE E) ^ k * b : OE E) : Qp p)‖ ≤ _
  push_cast
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) b.2.2
theorem tendstoZeroAtOne_of_pow_dvd {ι : Type} {H : Subgroup (Γ p)} {f : Γ p → ι → E}
    (h : ∀ k, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H → ∀ i, ∃ a,
      (p : OE E) ^ k ∣ a ∧ f g i = vE E a) : TendsToZeroAtOneOn H f := fun ε hε => by
  have l : ‖(p : Qp p)‖ < 1 := by
    have := norm_p_lt (p := p)
    rwa [← PadicComplex.coe_natCast, PadicComplex.norm_extends] at this
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε l
  obtain ⟨U, u1, u2⟩ := h k
  refine ⟨U, u1, fun g a b i => ?_⟩
  obtain ⟨x, x1, x2⟩ := u2 g b a i
  exact x2 ▸ (norm_vE_le_of_pow_dvd x1).trans hk.le
theorem ex_delta (σ : Sg E) : ∃ δ : Γ p, ∀ a : E, σ a = δ⁻¹ (a : Qp p) :=
  ⟨(AlgEquiv.ofBijective (σ.liftNormal (Qp p)) (AlgHom.normal_bijective ℚ_[p] _ _ _))⁻¹, fun a => by
    rw [inv_inv]; exact (σ.liftNormal_commutes (Qp p) a).symm⟩
theorem cyclotomicCharacter_eq_algebraMap (g : Γ p) : cyclotomicCharacterCoeffField E g = vE E (algebraMap ℤ_[p] (OE E) (chi g)) := rfl

end PhiModuleTheory.X.AdjointMatrixRepresentation
end
section

open scoped Matrix Kronecker Classical

namespace PhiModuleTheory.X
open PadicHodge AdjointMatrixRepresentation NormedDualRepresentation Matrix.GeneralLinearGroup
namespace AdjointCoordinates
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {m : ℕ} {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin m) (OE E)}
def adE (ρ : Γ p → GL (Fin m) (OE E)) (g : Γ p) : Matrix (Fin m × Fin m) (Fin m × Fin m) E := (adM (ρ g)).map (vE E)
def coO (ρ : Γ p → GL (Fin m) (OE E)) (c : Γ p → Matrix (Fin m) (Fin m) (OE E)) (g : Γ p) : Fin m × Fin m → OE E :=
  matrixToVec (c g * (ρ g)⁻¹.val)
def coE (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin m) (OE E)) (c : Γ p → Matrix (Fin m) (Fin m) (OE E)) (g : Γ p) :
    Fin m × Fin m → E := if g ∈ H then fun i => vE E (coO ρ c g i) else 0
theorem m_one : (1 : Matrix (Fin m × Fin m) (Fin m × Fin m) (OE E)).map (vE E) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)
theorem vs (g i j) : (adE ρ g - 1) i j = vE E ((adM (ρ g) - 1) i j) := by
  rw [← m_one, adE, ← Matrix.map_sub _ (map_sub _)]; rfl
theorem rmul (hρ : PeriodModule.Rp H fun h => (ρ h).val) : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b :=
  fun a ha b hb => Units.ext (hρ.mul a ha b hb)
theorem rinv (hρ : PeriodModule.Rp H fun h => (ρ h).val) : ∀ g ∈ H, ρ g⁻¹ = (ρ g)⁻¹ := fun g hg =>
  eq_inv_of_mul_eq_one_left (by rw [← rmul hρ _ (inv_mem hg) _ hg, inv_mul_cancel]; exact Units.ext hρ.one)
theorem rp (hρ : PeriodModule.Rp H fun h => (ρ h).val) : IsContinuousRepOn H (adE ρ) :=
  ⟨hρ.op, by rw [adE, show ρ 1 = 1 from Units.ext hρ.one, adjointMatrix_one, m_one],
    fun a ha b hb => by rw [adE, adE, adE, rmul hρ a ha b hb, adjointMatrix_mul₂, Matrix.map_mul],
    tendstoZeroAtOne_of_pow_dvd fun k => (hρ.cts k).imp fun U h => ⟨h.1, fun g a b i => ⟨_, dvd_adjointMatrix_sub_one_entry (h.2 g a b) i.1 i.2, vs g _ _⟩⟩⟩
theorem sm (h1 : ∀ h ∈ H, ∀ a b, (p : OE E) ∣ ((ρ h).val - 1) a b) : IsCongruentOneModP H (adE ρ) := fun g hg i j => by
  rw [vs]; exact (norm_vE_le_of_pow_dvd (k := 1) (by rw [pow_one]; exact dvd_adjointMatrix_sub_one_entry (h1 g hg) i j)).trans_eq (pow_one _)
theorem norm_chiE_sub_one_le {g : Γ p} (h : (p : ℤ_[p]) ∣ chi g - 1) : ‖(cyclotomicCharacterCoeffField E g - 1 : E).1‖ ≤ ‖(p : Qp p)‖ := by
  have := norm_vE_le_of_pow_dvd (E := E) (k := 1) (a := algebraMap ℤ_[p] (OE E) (chi g - 1))
    (by simpa using map_dvd (algebraMap ℤ_[p] (OE E)) h)
  rwa [map_sub, map_one, map_sub, map_one, pow_one] at this
theorem nop [FiniteDimensional ℚ_[p] E] [Algebra E (BmaxPlusWithCoefficients p (OE E))] (R : GeneralPeriodData E (BmaxPlusWithCoefficients p (OE E)))
    (ra : ∀ a : OE E, algebraMap E _ (⟨a, a.2.1⟩ : E) = BreuilKisin.aB (p := p) (OE E) a)
    (rs : ∀ g x, R.s g x = BreuilKisin.gB (OE E) g x) (rφ : ∀ x, R.φ x = BreuilKisin.fB (OE E) x)
    (rχ : ∀ g, algebraMap E _ (cyclotomicCharacterCoeffField E g) = W.zB p (OE E) (chi g)) (hρ : PeriodModule.Rp H fun h => (ρ h).val)
    (hP : ∀ g : ℕ, ¬ PeriodModule.HasPer H (PeriodModule.cyclotomicTwist₂ 1 (PeriodModule.adR ρ)) (AlgHom.id _ _) g 0) : NoPer R H (adE ρ) :=
    fun h x x1 x2 => by
      by_contra hn
      refine hP h ⟨fun z => x z.swap, ⟨fun i => (rφ _).symm.trans (x1 _), fun g hg => funext fun z => ?_,
        fun _ _ => by simp⟩, fun e => hn (funext fun z => congrFun e z.swap)⟩
      have := congrFun (x2 g hg) z.swap
      rw [Pi.smul_apply, Algebra.smul_def, map_pow, rχ] at this
      refine Eq.trans ?_ this
      simp only [GeneralPeriodData.ac, Matrix.mulVec, dotProduct]
      refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun u => ?_
      rw [rs]
      refine congrArg (· * _) ((ra _).symm.trans (congrArg (algebraMap E _) ?_))
      change vE E (algebraMap ℤ_[p] (OE E) ((PeriodModule.chU g ^ (1 : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) *
          ((ρ g).val z.1 u.1 * (ρ g)⁻¹.val u.2 z.2)) =
        cyclotomicCharacterCoeffField E g * vE E ((ρ g⁻¹).val u.2 z.2 * (ρ g⁻¹)⁻¹.val z.1 u.1)
      rw [rinv hρ g hg, inv_inv, zpow_one, map_mul, mul_comm ((ρ g).val _ _)]
      rfl
theorem eig {σ : Sg E} {δ : Γ p} (hδ : ∀ a : E, σ a = δ⁻¹ (a : Qp p)) {w : Fin m → ℤ} (hw : PhiModuleTheory.T.DBs (toL ρ) δ w) :
    HasDeRhamEigenbasis (adE ρ) σ fun z => w z.1 - w z.2 := by
      obtain ⟨U, M, u1, u2⟩ := hw
      refine ⟨U, adU M, u1, fun g hg => ?_⟩
      let f : OE E →+* BdRPlus p := (G.fD p).comp (σ.toRingHom.comp (vE E))
      have e : map f (ρ g) * map (σDp g) M * AdjointMatrixRepresentation.dgU (fun l => Units.map (G.fD p).toMonoidHom (epsL g ^ w l)) = M := by
        refine Units.ext (Eq.trans ?_ (u2 g hg))
        rw [Units.val_mul, Units.val_mul]
        congr 2
        ext a b : 1
        exact congrArg (G.fD p) (hδ _)
      have := congrArg adM e
      rw [adjointMatrix_mul₂, adjointMatrix_mul₂, adjointMatrix_map, adjointMatrix_map, adjointMatrix_diagonal] at this
      refine Eq.trans ?_ this
      congr 2
      ext z
      rw [zpow_sub, ← map_inv, ← map_mul]
      rfl
variable {c : Γ p → Matrix (Fin m) (Fin m) (OE E)}
theorem isContinuousCocycleOn_of_fromBlocks (hρ : PeriodModule.Rp H fun h => (ρ h).val) (hc : ∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a * (ρ b).val + (ρ a).val * c b)
    (hR : PeriodModule.Rp H fun h => Matrix.fromBlocks (ρ h).val (c h) 0 (ρ h).val) : IsContinuousCocycleOn H (adE ρ) (coE H ρ c) :=
    ⟨fun g hg => if_neg hg, fun a ha b hb => by
        simp only [coE, if_pos ha, if_pos hb, if_pos (mul_mem ha hb)]
        have : coO ρ c (a * b) = coO ρ c a + adM (ρ a) *ᵥ coO ρ c b := by
          simp only [coO, adjointMatrix_mulVec_matrixToVec, hc a ha b hb, rmul hρ a ha b hb, mul_inv_rev, Units.val_mul, add_mul]
          rw [← mul_assoc, mul_assoc (c a), Units.mul_inv, mul_one, ← mul_assoc, ← mul_assoc]
          rfl
        funext i
        rw [this, Pi.add_apply, map_add, RingHom.map_mulVec]
        rfl,
      tendstoZeroAtOne_of_pow_dvd fun k => (hR.cts k).imp fun U h => ⟨h.1, fun g a b i => ⟨coO ρ c g i,
        show _ ∣ ∑ l, c g i.1 l * (ρ g)⁻¹.val l i.2 from Finset.dvd_sum fun l _ => Dvd.dvd.mul_right (by simpa using h.2 g a b (.inl i.1) (.inr l)) _,
        congrFun (if_pos b) i⟩⟩⟩
theorem cocycle_dies_of_deRham {σ : Sg E} {δ : Γ p} (hδ : ∀ a : E, σ a = δ⁻¹ (a : Qp p)) (hD : PeriodModule.DRc H ρ δ c) :
    CocycleDiesInBdRPlus H (adE ρ) σ (coE H ρ c) := by
      obtain ⟨U, Z, u1, u2⟩ := hD
      refine ⟨U, matrixToVec (-Z), u1, fun g a b => ?_⟩
      let f : OE E →+* BdRPlus p := (G.fD p).comp (σ.toRingHom.comp (vE E))
      have ef : (fun a : OE E => G.fD p (δ⁻¹ (a : Qp p))) = f := funext fun a => congrArg (G.fD p) (hδ (vE E a)).symm
      have e := u2 g a b
      rw [ef] at e
      have e2 : (c g * (ρ g)⁻¹.val).map f =
          (map f (ρ g)).val * (-Z).map (σDp g) * (map f (ρ g))⁻¹.val - -Z := by
        rw [Matrix.map_mul, e, show (ρ g)⁻¹.val.map f = (map f (ρ g))⁻¹.val by rw [← map_inv]; rfl, sub_mul,
          show (ρ g).val.map f = (map f (ρ g)).val from rfl, mul_assoc Z, Units.mul_inv, mul_one,
          Matrix.map_neg _ (map_neg _)]
        noncomm_ring
      have e3 := adjointMatrix_mulVec_matrixToVec (map f (ρ g)) ((-Z).map (σDp g))
      rw [adjointMatrix_map] at e3
      simp only [coE, if_pos a]
      exact (congrArg matrixToVec e2).trans (congrArg (· - matrixToVec (-Z)) e3.symm)
theorem lin {κ : Type} [Fintype κ] {c : κ → Γ p → Matrix (Fin m) (Fin m) (OE E)}
    (li : LinearIndependent (OE E) fun j (h : H) => c j h) : LinearIndependent E fun j => coE H ρ (c j) := by
      refine Fintype.linearIndependent_iff.2 fun a ha => ?_
      obtain ⟨k, b, hk⟩ : ∃ (k : ℕ) (b : κ → OE E), ∀ j, vE E (b j) = (p : E) ^ k * a j := by
        have l : ‖(p : Qp p)‖ < 1 := by
          have := norm_p_lt (p := p)
          rwa [← PadicComplex.coe_natCast, PadicComplex.norm_extends] at this
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (x := (∑ j, ‖(a j : Qp p)‖ + 1)⁻¹) (by positivity) l
        refine ⟨k, fun j => ⟨((p : E) ^ k * a j : E), ((p : E) ^ k * a j).2, ?_⟩, fun j => rfl⟩
        have s := Finset.single_le_sum (f := fun j => ‖(a j : Qp p)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
        push_cast
        rw [norm_mul, norm_pow]
        exact (mul_le_mul hk.le (s.trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _) (by positivity)).trans
          (inv_mul_cancel₀ (by positivity)).le
      have := Fintype.linearIndependent_iff.1 li b (funext fun g => by
        have z : (∑ j, b j • c j g) * (ρ g)⁻¹.val = 0 := by
          ext i l : 1
          refine vE_injective ?_
          have := congrArg ((p : E) ^ k * ·) (congrFun (congrFun ha g) (i, l))
          simp only [Finset.sum_apply, Pi.smul_apply, coE, if_pos g.2, smul_eq_mul, Finset.mul_sum, ← mul_assoc,
            ← hk, Pi.zero_apply, mul_zero, ← map_mul, ← map_sum] at this
          rw [Matrix.zero_apply, map_zero, ← this, Finset.sum_mul, Matrix.sum_apply]
          simp only [Matrix.smul_mul]
          rfl
        simpa using (Units.mul_left_eq_zero (ρ g)⁻¹).1 z)
      intro j
      have e := hk j
      rw [this j, map_zero] at e
      exact (mul_eq_zero.1 e.symm).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
end
end AdjointCoordinates
open AdjointCoordinates

theorem adjointDeRhamBound_of_generalCocycleBound (p : ℕ) [Fact p.Prime] (hx : GEx p) (hb : GeneralCocycleBound₂ p) : PeriodModule.H1g p := by
  intro E _ H m ρ κ _ c _ hρ _ hw hP hc hR h1 hχ hD li
  obtain ⟨al, R, ok, ra, rs, rφ, rχ⟩ := hx E
  choose δ hδ using ex_delta (E := E)
  choose w w1 w2 using hw
  have key := hb E _ R ok _ H (adE ρ) (fun σ z => w (δ σ) z.1 - w (δ σ) z.2) (m ^ 2 - m * (m - 1) / 2) κ _ (rp hρ)
    (sm h1) (fun g hg => norm_chiE_sub_one_le (hχ g hg)) (nop R ra rs rφ rχ hρ hP) (fun σ => eig (hδ σ) (w2 _))
    (fun σ => by have := count (w1 (δ σ)); omega) (fun j => isContinuousCocycleOn_of_fromBlocks hρ (hc j) (hR j))
    (fun j σ => cocycle_dies_of_deRham (hδ σ) (hD j _)) (lin li)
  have c0 : m * (m - 1) / 2 ≤ m ^ 2 := (Nat.div_le_self _ _).trans (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le c0
  rw [Fintype.card_prod, Fintype.card_fin, ← sq, hr, Nat.add_sub_cancel_left] at key
  rw [hr]
  nlinarith

end PhiModuleTheory.X
end
