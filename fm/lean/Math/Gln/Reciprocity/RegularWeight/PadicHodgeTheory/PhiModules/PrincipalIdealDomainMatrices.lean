import Mathlib
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.AbstractAnnuli
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C.SmithFactorisationPid
variable {R : Type} [CommRing R]

theorem matExt {a b : ℕ} {X Y : Matrix (Fin a) (Fin b) R} (h : ∀ x, X *ᵥ x = Y *ᵥ x) : X = Y :=
  Matrix.toLin'.injective (LinearMap.ext fun x => by simpa [Matrix.toLin'_apply] using h x)

theorem rowsLe [Nontrivial R] {a b : ℕ} (X : Matrix (Fin a) (Fin b) R)
    (Y : Matrix (Fin b) (Fin a) R) (h : X * Y = 1) : a ≤ b := by
  have hinj : Function.Injective (Matrix.toLin' Y) := by
    intro u v huv
    have := congrArg (Matrix.toLin' X) huv
    simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, h] using this
  exact le_of_fin_injective R (Matrix.toLin' Y) hinj

variable [IsDomain R] [IsPrincipalIdealRing R]

theorem splitKer {n ν : ℕ} (S : Matrix (Fin ν) (Fin n) R) (S' : Matrix (Fin n) (Fin ν) R)
    (h : S * S' = 1) :
    ∃ (k : ℕ) (I : Matrix (Fin n) (Fin k) R) (T : Matrix (Fin k) (Fin n) R),
      T * I = 1 ∧ S * I = 0 ∧ T * S' = 0 ∧ I * T + S' * S = 1 := by
  classical
  let K := LinearMap.ker (Matrix.toLin' S)
  obtain ⟨k, bk⟩ := Submodule.basisOfPid (Pi.basisFun R (Fin n)) K
  have hSS : ∀ y, S *ᵥ (S' *ᵥ y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  let pr : (Fin n → R) →ₗ[R] K :=
    LinearMap.codRestrict K (LinearMap.id - Matrix.toLin' S' ∘ₗ Matrix.toLin' S) (by
      intro x
      rw [LinearMap.mem_ker]
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        Matrix.toLin'_apply]
      rw [Matrix.mulVec_sub, hSS, sub_self])
  let rr : (Fin n → R) →ₗ[R] (Fin k → R) := bk.equivFun.toLinearMap ∘ₗ pr
  let ii : (Fin k → R) →ₗ[R] (Fin n → R) := K.subtype ∘ₗ bk.equivFun.symm.toLinearMap
  have hpr : ∀ x, ((pr x : K) : Fin n → R) = x - S' *ᵥ (S *ᵥ x) := fun x => by
    simp [pr, Matrix.toLin'_apply]
  have hii : ∀ c, ii c = ((bk.equivFun.symm c : K) : Fin n → R) := fun _ => rfl
  have hK : ∀ c, S *ᵥ ii c = 0 := fun c => by
    have := LinearMap.mem_ker.1 (bk.equivFun.symm c).2
    rwa [Matrix.toLin'_apply] at this
  have hri : ∀ c, rr (ii c) = c := fun c => by
    have : pr (ii c) = bk.equivFun.symm c := by
      apply Subtype.ext
      rw [hpr, hK, Matrix.mulVec_zero, sub_zero, hii]
    show bk.equivFun (pr (ii c)) = c
    rw [this, LinearEquiv.apply_symm_apply]
  have hir : ∀ x, ii (rr x) = x - S' *ᵥ (S *ᵥ x) := fun x => by
    rw [hii, ← hpr]
    show ((bk.equivFun.symm (bk.equivFun (pr x)) : K) : Fin n → R) = _
    rw [LinearEquiv.symm_apply_apply]
  have hr0 : ∀ y, rr (S' *ᵥ y) = 0 := fun y => by
    have : pr (S' *ᵥ y) = 0 := by
      apply Subtype.ext
      rw [hpr, hSS, sub_self]; rfl
    show bk.equivFun (pr _) = 0
    rw [this, map_zero]
  have mI : ∀ c, LinearMap.toMatrix' ii *ᵥ c = ii c := fun c => by
    rw [LinearMap.toMatrix'_mulVec]
  have mT : ∀ c, LinearMap.toMatrix' rr *ᵥ c = rr c := fun c => by
    rw [LinearMap.toMatrix'_mulVec]
  refine ⟨k, LinearMap.toMatrix' ii, LinearMap.toMatrix' rr, ?_, ?_, ?_, ?_⟩
  · refine matExt fun c => ?_
    rw [← Matrix.mulVec_mulVec, mI, mT, hri, Matrix.one_mulVec]
  · refine matExt fun c => ?_
    rw [← Matrix.mulVec_mulVec, mI, hK, Matrix.zero_mulVec]
  · refine matExt fun c => ?_
    rw [← Matrix.mulVec_mulVec, mT, hr0, Matrix.zero_mulVec]
  · refine matExt fun c => ?_
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mT, mI, hir,
      Matrix.one_mulVec, sub_add_cancel]

theorem smithFac {m n : ℕ} (U : Matrix (Fin m) (Fin n) R) :
    ∃ (ν : ℕ) (J : Matrix (Fin m) (Fin ν) R) (J' : Matrix (Fin ν) (Fin m) R) (a : Fin ν → R)
      (S : Matrix (Fin ν) (Fin n) R) (S' : Matrix (Fin n) (Fin ν) R),
      J' * J = 1 ∧ (∀ i, a i ≠ 0) ∧ S * S' = 1 ∧ U = J * Matrix.diagonal a * S := by
  classical
  obtain ⟨ν, sf⟩ := Submodule.smithNormalForm (Pi.basisFun R (Fin m))
    (LinearMap.range (Matrix.toLin' U))
  let E : (Fin n → R) →ₗ[R] (Fin ν → R) :=
    sf.bN.equivFun.toLinearMap ∘ₗ (Matrix.toLin' U).rangeRestrict
  have hE : Function.Surjective E :=
    sf.bN.equivFun.surjective.comp (Matrix.toLin' U).surjective_rangeRestrict
  obtain ⟨h, hh⟩ := Module.projective_lifting_property E LinearMap.id hE
  let J : Matrix (Fin m) (Fin ν) R := Matrix.of fun r i => sf.bM (sf.f i) r
  let L : (Fin m → R) →ₗ[R] (Fin ν → R) := LinearMap.funLeft R R sf.f ∘ₗ sf.bM.equivFun.toLinearMap
  have hJ : ∀ c, J *ᵥ c = ∑ i, c i • sf.bM (sf.f i) := fun c => by
    ext r
    simp [J, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hL : ∀ c, L (∑ i, c i • sf.bM (sf.f i)) = c := fun c => by
    ext j
    simp [L, LinearMap.funLeft, map_sum, Finsupp.single_apply, sf.f.injective.eq_iff]
  have mL : ∀ c, LinearMap.toMatrix' L *ᵥ c = L c := fun c => by
    rw [LinearMap.toMatrix'_mulVec]
  have mE : ∀ c, LinearMap.toMatrix' E *ᵥ c = E c := fun c => by
    rw [LinearMap.toMatrix'_mulVec]
  have mh : ∀ c, LinearMap.toMatrix' h *ᵥ c = h c := fun c => by
    rw [LinearMap.toMatrix'_mulVec]
  refine ⟨ν, J, LinearMap.toMatrix' L, sf.a, LinearMap.toMatrix' E, LinearMap.toMatrix' h,
    ?_, ?_, ?_, ?_⟩
  · refine matExt fun c => ?_
    rw [← Matrix.mulVec_mulVec, hJ, mL, hL, Matrix.one_mulVec]
  · intro i hi
    have h1 := sf.snf i
    rw [hi, zero_smul] at h1
    exact sf.bN.ne_zero i (Subtype.ext h1)
  · refine matExt fun c => ?_
    rw [← Matrix.mulVec_mulVec, mh, mE, Matrix.one_mulVec]
    exact LinearMap.congr_fun hh c
  · refine matExt fun x => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mE, hJ]
    have h1 := congrArg (Subtype.val) (sf.bN.sum_repr ((Matrix.toLin' U).rangeRestrict x))
    have h2 : (((Matrix.toLin' U).rangeRestrict x : _) : Fin m → R) = U *ᵥ x := by
      simp [Matrix.toLin'_apply]
    rw [← h2, ← h1]
    simp only [Submodule.coe_sum, Submodule.coe_smul, sf.snf, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [E, smul_smul, mul_comm]

theorem satFac {m ν : ℕ} (I : Matrix (Fin m) (Fin ν) R) (I' : Matrix (Fin ν) (Fin m) R) (d : R)
    (hd : d ≠ 0) (h : I' * I = d • 1) :
    ∃ (J : Matrix (Fin m) (Fin ν) R) (J' : Matrix (Fin ν) (Fin m) R)
      (V : Matrix (Fin ν) (Fin ν) R), J' * J = 1 ∧ I = J * V ∧ V.det ≠ 0 := by
  classical
  obtain ⟨μ, J, J', a, S, S', h1, ha, h2, h3⟩ := smithFac I
  have hle : μ ≤ ν := rowsLe S S' h2
  have hge : ν ≤ μ := by
    have hinj : Function.Injective (Matrix.toLin' S) := by
      intro u v huv
      have huv' : S *ᵥ u = S *ᵥ v := by simpa [Matrix.toLin'_apply] using huv
      have e : ∀ w, d • w = (I' * (J * Matrix.diagonal a)) *ᵥ (S *ᵥ w) := fun w => by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc J, ← h3, h]
        simp [Matrix.smul_mulVec]
      have := (e u).trans ((congrArg _ huv').trans (e v).symm)
      funext i
      exact mul_left_cancel₀ hd (by simpa using congrFun this i)
    exact le_of_fin_injective R (Matrix.toLin' S) hinj
  obtain rfl : μ = ν := le_antisymm hle hge
  refine ⟨J, J', Matrix.diagonal a * S, h1, by rw [h3, Matrix.mul_assoc], ?_⟩
  rw [Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ha i) fun h0 => ?_
  have := congrArg Matrix.det h2
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

end PhiModuleTheory.C.SmithFactorisationPid
end
section

open scoped Matrix BigOperators
open PhiModuleTheory.C.SmithFactorisationPid

namespace PhiModuleTheory.C.SaturatedImageGenerators
variable {R C : Type} [CommRing R] [CommRing C] (a f : R →+* C)

section maps
variable {u v w : ℕ}
theorem mapMul (X : Matrix (Fin u) (Fin v) R) (Y : Matrix (Fin v) (Fin w) R) :
    (X * Y).map a = X.map a * Y.map a := Matrix.map_mul
theorem mapOne : (1 : Matrix (Fin u) (Fin u) R).map a = 1 :=
  Matrix.map_one a (map_zero a) (map_one a)
theorem mapZero : (0 : Matrix (Fin u) (Fin v) R).map a = 0 := by
  ext i j; simp
theorem mapAdd (X Y : Matrix (Fin u) (Fin v) R) : (X + Y).map a = X.map a + Y.map a := by
  ext i j; simp
theorem mapSmul (d : R) (X : Matrix (Fin u) (Fin v) R) : (d • X).map a = a d • X.map a := by
  ext i j; simp
theorem mapDet (X : Matrix (Fin u) (Fin u) R) : (X.map a).det = a X.det := by
  rw [RingHom.map_det]; rfl
end maps

theorem smulZero [IsDomain C] {u v : ℕ} {c : C} (hc : c ≠ 0) {W : Matrix (Fin u) (Fin v) C}
    (h : c • W = 0) : W = 0 := by
  ext i j
  have := congrFun (congrFun h i) j
  simpa [hc] using this

theorem det_blockTriangular_of_split_exact [Nontrivial R] {k n l : ℕ} (K : Matrix (Fin k) (Fin k) C)
    (M : Matrix (Fin n) (Fin n) C) (P : Matrix (Fin l) (Fin l) C)
    (I : Matrix (Fin n) (Fin k) R) (Q : Matrix (Fin l) (Fin n) R)
    (T : Matrix (Fin k) (Fin n) R) (S : Matrix (Fin n) (Fin l) R)
    (h1 : M * I.map f = I.map a * K) (h2 : P * Q.map f = Q.map a * M)
    (e1 : T * I = 1) (e2 : Q * S = 1) (e3 : Q * I = 0) (e4 : T * S = 0)
    (e5 : I * T + S * Q = 1) :
    n = k + l ∧ ∃ g : Rˣ, M.det * f g = a g * (K.det * P.det) := by
  classical
  let e : Fin k ⊕ Fin l ≃ Fin (k + l) := finSumFinEquiv
  let G : Matrix (Fin n) (Fin k ⊕ Fin l) R := Matrix.fromCols I S
  let G' : Matrix (Fin k ⊕ Fin l) (Fin n) R := Matrix.fromRows T Q
  have hGG : G * G' = 1 := by
    rw [Matrix.fromCols_mul_fromRows, e5]
  have hGG' : G' * G = 1 := by
    rw [Matrix.fromRows_mul_fromCols, e1, e2, e3, e4, Matrix.fromBlocks_one]
  have q1 : G.submatrix id e.symm * G'.submatrix e.symm id = 1 := by
    rw [Matrix.submatrix_mul_equiv, hGG, Matrix.submatrix_id_id]
  have q2 : G'.submatrix e.symm id * G.submatrix id e.symm = 1 := by
    have h0 := Matrix.submatrix_mul_equiv G' G e.symm (Equiv.refl _) e.symm
    rw [hGG', Matrix.submatrix_one_equiv] at h0
    exact h0
  have hn : n = k + l := le_antisymm (rowsLe _ _ q1) (rowsLe _ _ q2)
  subst hn
  refine ⟨rfl, ?_⟩
  let X : Matrix (Fin k) (Fin l) C := T.map a * M * S.map f
  let B : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) C := Matrix.fromBlocks K X 0 P
  have hmap : ∀ b : R →+* C, G.map b = Matrix.fromCols (I.map b) (S.map b) := fun b => by
    ext i (j | j) <;> rfl
  have hIT : I.map a * T.map a + S.map a * Q.map a = 1 := by
    rw [← mapMul, ← mapMul, ← mapAdd, e5, mapOne]
  have hQS : Q.map f * S.map f = 1 := by rw [← mapMul, e2, mapOne]
  have hmain : M * G.map f = G.map a * B := by
    rw [hmap, hmap, Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks, h1]
    congr 1
    · rw [Matrix.mul_zero, add_zero]
    · have h3 : S.map a * P = S.map a * Q.map a * M * S.map f := by
        rw [Matrix.mul_assoc (S.map a), ← h2, Matrix.mul_assoc, Matrix.mul_assoc, hQS,
          Matrix.mul_one]
      have h4 : I.map a * X = I.map a * T.map a * M * S.map f := by
        simp only [X, Matrix.mul_assoc]
      rw [h3, h4, ← Matrix.add_mul, ← Matrix.add_mul, hIT, Matrix.one_mul]
  have hsq : M * (G.submatrix id e.symm).map f
      = (G.submatrix id e.symm).map a * B.submatrix e.symm e.symm := by
    have l1 : M * (G.submatrix id e.symm).map f = (M * G.map f).submatrix id e.symm := by
      ext i j; simp [Matrix.mul_apply]
    have l2 : (G.submatrix id e.symm).map a * B.submatrix e.symm e.symm
        = (G.map a * B).submatrix id e.symm := by
      exact Matrix.submatrix_mul_equiv (G.map a) B id e.symm e.symm
    rw [l1, l2, hmain]
  have hdet := congrArg Matrix.det hsq
  rw [Matrix.det_mul, Matrix.det_mul, mapDet, mapDet, Matrix.det_submatrix_equiv_self,
    Matrix.det_fromBlocks_zero₂₁] at hdet
  obtain ⟨g, hg⟩ := Matrix.isUnit_det_of_right_inverse q1
  exact ⟨g, by rw [hg]; exact hdet⟩

theorem detUnits {g : Rˣ} {x y z : C} (h : x * f g = a g * (y * z)) (hx : IsUnit x) :
    IsUnit y ∧ IsUnit z := by
  have h1 : IsUnit (a g * (y * z)) := by
    rw [← h]; exact hx.mul (g.isUnit.map f)
  have h2 : IsUnit (y * z) := isUnit_of_mul_isUnit_right h1
  exact ⟨isUnit_of_mul_isUnit_left h2, isUnit_of_mul_isUnit_right h2⟩

theorem subHomo {n k l : ℕ} (M : Matrix (Fin n) (Fin n) C) (I : Matrix (Fin n) (Fin k) R)
    (T : Matrix (Fin k) (Fin n) R) (Q : Matrix (Fin l) (Fin n) R) (S : Matrix (Fin n) (Fin l) R)
    (h5 : Q.map a * (M * I.map f) = 0) (e : I * T + S * Q = 1) :
    M * I.map f = I.map a * (T.map a * M * I.map f) := by
  have h4 : I.map a * T.map a + S.map a * Q.map a = 1 := by
    rw [← mapMul, ← mapMul, ← mapAdd, e, mapOne]
  calc M * I.map f = (I.map a * T.map a + S.map a * Q.map a) * (M * I.map f) := by
        rw [h4, Matrix.one_mul]
    _ = _ := by
        rw [Matrix.add_mul, Matrix.mul_assoc (S.map a), h5, Matrix.mul_zero, add_zero]
        simp only [Matrix.mul_assoc]

variable [IsDomain R] [IsPrincipalIdealRing R]

theorem kerGen {n ν : ℕ} (M : Matrix (Fin n) (Fin n) C) (P : Matrix (Fin ν) (Fin ν) C)
    (S : Matrix (Fin ν) (Fin n) R) (S' : Matrix (Fin n) (Fin ν) R) (hM : IsUnit M.det)
    (hH : P * S.map f = S.map a * M) (hS : S * S' = 1) :
    IsUnit P.det ∧ ∃ (k : ℕ) (K : Matrix (Fin k) (Fin k) C) (I : Matrix (Fin n) (Fin k) R)
      (T : Matrix (Fin k) (Fin n) R), IsUnit K.det ∧ M * I.map f = I.map a * K ∧
      T * I = 1 ∧ S * I = 0 ∧ T * S' = 0 ∧ I * T + S' * S = 1 ∧ n = k + ν := by
  obtain ⟨k, I, T, e1, e2, e3, e4⟩ := splitKer S S' hS
  have h5 : S.map a * (M * I.map f) = 0 := by
    rw [← Matrix.mul_assoc, ← hH, Matrix.mul_assoc, ← mapMul, e2, mapZero, Matrix.mul_zero]
  have hK := subHomo a f M I T S S' h5 e4
  obtain ⟨hn, g, hg⟩ := det_blockTriangular_of_split_exact a f (T.map a * M * I.map f) M P I S T S' hK hH e1 hS e2 e3 e4
  obtain ⟨u1, u2⟩ := detUnits a f hg hM
  exact ⟨u2, k, _, I, T, u1, hK, e1, e2, e3, e4, hn⟩

theorem imgGen [IsDomain C] (ha : Function.Injective a) {n m : ℕ} (M : Matrix (Fin n) (Fin n) C)
    (M' : Matrix (Fin m) (Fin m) C) (U : Matrix (Fin m) (Fin n) R) (hM : IsUnit M.det)
    (hH : M' * U.map f = U.map a * M) :
    ∃ (ν : ℕ) (P : Matrix (Fin ν) (Fin ν) C) (S : Matrix (Fin ν) (Fin n) R)
      (I : Matrix (Fin m) (Fin ν) R) (S' : Matrix (Fin n) (Fin ν) R)
      (I' : Matrix (Fin ν) (Fin m) R) (d : R),
      IsUnit P.det ∧ U = I * S ∧ P * S.map f = S.map a * M ∧ M' * I.map f = I.map a * P ∧
      S * S' = 1 ∧ d ≠ 0 ∧ I' * I = d • 1 ∧ ν ≤ n ∧ ν ≤ m := by
  classical
  obtain ⟨ν, J, J', c, S, S', h1, hc, h2, h3⟩ := smithFac U
  obtain ⟨D, hD⟩ : ∃ D, D = Matrix.diagonal c := ⟨_, rfl⟩
  rw [← hD] at h3
  obtain ⟨I, hI⟩ : ∃ I, I = J * D := ⟨_, rfl⟩
  rw [← hI] at h3
  have hd : D.det ≠ 0 := by
    rw [hD, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hc i
  have hII : (D.adjugate * J') * I = D.det • 1 := by
    rw [hI, Matrix.mul_assoc, ← Matrix.mul_assoc J', h1, Matrix.one_mul, Matrix.adjugate_mul]
  obtain ⟨P, hP⟩ : ∃ P, P = S.map a * M * S'.map f := ⟨_, rfl⟩
  have H2 : M' * I.map f = I.map a * P := by
    have h4 : I.map a * P = U.map a * M * S'.map f := by
      rw [hP, h3, mapMul a I S]
      simp only [Matrix.mul_assoc]
    rw [h4, ← hH, Matrix.mul_assoc, ← mapMul, h3, Matrix.mul_assoc, h2, Matrix.mul_one]
  have H1 : P * S.map f = S.map a * M := by
    have hz : I.map a * (P * S.map f - S.map a * M) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← H2, Matrix.mul_assoc, ← mapMul f, ← h3, hH,
        ← Matrix.mul_assoc, ← mapMul a, ← h3, sub_self]
    have hz2 : a D.det • (P * S.map f - S.map a * M) = 0 := by
      have h5 := congrArg ((D.adjugate * J').map a * ·) hz
      rw [← Matrix.mul_assoc, ← mapMul, hII, mapSmul, mapOne, Matrix.mul_zero, Matrix.smul_mul,
        Matrix.one_mul] at h5
      exact h5
    exact sub_eq_zero.1 (smulZero ((map_ne_zero_iff a ha).2 hd) hz2)
  exact ⟨ν, P, S, I, S', _, _, (kerGen a f M P S S' hM H1 h2).1, h3, H1, H2, h2, hd, hII,
    rowsLe S S' h2, rowsLe J' J h1⟩

theorem satGen [IsDomain C] (hf : Function.Injective f) {ν m : ℕ} (P : Matrix (Fin ν) (Fin ν) C)
    (M : Matrix (Fin m) (Fin m) C) (I : Matrix (Fin m) (Fin ν) R)
    (I' : Matrix (Fin ν) (Fin m) R) (d : R) (hM : IsUnit M.det)
    (hH : M * I.map f = I.map a * P) (hd : d ≠ 0) (h : I' * I = d • 1) :
    ∃ (l : ℕ) (P' : Matrix (Fin ν) (Fin ν) C) (N : Matrix (Fin l) (Fin l) C)
      (J : Matrix (Fin m) (Fin ν) R) (V : Matrix (Fin ν) (Fin ν) R)
      (Q : Matrix (Fin l) (Fin m) R) (J' : Matrix (Fin ν) (Fin m) R)
      (S : Matrix (Fin m) (Fin l) R),
      IsUnit P'.det ∧ IsUnit N.det ∧ M * J.map f = J.map a * P' ∧ N * Q.map f = Q.map a * M ∧
      J' * J = 1 ∧ Q * S = 1 ∧ Q * J = 0 ∧ J' * S = 0 ∧ J * J' + S * Q = 1 ∧
      P' * V.map f = V.map a * P ∧ I = J * V ∧ V.det ≠ 0 := by
  obtain ⟨J, J', V, h1, h2, h3⟩ := satFac I I' d hd h
  obtain ⟨l, S, Q, e1, e2, e3, e4⟩ := splitKer J' J h1
  have e4' : J * J' + S * Q = 1 := by rw [add_comm]; exact e4
  have hZ : Q.map a * (M * J.map f) = 0 := by
    have hV : V.map f * V.adjugate.map f = f V.det • 1 := by
      rw [← mapMul, Matrix.mul_adjugate, mapSmul, mapOne]
    have h0 : Q.map a * (M * J.map f) * V.map f = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← mapMul f J V, ← h2, hH, ← Matrix.mul_assoc,
        ← mapMul, h2, ← Matrix.mul_assoc, e3, Matrix.zero_mul, mapZero, Matrix.zero_mul]
    have h00 : f V.det • (Q.map a * (M * J.map f)) = 0 := by
      have h5 := congrArg (· * V.adjugate.map f) h0
      rw [Matrix.mul_assoc _ (V.map f), hV, Matrix.mul_smul, Matrix.mul_one,
        Matrix.zero_mul] at h5
      exact h5
    exact smulZero ((map_ne_zero_iff f hf).2 h3) h00
  have hJ := subHomo a f M J J' Q S hZ e4'
  have hQ : (Q.map a * M * S.map f) * Q.map f = Q.map a * M := by
    have h4 : S.map f * Q.map f + J.map f * J'.map f = 1 := by
      rw [← mapMul, ← mapMul, ← mapAdd, e4, mapOne]
    calc (Q.map a * M * S.map f) * Q.map f
        = Q.map a * M * (S.map f * Q.map f + J.map f * J'.map f) := by
          rw [Matrix.mul_add, ← Matrix.mul_assoc _ (J.map f), Matrix.mul_assoc (Q.map a) M (J.map f),
            hZ, Matrix.zero_mul, add_zero, ← Matrix.mul_assoc]
      _ = Q.map a * M := by rw [h4, Matrix.mul_one]
  have hV : (J'.map a * M * J.map f) * V.map f = V.map a * P := by
    rw [Matrix.mul_assoc, ← mapMul, ← h2, Matrix.mul_assoc, hH, ← Matrix.mul_assoc, ← mapMul, h2,
      ← Matrix.mul_assoc, h1, Matrix.one_mul]
  obtain ⟨-, g, hg⟩ := det_blockTriangular_of_split_exact a f _ M _ J Q J' S hJ hQ h1 e1 e3 e2 e4'
  obtain ⟨u1, u2⟩ := detUnits a f hg hM
  exact ⟨l, _, _, J, V, Q, J', S, u1, u2, hJ, hQ, h1, e1, e3, e2, e4', hV, h2, h3⟩

end PhiModuleTheory.C.SaturatedImageGenerators
end
section

open scoped Matrix BigOperators
open PhiModuleTheory.C.SaturatedImageGenerators

namespace PhiModuleTheory.C
namespace AnnulusPowerLineTwist
variable {p : ℕ} {F : Type} [NormedField F] (A : AnnulusRings p F)

theorem power_eq_restrict_term (k : ℤ) : A.pw k = A.a1 (A.trm 1 k) := by
  simp [AnnulusRings.pw, AnnulusRings.trm]

theorem lowerIndex_power (hI : A.HasIndexTheory) (k : ℤ) : A.lo1 (A.pw k) = k := by
  rw [power_eq_restrict_term]
  exact (hI.s1.trm 1 k one_ne_zero).1

theorem pwMul (k l : ℤ) : A.pw k * A.pw l = A.pw (k + l) := by
  simp only [AnnulusRings.pw, ← map_mul, ← Units.val_mul, ← zpow_add]

theorem power_zero_eq_one : A.pw 0 = 1 := by
  simp [AnnulusRings.pw]

theorem isUnit_uniformizer_power (k : ℤ) : IsUnit (A.pw k) :=
  IsUnit.of_mul_eq_one (A.pw (-k)) (by rw [pwMul, add_neg_cancel, power_zero_eq_one])

theorem power_pow_eq_power_mul (k : ℤ) (n : ℕ) : A.pw k ^ n = A.pw (n * k) := by
  induction n with
  | zero => simp [power_zero_eq_one]
  | succ n ih => rw [pow_succ, ih, pwMul]; congr 1; push_cast; ring

theorem loMul (hI : A.HasIndexTheory) {x y : A.B1} (hx : x ≠ 0) (hy : y ≠ 0) :
    A.lo1 (x * y) = A.lo1 x + A.lo1 y := hI.s1.lo_mul x y hx hy

theorem hiMul (hI : A.HasIndexTheory) {x y : A.B1} (hx : x ≠ 0) (hy : y ≠ 0) :
    A.hi1 (x * y) = A.hi1 x + A.hi1 y := hI.s1.hi_mul x y hx hy

theorem unitNe (hI : A.HasIndexTheory) {x : A.B1} (hx : IsUnit x) : x ≠ 0 := by
  have := hI.dom1
  exact hx.ne_zero

theorem frobeniusMap_injective (hI : A.HasIndexTheory) : Function.Injective A.fa :=
  A.φ.injective.comp hI.s2.inj

theorem lowerIndex_frobeniusMap (hI : A.HasIndexTheory) (f : A.B) : A.lo1 (A.fa f) = A.lo2 (A.a2 f) := (hI.phi _).1

theorem upperIndex_frobeniusMap (hI : A.HasIndexTheory) (f : A.B) : A.hi1 (A.fa f) = A.hi2 (A.a2 f) := (hI.phi _).2

theorem unitLo (hI : A.HasIndexTheory) (g : A.Bˣ) : A.lo1 (A.a1 g) = A.lo1 (A.fa g) := by
  rw [lowerIndex_frobeniusMap A hI]
  have h1 := ((hI.unit g).1 g.isUnit).2
  have h2 := ((hI.s2.unit (A.a2 g)).1 (g.isUnit.map A.a2)).2
  have h3 : A.lo2 (A.a2 g) = A.hi2 (A.a2 g) := h2
  rw [← h1, h3]

theorem degree_le_of_hom_det_ne_zero (hI : A.HasIndexTheory) {n : ℕ} (M M' : Matrix (Fin n) (Fin n) A.B1)
    (U : Matrix (Fin n) (Fin n) A.B) (hM : IsUnit M.det) (hM' : IsUnit M'.det)
    (hH : A.Homo M M' U) (hU : U.det ≠ 0) :
    A.phiModuleDegree M ≤ A.phiModuleDegree M' ∧ (A.phiModuleDegree M = A.phiModuleDegree M' → IsUnit U.det) := by
  have := hI.dom1
  have hdet : M'.det * A.fa U.det = A.a1 U.det * M.det := by
    have := congrArg Matrix.det hH
    rwa [Matrix.det_mul, Matrix.det_mul, mapDet, mapDet] at this
  have n1 : A.a1 U.det ≠ 0 := (map_ne_zero_iff _ hI.s1.inj).2 hU
  have n2 : A.fa U.det ≠ 0 := (map_ne_zero_iff _ (frobeniusMap_injective A hI)).2 hU
  have u0 := unitNe A hI hM
  have u1 := unitNe A hI hM'
  have l1 := loMul A hI u1 n2
  have l2 := loMul A hI n1 u0
  have k1 := hiMul A hI u1 n2
  have k2 := hiMul A hI n1 u0
  rw [hdet] at l1 k1
  rw [l2, lowerIndex_frobeniusMap A hI] at l1
  rw [k2, upperIndex_frobeniusMap A hI] at k1
  have c := hI.cross U.det hU
  have c1 : A.lo1 (A.a1 U.det) ≤ A.hi1 (A.a1 U.det) := hI.s1.lo_le _ n1
  have d0 : A.lo1 M.det = A.hi1 M.det := ((hI.s1.unit _).1 hM).2
  have d1 : A.lo1 M'.det = A.hi1 M'.det := ((hI.s1.unit _).1 hM').2
  unfold AnnulusRings.phiModuleDegree
  refine ⟨by omega, fun he => ?_⟩
  exact (hI.unit _).2 ⟨hU, by omega⟩

theorem addAux (hI : A.HasIndexTheory) {k n l : ℕ} (K : Matrix (Fin k) (Fin k) A.B1)
    (M : Matrix (Fin n) (Fin n) A.B1) (P : Matrix (Fin l) (Fin l) A.B1)
    (I : Matrix (Fin n) (Fin k) A.B) (Q : Matrix (Fin l) (Fin n) A.B)
    (hK : IsUnit K.det) (hP : IsUnit P.det) (h : A.IsShortExactPhiModules K M P I Q) :
    n = k + l ∧ IsUnit M.det ∧ A.phiModuleDegree M = A.phiModuleDegree K + A.phiModuleDegree P := by
  have := hI.dom
  have := hI.dom1
  obtain ⟨h1, h2, T, S, e1, e2, e3, e4, e5⟩ := h
  obtain ⟨hn, g, hg⟩ := det_blockTriangular_of_split_exact A.a1 A.fa K M P I Q T S h1 h2 e1 e2 e3 e4 e5
  have hu : IsUnit M.det := by
    have : IsUnit (M.det * A.fa g) := by
      rw [hg]; exact (g.isUnit.map A.a1).mul (hK.mul hP)
    exact isUnit_of_mul_isUnit_left this
  refine ⟨hn, hu, ?_⟩
  have u0 := unitNe A hI hu
  have uK := unitNe A hI hK
  have uP := unitNe A hI hP
  have g1 := unitNe A hI (g.isUnit.map A.a1)
  have g2 := unitNe A hI (g.isUnit.map A.fa)
  have l1 := loMul A hI u0 g2
  have l2 := loMul A hI g1 (mul_ne_zero uK uP)
  have l3 := loMul A hI uK uP
  have l4 := unitLo A hI g
  rw [hg] at l1
  unfold AnnulusRings.phiModuleDegree
  omega

theorem oneAux (hP : ∀ u : A.B1, IsUnit u → ∃ v : A.Bˣ, u * A.fa v = A.a1 v * A.pw (A.lo1 u))
    (M : Matrix (Fin 1) (Fin 1) A.B1) (hM : IsUnit M.det) :
    ∃ U : Matrix (Fin 1) (Fin 1) A.B, IsUnit U.det ∧ A.Homo (A.line (A.phiModuleDegree M)) M U := by
  rw [Matrix.det_fin_one] at hM
  obtain ⟨v, hv⟩ := hP _ hM
  refine ⟨Matrix.diagonal fun _ => (v : A.B), ?_, ?_⟩
  · simp
  · ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simpa [AnnulusRings.Homo, AnnulusRings.line, AnnulusRings.phiModuleDegree, Matrix.mul_apply, Matrix.det_fin_one] using hv

theorem lineDet (k : ℤ) : (A.line k).det = A.pw (-k) := by
  simp [AnnulusRings.line]

theorem lineAux (hI : A.HasIndexTheory) (k : ℤ) : IsUnit (A.line k).det ∧ A.phiModuleDegree (A.line k) = k := by
  refine ⟨by rw [lineDet]; exact isUnit_uniformizer_power A _, ?_⟩
  unfold AnnulusRings.phiModuleDegree
  rw [lineDet, lowerIndex_power A hI, neg_neg]

theorem twistAux (hI : A.HasIndexTheory) {n : ℕ} (M : Matrix (Fin n) (Fin n) A.B1) (k : ℤ)
    (hM : IsUnit M.det) :
    IsUnit (A.pw (-k) • M).det ∧ A.phiModuleDegree (A.pw (-k) • M) = A.phiModuleDegree M + n * k := by
  have hd : (A.pw (-k) • M).det = A.pw (n * -k) * M.det := by
    rw [Matrix.det_smul, Fintype.card_fin, power_pow_eq_power_mul]
  refine ⟨by rw [hd]; exact (isUnit_uniformizer_power A _).mul hM, ?_⟩
  have l1 := loMul A hI (unitNe A hI (isUnit_uniformizer_power A (n * -k))) (unitNe A hI hM)
  rw [lowerIndex_power A hI] at l1
  unfold AnnulusRings.phiModuleDegree
  rw [hd, l1]
  ring

end AnnulusPowerLineTwist

section
variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem tObj (h1 : T.AnnulusIndexTheory p F) (h2 : T.AnnulusPrincipalIdeal p F) (h3 : T.PhiModulePicard p F) : T.PhiModuleDegreeTheorem p F := by
  intro A
  have hI := h1 A
  have := h2 A
  have := hI.dom
  have := hI.dom1
  refine
    { dle := fun n M M' U hM hM' hH hU => AnnulusPowerLineTwist.degree_le_of_hom_det_ne_zero A hI M M' U hM hM' hH hU
      add := fun k n l K M P I Q hK hP h => AnnulusPowerLineTwist.addAux A hI K M P I Q hK hP h
      img := fun n m M M' U hM _ hH => imgGen A.a1 A.fa hI.s1.inj M M' U hM hH
      ker := fun n ν M P S S' hM _ hH hS => ?_
      sat := fun ν m P M I I' d _ hM hH hd h => ?_
      one := fun M hM => AnnulusPowerLineTwist.oneAux A (h3 A) M hM
      line := fun k => AnnulusPowerLineTwist.lineAux A hI k
      twist := fun n M k hM => AnnulusPowerLineTwist.twistAux A hI M k hM }
  · obtain ⟨-, k, K, I, R, u, hK, e1, e2, e3, e4, -⟩ := kerGen A.a1 A.fa M P S S' hM hH hS
    exact ⟨k, K, I, u, hK, hH, R, S', e1, hS, e2, e3, e4⟩
  · obtain ⟨l, P', N, J, V, Q, J', S, u1, u2, hJ, hQ, e1, e2, e3, e4, e5, hV, hIV, hdet⟩ :=
      satGen A.a1 A.fa (AnnulusPowerLineTwist.frobeniusMap_injective A hI) P M I I' d hM hH hd h
    exact ⟨l, P', N, J, V, Q, u1, u2, ⟨hJ, hQ, J', S, e1, e2, e3, e4, e5⟩, hV, hIV, hdet⟩
end

end PhiModuleTheory.C
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C.BundleHomSections
open PhiModuleTheory.C PhiModuleTheory.C.T

section basic
variable {p : ℕ} {F : Type} [NormedField F] {A : AnnulusRings p F}
variable {a b c : ℕ}

theorem mapOne {R S : Type} [Ring R] [Ring S] (f : R →+* S) {U : Matrix (Fin a) (Fin b) R}
    {W : Matrix (Fin b) (Fin a) R} (h : U * W = 1) : U.map f * W.map f = 1 := by
  rw [← Matrix.map_mul, h]
  exact Matrix.map_one f (map_zero f) (map_one f)

theorem homoComp {𝒜 : Matrix (Fin a) (Fin a) A.B1} {𝒜' : Matrix (Fin b) (Fin b) A.B1}
    {𝒜'' : Matrix (Fin c) (Fin c) A.B1} {U : Matrix (Fin b) (Fin a) A.B}
    {V : Matrix (Fin c) (Fin b) A.B}
    (h : A.Homo 𝒜 𝒜' U) (h' : A.Homo 𝒜' 𝒜'' V) : A.Homo 𝒜 𝒜'' (V * U) := by
  unfold AnnulusRings.Homo at *
  rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, h', Matrix.mul_assoc, h,
    Matrix.mul_assoc]

theorem homoInv {𝒜 : Matrix (Fin a) (Fin a) A.B1} {𝒜' : Matrix (Fin b) (Fin b) A.B1}
    {U : Matrix (Fin b) (Fin a) A.B} {W : Matrix (Fin a) (Fin b) A.B}
    (h : A.Homo 𝒜 𝒜' U) (h1 : U * W = 1) (h2 : W * U = 1) : A.Homo 𝒜' 𝒜 W := by
  unfold AnnulusRings.Homo at *
  calc 𝒜 * W.map A.fa = (W.map A.a1 * U.map A.a1) * 𝒜 * W.map A.fa := by
        rw [mapOne A.a1 h2, Matrix.one_mul]
    _ = W.map A.a1 * (U.map A.a1 * 𝒜) * W.map A.fa := by rw [Matrix.mul_assoc (W.map A.a1)]
    _ = W.map A.a1 * 𝒜' * (U.map A.fa * W.map A.fa) := by
        rw [← h, Matrix.mul_assoc (W.map A.a1), Matrix.mul_assoc (W.map A.a1),
          Matrix.mul_assoc 𝒜']
    _ = W.map A.a1 * 𝒜' := by rw [mapOne A.fa h1, Matrix.mul_one]

theorem uniformizerPow_add_eq_mul (i j : ℤ) : A.pw (i + j) = A.pw i * A.pw j := by
  simp [AnnulusRings.pw, zpow_add]

theorem power_zero_eq_one : A.pw 0 = 1 := by simp [AnnulusRings.pw]

theorem power_mul_power_neg (i : ℤ) : A.pw i * A.pw (-i) = 1 := by
  rw [← uniformizerPow_add_eq_mul, add_neg_cancel, power_zero_eq_one]

def vectorAsColumn {R : Type} {n : ℕ} (x : Fin n → R) : Matrix (Fin n) (Fin 1) R := Matrix.of fun i _ => x i

theorem sectHomo {𝒜 : Matrix (Fin a) (Fin a) A.B1} {k : ℤ} {x : Fin a → A.B} :
    A.Sect 𝒜 k x ↔ A.Homo (A.line k) 𝒜 (vectorAsColumn x) := by
  unfold AnnulusRings.Sect AnnulusRings.Homo AnnulusRings.line
  constructor
  · intro h
    ext i j
    have := congrFun h i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simpa [vectorAsColumn, mul_comm] using this
  · intro h
    funext i
    have := congrFun (congrFun h i) 0
    rw [Matrix.mul_diagonal, Matrix.mul_apply] at this
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    simpa [vectorAsColumn, mul_comm] using this

theorem columnMatrix_eta {R : Type} {n : ℕ} (W : Matrix (Fin n) (Fin 1) R) :
    vectorAsColumn (fun i => W i 0) = W := by
  ext i j
  have : j = 0 := Subsingleton.elim _ _
  subst this
  rfl

theorem sectOfHomo {𝒜 : Matrix (Fin a) (Fin a) A.B1} {k : ℤ} {W : Matrix (Fin a) (Fin 1) A.B}
    (h : A.Homo (A.line k) 𝒜 W) (h0 : W ≠ 0) : ∃ x, x ≠ 0 ∧ A.Sect 𝒜 k x := by
  refine ⟨fun i => W i 0, ?_, ?_⟩
  · intro hx
    apply h0
    rw [← columnMatrix_eta W, hx]
    ext i j
    rfl
  · rw [sectHomo, columnMatrix_eta]
    exact h

theorem homoOfSect {𝒜 : Matrix (Fin a) (Fin a) A.B1} {k : ℤ} {x : Fin a → A.B}
    (h : A.Sect 𝒜 k x) (h0 : x ≠ 0) :
    ∃ W : Matrix (Fin a) (Fin 1) A.B, W ≠ 0 ∧ A.Homo (A.line k) 𝒜 W := by
  refine ⟨vectorAsColumn x, ?_, sectHomo.1 h⟩
  intro hW
  apply h0
  funext i
  exact congrFun (congrFun hW i) 0

theorem sectTwist {𝒜 : Matrix (Fin a) (Fin a) A.B1} {k : ℤ} {x : Fin a → A.B} :
    A.Sect (A.pw k • 𝒜) 0 x ↔ A.Sect 𝒜 k x := by
  unfold AnnulusRings.Sect
  rw [Matrix.smul_mulVec, neg_zero, power_zero_eq_one, one_smul]
  constructor
  · intro h
    rw [← h, smul_smul, (by rw [mul_comm, power_mul_power_neg] : A.pw (-k) * A.pw k = 1), one_smul]
  · intro h
    rw [h, smul_smul, power_mul_power_neg, one_smul]

end basic
end PhiModuleTheory.C.BundleHomSections
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C.QuotientKernelLine
open PhiModuleTheory.C PhiModuleTheory.C.T PhiModuleTheory.C.BundleHomSections

section basic
variable {p : ℕ} {F : Type} [NormedField F] {A : AnnulusRings p F}

theorem mulNe [IsDomain A.B] {a b c : ℕ} {I : Matrix (Fin a) (Fin b) A.B}
    {I' : Matrix (Fin b) (Fin a) A.B} {δ : A.B} {W : Matrix (Fin b) (Fin c) A.B}
    (h : I' * I = δ • 1) (hδ : δ ≠ 0) (hW : W ≠ 0) : I * W ≠ 0 := by
  intro h0
  apply hW
  have h1 : δ • W = 0 := by
    have : (I' * I) * W = 0 := by rw [Matrix.mul_assoc, h0, Matrix.mul_zero]
    rwa [h, Matrix.smul_mul, Matrix.one_mul] at this
  ext i j
  have := congrFun (congrFun h1 i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
  simpa [hδ] using this

theorem detNe [IsDomain A.B] {b : ℕ} {I I' : Matrix (Fin b) (Fin b) A.B} {δ : A.B}
    (h : I' * I = δ • 1) (hδ : δ ≠ 0) : I.det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at this
  exact pow_ne_zero _ hδ this.symm

theorem exists_section_of_sub_section [IsDomain A.B] {k n l : ℕ} {𝒦 : Matrix (Fin k) (Fin k) A.B1}
    {𝒜 : Matrix (Fin n) (Fin n) A.B1} {𝒬 : Matrix (Fin l) (Fin l) A.B1}
    {I : Matrix (Fin n) (Fin k) A.B} {Q : Matrix (Fin l) (Fin n) A.B} {c : ℤ} {x : Fin k → A.B}
    (h : A.IsShortExactPhiModules 𝒦 𝒜 𝒬 I Q) (hx : A.Sect 𝒦 c x) (h0 : x ≠ 0) : ∃ y, y ≠ 0 ∧ A.Sect 𝒜 c y := by
  obtain ⟨W, hW, hWh⟩ := homoOfSect hx h0
  obtain ⟨hI, -, R, S, hRI, -⟩ := h
  refine sectOfHomo (homoComp hWh hI) ?_
  exact mulNe (δ := 1) (by rw [hRI, one_smul]) one_ne_zero hW

theorem shortExact_precomp_iso {k k' n l : ℕ} {𝒢 : Matrix (Fin k') (Fin k') A.B1}
    {𝒦 : Matrix (Fin k) (Fin k) A.B1}
    {𝒜 : Matrix (Fin n) (Fin n) A.B1} {𝒬 : Matrix (Fin l) (Fin l) A.B1}
    {I : Matrix (Fin n) (Fin k) A.B} {Q : Matrix (Fin l) (Fin n) A.B}
    {U : Matrix (Fin k) (Fin k') A.B} {W : Matrix (Fin k') (Fin k) A.B}
    (h : A.IsShortExactPhiModules 𝒦 𝒜 𝒬 I Q) (hU : A.Homo 𝒢 𝒦 U) (h1 : U * W = 1) (h2 : W * U = 1) :
    A.IsShortExactPhiModules 𝒢 𝒜 𝒬 (I * U) Q := by
  obtain ⟨hI, hQ, R, S, hRI, hQS, hQI, hRS, hid⟩ := h
  refine ⟨homoComp hU hI, hQ, W * R, S, ?_, hQS, ?_, ?_, ?_⟩
  · calc W * R * (I * U) = W * (R * I) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRI, Matrix.mul_one, h2]
  · rw [← Matrix.mul_assoc, hQI, Matrix.zero_mul]
  · rw [Matrix.mul_assoc, hRS, Matrix.mul_zero]
  · calc I * U * (W * R) + S * Q = I * (U * W) * R + S * Q := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one, hid]

end basic

section main
variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p] {A : AnnulusRings p F}

theorem quotLine (hI : A.HasIndexTheory) (hO : PhiModuleDegreeProperties p F A) {n : ℕ} {𝒜 : AnnulusSquareMatrix A n} (h𝒜 : IsUnit 𝒜.det)
    {d : ℤ} {U₀ : Matrix (Fin 1) (Fin n) A.B} (h0 : U₀ ≠ 0) (hU₀ : A.Homo 𝒜 (A.line d) U₀)
    (hmin : ∀ (d' : ℤ) (U : Matrix (Fin 1) (Fin n) A.B), U ≠ 0 → A.Homo 𝒜 (A.line d') U → d ≤ d') :
    ∃ (U : Matrix (Fin 1) (Fin n) A.B) (T : Matrix (Fin n) (Fin 1) A.B),
      A.Homo 𝒜 (A.line d) U ∧ U * T = 1 := by
  have := hI.dom
  have := hI.dom1
  obtain ⟨ν, 𝒞, S, J, S', J', δ, h𝒞, hU, hS, hJ, hSS, hδ, hJJ, hn, h1⟩ :=
    hO.img n 1 𝒜 (A.line d) U₀ h𝒜 (hO.line d).1 hU₀
  have hν : ν ≠ 0 := by
    rintro rfl
    apply h0
    rw [hU]
    ext i j
    simp [Matrix.mul_apply]
  obtain rfl : ν = 1 := by omega
  obtain ⟨V, hV, hVh⟩ := hO.one 𝒞 h𝒞
  have hV1 : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hV
  have hV2 : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hV
  have hVi := homoInv hVh hV1 hV2
  have hUT : (V⁻¹ * S) * (S' * V) = 1 := by
    calc V⁻¹ * S * (S' * V) = V⁻¹ * (S * S') * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSS, Matrix.mul_one, hV2]
  have hW := homoComp hS hVi
  have hne : V⁻¹ * S ≠ 0 := by
    intro hz
    rw [hz, Matrix.zero_mul] at hUT
    exact zero_ne_one hUT
  have hle := hmin _ _ hne hW
  have hdet : (J * V).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (detNe hJJ hδ) (hV.ne_zero)
  have hge := (hO.dle 1 _ _ _ (hO.line _).1 (hO.line d).1 (homoComp hVh hJ) hdet).1
  rw [(hO.line _).2, (hO.line d).2] at hge
  have heq : A.phiModuleDegree 𝒞 = d := le_antisymm hge hle
  rw [heq] at hW
  exact ⟨_, _, hW, hUT⟩

theorem kerLine (hO : PhiModuleDegreeProperties p F A) {n : ℕ} {𝒜 : AnnulusSquareMatrix A n} (h𝒜 : IsUnit 𝒜.det) {d : ℤ}
    {U : Matrix (Fin 1) (Fin n) A.B} {T : Matrix (Fin n) (Fin 1) A.B}
    (hU : A.Homo 𝒜 (A.line d) U) (hT : U * T = 1) :
    ∃ (k : ℕ) (𝒦 : AnnulusSquareMatrix A k) (I : Matrix (Fin n) (Fin k) A.B), IsUnit 𝒦.det ∧
      A.IsShortExactPhiModules 𝒦 𝒜 (A.line d) I U ∧ n = k + 1 ∧ A.phiModuleDegree 𝒜 = A.phiModuleDegree 𝒦 + d := by
  obtain ⟨k, 𝒦, I, h𝒦, hs⟩ := hO.ker n 1 𝒜 (A.line d) U T h𝒜 (hO.line d).1 hU hT
  obtain ⟨h1, -, h3⟩ := hO.add k n 1 𝒦 𝒜 (A.line d) I U h𝒦 (hO.line d).1 hs
  rw [(hO.line d).2] at h3
  exact ⟨k, 𝒦, I, h𝒦, hs, h1, h3⟩

end main
end PhiModuleTheory.C.QuotientKernelLine
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C.RankInductionFirstCase
open PhiModuleTheory.C PhiModuleTheory.C.T PhiModuleTheory.C.BundleHomSections PhiModuleTheory.C.QuotientKernelLine

section main
variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

def Upto (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [IsAlgClosed F] [CharP F p] (n : ℕ) : Prop :=
  ∀ m < n, ∀ (A : AnnulusRings p F) (𝒜 : AnnulusSquareMatrix A m), 0 < m → IsUnit 𝒜.det → 0 ≤ A.phiModuleDegree 𝒜 →
    ∃ x, x ≠ 0 ∧ A.Sect 𝒜 0 x

theorem caseOne (hI : AnnulusIndexTheory p F) (hO : PhiModuleDegreeTheorem p F) (hP : PushforwardBaseChangeTheorem p F) (hE : RootExtensionExists p F)
    (hK : TKeyM p F) {A : AnnulusRings p F} {k n : ℕ} (hk : 0 < k) (hU : Upto p F (k + 1))
    {𝒦 : AnnulusSquareMatrix A k} {𝒜 : AnnulusSquareMatrix A n} {I : Matrix (Fin n) (Fin k) A.B}
    {Q : Matrix (Fin 1) (Fin n) A.B} (h𝒦 : IsUnit 𝒦.det) (hdeg : A.phiModuleDegree 𝒦 = -1)
    (hs : A.IsShortExactPhiModules 𝒦 𝒜 (A.line 1) I Q) : ∃ x, x ≠ 0 ∧ A.Sect 𝒜 0 x := by
  have hOA := hO A
  have := (hI A).dom
  obtain ⟨A', ⟨X⟩⟩ := hE A k hk
  have hPA := hP A A' k X
  obtain ⟨hb1, hb2⟩ := hPA.bc k 𝒦 h𝒦
  obtain ⟨ht1, ht2⟩ := (hO A').twist k (𝒦.map X.β1) 1 hb1
  have hz : 0 ≤ A'.phiModuleDegree (A'.pw (-1) • 𝒦.map X.β1) := by
    rw [ht2, hb2, hdeg]
    simp
  obtain ⟨x, hx0, hx⟩ := hU k (by omega) A' _ hk ht1 hz
  obtain ⟨U, hU0, hUh⟩ := hPA.hom k 𝒦 (-1) x hx0 (sectTwist.1 hx)
  obtain ⟨ν, 𝒞, S, J, S', J', δ, h𝒞, hUJ, hS, hJ, hSS, hδ, hJJ, hν, hν'⟩ :=
    hOA.img k k (A.push k (-1)) 𝒦 U (hPA.det (-1)).1 h𝒦 hUh
  have hq := hPA.quo ν 𝒞 (-1) S S' h𝒞 hS hSS
  have hν0 : ν ≠ 0 := by
    rintro rfl
    apply hU0
    rw [hUJ]
    ext i j
    simp [Matrix.mul_apply]
  rcases lt_or_eq_of_le hν with hlt | rfl
  · have hg : 0 ≤ A.phiModuleDegree 𝒞 := by
      by_contra hneg
      have h1 : A.phiModuleDegree 𝒞 ≤ -1 := by omega
      have h2 : (ν : ℤ) < k := by exact_mod_cast hlt
      have h3 : (0 : ℤ) < k := by exact_mod_cast hk
      nlinarith
    obtain ⟨y, hy0, hy⟩ := hU ν (by omega) A 𝒞 (by omega) h𝒞 hg
    obtain ⟨W, hW0, hW⟩ := homoOfSect hy hy0
    obtain ⟨z, hz0, hz⟩ := sectOfHomo (homoComp hW hJ) (mulNe hJJ hδ hW0)
    exact exists_section_of_sub_section hs hz hz0
  · have hd := hOA.dle ν 𝒞 𝒦 J h𝒞 h𝒦 hJ (detNe hJJ hδ)
    have hν1 : (0 : ℤ) < ν := by exact_mod_cast hk
    have hg : A.phiModuleDegree 𝒞 = -1 := by
      have h1 := hd.1
      rw [hdeg] at h1
      have h2 : -1 ≤ A.phiModuleDegree 𝒞 := by
        by_contra hneg
        have h3 : A.phiModuleDegree 𝒞 ≤ -2 := by omega
        nlinarith
      omega
    have hJu : IsUnit J.det := hd.2 (by rw [hg, hdeg])
    have h1 : (J * S) * (S' * J⁻¹) = 1 := by
      calc J * S * (S' * J⁻¹) = J * (S * S') * J⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hSS, Matrix.mul_one, Matrix.mul_nonsing_inv J hJu]
    have h2 : (S' * J⁻¹) * (J * S) = 1 := mul_eq_one_comm.1 h1
    exact hK A ν n 𝒜 _ Q hk (shortExact_precomp_iso hs (homoComp hS hJ) h1 h2)

end main
end PhiModuleTheory.C.RankInductionFirstCase
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C.LineBundlePushout
open PhiModuleTheory.C PhiModuleTheory.C.T PhiModuleTheory.C.BundleHomSections PhiModuleTheory.C.QuotientKernelLine PhiModuleTheory.C.RankInductionFirstCase

section basic
variable {p : ℕ} {F : Type} [NormedField F] {A : AnnulusRings p F}

theorem lineMul (c : ℤ) : A.line c * A.line (-c) = 1 := by
  unfold AnnulusRings.line
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [neg_neg, mul_comm, power_mul_power_neg]

theorem transpose_line (c : ℤ) : (A.line c)ᵀ = A.line c := Matrix.diagonal_transpose _

theorem homoDual {k : ℕ} {𝒦 : Matrix (Fin k) (Fin k) A.B1} (hu : IsUnit 𝒦.det) {c : ℤ}
    {W : Matrix (Fin k) (Fin 1) A.B} (h : A.Homo (A.line (-c)) (𝒦⁻¹)ᵀ W) :
    A.Homo 𝒦 (A.line c) Wᵀ := by
  unfold AnnulusRings.Homo at *
  have h1 := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← Matrix.transpose_map, ← Matrix.transpose_map, transpose_line] at h1
  calc A.line c * Wᵀ.map A.fa = A.line c * (Wᵀ.map A.fa * 𝒦⁻¹ * 𝒦) := by
        rw [Matrix.mul_assoc (Wᵀ.map A.fa), Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    _ = A.line c * (A.line (-c) * Wᵀ.map A.a1 * 𝒦) := by rw [h1]
    _ = (A.line c * A.line (-c)) * (Wᵀ.map A.a1 * 𝒦) := by simp only [Matrix.mul_assoc]
    _ = Wᵀ.map A.a1 * 𝒦 := by rw [lineMul, Matrix.one_mul]

def twoRows {R : Type} {n : ℕ} (P Q : Matrix (Fin 1) (Fin n) R) : Matrix (Fin 2) (Fin n) R :=
  Matrix.of ![P 0, Q 0]

theorem pushHomo {k n : ℕ} {𝒦 : Matrix (Fin k) (Fin k) A.B1}
    {𝒜 : Matrix (Fin n) (Fin n) A.B1} {I : Matrix (Fin n) (Fin k) A.B}
    {R : Matrix (Fin k) (Fin n) A.B} {S : Matrix (Fin n) (Fin 1) A.B}
    {Q u : Matrix (Fin 1) (Fin _) A.B} {c d : ℤ}
    (hI : A.Homo 𝒦 𝒜 I) (hQ : A.Homo 𝒜 (A.line d) Q) (hu : A.Homo 𝒦 (A.line c) u)
    (hRI : R * I = 1) (hid : I * R + S * Q = 1) :
    ∃ β : A.B1, A.Homo 𝒜 !![A.pw (-c), β; 0, A.pw (-d)] (twoRows (u * R) Q) := by
  have hone : I.map A.fa * R.map A.fa + S.map A.fa * Q.map A.fa = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add A.fa), hid]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hRI1 : R.map A.a1 * I.map A.a1 = 1 := mapOne A.a1 hRI
  unfold AnnulusRings.Homo at hI hQ hu
  set Bm : Matrix (Fin 1) (Fin 1) A.B1 := (u * R).map A.a1 * 𝒜 * S.map A.fa with hBm
  have hE : A.line c * (u * R).map A.fa + Bm * Q.map A.fa = (u * R).map A.a1 * 𝒜 := by
    calc A.line c * (u * R).map A.fa + Bm * Q.map A.fa
        = (u.map A.a1 * (R.map A.a1 * I.map A.a1)) * 𝒦 * R.map A.fa + Bm * Q.map A.fa := by
          rw [Matrix.map_mul, ← Matrix.mul_assoc, hu, hRI1, Matrix.mul_one]
      _ = (u * R).map A.a1 * (𝒜 * I.map A.fa) * R.map A.fa + Bm * Q.map A.fa := by
          rw [hI, Matrix.map_mul]
          simp only [Matrix.mul_assoc]
      _ = (u * R).map A.a1 * 𝒜 * (I.map A.fa * R.map A.fa + S.map A.fa * Q.map A.fa) := by
          rw [hBm, Matrix.mul_add]
          simp only [Matrix.mul_assoc]
      _ = (u * R).map A.a1 * 𝒜 := by rw [hone, Matrix.mul_one]
  refine ⟨Bm 0 0, ?_⟩
  unfold AnnulusRings.Homo
  ext i j
  fin_cases i
  · have := congrFun (congrFun hE 0) j
    simpa [AnnulusRings.line, twoRows, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] using this
  · have := congrFun (congrFun hQ 0) j
    simpa [AnnulusRings.line, twoRows, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] using this

theorem pushOne : A.push 1 (-1) = A.line (-1) := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  simp [AnnulusRings.push, AnnulusRings.line]

theorem twistSES (γ : A.B1) :
    A.IsShortExactPhiModules (A.push 1 (-1)) !![A.pw 1, γ; 0, A.pw (-1)] (A.line 1) !![1; 0] !![0, 1] := by
  rw [pushOne]
  refine ⟨?_, ?_, !![1, 0], !![0; 1], ?_, ?_, ?_, ?_, ?_⟩
  · unfold AnnulusRings.Homo
    ext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    fin_cases i <;> simp [AnnulusRings.line, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  · unfold AnnulusRings.Homo
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    fin_cases j <;> simp [AnnulusRings.line, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]
  · ext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [Matrix.mul_apply]
  · ext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [Matrix.mul_apply]
  · ext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [Matrix.mul_apply]
  · ext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp [Matrix.mul_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

theorem twistEq (d : ℤ) (β : A.B1) :
    A.pw (d - 1) • !![A.pw (-(d - 2)), β; 0, A.pw (-d)] =
      !![A.pw 1, A.pw (d - 1) * β; 0, A.pw (-1)] := by
  have h1 : A.pw (d - 1) * A.pw (-(d - 2)) = A.pw 1 := by
    rw [← uniformizerPow_add_eq_mul]
    congr 1
    ring
  have h2 : A.pw (d - 1) * A.pw (-d) = A.pw (-1) := by
    rw [← uniformizerPow_add_eq_mul]
    congr 1
    ring
  have h0 : -(d - 2) = 2 - d := by ring
  rw [h0] at h1 ⊢
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1, h2]

theorem leftInv [IsDomain A.B] {m : ℕ} {W : Matrix (Fin m) (Fin 1) A.B} (h : W ≠ 0) :
    ∃ (J : Matrix (Fin 1) (Fin m) A.B) (δ : A.B), δ ≠ 0 ∧ J * W = δ • 1 := by
  have : ∃ i, W i 0 ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    apply h
    ext i j
    have : j = 0 := Subsingleton.elim _ _
    subst this
    exact hc i
  obtain ⟨i, hi⟩ := this
  refine ⟨Matrix.of fun _ l => if l = i then 1 else 0, W i 0, hi, ?_⟩
  ext a b
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst ha hb
  simp [Matrix.mul_apply]

end basic
end PhiModuleTheory.C.LineBundlePushout
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C.RankInductionStep
open PhiModuleTheory.C PhiModuleTheory.C.T PhiModuleTheory.C.BundleHomSections PhiModuleTheory.C.QuotientKernelLine PhiModuleTheory.C.RankInductionFirstCase PhiModuleTheory.C.LineBundlePushout

section basic
variable {p : ℕ} {F : Type} [NormedField F] {A : AnnulusRings p F}

theorem loOne (hI : A.HasIndexTheory) : A.lo1 (1 : A.B1) = 0 := by
  have := hI.dom1
  have h := hI.s1.lo_mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  unfold AnnulusRings.lo1
  omega

theorem dualDeg (hI : A.HasIndexTheory) {k : ℕ} {𝒦 : Matrix (Fin k) (Fin k) A.B1} (hu : IsUnit 𝒦.det) :
    IsUnit ((𝒦⁻¹)ᵀ).det ∧ A.phiModuleDegree (𝒦⁻¹)ᵀ = - A.phiModuleDegree 𝒦 := by
  have := hI.dom1
  have h1 : (𝒦⁻¹).det * 𝒦.det = 1 := by
    rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hu, Matrix.det_one]
  have h0 : (𝒦⁻¹).det ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have h2 : A.lo1 ((𝒦⁻¹).det * 𝒦.det) = A.lo1 (𝒦⁻¹).det + A.lo1 𝒦.det :=
    hI.s1.lo_mul _ _ h0 hu.ne_zero
  rw [h1, loOne hI] at h2
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_transpose]
    exact IsUnit.of_mul_eq_one _ h1
  · unfold AnnulusRings.phiModuleDegree
    rw [Matrix.det_transpose]
    omega

theorem notRank [IsDomain A.B] {n k l : ℕ} {𝒞 : Matrix (Fin 1) (Fin 1) A.B1}
    {M : Matrix (Fin 2) (Fin 2) A.B1} {𝒬 : Matrix (Fin l) (Fin l) A.B1}
    {J : Matrix (Fin 2) (Fin 1) A.B} {Q₂ : Matrix (Fin l) (Fin 2) A.B}
    {u : Matrix (Fin 1) (Fin k) A.B} {R : Matrix (Fin k) (Fin n) A.B}
    {I : Matrix (Fin n) (Fin k) A.B} {Q : Matrix (Fin 1) (Fin n) A.B}
    {S : Matrix (Fin n) (Fin 1) A.B}
    (hs : A.IsShortExactPhiModules 𝒞 M 𝒬 J Q₂) (h : Q₂ * twoRows (u * R) Q = 0) (hRI : R * I = 1)
    (hQS : Q * S = 1) (hQI : Q * I = 0) : u = 0 := by
  obtain ⟨-, -, R₂, S₂, -, -, -, -, hid⟩ := hs
  obtain ⟨Y, hT⟩ : ∃ Y : Matrix (Fin 1) (Fin n) A.B, twoRows (u * R) Q = J * Y := by
    refine ⟨R₂ * twoRows (u * R) Q, ?_⟩
    calc twoRows (u * R) Q = (J * R₂ + S₂ * Q₂) * twoRows (u * R) Q := by
          rw [hid, Matrix.one_mul]
      _ = J * (R₂ * twoRows (u * R) Q) + S₂ * (Q₂ * twoRows (u * R) Q) := by
          rw [Matrix.add_mul]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_zero, add_zero]
  have hP : u * R = J 0 0 • Y := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have := congrFun (congrFun hT 0) j
    simpa [twoRows, Matrix.mul_apply] using this
  have hQ : Q = J 1 0 • Y := by
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have := congrFun (congrFun hT 1) j
    simpa [twoRows, Matrix.mul_apply] using this
  have h1 : J 1 0 • (Y * S) = 1 := by
    rw [← Matrix.smul_mul, ← hQ]
    exact hQS
  have hb : J 1 0 ≠ 0 := by
    intro hb
    rw [hb, zero_smul] at h1
    exact zero_ne_one h1
  have h2 : J 1 0 • (Y * I) = 0 := by
    rw [← Matrix.smul_mul, ← hQ]
    exact hQI
  have h3 : Y * I = 0 := by
    ext i j
    have := congrFun (congrFun h2 i) j
    simpa [hb] using this
  calc u = u * R * I := by rw [Matrix.mul_assoc, hRI, Matrix.mul_one]
    _ = J 0 0 • (Y * I) := by rw [hP, Matrix.smul_mul]
    _ = 0 := by rw [h3, smul_zero]

end basic

section main
variable {p : ℕ} [Fact p.Prime] {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem dualSec {A : AnnulusRings p F} (hI : A.HasIndexTheory) (hO : PhiModuleDegreeProperties p F A) {k : ℕ} (hk : 0 < k)
    (hU : Upto p F (k + 1)) {𝒦 : AnnulusSquareMatrix A k} (h𝒦 : IsUnit 𝒦.det) {c : ℤ}
    (hc : 0 ≤ - A.phiModuleDegree 𝒦 + k * c) :
    ∃ u : Matrix (Fin 1) (Fin k) A.B, u ≠ 0 ∧ A.Homo 𝒦 (A.line c) u := by
  obtain ⟨h1, h2⟩ := dualDeg hI h𝒦
  obtain ⟨t1, t2⟩ := hO.twist k (𝒦⁻¹)ᵀ c h1
  obtain ⟨x, hx0, hx⟩ := hU k (by omega) A _ hk t1 (by rw [t2, h2]; exact hc)
  obtain ⟨W, hW0, hW⟩ := homoOfSect (sectTwist.1 hx) hx0
  exact ⟨Wᵀ, fun h => hW0 (Matrix.transpose_eq_zero.1 h), homoDual h𝒦 hW⟩

theorem caseTwo {A : AnnulusRings p F} (hI : A.HasIndexTheory) (hO : PhiModuleDegreeProperties p F A) (hK : TKeyM p F) {k n : ℕ}
    {𝒦 : AnnulusSquareMatrix A k} {𝒜 : AnnulusSquareMatrix A n} {I : Matrix (Fin n) (Fin k) A.B}
    {Q : Matrix (Fin 1) (Fin n) A.B} {d : ℤ}
    (hmin : ∀ (d' : ℤ) (U : Matrix (Fin 1) (Fin n) A.B), U ≠ 0 → A.Homo 𝒜 (A.line d') U → d ≤ d')
    (hs : A.IsShortExactPhiModules 𝒦 𝒜 (A.line d) I Q) {u : Matrix (Fin 1) (Fin k) A.B} (hu0 : u ≠ 0)
    (hu : A.Homo 𝒦 (A.line (d - 2)) u) : False := by
  have := hI.dom
  have := hI.dom1
  obtain ⟨hIh, hQ, R, S, hRI, hQS, hQI, hRS, hid⟩ := hs
  obtain ⟨β, hT⟩ := pushHomo hIh hQ hu hRI hid
  have hdet : (!![A.pw (-(d - 2)), β; 0, A.pw (-d)] : AnnulusSquareMatrix A 2).det =
      (A.line (d - 2 + d)).det := by
    have h1 : A.pw (-(d - 2 + d)) = A.pw (-(d - 2)) * A.pw (-d) := by
      rw [← uniformizerPow_add_eq_mul]
      congr 1
      ring
    have h2 : (A.line (d - 2 + d)).det = A.pw (-(d - 2 + d)) := by
      rw [AnnulusRings.line, Matrix.det_diagonal, Fin.prod_univ_one]
    rw [h2, h1, Matrix.det_fin_two_of]
    ring
  have hMu : IsUnit (!![A.pw (-(d - 2)), β; 0, A.pw (-d)] : AnnulusSquareMatrix A 2).det := by
    rw [hdet]
    exact (hO.line _).1
  have hMd : A.phiModuleDegree (!![A.pw (-(d - 2)), β; 0, A.pw (-d)] : AnnulusSquareMatrix A 2) = d - 2 + d := by
    unfold AnnulusRings.phiModuleDegree
    rw [hdet]
    exact (hO.line _).2
  obtain ⟨x, hx0, hx⟩ := hK A 1 2 _ _ _ one_pos (twistSES (A.pw (d - 1) * β))
  rw [← twistEq] at hx
  obtain ⟨W, hW0, hW⟩ := homoOfSect (sectTwist.1 hx) hx0
  obtain ⟨J', δ, hδ, hJ⟩ := leftInv hW0
  obtain ⟨l, 𝒞, 𝒬, J, V, Q₂, hc, hq, hses, hV, -, hVd⟩ :=
    hO.sat 1 2 (A.line (d - 1)) _ W J' δ (hO.line _).1 hMu hW hδ hJ
  obtain ⟨h2, -, h3⟩ := hO.add 1 2 l 𝒞 _ 𝒬 J Q₂ hc hq hses
  obtain rfl : l = 1 := by omega
  have hle := (hO.dle 1 _ _ V (hO.line _).1 hc hV hVd).1
  rw [(hO.line _).2] at hle
  obtain ⟨Uq, hUq, hUqh⟩ := hO.one 𝒬 hq
  have hq1 : Uq * Uq⁻¹ = 1 := Matrix.mul_nonsing_inv Uq hUq
  have hq2 : Uq⁻¹ * Uq = 1 := Matrix.nonsing_inv_mul Uq hUq
  have hne : Q₂ * twoRows (u * R) Q ≠ 0 := fun h => hu0 (notRank hses h hRI hQS hQI)
  have hY : Uq⁻¹ * (Q₂ * twoRows (u * R) Q) ≠ 0 := by
    intro h
    apply hne
    calc Q₂ * twoRows (u * R) Q = Uq * (Uq⁻¹ * (Q₂ * twoRows (u * R) Q)) := by
          rw [← Matrix.mul_assoc, hq1, Matrix.one_mul]
      _ = 0 := by rw [h, Matrix.mul_zero]
  have hd := hmin _ _ hY (homoComp (homoComp hT hses.2.1) (homoInv hUqh hq1 hq2))
  rw [hMd] at h3
  omega

theorem caseRank {A : AnnulusRings p F} (hI : A.HasIndexTheory) (hO : PhiModuleDegreeProperties p F A) (hL : LineBundleCohomology p F A)
    {𝒜 : AnnulusSquareMatrix A 1} (h𝒜 : IsUnit 𝒜.det) (hd : 0 ≤ A.phiModuleDegree 𝒜) : ∃ x, x ≠ 0 ∧ A.Sect 𝒜 0 x := by
  have := hI.dom
  have := hI.dom1
  obtain ⟨U, hU, hUh⟩ := hO.one 𝒜 h𝒜
  obtain ⟨f, hf, hff⟩ := hL.ex _ hd
  have hs : A.Sect (A.line (A.phiModuleDegree 𝒜)) 0 (fun _ => f) := by
    unfold AnnulusRings.Sect
    funext i
    simp only [AnnulusRings.line, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, neg_zero, power_zero_eq_one,
      one_mul, hff]
    rw [← mul_assoc, mul_comm (A.pw _), power_mul_power_neg, one_mul]
  have h0 : (fun _ => f : Fin 1 → A.B) ≠ 0 := by
    intro h
    have hf0 : f = 0 := congrFun h 0
    rw [hf0, map_zero] at hf
    exact not_isUnit_zero hf
  obtain ⟨W, hW0, hW⟩ := homoOfSect hs h0
  refine sectOfHomo (homoComp hW hUh) (mulNe (I' := U⁻¹) (δ := 1) ?_ one_ne_zero hW0)
  rw [Matrix.nonsing_inv_mul U hU, one_smul]

theorem exists_ne_zero_section_of_degree_nonneg (h1 : AnnulusIndexTheory p F) (h2 : LineBundleCohomologyTheorem p F) (h3 : LineSlopesBounded p F) (h4 : PhiModuleDegreeTheorem p F) (h5 : PushforwardBaseChangeTheorem p F)
    (h6 : RootExtensionExists p F) (h8 : TKeyM p F) {n : ℕ} (hU : Upto p F n) (A : AnnulusRings p F) (𝒜 : AnnulusSquareMatrix A n)
    (hn : 0 < n) (h𝒜 : IsUnit 𝒜.det) (hdeg : 0 ≤ A.phiModuleDegree 𝒜) : ∃ x, x ≠ 0 ∧ A.Sect 𝒜 0 x := by
  have := (h1 A).dom
  by_cases hn1 : n = 1
  · subst hn1
    exact caseRank (h1 A) (h4 A) (h2 A) h𝒜 hdeg
  obtain ⟨b, -, hb, hex⟩ := h3 A n 𝒜 h𝒜
  obtain ⟨d, ⟨U₀, hU₀, hU₀h⟩, hmin'⟩ := Int.exists_least_of_bdd
    (P := fun d => ∃ U : Matrix (Fin 1) (Fin n) A.B, U ≠ 0 ∧ A.Homo 𝒜 (A.line d) U)
    ⟨-(b : ℤ), fun z ⟨U, h, h'⟩ => hb z U h h'⟩ ⟨b, (hex hn).2⟩
  have hmin : ∀ (d' : ℤ) (U : Matrix (Fin 1) (Fin n) A.B), U ≠ 0 →
      A.Homo 𝒜 (A.line d') U → d ≤ d' := fun d' U h h' => hmin' d' ⟨U, h, h'⟩
  obtain ⟨U, T, hUh, hT⟩ := quotLine (h1 A) (h4 A) h𝒜 hU₀ hU₀h hmin
  obtain ⟨k, 𝒦, I, h𝒦, hs, hnk, hdg⟩ := kerLine (h4 A) h𝒜 hUh hT
  have hk : 0 < k := by omega
  subst hnk
  by_cases hD : 0 ≤ A.phiModuleDegree 𝒦
  · obtain ⟨x, hx0, hx⟩ := hU k (by omega) A 𝒦 hk h𝒦 hD
    exact exists_section_of_sub_section hs hx hx0
  by_cases hd1 : d = 1
  · subst hd1
    exact caseOne h1 h4 h5 h6 h8 hk hU h𝒦 (by omega) hs
  · exfalso
    have hd2 : 0 ≤ d - 2 := by omega
    have hk' : (0 : ℤ) ≤ k := by omega
    obtain ⟨u, hu0, hu⟩ := dualSec (c := d - 2) (h1 A) (h4 A) hk hU h𝒦
      (by nlinarith [mul_nonneg hk' hd2])
    exact caseTwo (h1 A) (h4 A) h8 hmin hs hu0 hu

end main
end PhiModuleTheory.C.RankInductionStep

namespace PhiModuleTheory.C
open PhiModuleTheory.C.RankInductionStep

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
  [IsAlgClosed F] [CharP F p]

theorem tSn (h1 : T.AnnulusIndexTheory p F) (h2 : T.LineBundleCohomologyTheorem p F) (h3 : T.LineSlopesBounded p F) (h4 : T.PhiModuleDegreeTheorem p F)
    (h5 : T.PushforwardBaseChangeTheorem p F) (h6 : T.RootExtensionExists p F) (_h7 : T.RootExtensionRefl p F) (h8 : T.TKeyM p F) :
    T.PhiModuleRankStatement p F := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A 𝒜 hn hu hd
    exact exists_ne_zero_section_of_degree_nonneg h1 h2 h3 h4 h5 h6 h8 (fun m hm A 𝒜 => ih m hm A 𝒜) A 𝒜 hn hu hd

end PhiModuleTheory.C
end
