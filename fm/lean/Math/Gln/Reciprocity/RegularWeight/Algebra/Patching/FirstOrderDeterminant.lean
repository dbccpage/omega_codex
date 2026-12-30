import Mathlib
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionToGalois
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.Algebra.LiftingAlgebra.Dilation
section

open Polynomial Matrix

noncomputable section
namespace NormFunctor.FirstOrderDeterminant

lemma prod_eps {T ι : Type} [CommRing T] [DecidableEq ι] {ε : T} (hε : ε * ε = 0) (s : Finset ι)
    (a b : ι → T) :
    ∏ i ∈ s, (a i + ε * b i) = ∏ i ∈ s, a i + ε * ∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk, ih, Finset.erase_insert hk]
    have e : ∀ i ∈ s, b i * ∏ j ∈ (insert k s).erase i, a j = a k * (b i * ∏ j ∈ s.erase i, a j) := by
      intro i hi
      have hik : k ≠ i := fun h => hk (h ▸ hi)
      rw [Finset.erase_insert_of_ne hik, Finset.prod_insert (fun h => hk (Finset.mem_of_mem_erase h))]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    linear_combination (b k * ∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j) * hε

lemma det_eps {T n : Type} [CommRing T] [Fintype n] [DecidableEq n] {ε : T} (hε : ε * ε = 0)
    (A B : Matrix n n T) : (A + ε • B).det = A.det + ε * (A.adjugate * B).trace := by
  have h1 : ∀ σ : Equiv.Perm n, ∏ i, (A + ε • B) (σ i) i =
      ∏ i, A (σ i) i + ε * ∑ i, B (σ i) i * ∏ j ∈ Finset.univ.erase i, A (σ j) j := fun σ => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact prod_eps hε _ _ _
  have h2 : (A.adjugate * B).trace = ∑ i, (A.updateCol i (fun k => B k i)).det := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    simp [Matrix.mulVec, dotProduct]
  have h3 : ∀ i, (A.updateCol i (fun k => B k i)).det =
      ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • (B (σ i) i * ∏ j ∈ Finset.univ.erase i, A (σ j) j) :=
    fun i => by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Matrix.updateCol_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]
  rw [Matrix.det_apply, Matrix.det_apply, h2]
  simp only [h1, h3, smul_add, Finset.sum_add_distrib, ← mul_smul_comm, ← Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]

variable {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]

def gsm (Ψ : Matrix n n R) (i : ℕ) : Matrix n n R[X] :=
  ∑ k ∈ Finset.range i, Matrix.scalar n (X : R[X]) ^ k * ((C : R →+* R[X]).mapMatrix Ψ) ^ (i - 1 - k)

def charmatrixAdjugatePolynomial (Ψ : Matrix n n R) : Matrix n n R[X] :=
  ∑ i ∈ Finset.range (Fintype.card n + 1), C (Ψ.charpoly.coeff i) • gsm Ψ i

lemma natDeg_lt (Ψ : Matrix n n R) : Ψ.charpoly.natDegree < Fintype.card n + 1 := by
  rcases subsingleton_or_nontrivial R with h | h
  · rw [Subsingleton.elim Ψ.charpoly 0]; simp
  · rw [charpoly_natDegree_eq_dim]; omega

lemma trace_mapMatrix_C (M : Matrix n n R) : ((C : R →+* R[X]).mapMatrix M).trace = C M.trace := by
  simp [Matrix.trace]

lemma charmatrixAdjugatePolynomial_mul_charmatrix (Ψ : Matrix n n R) : charmatrixAdjugatePolynomial Ψ * charmatrix Ψ = Ψ.charpoly • (1 : Matrix n n R[X]) := by
  have hc : Commute (Matrix.scalar n (X : R[X])) ((C : R →+* R[X]).mapMatrix Ψ) :=
    Matrix.scalar_commute _ (fun r => Commute.all _ r) _
  have e1 : ∀ i, gsm Ψ i * charmatrix Ψ =
      Matrix.scalar n (X : R[X]) ^ i - ((C : R →+* R[X]).mapMatrix Ψ) ^ i := fun i => by
    rw [charmatrix]; exact hc.geom_sum₂_mul i
  simp only [charmatrixAdjugatePolynomial, Finset.sum_mul, smul_mul_assoc, e1, smul_sub, Finset.sum_sub_distrib]
  have e2 : ∑ i ∈ Finset.range (Fintype.card n + 1), C (Ψ.charpoly.coeff i) • Matrix.scalar n (X : R[X]) ^ i =
      Ψ.charpoly • (1 : Matrix n n R[X]) := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_pow,
      Matrix.diagonal_apply, Pi.pow_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · simp only [mul_one]; exact (as_sum_range_C_mul_X_pow' _ (natDeg_lt Ψ)).symm
    · simp
  have e3 : ∑ i ∈ Finset.range (Fintype.card n + 1), C (Ψ.charpoly.coeff i) •
      ((C : R →+* R[X]).mapMatrix Ψ) ^ i = 0 := by
    have h0 := aeval_eq_sum_range' (natDeg_lt Ψ) Ψ
    rw [aeval_self_charpoly] at h0
    refine Matrix.ext fun a b => ?_
    have := congrArg (fun M : Matrix n n R => C (M a b)) h0
    simp only [Matrix.zero_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_zero, map_sum,
      map_mul] at this ⊢
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_pow, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [e2, e3, sub_zero]

lemma adj_eq (Ψ : Matrix n n R) : adjugate (charmatrix Ψ) = charmatrixAdjugatePolynomial Ψ := by
  have h1 := charmatrixAdjugatePolynomial_mul_charmatrix Ψ
  have h2 : charmatrix Ψ * adjugate (charmatrix Ψ) = Ψ.charpoly • (1 : Matrix n n R[X]) := by
    rw [mul_adjugate]; rfl
  have h3 : adjugate (charmatrix Ψ) * charmatrix Ψ = Ψ.charpoly • (1 : Matrix n n R[X]) := by
    rw [adjugate_mul]; rfl
  have h4 : Ψ.charpoly • (charmatrixAdjugatePolynomial Ψ - adjugate (charmatrix Ψ)) = 0 := by
    calc Ψ.charpoly • (charmatrixAdjugatePolynomial Ψ - adjugate (charmatrix Ψ))
        = (charmatrixAdjugatePolynomial Ψ - adjugate (charmatrix Ψ)) * (charmatrix Ψ * adjugate (charmatrix Ψ)) := by
          rw [h2, Matrix.mul_smul, mul_one]
      _ = (charmatrixAdjugatePolynomial Ψ * charmatrix Ψ - adjugate (charmatrix Ψ) * charmatrix Ψ) * adjugate (charmatrix Ψ) := by
          rw [sub_mul, sub_mul, mul_assoc, mul_assoc]
      _ = 0 := by rw [h1, h3, sub_self, zero_mul]
  refine Matrix.ext fun a b => ?_
  have := congrFun (congrFun h4 a) b
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.zero_apply] at this
  exact (sub_eq_zero.1 ((Matrix.charpoly_monic Ψ).mul_right_eq_zero_iff.1 this)).symm

lemma tr_adj_mul (Ψ Z : Matrix n n R) (h : ∀ j : ℕ, (Ψ ^ j * Z).trace = 0) :
    (adjugate (charmatrix Ψ) * (C : R →+* R[X]).mapMatrix Z).trace = 0 := by
  rw [adj_eq, charmatrixAdjugatePolynomial, Finset.sum_mul, trace_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [smul_mul_assoc, trace_smul, gsm, Finset.sum_mul, trace_sum, Finset.sum_eq_zero, smul_zero]
  intro k _
  rw [mul_assoc, ← map_pow (Matrix.scalar n), Matrix.scalar_apply, ← smul_eq_diagonal_mul, trace_smul,
    ← map_pow, ← map_mul, trace_mapMatrix_C, h, map_zero, smul_zero]

lemma tr_adj (Ψ : Matrix n n R) : (adjugate (charmatrix Ψ)).trace = derivative Ψ.charpoly := by
  let ε : DualNumber R[X] := DualNumber.eps
  have hε : ε * ε = 0 := DualNumber.eps_mul_eps
  have hε2 : ε ^ 2 = 0 := by rw [pow_two, hε]
  let ι : R[X] →ₐ[R] DualNumber R[X] := TrivSqZeroExt.inlAlgHom R R[X] R[X]
  let φ : R[X] →ₐ[R] DualNumber R[X] := aeval (ι X + ε)
  have hC : ∀ r : R, φ (C r) = ι (C r) := fun r => by
    rw [aeval_C]; exact (ι.commutes r).symm
  have e1 : (charmatrix Ψ).map φ = (charmatrix Ψ).map ι + ε • (1 : Matrix n n (DualNumber R[X])) := by
    refine Matrix.ext fun a b => ?_
    by_cases h : a = b
    · subst h
      simp only [Matrix.map_apply, charmatrix_apply_eq, map_sub, hC, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, φ, aeval_X]
      ring
    · simp only [Matrix.map_apply, charmatrix_apply_ne _ _ _ h, map_neg, hC, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply_ne h, smul_eq_mul, mul_zero, add_zero]
  have e2 : φ Ψ.charpoly = ι Ψ.charpoly + ι (derivative Ψ.charpoly) * ε := by
    simp only [φ]
    rw [aeval_add_of_sq_eq_zero _ _ _ hε2, aeval_algHom_apply, aeval_algHom_apply, aeval_X_left_apply,
      aeval_X_left_apply]
  have e3 : φ Ψ.charpoly = ι Ψ.charpoly + ε * ι (adjugate (charmatrix Ψ)).trace := by
    have h1 : φ Ψ.charpoly = ((charmatrix Ψ).map φ).det := RingHom.map_det φ.toRingHom _
    have h2 : ι Ψ.charpoly = ((charmatrix Ψ).map ι).det := RingHom.map_det ι.toRingHom _
    have h3 : ((charmatrix Ψ).map ι).adjugate = (adjugate (charmatrix Ψ)).map ι :=
      (RingHom.map_adjugate ι.toRingHom _).symm
    have h4 : ι (adjugate (charmatrix Ψ)).trace = ((adjugate (charmatrix Ψ)).map ι).trace := by
      simp [Matrix.trace, map_sum]
    rw [h1, e1, det_eps hε, mul_one, h2, h3, h4]
  have := congrArg TrivSqZeroExt.snd (e2.symm.trans e3)
  simpa [ι, ε, DualNumber.snd_mul, TrivSqZeroExt.inlAlgHom_apply] using this.symm

end NormFunctor.FirstOrderDeterminant
end
end
section

open Polynomial Matrix

noncomputable section
namespace NormFunctor.NilpotentPerturbation

variable {R : Type} [CommRing R]

lemma pow_add_nil {B : Type} [Ring B] {x y : B} (hc : x * y = y * x) (hy : y * y = 0) :
    ∀ k : ℕ, (x + y) ^ (k + 1) = x ^ (k + 1) + ((k + 1 : ℕ) : B) * (x ^ k * y)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_add_nil hc hy k]
    have e1 : x ^ k * y * x = x ^ (k + 1) * y := by
      rw [mul_assoc, ← hc, ← mul_assoc, pow_succ]
    have e2 : x ^ k * y * y = 0 := by rw [mul_assoc, hy, mul_zero]
    have e3 : ((k + 1 : ℕ) : B) * (x ^ k * y) * x = ((k + 1 : ℕ) : B) * (x ^ (k + 1) * y) := by
      rw [mul_assoc, e1]
    have e4 : ((k + 1 : ℕ) : B) * (x ^ k * y) * y = 0 := by rw [mul_assoc, e2, mul_zero]
    rw [add_mul, mul_add, mul_add, e3, e4, add_zero, ← pow_succ]
    push_cast
    simp only [add_mul, one_mul]
    abel

lemma aeval_add_nil {B : Type} [Ring B] [Algebra R B] {x y : B} (hc : x * y = y * x) (hy : y * y = 0)
    (p : R[X]) : aeval (x + y) p = aeval x p + aeval x (derivative p) * y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]; abel
  | monomial k r =>
    rcases k with _ | k
    · simp
    · rw [aeval_monomial, aeval_monomial, derivative_monomial, aeval_monomial, pow_add_nil hc hy k]
      simp only [Nat.add_sub_cancel, map_mul, map_natCast, mul_add]
      rw [mul_assoc, mul_assoc, ← mul_assoc (((k + 1 : ℕ) : B)), Nat.cast_comm, mul_assoc]

variable {n : Type} [Fintype n] [DecidableEq n]

lemma map_det_cm {S : Type} [CommRing S] (f : R →+* S) (Ψ : Matrix n n R) :
    ((mapRingHom f).mapMatrix (charmatrix Ψ)).det = Ψ.charpoly.map f :=
  (RingHom.map_det (mapRingHom f) (charmatrix Ψ)).symm

lemma map_tr_adj {S : Type} [CommRing S] (f : R →+* S) (Ψ : Matrix n n R) (W : Matrix n n R[X]) :
    (adjugate ((mapRingHom f).mapMatrix (charmatrix Ψ)) * (mapRingHom f).mapMatrix W).trace =
      mapRingHom f (adjugate (charmatrix Ψ) * W).trace := by
  rw [← RingHom.map_adjugate, ← map_mul]
  simp only [Matrix.trace, Matrix.diag, RingHom.mapMatrix_apply, Matrix.map_apply, map_sum]

theorem aeval_derivative_charpoly_mul_eq_zero (Ψ Z : Matrix n n R) (hc : Ψ * Z = Z * Ψ) (h : ∀ j : ℕ, (Ψ ^ j * Z).trace = 0) :
    aeval Ψ (derivative Ψ.charpoly) * Z = 0 := by
  let ε : DualNumber R := DualNumber.eps
  let ι : R →+* DualNumber R := algebraMap R (DualNumber R)
  let φ : Matrix n n R →ₐ[R] Matrix n n (DualNumber R) := (Algebra.ofId R (DualNumber R)).mapMatrix
  have hφ : ∀ (M : Matrix n n R) a b, φ M a b = ι (M a b) := fun M a b => rfl
  let x : Matrix n n (DualNumber R) := φ Ψ
  let y : Matrix n n (DualNumber R) := ε • φ Z
  have ms : ∀ (c : DualNumber R) (M N : Matrix n n (DualNumber R)), M * c • N = c • (M * N) :=
    fun c M N => Matrix.mul_smul M c N
  have sm : ∀ (c : DualNumber R) (M N : Matrix n n (DualNumber R)), c • M * N = c • (M * N) :=
    fun c M N => Matrix.smul_mul c M N
  have pm : ∀ M N : Matrix n n R, φ M * φ N = φ (M * N) := fun M N => (map_mul φ M N).symm
  have hxy : x * y = y * x := by
    simp only [x, y, ms, sm, pm, hc]
  have hyy : y * y = 0 := by
    simp only [y, ms, sm, smul_smul, ε, DualNumber.eps_mul_eps]
    exact zero_smul (DualNumber R) (φ Z * φ Z)
  have hcp : (x + y).charpoly = Ψ.charpoly.map ι := by
    let εT : (DualNumber R)[X] := C ε
    have hεT : εT * εT = 0 := by rw [← C_mul, DualNumber.eps_mul_eps, C_0]
    let A := (mapRingHom ι).mapMatrix (charmatrix Ψ)
    let B : Matrix n n (DualNumber R)[X] := -((mapRingHom ι).mapMatrix ((C : R →+* R[X]).mapMatrix Z))
    have e1 : charmatrix (x + y) = A + εT • B := by
      refine Matrix.ext fun a b => ?_
      by_cases hab : a = b
      · subst hab
        simp only [charmatrix_apply_eq, A, B, εT, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
          Matrix.neg_apply, x, y, hφ, smul_eq_mul, coe_mapRingHom, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C, RingHom.mapMatrix_apply, C_add, C_mul]
        ring
      · simp only [charmatrix_apply_ne _ _ _ hab, A, B, εT, Matrix.add_apply, Matrix.smul_apply,
          Matrix.map_apply, Matrix.neg_apply, x, y, hφ, smul_eq_mul, coe_mapRingHom, Polynomial.map_neg,
          Polynomial.map_C, RingHom.mapMatrix_apply, C_add, C_mul]
        ring
    have e2 : (adjugate A * B).trace = 0 := by
      have mn : ∀ M N : Matrix n n (DualNumber R)[X], (M * -N).trace = -(M * N).trace :=
        fun M N => (congrArg Matrix.trace (Matrix.mul_neg M N)).trans (trace_neg _)
      simp only [B, mn, A]
      have nz : ∀ t : (DualNumber R)[X], t = 0 → -t = 0 := fun t ht => by
        rw [ht]; exact @neg_zero (DualNumber R)[X] _
      refine nz _ ?_
      rw [map_tr_adj, FirstOrderDeterminant.tr_adj_mul Ψ Z h, map_zero]
    rw [charpoly, e1, FirstOrderDeterminant.det_eps hεT, e2, mul_zero, add_zero]
    exact map_det_cm ι Ψ
  have hch := aeval_self_charpoly (x + y)
  rw [hcp, aeval_map_algebraMap, aeval_add_nil hxy hyy] at hch
  simp only [x, aeval_algHom_apply, aeval_self_charpoly, map_zero, zero_add, y, ms,
    pm] at hch
  refine Matrix.ext fun a b => ?_
  have h2 := congrFun (congrFun hch a) b
  rw [Matrix.smul_apply, hφ, smul_eq_mul, Matrix.zero_apply] at h2
  have := congrArg TrivSqZeroExt.snd h2
  simpa [ε, ι, DualNumber.snd_mul, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl] using this

end NormFunctor.NilpotentPerturbation
end
end
section

open Polynomial Matrix

noncomputable section
namespace NormFunctor.SplitCharacteristicPolynomial

variable {R : Type} [CommRing R] {m : ℕ}

def pP (a : Fin m → R) (s : Fin m) : R[X] := ∏ j ∈ Finset.univ.erase s, (X - C (a j))
def dd (a : Fin m → R) (s : Fin m) : R := ∏ j ∈ Finset.univ.erase s, (a s - a j)

lemma chi_eq (a : Fin m → R) (s : Fin m) : ∏ j, (X - C (a j)) = (X - C (a s)) * pP a s :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ s)).symm

lemma eval_pP_eq_ite (a : Fin m → R) (s u : Fin m) : (pP a s).eval (a u) = if u = s then dd a s else 0 := by
  unfold pP dd
  rw [eval_prod]
  split_ifs with h
  · subst h; simp
  · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h, Finset.mem_univ u⟩) (by simp)

lemma deriv_chi (a : Fin m → R) : derivative (∏ j, (X - C (a j))) = ∑ s, pP a s := by
  rw [derivative_prod_finset]
  simp [pP, derivative_X_sub_C]

lemma map_auxPolynomial {A : Type} [CommRing A] (f : A →+* R) (t : Fin m → A) (s : Fin m) :
    (pP t s).map f = pP (fun j => f (t j)) s := by
  simp [pP, Polynomial.map_prod]

lemma map_aux_naturality {A : Type} [CommRing A] (f : A →+* R) (t : Fin m → A) (s : Fin m) :
    f (dd t s) = dd (fun j => f (t j)) s := by
  simp [dd, map_prod]

section E
variable {a : Fin m → R} {Ψ : Matrix (Fin m) (Fin m) R} (hχ : Ψ.charpoly = ∏ j, (X - C (a j)))
include hχ

lemma aeval_chi : aeval Ψ (∏ j, (X - C (a j))) = 0 := hχ ▸ aeval_self_charpoly Ψ

lemma e_mul_ne {s u : Fin m} (h : s ≠ u) : aeval Ψ (pP a s) * aeval Ψ (pP a u) = 0 := by
  rw [← map_mul]
  have : pP a s * pP a u = (∏ j ∈ (Finset.univ.erase s).erase u, (X - C (a j))) * ∏ j, (X - C (a j)) := by
    rw [chi_eq a u]
    unfold pP
    rw [← Finset.mul_prod_erase (Finset.univ.erase s) _ (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ u⟩)]
    ring
  rw [this, map_mul, aeval_chi hχ, mul_zero]

lemma e_sq (u : Fin m) : aeval Ψ (pP a u) * aeval Ψ (pP a u) = dd a u • aeval Ψ (pP a u) := by
  have hr : (pP a u - C (dd a u)).IsRoot (a u) := by simp [IsRoot, eval_pP_eq_ite]
  have h := mul_divByMonic_eq_iff_isRoot.2 hr
  have e : pP a u * pP a u = dd a u • pP a u +
      ((pP a u - C (dd a u)) /ₘ (X - C (a u))) * ∏ j, (X - C (a j)) := by
    rw [chi_eq a u, smul_eq_C_mul]
    linear_combination (-(pP a u)) * h
  rw [← map_mul, e, map_add, map_smul, map_mul, aeval_chi hχ, mul_zero, add_zero]

lemma psi_e (s : Fin m) : Ψ * aeval Ψ (pP a s) = a s • aeval Ψ (pP a s) := by
  have h := aeval_chi hχ
  rw [chi_eq a s, map_mul, map_sub, aeval_X, aeval_C, sub_mul, sub_eq_zero] at h
  rw [h, Algebra.smul_def]

lemma psi_pow_e (s : Fin m) (j : ℕ) : Ψ ^ j * aeval Ψ (pP a s) = a s ^ j • aeval Ψ (pP a s) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_assoc, ih, Matrix.mul_smul, psi_e hχ, smul_smul, pow_succ', mul_comm]

end E

def adjugatePolynomial (Ψ : Matrix (Fin m) (Fin m) R) (x : R) : R[X] :=
  ∑ i ∈ Finset.range (Fintype.card (Fin m) + 1), Ψ.charpoly.coeff i • ∑ k ∈ Finset.range i, x ^ k • (X : R[X]) ^ (i - 1 - k)

lemma ev_adj (Ψ : Matrix (Fin m) (Fin m) R) (x : R) :
    (evalRingHom x).mapMatrix (adjugate (charmatrix Ψ)) = aeval Ψ (adjugatePolynomial Ψ x) := by
  have hs : (evalRingHom x).mapMatrix (Matrix.scalar (Fin m) (X : R[X])) = x • (1 : Matrix (Fin m) (Fin m) R) := by
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j
    · subst h; simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, h]
  have hΨ : (evalRingHom x).mapMatrix ((C : R →+* R[X]).mapMatrix Ψ) = Ψ := by
    refine Matrix.ext fun i j => ?_; simp
  have hsm : ∀ (r : R) (M : Matrix (Fin m) (Fin m) R[X]),
      (evalRingHom x).mapMatrix (C r • M) = r • (evalRingHom x).mapMatrix M := fun r M => by
    refine Matrix.ext fun i j => ?_; simp
  rw [FirstOrderDeterminant.adj_eq, FirstOrderDeterminant.charmatrixAdjugatePolynomial, adjugatePolynomial]
  simp only [map_sum, hsm, FirstOrderDeterminant.gsm, map_mul, map_pow, hs, hΨ, map_smul, aeval_X, _root_.smul_pow, one_pow,
    smul_mul_assoc, one_mul]

lemma qW_eq_pP_of_charpoly {a : Fin m → R} {Ψ : Matrix (Fin m) (Fin m) R} (hχ : Ψ.charpoly = ∏ j, (X - C (a j)))
    (s : Fin m) : adjugatePolynomial Ψ (a s) = pP a s := by
  have hc : Commute (C (a s)) (X : R[X]) := Commute.all _ _
  have e1 : ∀ i, (∑ k ∈ Finset.range i, a s ^ k • (X : R[X]) ^ (i - 1 - k)) * (C (a s) - X) =
      C (a s) ^ i - X ^ i := fun i => by
    rw [← hc.geom_sum₂_mul i]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_eq_C_mul, C_pow]
  have f1 : ∑ i ∈ Finset.range (Fintype.card (Fin m) + 1), Ψ.charpoly.coeff i • (X : R[X]) ^ i = Ψ.charpoly := by
    conv_rhs => rw [as_sum_range_C_mul_X_pow' Ψ.charpoly (FirstOrderDeterminant.natDeg_lt Ψ)]
    simp only [smul_eq_C_mul]
  have f2 : ∑ i ∈ Finset.range (Fintype.card (Fin m) + 1), Ψ.charpoly.coeff i • C (a s) ^ i =
      C (Ψ.charpoly.eval (a s)) := by
    conv_rhs => rw [eval_eq_sum_range' (FirstOrderDeterminant.natDeg_lt Ψ)]
    simp only [map_sum, C_mul, C_pow, smul_eq_C_mul]
  have f3 : Ψ.charpoly.eval (a s) = 0 := by rw [hχ, chi_eq a s]; simp
  have e2 : adjugatePolynomial Ψ (a s) * (C (a s) - X) = -(∏ j, (X - C (a j))) := by
    simp only [adjugatePolynomial, Finset.sum_mul, smul_mul_assoc, e1, smul_sub, Finset.sum_sub_distrib]
    rw [f1, f2, f3, C_0, zero_sub, hχ]
  have e3 : (adjugatePolynomial Ψ (a s) - pP a s) * (X - C (a s)) = 0 := by
    have : (adjugatePolynomial Ψ (a s) - pP a s) * (X - C (a s)) = -(adjugatePolynomial Ψ (a s) * (C (a s) - X)) - (X - C (a s)) * pP a s := by
      ring
    rw [this, e2, chi_eq a s]; ring
  exact sub_eq_zero.1 ((monic_X_sub_C (a s)).mul_left_eq_zero_iff.1 e3)

lemma tr_e {a : Fin m → R} {Ψ : Matrix (Fin m) (Fin m) R} (hχ : Ψ.charpoly = ∏ j, (X - C (a j)))
    (s : Fin m) : (aeval Ψ (pP a s)).trace = dd a s := by
  rw [← qW_eq_pP_of_charpoly hχ, ← ev_adj]
  have : ((evalRingHom (a s)).mapMatrix (adjugate (charmatrix Ψ))).trace =
      eval (a s) (adjugate (charmatrix Ψ)).trace := by
    simp [Matrix.trace, eval_finset_sum]
  rw [this, FirstOrderDeterminant.tr_adj, hχ, deriv_chi, eval_finset_sum, Finset.sum_eq_single s]
  · rw [eval_pP_eq_ite, if_pos rfl]
  · intro u _ hu; rw [eval_pP_eq_ite, if_neg (Ne.symm hu)]
  · simp

end NormFunctor.SplitCharacteristicPolynomial
end
end
section

open Polynomial Matrix

noncomputable section
namespace NormFunctor.LagrangeTraceIdentity
open NormFunctor.SplitCharacteristicPolynomial

variable {R : Type} [CommRing R] {m : ℕ}

lemma sum_lagrange_pP_eq_C_prod {A : Type} [CommRing A] [IsDomain A] (hm : 0 < m) (t : Fin m → A)
    (ht : Function.Injective t) :
    ∑ s, C (∏ u ∈ Finset.univ.erase s, dd t u) * pP t s = C (∏ s, dd t s) := by
  rw [← sub_eq_zero]
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ht
  · intro v
    rw [eval_sub, eval_finset_sum, eval_C, Finset.sum_eq_single v]
    · rw [eval_mul, eval_C, eval_pP_eq_ite, if_pos rfl, Finset.prod_erase_mul _ _ (Finset.mem_univ v), sub_self]
    · intro s _ hs; rw [eval_mul, eval_pP_eq_ite, if_neg (Ne.symm hs), mul_zero]
    · simp
  · rw [Fintype.card_fin]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
    rw [natDegree_C, Nat.max_zero]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := m - 1) fun s _ => ?_) (by omega)
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun j _ => natDegree_X_sub_C_le _).trans ?_
    simp [Finset.card_erase_of_mem]

lemma lagrange_sum_smul_aeval_eq_smul_one {A : Type} [CommRing A] [IsDomain A] (f : A →+* R) (hm : 0 < m) (t : Fin m → A)
    (ht : Function.Injective t) (Ψ : Matrix (Fin m) (Fin m) R) :
    ∑ s, f (∏ u ∈ Finset.univ.erase s, dd t u) • aeval Ψ (pP (fun j => f (t j)) s) =
      f (∏ s, dd t s) • (1 : Matrix (Fin m) (Fin m) R) := by
  have h := congrArg (fun p => aeval Ψ (p.map f)) (sum_lagrange_pP_eq_C_prod hm t ht)
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, map_auxPolynomial, map_sum, map_mul,
    aeval_C] at h
  rw [Algebra.algebraMap_eq_smul_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Algebra.smul_def]

theorem key {A : Type} [CommRing A] [IsDomain A] (f : A →+* R) (t : Fin m → A) (ht : Function.Injective t)
    (Ψ Z : Matrix (Fin m) (Fin m) R) (hχ : Ψ.charpoly = ∏ j, (X - C (f (t j)))) (hc : Ψ * Z = Z * Ψ)
    (h : ∀ j : ℕ, (Ψ ^ j * Z).trace = 0) : f (∏ s, dd t s) ^ 2 • Z = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Matrix.ext fun i => i.elim0
  have h0 := NilpotentPerturbation.aeval_derivative_charpoly_mul_eq_zero Ψ Z hc h
  rw [hχ, deriv_chi, map_sum] at h0
  have ann : ∀ u, f (dd t u) • (aeval Ψ (pP (fun j => f (t j)) u) * Z) = 0 := fun u => by
    have := congrArg (aeval Ψ (pP (fun j => f (t j)) u) * ·) h0
    simp only [mul_zero, ← mul_assoc, Finset.mul_sum, Finset.sum_mul] at this
    rw [Finset.sum_eq_single u, e_sq hχ, Matrix.smul_mul, ← map_aux_naturality] at this
    · exact this
    · intro s _ hs; rw [e_mul_ne hχ (Ne.symm hs), zero_mul]
    · simp
  have hDZ : f (∏ s, dd t s) • Z =
      ∑ s, f (∏ u ∈ Finset.univ.erase s, dd t u) • (aeval Ψ (pP (fun j => f (t j)) s) * Z) := by
    rw [← Matrix.one_mul Z, ← Matrix.smul_mul, ← lagrange_sum_smul_aeval_eq_smul_one f hm t ht Ψ, Finset.sum_mul]
    simp only [Matrix.smul_mul, Matrix.one_mul]
  rw [pow_two, mul_smul, hDZ, Finset.smul_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [smul_comm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s), map_mul, mul_smul,
    smul_comm (f (dd t s)) (f (∏ x ∈ Finset.univ.erase s, dd t x)), ann, smul_zero, smul_zero]

theorem mul_trace_pow_eq_mul_sum_pow {A : Type} [CommRing A] [IsDomain A] (f : A →+* R) (t : Fin m → A) (ht : Function.Injective t)
    (Ψ : Matrix (Fin m) (Fin m) R) (hχ : Ψ.charpoly = ∏ j, (X - C (f (t j)))) (k : ℕ) :
    f (∏ s, dd t s) * (Ψ ^ k).trace = f (∏ s, dd t s) * ∑ s, f (t s) ^ k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Matrix.trace]
  have e1 : f (∏ s, dd t s) * (Ψ ^ k).trace = (Ψ ^ k * (f (∏ s, dd t s) • (1 : Matrix (Fin m) (Fin m) R))).trace := by
    rw [Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]
  rw [e1, ← lagrange_sum_smul_aeval_eq_smul_one f hm t ht Ψ, Finset.mul_sum, Finset.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_smul, psi_pow_e hχ, trace_smul, trace_smul, tr_e hχ, ← map_aux_naturality,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ s), map_mul, smul_eq_mul, smul_eq_mul]
  ring

end NormFunctor.LagrangeTraceIdentity
end
end
section

open Polynomial Matrix
open LocalLiftingRing FramedDeformation AutomorphyLiftingStatement

noncomputable section
namespace NormFunctor.LinearTwistLift

lemma lift {l : ℕ} [Fact l.Prime] {E' : Cf l} (D : OE E') (hD : D ≠ 0) : ∃ c : ℕ, ∀ (K : ℕ) (x : Trc E' (K + c)),
    mkT E' (K + c) D * x = 0 → Cmn x (0 : Trc E' K) := by
  have hD' : (D : Ql l) ≠ 0 := fun h => hD (Subtype.ext h)
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hD') (LocalLiftingRing.norm_natCast_coefficientRing_lt_one (E := E'))
  have hdvd : D ∣ (l : OE E') ^ c := LocalLiftingRing.dvd_of_norm hD' (by
    have : (((l : OE E') ^ c : OE E') : Ql l) = ((l : OE E') : Ql l) ^ c := by push_cast; rfl
    rw [this, norm_pow]; exact hc.le)
  obtain ⟨u, hu⟩ := hdvd
  refine ⟨c, fun K x hx => ?_⟩
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨o, rfl, ?_⟩
  change Ideal.Quotient.mk _ D * Ideal.Quotient.mk _ o = 0 at hx
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
  obtain ⟨w, hw⟩ := hx
  change Ideal.Quotient.mk _ o = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine ⟨u * w, mul_left_cancel₀ hD ?_⟩
  rw [hw, pow_add, hu]; ring

theorem twLin : NormFunctor.C.TwLin := by
  intro l _ E' m t hE ht
  let T : Fin m → OE E' := fun s => (t s : OE E')
  have hT : Function.Injective T := fun a b h => ht (Units.ext h)
  let D : OE E' := ∏ s, SplitCharacteristicPolynomial.dd T s
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => Finset.prod_ne_zero_iff.2 fun j hj =>
    sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hj) (hT h).symm
  obtain ⟨c, hc⟩ := lift (D ^ 3) (pow_ne_zero 3 hD)
  refine ⟨c, fun K Φ Ψ τ η hΦΨ hτΦ hχ htr i j => ?_⟩
  set f := mkT E' (K + c) with hf
  have hΨΦ : Ψ * Φ = 1 := mul_eq_one_comm.1 hΦΨ
  have hτΨ : τ * Ψ = Ψ * τ := by
    calc τ * Ψ = Ψ * Φ * (τ * Ψ) := by rw [hΨΦ, Matrix.one_mul]
      _ = Ψ * (Φ * τ) * Ψ := by simp only [mul_assoc]
      _ = Ψ * (τ * Φ) * Ψ := by rw [hτΦ]
      _ = Ψ * τ * (Φ * Ψ) := by simp only [mul_assoc]
      _ = Ψ * τ := by rw [hΦΨ, Matrix.mul_one]
  set Y := τ - (1 + f η • Φ) with hY
  have hχ' : Ψ.charpoly = ∏ j, (X - C (f (T j))) := hχ
  have trΨ : ∀ k, f D * (Ψ ^ k).trace = f D * ∑ s, f ((t s : (OE E')ˣ) : OE E') ^ k := LagrangeTraceIdentity.mul_trace_pow_eq_mul_sum_pow f T hT Ψ hχ'
  have hYΨ : Ψ * Y = Y * Ψ := by
    simp only [hY, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hΨΦ, hΦΨ, hτΨ]
  have hcZ : Ψ * (f D • (Y * Ψ)) = f D • (Y * Ψ) * Ψ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc, hYΨ]
  have hu : ∀ s, f (((t s)⁻¹ : (OE E')ˣ) : OE E') * f (T s) = 1 := fun s => by
    rw [← map_mul, Units.inv_mul, map_one]
  have htrZ : ∀ k : ℕ, (Ψ ^ k * (f D • (Y * Ψ))).trace = 0 := by
    intro k
    have e1 : Ψ ^ k * (Y * Ψ) = τ * Ψ ^ (k + 1) - Ψ ^ (k + 1) - f η • Ψ ^ k := by
      have hc' : Ψ ^ k * τ = τ * Ψ ^ k := ((Commute.pow_right hτΨ k).eq).symm
      simp only [hY, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_sub,
        Matrix.mul_add, Matrix.mul_smul, ← mul_assoc, hc']
      simp only [mul_assoc, ← pow_succ, hΦΨ, Matrix.mul_one]
      abel
    rw [Matrix.mul_smul, e1, trace_smul, trace_sub, trace_sub, trace_smul, htr (k + 1), smul_eq_mul,
      smul_eq_mul]
    have hs : ∀ s, f (1 + η * ((t s)⁻¹ : (OE E')ˣ)) * f ((t s : (OE E')ˣ) : OE E') ^ (k + 1) =
        f ((t s : (OE E')ˣ) : OE E') ^ (k + 1) + f η * f ((t s : (OE E')ˣ) : OE E') ^ k := fun s => by
      rw [map_add, map_one, map_mul, pow_succ]
      linear_combination (f η * f ((t s : (OE E')ˣ) : OE E') ^ k) * hu s
    simp only [hs, Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination (-1 : Trc E' (K + c)) * trΨ (k + 1) + (-(f η)) * trΨ k
  have hk := LagrangeTraceIdentity.key f T hT Ψ (f D • (Y * Ψ)) hχ' hcZ htrZ
  have hY3 : f (D ^ 3) • Y = 0 := by
    have := congrArg (· * Φ) hk
    simp only [Matrix.smul_mul, mul_assoc, hΨΦ, Matrix.mul_one, Matrix.zero_mul, smul_smul] at this
    rw [map_pow, pow_succ]; exact this
  have hYij := congrFun (congrFun hY3 i) j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hYij
  exact hc K _ hYij

end NormFunctor.LinearTwistLift
end
end
section

namespace NormFunctor.C

theorem twLinM : NormFunctor.C.TwLin := NormFunctor.LinearTwistLift.twLin

theorem tame_commutation_holds : NormFunctor.C.TameInertiaCommutesFrobenius := NormFunctor.TameCommutation.tameCom

theorem apprM : NormFunctor.C.Appr := NormFunctor.TameCommutation.appr

end NormFunctor.C
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Filter Topology
open FramedDeformation (BlockMatrix₃ GlobalLiftingData OPt)

noncomputable section
namespace NormFunctor.GramMatrixQuotient
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

section
variable {B₀ : CompleteNoetherianLocalAlgebra E} (X : (ℕ → G) → B₀.R) (Dn : ℕ → Set G) (N : ℕ → Fld) (L L₁ : Fld)
  (σ : G ⧸ Gal L₁ → G) (σ₀ : G) (g : Fin m × Fin m → G)

def ApproxTraceGramMatrix (t : G ⧸ Gal L₁) : Matrix (Fin m × Fin m) (Fin m × Fin m) B₀.R :=
  Matrix.of fun j i => X (ResidueApproximation.near Dn N fun _ => σ t * (g j * g i))
def approxTraceVectorLeft (i : Fin m × Fin m) : B₀.R := X (ResidueApproximation.near Dn N fun _ => σ₀ * g i)
def approxTraceVectorRight (t : G ⧸ Gal L₁) (γ : ℕ → G) (j : Fin m × Fin m) : B₀.R :=
  X (ResidueApproximation.near Dn N (ResidueApproximationSetup.translatedGaloisSeq L L₁ σ σ₀ g t γ j))
def approxAdjugateNumerator (t : G ⧸ Gal L₁) (γ : ℕ → G) : B₀.R :=
  AdjugateTraceBilinear.adjugateBilinear (ApproxTraceGramMatrix X Dn N L₁ σ g t) (approxTraceVectorLeft X Dn N σ₀ g) (approxTraceVectorRight X Dn N L L₁ σ σ₀ g t γ)
end

section
variable {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {q : ℕ} {Q : ℕ → FramedDeformation.TaylorWilesPrimes q} {L₁ : Fld} {Dn : ℕ → Set G}
  {N : ℕ → Fld} {g : Fin m × Fin m → G} {σ₀ : G} {σ : G ⧸ Gal L₁ → G}
  {B₀ : CompleteNoetherianLocalAlgebra E} {X : (ℕ → G) → B₀.R} {z₀ : OPt B₀}

theorem approxTraceGramMatrix_map (S : ResidueApproximationSetup.Setup D U Q L₁ Dn N g σ₀ σ) (hs : FramedDeformation.TrLim U Dn D.R' fun γ => z₀ (X γ))
    (t : G ⧸ Gal L₁) : (ApproxTraceGramMatrix X Dn N L₁ σ g t).map z₀ = BlockTraceMatrixDivision.traceGramMatrix₃ (ResidueApproximationSetup.firstBlockRep D) (σ t) g := by
  refine Matrix.ext fun j i => ?_
  exact (ResidueApproximationSetup.tr_off S hs (ResidueApproximationSetup.coset_mul_mem_and_not_mem S t j i).1 (ResidueApproximationSetup.coset_mul_mem_and_not_mem S t j i).2).symm

theorem aB_map (S : ResidueApproximationSetup.Setup D U Q L₁ Dn N g σ₀ σ) (hs : FramedDeformation.TrLim U Dn D.R' fun γ => z₀ (X γ))
    (i : Fin m × Fin m) : z₀ (approxTraceVectorLeft X Dn N σ₀ g i) = (ResidueApproximationSetup.firstBlockRep D (σ₀ * g i)).trace :=
  (ResidueApproximationSetup.tr_off S hs (ResidueApproximationSetup.auxElement_mem S i).1 (ResidueApproximationSetup.auxElement_mem S i).2).symm

theorem det_map (S : ResidueApproximationSetup.Setup D U Q L₁ Dn N g σ₀ σ) (hs : FramedDeformation.TrLim U Dn D.R' fun γ => z₀ (X γ))
    (t : G ⧸ Gal L₁) : z₀ (ApproxTraceGramMatrix X Dn N L₁ σ g t).det = (BlockTraceMatrixDivision.traceGramMatrix₃ (ResidueApproximationSetup.firstBlockRep D) (σ t) g).det := by
  rw [← approxTraceGramMatrix_map S hs t]
  exact RingHom.map_det (z₀ : B₀.R →+* OE E) _

theorem num_cont {I : Type} [Fintype I] [DecidableEq I] (Γ : Matrix I I (Ql l)) (a : I → Ql l) :
    Continuous fun b : I → Ql l => AdjugateTraceBilinear.adjugateBilinear Γ a b := by
  unfold AdjugateTraceBilinear.adjugateBilinear
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

theorem seed_gen (S : ResidueApproximationSetup.Setup D U Q L₁ Dn N g σ₀ σ) (hs : FramedDeformation.TrLim U Dn D.R' fun γ => z₀ (X γ))
    (γ : ℕ → G) (hγ : ∀ n, γ n ∈ Gal D.L) : ∃ t₀ : OE E,
      (BlockTraceMatrixDivision.traceGramMatrix₃ (ResidueApproximationSetup.firstBlockRep D) (σ (ResidueApproximation.ultrafilterCosetClass U L₁ γ)) g).det * t₀ = z₀ (approxAdjugateNumerator X Dn N D.L L₁ σ σ₀ g (ResidueApproximation.ultrafilterCosetClass U L₁ γ) γ) ∧
      Tendsto (fun n => ((ResidueApproximationSetup.firstBlockRep D (γ n)).trace : Ql l)) U (𝓝 (t₀ : Ql l)) := by
  have hD := S.ok
  have := S.fin
  set t := ResidueApproximation.ultrafilterCosetClass U L₁ γ
  set Γ := BlockTraceMatrixDivision.traceGramMatrix₃ (ResidueApproximationSetup.firstBlockRep D) (σ t) g
  set d : OE E := Γ.det
  let c : OE E →+* Ql l := (OE E).subtype
  have hd : c d ≠ 0 := ResidueApproximationSetup.det_ne S t
  set aO : Fin m × Fin m → OE E := fun i => (ResidueApproximationSetup.firstBlockRep D (σ₀ * g i)).trace
  set bO : ℕ → Fin m × Fin m → OE E := fun n j => (ResidueApproximationSetup.firstBlockRep D (ResidueApproximationSetup.translatedGaloisSeq D.L L₁ σ σ₀ g t γ j n)).trace
  set w : Ql l := c (z₀ (approxAdjugateNumerator X Dn N D.L L₁ σ σ₀ g t γ)) / c d
  have hw : c (z₀ (approxAdjugateNumerator X Dn N D.L L₁ σ σ₀ g t γ)) = AdjugateTraceBilinear.adjugateBilinear (Γ.map c) (c ∘ aO) fun j => c (z₀ (approxTraceVectorRight X Dn N D.L L₁ σ σ₀ g t γ j)) := by
    have h1 : z₀ (approxAdjugateNumerator X Dn N D.L L₁ σ σ₀ g t γ) = AdjugateTraceBilinear.adjugateBilinear ((ApproxTraceGramMatrix X Dn N L₁ σ g t).map z₀) (z₀ ∘ approxTraceVectorLeft X Dn N σ₀ g)
        (z₀ ∘ approxTraceVectorRight X Dn N D.L L₁ σ σ₀ g t γ) := AdjugateTraceBilinear.num_map (z₀ : B₀.R →+* OE E) _ _ _
    rw [h1, AdjugateTraceBilinear.num_map c]
    congr 1
    · rw [approxTraceGramMatrix_map S hs t]
    · funext i; simp only [Function.comp, aO]; rw [← aB_map S hs i]
  have hlim : Tendsto (fun n => c (AdjugateTraceBilinear.adjugateBilinear Γ aO (bO n)) / c d) U (𝓝 w) := by
    refine Tendsto.div_const ?_ _
    have e : ∀ n, c (AdjugateTraceBilinear.adjugateBilinear Γ aO (bO n)) = AdjugateTraceBilinear.adjugateBilinear (Γ.map c) (c ∘ aO) fun j => c (bO n j) := fun n => by
      rw [AdjugateTraceBilinear.num_map c]; rfl
    simp only [e, w, hw]
    refine ((num_cont _ _).tendsto _).comp (tendsto_pi_nhds.2 fun j => ?_)
    exact ResidueApproximationSetup.lim_off S hs _ fun n => ResidueApproximationSetup.translatedGaloisSeq_mem_and_not_mem S t γ j n
  have hev : ∀ᶠ n in (U : Filter ℕ), ((ResidueApproximationSetup.firstBlockRep D (γ n)).trace : Ql l) = c (AdjugateTraceBilinear.adjugateBilinear Γ aO (bO n)) / c d := by
    filter_upwards [ResidueApproximation.cls_mem U L₁ γ] with n hn
    have hgs : ∀ j, ResidueApproximationSetup.translatedGaloisSeq D.L L₁ σ σ₀ g t γ j n = σ t * (g j * (σ₀⁻¹ * γ n)) := fun j => by
      simp only [ResidueApproximationSetup.translatedGaloisSeq, ResidueApproximationSetup.cosetSequence]; rw [if_pos ⟨hn, hγ n⟩]
    have hk := BlockTraceMatrixDivision.keyR (ResidueApproximationSetup.firstBlockRep D) (fun x hx y hy => ResidueApproximationSetup.rho_mul hD hx hy) (S.sL t) S.s0L (hγ n)
      (fun i => ResidueApproximationSetup.fix_le S.norm.1 (S.galoisCondition i))
    have hb : bO n = fun j => (ResidueApproximationSetup.firstBlockRep D (σ t * (g j * (σ₀⁻¹ * γ n)))).trace := funext fun j => by
      simp only [bO, hgs]
    rw [← hb] at hk
    rw [eq_div_iff hd, mul_comm]
    show c d * c (ResidueApproximationSetup.firstBlockRep D (γ n)).trace = _
    rw [← map_mul, hk]
  have hT : Tendsto (fun n => ((ResidueApproximationSetup.firstBlockRep D (γ n)).trace : Ql l)) U (𝓝 w) := hlim.congr' (hev.mono fun n h => h.symm)
  have hwE : w ∈ OE E := by
    refine mem_coefficientRing_iff.2 ⟨div_mem (z₀ _).2.1 d.2.1, ?_⟩
    have : Tendsto (fun n => ‖((ResidueApproximationSetup.firstBlockRep D (γ n)).trace : Ql l)‖) U (𝓝 ‖w‖) := hT.norm
    exact le_of_tendsto this (Eventually.of_forall fun n => nle _)
  refine ⟨⟨w, hwE⟩, Subtype.ext ?_, hT⟩
  show c d * w = c (z₀ (approxAdjugateNumerator X Dn N D.L L₁ σ σ₀ g t γ))
  rw [mul_div_cancel₀ _ hd]
end



section
variable {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {q : ℕ} {Q : ℕ → FramedDeformation.TaylorWilesPrimes q} {L₁ : Fld} {Dn : ℕ → Set G}
  {N : ℕ → Fld} {g : Fin m × Fin m → G} {σ₀ : G} {σ : G ⧸ Gal L₁ → G}
  {B₀ : CompleteNoetherianLocalAlgebra E} {X : (ℕ → G) → B₀.R} {z₀ : OPt B₀}

theorem quot_all (S : ResidueApproximationSetup.Setup D U Q L₁ Dn N g σ₀ σ) (hs : FramedDeformation.TrLim U Dn D.R' fun γ => z₀ (X γ))
    {B : CompleteNoetherianLocalAlgebra E} (ι : B₀.R →ₐ[OE E] B.R) {ϖ : OE E} {M : ℕ}
    (hpw : ∀ a, z₀ a = 0 → ι a ∈ FramedDeformation.spanAlgebraMapPow ϖ M B.R) (e : G ⧸ Gal L₁ → OE E)
    (hde : ∀ t, (BlockTraceMatrixDivision.traceGramMatrix₃ (ResidueApproximationSetup.firstBlockRep D) (σ t) g).det * e t = ϖ ^ M) (he : ∀ t, ‖(e t : Ql l)‖ < 1)
    (γ : ℕ → G) (hγ : ∀ n, γ n ∈ Gal D.L) :
    ∃ x, ι (GramMatrixQuotient.ApproxTraceGramMatrix X Dn N L₁ σ g (ResidueApproximation.ultrafilterCosetClass U L₁ γ)).det * x = ι (GramMatrixQuotient.approxAdjugateNumerator X Dn N D.L L₁ σ σ₀ g (ResidueApproximation.ultrafilterCosetClass U L₁ γ) γ) := by
  obtain ⟨t₀, ht₀, -⟩ := GramMatrixQuotient.seed_gen S hs γ hγ
  set t := ResidueApproximation.ultrafilterCosetClass U L₁ γ
  set d := (BlockTraceMatrixDivision.traceGramMatrix₃ (ResidueApproximationSetup.firstBlockRep D) (σ t) g).det
  refine BlockTraceMatrixDivision.quot_ex B (t := t₀) (hde t) (he t) ?_ ?_
  · have : ι (GramMatrixQuotient.ApproxTraceGramMatrix X Dn N L₁ σ g t).det - algebraMap _ B.R d =
        ι ((GramMatrixQuotient.ApproxTraceGramMatrix X Dn N L₁ σ g t).det - algebraMap _ B₀.R d) := by rw [map_sub, AlgHom.commutes]
    rw [this]; apply hpw
    rw [map_sub, AlgHom.commutes, GramMatrixQuotient.det_map S hs t]; simp [d]
  · have : ι (GramMatrixQuotient.approxAdjugateNumerator X Dn N D.L L₁ σ σ₀ g t γ) - algebraMap _ B.R (d * t₀) =
        ι (GramMatrixQuotient.approxAdjugateNumerator X Dn N D.L L₁ σ σ₀ g t γ - algebraMap _ B₀.R (d * t₀)) := by rw [map_sub, AlgHom.commutes]
    rw [this]; apply hpw
    rw [map_sub, AlgHom.commutes, ← ht₀]; simp

theorem seed_q (S : ResidueApproximationSetup.Setup D U Q L₁ Dn N g σ₀ σ) (hs : FramedDeformation.TrLim U Dn D.R' fun γ => z₀ (X γ))
    {B : CompleteNoetherianLocalAlgebra E} (ι : B₀.R →ₐ[OE E] B.R) (z' : OPt B) (hc : z'.comp ι = z₀) (γ : ℕ → G)
    (hγ : ∀ n, γ n ∈ Gal D.L) (x : B.R)
    (hx : ι (GramMatrixQuotient.ApproxTraceGramMatrix X Dn N L₁ σ g (ResidueApproximation.ultrafilterCosetClass U L₁ γ)).det * x = ι (GramMatrixQuotient.approxAdjugateNumerator X Dn N D.L L₁ σ σ₀ g (ResidueApproximation.ultrafilterCosetClass U L₁ γ) γ)) :
    Tendsto (fun n => ((ResidueApproximationSetup.firstBlockRep D (γ n)).trace : Ql l)) U (𝓝 (z' x : Ql l)) := by
  obtain ⟨t₀, ht₀, hT⟩ := GramMatrixQuotient.seed_gen S hs γ hγ
  have hz : ∀ b, z' (ι b) = z₀ b := fun b => by rw [← hc]; rfl
  have h1 := congrArg z' hx
  rw [map_mul, hz, hz, GramMatrixQuotient.det_map S hs, ← ht₀] at h1
  have hd : (BlockTraceMatrixDivision.traceGramMatrix₃ (ResidueApproximationSetup.firstBlockRep D) (σ (ResidueApproximation.ultrafilterCosetClass U L₁ γ)) g).det ≠ 0 := fun h0 =>
    ResidueApproximationSetup.det_ne S _ (by rw [h0]; rfl)
  rw [mul_left_cancel₀ hd h1]; exact hT
end

end NormFunctor.GramMatrixQuotient

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Filter Topology
open FramedDeformation (BlockMatrix₃ Trc GlobalLiftingData OPt HasRepresentativeNear GalPt)

noncomputable section
namespace NormFunctor.TruncatedLiftGalois
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

def lift (E' : Cf l) (w : Ql l) : OE E' := if h : w ∈ OE E' then ⟨w, h⟩ else 0

theorem lift_coe {E' : Cf l} {w : Ql l} (h : w ∈ OE E') : ((lift E' w : OE E') : Ql l) = w := by
  rw [lift, dif_pos h]

theorem mem_and_mk_lift_eq_of_approx_zero {E' : Cf l} {K : ℕ} {x : Trc E' K} {w : Ql l} (h : HasRepresentativeNear 0 x w) :
    w ∈ OE E' ∧ NormFunctor.mkT E' K (lift E' w) = x := by
  obtain ⟨o, ho, h0⟩ := h
  have e : (o : Ql l) = w := sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  have hw : w ∈ OE E' := e ▸ o.2
  refine ⟨hw, ?_⟩
  rw [← ho]; congr 1; exact Subtype.ext (by rw [lift_coe hw, e])

theorem mod_eq {A : Type} [CommRing A] {L : Fld} (ρ : G → Matrix (Fin m) (Fin m) A)
    (hρ : ∀ x ∈ Gal L, ∀ y ∈ Gal L, ρ (x * y) = ρ x * ρ y) {σ σ₀ y : G} {g : Fin m × Fin m → G}
    (hσ : σ ∈ Gal L) (hσ₀ : σ₀ ∈ Gal L) (hy : y ∈ Gal L) (hg : ∀ i, g i ∈ Gal L)
    (Γ : Matrix (Fin m × Fin m) (Fin m × Fin m) A) (a b : Fin m × Fin m → A)
    (hΓ : ∀ j i, Γ j i = (ρ (σ * (g j * g i))).trace) (ha : ∀ i, a i = (ρ (σ₀ * g i)).trace)
    (hb : ∀ j, b j = (ρ (σ * (g j * (σ₀⁻¹ * y)))).trace) : Γ.det * (ρ y).trace = AdjugateTraceBilinear.adjugateBilinear Γ a b := by
  have e1 : Γ = BlockTraceMatrixDivision.traceGramMatrix₃ ρ σ g := Matrix.ext hΓ
  have e2 : a = fun i => (ρ (σ₀ * g i)).trace := funext ha
  have e3 : b = fun j => (ρ (σ * (g j * (σ₀⁻¹ * y)))).trace := funext hb
  rw [e1, e2, e3]
  exact BlockTraceMatrixDivision.keyR ρ hρ hσ hσ₀ hy hg


theorem gal_main {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {q : ℕ} {Q : ℕ → FramedDeformation.TaylorWilesPrimes q} {L₁ : Fld} {Dn : ℕ → Set G}
    {N : ℕ → Fld} {g : Fin m × Fin m → G} {σ₀ : G} {σ : G ⧸ Gal L₁ → G}
    {B₀ : CompleteNoetherianLocalAlgebra E} {X : (ℕ → G) → B₀.R} {z₀ : OPt B₀}
    (S : ResidueApproximationSetup.Setup D U Q L₁ Dn N g σ₀ σ) {B : CompleteNoetherianLocalAlgebra E} (ι : B₀.R →ₐ[OE E] B.R) (X' : (ℕ → G) → B.R)
    (hX1 : ∀ γ, (∀ n, γ n ∈ Dn n) → X' γ = ι (X γ))
    (hX2 : ∀ γ, (∀ n, γ n ∈ Gal D.L) → ¬ (∀ n, γ n ∈ Dn n) →
      ι (GramMatrixQuotient.ApproxTraceGramMatrix X Dn N L₁ σ g (ResidueApproximation.ultrafilterCosetClass U L₁ γ)).det * X' γ =
        ι (GramMatrixQuotient.approxAdjugateNumerator X Dn N D.L L₁ σ σ₀ g (ResidueApproximation.ultrafilterCosetClass U L₁ γ) γ))
    (a : ℕ) (z : Pt B) (hz : ∀ t, ‖(l : Ql l)‖ ^ a ≤ ‖z (ι (GramMatrixQuotient.ApproxTraceGramMatrix X Dn N L₁ σ g t).det)‖)
    {k : ℕ} (ex : Fin k → ℕ) (η : Fin q → Fin k → B₀.R) (ε : ℝ)
    (hg : GalPt D U ex Q Dn ε (fun i b => z (ι (η i b))) fun γ => z (ι (X γ))) :
    GalPt D U ex Q (fun _ => (Gal D.L : Set G)) ε (fun i b => z (ι (η i b))) fun γ => z (X' γ) := by
  have hD := S.ok
  have := S.fin
  obtain ⟨E', hE, y, fd, hy, hK⟩ := hg
  refine ⟨E', hE, y, fd, hy, fun K => ?_⟩
  obtain ⟨r, η', h1, h2, h3⟩ := hK (K + a)
  set f := BlockTraceMatrixDivision.truncationFactor E' K a
  refine ⟨fun n x => (r n x).map f, fun i b => f (η' i b), fun i b => TruncationKilling.approx_truncationFactor (h1 i b),
    h2.mono fun n hn => TruncationKilling.good_red D ex (Q n) E' hE y ε (r n) η' hn, fun γ hγ => ?_⟩
  have hγ' : ∀ n, γ n ∈ Gal D.L := hγ
  have htr : ∀ n x, ((r n x).map f).toBlocks₁₁.trace = f (r n x).toBlocks₁₁.trace := fun n x => by
    rw [BlockTraceMatrixDivision.blk_map, BlockTraceMatrixDivision.tr_map]
  simp only [htr]
  by_cases hd : ∀ n, γ n ∈ Dn n
  · rw [hX1 γ hd]; exact (h3 γ hd).mono fun n hn => TruncationKilling.approx_truncationFactor hn
  set t := ResidueApproximation.ultrafilterCosetClass U L₁ γ
  set ΓB := GramMatrixQuotient.ApproxTraceGramMatrix X Dn N L₁ σ g t
  set aBv := GramMatrixQuotient.approxTraceVectorLeft X Dn N σ₀ g
  set bBv := GramMatrixQuotient.approxTraceVectorRight X Dn N D.L L₁ σ σ₀ g t γ
  have hne := ResidueApproximationSetup.ne_dn S
  have eΓ : ∀ᶠ n in (U : Filter ℕ), ∀ j i, HasRepresentativeNear 0 (r n (ResidueApproximation.near Dn N (fun _ => σ t * (g j * g i)) n)).toBlocks₁₁.trace
      (z (ι (ΓB j i))) :=
    eventually_all.2 fun j => eventually_all.2 fun i => h3 _ (ResidueApproximation.ap_mem hne _)
  have ea : ∀ᶠ n in (U : Filter ℕ), ∀ i, HasRepresentativeNear 0 (r n (ResidueApproximation.near Dn N (fun _ => σ₀ * g i) n)).toBlocks₁₁.trace
      (z (ι (aBv i))) :=
    eventually_all.2 fun i => h3 _ (ResidueApproximation.ap_mem hne _)
  have eb : ∀ᶠ n in (U : Filter ℕ), ∀ j, HasRepresentativeNear 0 (r n (ResidueApproximation.near Dn N (ResidueApproximationSetup.translatedGaloisSeq D.L L₁ σ σ₀ g t γ j) n)).toBlocks₁₁.trace
      (z (ι (bBv j))) :=
    eventually_all.2 fun j => h3 _ (ResidueApproximation.ap_mem hne _)
  have := TruncationKilling.finite_truncation_of_finiteDimensional E' fd (K + a)
  filter_upwards [h2, eΓ, ea, eb, ResidueApproximation.cls_mem U L₁ γ,
    S.free (eventually_ge_atTop (Nat.card (BlockMatrix₃ m (Trc E' (K + a)))))] with n hG hΓ ha hb hS hN
  have := S.firstAuxCondition n
  have hρ : ∀ x ∈ Gal D.L, ∀ y ∈ Gal D.L, (r n (x * y)).toBlocks₁₁ = (r n x).toBlocks₁₁ * (r n y).toBlocks₁₁ :=
    fun x hx y hy => BlockTraceMatrixDivision.fst_mul hG.1 (ResidueApproximationSetup.fix_le hD.cm.le) hx hy
  have kl : ∀ δ : ℕ → G, δ n ∈ Gal D.L → δ n ∉ Gal L₁ → r n (ResidueApproximation.near Dn N δ n) = r n (δ n) := fun δ h h' =>
    TruncationKilling.kill_shift (S.kill n) (S.nov n) (r n) hN hG.1.hom hG.1.one hG.2.1 hG.2.2.1
      (ResidueApproximationSetup.fix_le hD.cm.le h) (ResidueApproximation.ap_near δ n ((S.den n).2 ⟨h, h'⟩))
  set ΓO : Matrix (Fin m × Fin m) (Fin m × Fin m) (OE E') := ΓB.map fun b => TruncatedLiftGalois.lift E' (z (ι b))
  set aO : Fin m × Fin m → OE E' := fun i => TruncatedLiftGalois.lift E' (z (ι (aBv i)))
  set bO : Fin m × Fin m → OE E' := fun j => TruncatedLiftGalois.lift E' (z (ι (bBv j)))
  have hgs : ∀ j, ResidueApproximationSetup.translatedGaloisSeq D.L L₁ σ σ₀ g t γ j n = σ t * (g j * (σ₀⁻¹ * γ n)) := fun j => by
    simp only [ResidueApproximationSetup.translatedGaloisSeq, ResidueApproximationSetup.cosetSequence]; rw [if_pos ⟨hS, hγ' n⟩]
  have hm := TruncatedLiftGalois.mod_eq (fun x => (r n x).toBlocks₁₁) hρ (S.sL t) S.s0L (hγ' n)
    (fun i => ResidueApproximationSetup.fix_le S.norm.1 (S.galoisCondition i)) (ΓO.map (NormFunctor.mkT E' (K + a))) (NormFunctor.mkT E' (K + a) ∘ aO)
    (NormFunctor.mkT E' (K + a) ∘ bO) (fun j i => by
      show NormFunctor.mkT E' (K + a) (TruncatedLiftGalois.lift E' (z (ι (ΓB j i)))) = _
      rw [(TruncatedLiftGalois.mem_and_mk_lift_eq_of_approx_zero (hΓ j i)).2,
        kl _ (ResidueApproximationSetup.coset_mul_mem_and_not_mem S t j i).1 (ResidueApproximationSetup.coset_mul_mem_and_not_mem S t j i).2])
    (fun i => by
      simp only [Function.comp, aO]
      rw [(TruncatedLiftGalois.mem_and_mk_lift_eq_of_approx_zero (ha i)).2, kl _ (ResidueApproximationSetup.auxElement_mem S i).1 (ResidueApproximationSetup.auxElement_mem S i).2])
    (fun j => by
      simp only [Function.comp, bO]
      rw [(TruncatedLiftGalois.mem_and_mk_lift_eq_of_approx_zero (hb j)).2, kl _ (ResidueApproximationSetup.translatedGaloisSeq_mem_and_not_mem S t γ j n).1 (ResidueApproximationSetup.translatedGaloisSeq_mem_and_not_mem S t γ j n).2, hgs])
  have hm' : NormFunctor.mkT E' (K + a) ΓO.det * (r n (γ n)).toBlocks₁₁.trace = NormFunctor.mkT E' (K + a) (AdjugateTraceBilinear.adjugateBilinear ΓO aO bO) := by
    rw [RingHom.map_det, AdjugateTraceBilinear.num_map]; exact hm
  let c : OE E' →+* Ql l := (OE E').subtype
  let zi : B₀.R →+* Ql l := ((z.comp ι : B₀.R →ₐ[OE E] Ql l) : B₀.R →+* Ql l)
  have hΓc : ΓO.map c = ΓB.map zi := by
    refine Matrix.ext fun j i => ?_
    simp only [Matrix.map_apply, ΓO]
    exact TruncatedLiftGalois.lift_coe (TruncatedLiftGalois.mem_and_mk_lift_eq_of_approx_zero (hΓ j i)).1
  have haC : c ∘ aO = zi ∘ aBv := funext fun i => TruncatedLiftGalois.lift_coe (TruncatedLiftGalois.mem_and_mk_lift_eq_of_approx_zero (ha i)).1
  have hbC : c ∘ bO = zi ∘ bBv := funext fun j => TruncatedLiftGalois.lift_coe (TruncatedLiftGalois.mem_and_mk_lift_eq_of_approx_zero (hb j)).1
  have hdc : c ΓO.det = z (ι ΓB.det) := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hΓc, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  have hnc : c (AdjugateTraceBilinear.adjugateBilinear ΓO aO bO) = z (ι (GramMatrixQuotient.approxAdjugateNumerator X Dn N D.L L₁ σ σ₀ g t γ)) := by
    rw [AdjugateTraceBilinear.num_map, hΓc, haC, hbC, ← AdjugateTraceBilinear.num_map]; rfl
  have hz2 := congrArg z (hX2 γ hγ' hd)
  rw [map_mul] at hz2
  have hd0 : z (ι ΓB.det) ≠ 0 := fun h0 => by
    have := hz t; rw [h0, norm_zero] at this
    exact absurd this (not_le.2 (pow_pos (norm_pos_iff.2 l_ne) a))
  have hxE : z (X' γ) ∈ OE E' := by
    refine mem_coefficientRing_iff.2 ⟨?_, pt_le B z _⟩
    have e : z (X' γ) = c (AdjugateTraceBilinear.adjugateBilinear ΓO aO bO) / c ΓO.det := by
      rw [hdc, hnc, ← hz2, mul_div_cancel_left₀ _ hd0]
    rw [e]; exact div_mem (AdjugateTraceBilinear.adjugateBilinear ΓO aO bO).2.1 ΓO.det.2.1
  have hdx : ΓO.det * TruncatedLiftGalois.lift E' (z (X' γ)) = AdjugateTraceBilinear.adjugateBilinear ΓO aO bO := Subtype.ext (by
    show c ΓO.det * c (TruncatedLiftGalois.lift E' (z (X' γ))) = c (AdjugateTraceBilinear.adjugateBilinear ΓO aO bO)
    rw [show c (TruncatedLiftGalois.lift E' (z (X' γ))) = z (X' γ) from TruncatedLiftGalois.lift_coe hxE, hdc, hnc, hz2])
  have hl : ‖(l : Ql l)‖ ^ a ≤ ‖((ΓO.det : OE E') : Ql l)‖ := by
    have : ((ΓO.det : OE E') : Ql l) = c ΓO.det := rfl
    rw [this, hdc]; exact hz t
  refine ⟨TruncatedLiftGalois.lift E' (z (X' γ)), (BlockTraceMatrixDivision.truncation_cancel hdx hl hm').symm ▸ rfl, ?_⟩
  rw [TruncatedLiftGalois.lift_coe hxE, sub_self, norm_zero]

end NormFunctor.TruncatedLiftGalois

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Filter Topology
open FramedDeformation (BlockMatrix₃ GlobalLiftingData OPt)

noncomputable section

theorem NormFunctor.C.reduction_of_approximation (h : NormFunctor.C.Appr) : NormFunctor.C.TracesExistOnDilation := by
  intro l _ E m q k D U ex Q L₁ Dn B₀ η X z₀ D₀ hD hQ hW
  have fd := hD.fd
  have hL₁ := hW.fin
  have hN : ∀ n, ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver D.F N ∧ NormFunctor.TruncationKilling.Kill D.F D.T (Q n).P n N :=
    fun n => h D.F D.T q (Q n).P n hD.cm.tr.1 hD.reps.1 (hQ n)
  choose N hNfd hNov hNk using hN
  obtain ⟨g, hgin, hgli, hgsp⟩ := NormFunctor.ResidueApproximation.basis_of (K := Ql l) (Gal L₁ : Set G)
    (fun x => (D.R' x).toBlocks₁₁.map ((↑) : OE E → Ql l)) hW.irr
  obtain ⟨σ₀, hσ₀L, hσ₀, -⟩ := hW.three 1 (one_mem _)
  have hσ : ∀ t : G ⧸ Gal L₁, ∃ s ∈ Gal D.L, s ∉ Gal L₁ ∧ s * (σ₀⁻¹ * NormFunctor.ResidueApproximation.galoisCosetRepresentative D.L L₁ t) ∉ Gal L₁ :=
    fun t => hW.three _ (mul_mem (inv_mem hσ₀L) (NormFunctor.ResidueApproximationSetup.rep_mem _ _ t))
  choose σ hσL hσG hσout using hσ
  have S : NormFunctor.ResidueApproximationSetup.Setup D U Q L₁ Dn N g σ₀ σ :=
    ⟨hD, hW.free, hW.fin, hW.norm, hW.den, hNk, hNfd, hNov, hgin, hgli, hgsp, hσ₀L, hσ₀, hσL, hσG, hσout⟩
  have hs := hW.seed
  have hd0 : ∀ t, ((NormFunctor.BlockTraceMatrixDivision.traceGramMatrix₃ (NormFunctor.ResidueApproximationSetup.firstBlockRep D) (σ t) g).det : Ql l) ≠ 0 := NormFunctor.ResidueApproximationSetup.det_ne S
  have hd : ∀ t, (0 : ℝ) < ‖((NormFunctor.BlockTraceMatrixDivision.traceGramMatrix₃ (NormFunctor.ResidueApproximationSetup.firstBlockRep D) (σ t) g).det : Ql l)‖ :=
    fun t => norm_pos_iff.2 (hd0 t)
  have := NormFunctor.ResidueApproximation.fin_res L₁
  obtain ⟨ϖ, -, hϖ1, hϖd⟩ := unif (E := E) fd
  obtain ⟨M, hM⟩ := NormFunctor.BlockTraceMatrixDivision.pow_lt_fin _ hd (norm_nonneg (ϖ : Ql l)) hϖ1
  obtain ⟨a, ha⟩ := NormFunctor.BlockTraceMatrixDivision.pow_lt_fin _ hd (norm_nonneg (l : Ql l)) norm_l
  haveI := hW.dom
  obtain ⟨B, ι, z', hBd, hc, -, hdim, hpw, hiso⟩ :=
    FramedDeformation.dilate_holds l E ϖ B₀ ⊥ z₀ D₀ M fd ⟨hϖ1, hϖd⟩ Ideal.bot_prime bot_le hW.dim
  have he : ∀ t, ∃ e : OE E, (NormFunctor.BlockTraceMatrixDivision.traceGramMatrix₃ (NormFunctor.ResidueApproximationSetup.firstBlockRep D) (σ t) g).det * e = ϖ ^ M ∧ ‖(e : Ql l)‖ < 1 :=
    fun t => by
    refine ⟨⟨(ϖ : Ql l) ^ M / ((NormFunctor.BlockTraceMatrixDivision.traceGramMatrix₃ (NormFunctor.ResidueApproximationSetup.firstBlockRep D) (σ t) g).det : Ql l),
      mem_coefficientRing_iff.2 ⟨div_mem (pow_mem ϖ.2.1 M) (NormFunctor.BlockTraceMatrixDivision.traceGramMatrix₃ (NormFunctor.ResidueApproximationSetup.firstBlockRep D) (σ t) g).det.2.1, ?_⟩⟩,
      Subtype.ext ?_, ?_⟩
    · rw [norm_div, norm_pow]; exact div_le_one_of_le₀ (hM t).le (norm_nonneg _)
    · show ((NormFunctor.BlockTraceMatrixDivision.traceGramMatrix₃ (NormFunctor.ResidueApproximationSetup.firstBlockRep D) (σ t) g).det : Ql l) *
        ((ϖ : Ql l) ^ M / ((NormFunctor.BlockTraceMatrixDivision.traceGramMatrix₃ (NormFunctor.ResidueApproximationSetup.firstBlockRep D) (σ t) g).det : Ql l)) = ((ϖ ^ M : OE E) : Ql l)
      rw [mul_div_cancel₀ _ (hd0 t)]; simp
    · show ‖(ϖ : Ql l) ^ M / ((NormFunctor.BlockTraceMatrixDivision.traceGramMatrix₃ (NormFunctor.ResidueApproximationSetup.firstBlockRep D) (σ t) g).det : Ql l)‖ < 1
      rw [norm_div, norm_pow]; exact (div_lt_one (hd t)).2 (hM t)
  choose e hde he1 using he
  let X' : (ℕ → G) → B.R := fun γ => if ∀ n, γ n ∈ Dn n then ι (X γ) else
    if hx : ∃ x, ι (NormFunctor.GramMatrixQuotient.ApproxTraceGramMatrix X Dn N L₁ σ g (NormFunctor.ResidueApproximation.ultrafilterCosetClass U L₁ γ)).det * x =
      ι (NormFunctor.GramMatrixQuotient.approxAdjugateNumerator X Dn N D.L L₁ σ σ₀ g (NormFunctor.ResidueApproximation.ultrafilterCosetClass U L₁ γ) γ) then hx.choose else 0
  have hX1 : ∀ γ, (∀ n, γ n ∈ Dn n) → X' γ = ι (X γ) := fun γ hγ => if_pos hγ
  have hX2 : ∀ γ, (∀ n, γ n ∈ Gal D.L) → ¬ (∀ n, γ n ∈ Dn n) →
      ι (NormFunctor.GramMatrixQuotient.ApproxTraceGramMatrix X Dn N L₁ σ g (NormFunctor.ResidueApproximation.ultrafilterCosetClass U L₁ γ)).det * X' γ =
        ι (NormFunctor.GramMatrixQuotient.approxAdjugateNumerator X Dn N D.L L₁ σ σ₀ g (NormFunctor.ResidueApproximation.ultrafilterCosetClass U L₁ γ) γ) := fun γ hγ hn => by
    have hx := NormFunctor.GramMatrixQuotient.quot_all S hs ι hpw e hde he1 γ hγ
    simp only [X', if_neg hn, dif_pos hx]; exact hx.choose_spec
  have hz : ∀ b, z' (ι b) = z₀ b := fun b => by rw [← hc]; rfl
  refine ⟨B, ι, X', z', ⟨hW.free, fun n => ⟨subset_rfl, subset_closure⟩, hBd, hdim,
    fun i b => by rw [hz]; exact hW.eta i b, ?_, ?_, ?_⟩, hX1⟩
  · intro γ hγ
    have hγ' : ∀ n, γ n ∈ Gal D.L := hγ
    by_cases hn : ∀ n, γ n ∈ Dn n
    · show Tendsto _ _ (𝓝 ((z' (X' γ) : OE E) : Ql l))
      rw [hX1 γ hn, hz]; exact hs γ hn
    · exact NormFunctor.GramMatrixQuotient.seed_q S hs ι z' hc γ hγ' _ (hX2 γ hγ' hn)
  · intro P hP hle hη _
    refine hiso P hP hle (Ideal.map_le_iff_le_comap.2 ?_)
    have e1 := hW.iso (P.comap ι) (Ideal.comap_isPrime ι P) (fun x hx => by
        have h1 := hle hx
        rw [RingHom.mem_ker] at h1 ⊢; rw [← hz]; exact h1) hη
    rw [e1]
  · refine ⟨1, one_ne_zero, fun ε hε => ?_⟩
    obtain ⟨ε₁, hε₁, H⟩ := hW.gal ε hε
    have hl : (0 : ℝ) < ‖(l : Ql l)‖ ^ a := pow_pos (norm_pos_iff.2 l_ne) a
    refine ⟨min ε₁ (‖(l : Ql l)‖ ^ a / 2), lt_min hε₁ (half_pos hl), fun z hz' _ => ?_⟩
    have hzi : ∀ s, z₀ s = 0 → ‖(z.comp ι) s‖ ≤ ε₁ := fun s hs0 =>
      (hz' (ι s) (by rw [hz, hs0])).trans (min_le_left _ _)
    have Hg := H (z.comp ι) hzi
    have hzd : ∀ t, ‖(l : Ql l)‖ ^ a ≤ ‖z (ι (NormFunctor.GramMatrixQuotient.ApproxTraceGramMatrix X Dn N L₁ σ g t).det)‖ := fun t => by
      set x := z (ι (NormFunctor.GramMatrixQuotient.ApproxTraceGramMatrix X Dn N L₁ σ g t).det)
      set dt := ((NormFunctor.BlockTraceMatrixDivision.traceGramMatrix₃ (NormFunctor.ResidueApproximationSetup.firstBlockRep D) (σ t) g).det : Ql l)
      have h1 : z' (ι (NormFunctor.GramMatrixQuotient.ApproxTraceGramMatrix X Dn N L₁ σ g t).det -
          algebraMap _ B.R (NormFunctor.BlockTraceMatrixDivision.traceGramMatrix₃ (NormFunctor.ResidueApproximationSetup.firstBlockRep D) (σ t) g).det) = 0 := by
        rw [map_sub, AlgHom.commutes, hz, NormFunctor.GramMatrixQuotient.det_map S hs t]; simp
      have h2 := (hz' _ h1).trans (min_le_right _ _)
      rw [map_sub, AlgHom.commutes] at h2
      have h2' : ‖x - dt‖ ≤ ‖(l : Ql l)‖ ^ a / 2 := h2
      have h3 : ‖dt‖ ≤ max ‖x‖ ‖dt - x‖ := by
        simpa using IsUltrametricDist.norm_add_le_max x (dt - x)
      have h4 : ‖dt - x‖ < ‖dt‖ := by
        rw [norm_sub_rev]; linarith [ha t]
      rcases le_max_iff.1 h3 with h5 | h5
      · exact (ha t).le.trans h5
      · exact absurd h5 (not_le.2 h4)
    exact NormFunctor.TruncatedLiftGalois.gal_main (z₀ := z₀) S ι X' hX1 hX2 a z hzd ex η ε Hg

end
end
