import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Order.CanonicalLifts.Defs

noncomputable section
set_option linter.unusedSectionVars false
namespace ShtukaTheory.Abelian.Order.Lifts
open Matrix Polynomial
open scoped RealInnerProductSpace

variable {ι κ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

section Cast
variable {R : Type} [Ring R]

theorem int_mul (A : Matrix ι κ ℤ) (B : Matrix κ ν ℤ) : intMat R (A * B) = intMat R A * intMat R B :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem int_one : intMat R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem int_transpose (A : Matrix ι κ ℤ) : intMat R Aᵀ = (intMat R A)ᵀ := rfl

variable (R) in
def intHom : Matrix ι κ ℤ →ₗ[ℤ] Matrix ι κ R := (Int.castAddHom R).mapMatrix.toIntLinearMap

theorem int_add (A B : Matrix ι κ ℤ) : intMat R (A + B) = intMat R A + intMat R B := map_add (intHom R) A B

theorem int_zero : intMat R (0 : Matrix ι κ ℤ) = 0 := map_zero (intHom R)

theorem int_neg (A : Matrix ι κ ℤ) : intMat R (-A) = -intMat R A := map_neg (intHom R) A

theorem int_sub (A B : Matrix ι κ ℤ) : intMat R (A - B) = intMat R A - intMat R B := map_sub (intHom R) A B

theorem int_smul (n : ℤ) (A : Matrix ι κ ℤ) : intMat R (n • A) = n • intMat R A := map_smul (intHom R) n A

theorem int_nsmul (n : ℕ) (A : Matrix ι κ ℤ) : intMat R (n • A) = n • intMat R A := map_nsmul (intHom R) n A

theorem int_smul' (n : ℤ) (A : Matrix ι κ ℤ) : intMat R (n • A) = (n : R) • intMat R A := by
  rw [int_smul, Int.cast_smul_eq_zsmul]

theorem int_sum {α : Type} (s : Finset α) (A : α → Matrix ι κ ℤ) : intMat R (∑ k ∈ s, A k) = ∑ k ∈ s, intMat R (A k) :=
  map_sum (intHom R) A s

theorem int_pow (A : Matrix ι ι ℤ) (n : ℕ) : intMat R (A ^ n) = intMat R A ^ n := map_pow (Int.castRingHom R).mapMatrix A n

theorem int_aeval (A : Matrix ι ι ℤ) (P : ℤ[X]) : intMat R (aeval A P) = aeval (intMat R A) P :=
  by simp only [aeval_eq_sum_range, int_sum, int_smul, int_pow]

theorem int_trace (A : Matrix ι ι ℤ) : (A.trace : R) = (intMat R A).trace := by simp [trace]

theorem int_inj [CharZero R] {A B : Matrix ι κ ℤ} (h : intMat R A = intMat R B) : A = B :=
  Matrix.map_injective Int.cast_injective h

theorem int_unit {A : Matrix ι ι ℤ} (h : IsUnit A) : IsUnit (intMat R A) := h.map (Int.castRingHom R).mapMatrix

end Cast

theorem aeval_semiconj {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {A : Matrix ι ι S} {B : Matrix κ κ S}
    {f : Matrix κ ι S} (h : B * f = f * A) (P : R[X]) : aeval B P * f = f * aeval A P := by
  induction P using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q a b => simp [Matrix.add_mul, Matrix.mul_add, a, b]
  | monomial n a e =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval A), aeval_X, aeval_X, Matrix.mul_assoc, h, ← Matrix.mul_assoc, e,
      Matrix.mul_assoc]

structure Pol (ι : Type) [Fintype ι] [DecidableEq ι] where
  ψ : Matrix ι ι ℤ
  J : Matrix ι ι ℝ
  unit : IsUnit ψ.det
  alt : ψᵀ = -ψ
  pos : (Jᵀ * intMat ℝ ψ).PosDef

namespace Pol
variable (A : Pol ι) (B : Pol κ) (C : Pol ν)

open scoped MatrixOrder in
theorem exists_Q : ∃ Q : Matrix ι ι ℝ, IsUnit Q.det ∧ Qᵀ * Q = A.Jᵀ * intMat ℝ A.ψ := by
  obtain ⟨Q, u, e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 A.pos.isStrictlyPositive
  exact ⟨Q, (isUnit_iff_isUnit_det Q).1 u, e.symm⟩

def Q : Matrix ι ι ℝ := A.exists_Q.choose

theorem Q_unit : IsUnit A.Q.det := A.exists_Q.choose_spec.1

theorem gram : A.Qᵀ * A.Q = A.Jᵀ * intMat ℝ A.ψ := A.exists_Q.choose_spec.2

theorem mul_inv : intMat ℝ A.ψ * intMat ℝ A.ψ⁻¹ = 1 := by rw [← int_mul, mul_nonsing_inv _ A.unit, int_one]

theorem inv_mul : intMat ℝ A.ψ⁻¹ * intMat ℝ A.ψ = 1 := mul_eq_one_comm.1 A.mul_inv

def Hom (f : Matrix κ ι ℝ) : Prop := B.J * f = f * A.J

def polarisationAdjoint (f : Matrix κ ι ℝ) : Matrix ι κ ℝ := intMat ℝ A.ψ⁻¹ * fᵀ * intMat ℝ B.ψ

def euc (f : Matrix κ ι ℝ) : Matrix κ ι ℝ := B.Q * f * A.Q⁻¹

def vec : Matrix κ ι ℝ →ₗ[ℝ] EuclideanSpace ℝ (κ × ι) where
  toFun f := .toLp 2 fun k => A.euc B f k.1 k.2
  map_add' f g := by ext; simp [euc, Matrix.mul_add, Matrix.add_mul]
  map_smul' c f := by ext; simp [euc]

def intMatrixToEuclidean : Matrix κ ι ℤ →ₗ[ℤ] EuclideanSpace ℝ (κ × ι) := (A.vec B).restrictScalars ℤ ∘ₗ intHom ℝ

theorem intVec_eq_vec_intMat (f) : A.intMatrixToEuclidean B f = A.vec B (intMat ℝ f) := rfl

theorem int_adj (f : Matrix κ ι ℤ) : intMat ℝ (adj A.ψ B.ψ f) = A.polarisationAdjoint B (intMat ℝ f) := by
  rw [adj, int_mul, int_mul]; rfl

theorem realAdjoint_mul (g : Matrix ν κ ℝ) (f : Matrix κ ι ℝ) : A.polarisationAdjoint C (g * f) = A.polarisationAdjoint B f * B.polarisationAdjoint C g := by
  simp only [polarisationAdjoint, transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (intMat ℝ B.ψ), B.mul_inv, Matrix.one_mul]

theorem realAdjoint_smul (c : ℝ) (f : Matrix κ ι ℝ) : A.polarisationAdjoint B (c • f) = c • A.polarisationAdjoint B f := by simp [polarisationAdjoint]

theorem realAdjoint_one : A.polarisationAdjoint A 1 = 1 := by rw [polarisationAdjoint, transpose_one, Matrix.mul_one, inv_mul]

theorem transpose_realForm_eq_neg : (intMat ℝ A.ψ)ᵀ = -intMat ℝ A.ψ := by rw [← int_transpose, A.alt, int_neg]

theorem realAdjoint_realAdjoint (f : Matrix κ ι ℝ) : B.polarisationAdjoint A (A.polarisationAdjoint B f) = f := by
  have : (intMat ℝ A.ψ⁻¹)ᵀ * intMat ℝ A.ψ = -1 := by
    rw [← neg_neg (intMat ℝ A.ψ), ← transpose_realForm_eq_neg, Matrix.mul_neg, ← transpose_mul, mul_inv, transpose_one]
  simp only [polarisationAdjoint, transpose_mul, transpose_transpose, Matrix.mul_assoc, this, transpose_realForm_eq_neg, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, Matrix.mul_one]
  rw [← Matrix.mul_assoc, inv_mul, Matrix.one_mul]

theorem realAdjoint_J : A.polarisationAdjoint A A.J = -A.J := by
  have : (A.Jᵀ * intMat ℝ A.ψ)ᵀ = _ := A.pos.1
  rw [polarisationAdjoint, Matrix.mul_assoc, ← this, transpose_mul, transpose_realForm_eq_neg, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc, inv_mul, Matrix.one_mul]

theorem euclidean_mul (g : Matrix ν κ ℝ) (f : Matrix κ ι ℝ) : A.euc C (g * f) = B.euc C g * A.euc B f := by
  simp only [euc, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ B.Q_unit]

theorem euclidean_one : A.euc A 1 = 1 := by rw [euc, Matrix.mul_one, mul_nonsing_inv _ A.Q_unit]

theorem euclidean_injective : Function.Injective (A.euc B) :=
  Function.LeftInverse.injective (g := fun f => B.Q⁻¹ * f * A.Q) fun f => by
    simp only [euc, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ B.Q_unit, nonsing_inv_mul _ A.Q_unit, Matrix.mul_one]

theorem vec_injective : Function.Injective (A.vec B) := fun _ _ e =>
  A.euclidean_injective B (Matrix.ext fun a b => congrArg (fun v : EuclideanSpace ℝ (κ × ι) => v (a, b)) e)

theorem intVec_injective : Function.Injective (A.intMatrixToEuclidean B) := fun _ _ e => int_inj (A.vec_injective B e)

theorem norm_vec_sq (f : Matrix κ ι ℝ) : ‖A.vec B f‖ ^ 2 = ∑ a, ∑ b, A.euc B f a b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]; rfl

theorem norm_mul_le (g : Matrix ν κ ℝ) (f : Matrix κ ι ℝ) : ‖A.vec C (g * f)‖ ≤ ‖B.vec C g‖ * ‖A.vec B f‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_vec_sq, norm_vec_sq, norm_vec_sq, A.euclidean_mul B, Finset.sum_comm (f := fun a b => A.euc B f a b ^ 2),
    Finset.sum_mul_sum]
  gcongr with a _ b
  exact Finset.sum_mul_sq_le_sq_mul_sq ..

theorem inorm_mul_le (g : Matrix ν κ ℤ) (f : Matrix κ ι ℤ) : ‖A.intMatrixToEuclidean C (g * f)‖ ≤ ‖B.intMatrixToEuclidean C g‖ * ‖A.intMatrixToEuclidean B f‖ := by
  rw [intVec_eq_vec_intMat, int_mul]; exact A.norm_mul_le B C _ _

theorem norm_one_sq : ‖A.vec A 1‖ ^ 2 = Fintype.card ι := by simp [norm_vec_sq, euclidean_one, one_apply]

variable {A B C} {f f' : Matrix κ ι ℝ} {g : Matrix ν κ ℝ}

namespace Hom

theorem one : A.Hom A 1 := by simp [Hom]

theorem mul (k : B.Hom C g) (h : A.Hom B f) : A.Hom C (g * f) := by
  rw [Hom, ← Matrix.mul_assoc, k, Matrix.mul_assoc, h, Matrix.mul_assoc]

theorem smul (h : A.Hom B f) (c : ℝ) : A.Hom B (c • f) := by rw [Hom, Matrix.mul_smul, h, Matrix.smul_mul]

theorem hom_polarisationAdjoint (h : A.Hom B f) : B.Hom A (A.polarisationAdjoint B f) := by
  have := congrArg (A.polarisationAdjoint B) h
  rw [A.realAdjoint_mul B B, A.realAdjoint_mul A B, realAdjoint_J, realAdjoint_J] at this
  simpa [Hom] using this.symm

theorem euc_realAdjoint_eq_transpose (h : A.Hom B f) : B.euc A (A.polarisationAdjoint B f) = (A.euc B f)ᵀ := by
  have u : IsUnit A.Qᵀ.det := by simpa using A.Q_unit
  have : A.Qᵀ * (A.Q * A.polarisationAdjoint B f) = fᵀ * B.Qᵀ * B.Q := by
    rw [← Matrix.mul_assoc, gram, Matrix.mul_assoc fᵀ, gram, ← Matrix.mul_assoc fᵀ, ← transpose_mul, h, Pol.polarisationAdjoint]
    simp only [transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (intMat ℝ A.ψ), mul_inv, Matrix.one_mul]
  rw [euc, ← nonsing_inv_mul_cancel_left _ (A.Q * A.polarisationAdjoint B f) u, this]
  simp only [euc, transpose_mul, Matrix.mul_assoc, mul_nonsing_inv _ B.Q_unit, Matrix.mul_one, transpose_nonsing_inv]

theorem inner (h : A.Hom B f) (f') : ⟪A.vec B f, A.vec B f'⟫ = (A.polarisationAdjoint B f * f').trace := by
  have : (A.euc A (A.polarisationAdjoint B f * f')).trace = (A.polarisationAdjoint B f * f').trace := by
    rw [euc, trace_mul_cycle, nonsing_inv_mul _ A.Q_unit, Matrix.one_mul]
  rw [← this, A.euclidean_mul B, h.euc_realAdjoint_eq_transpose, PiLp.inner_apply, Fintype.sum_prod_type_right]
  simp [trace, mul_apply, vec, mul_comm]

theorem norm_vec_realAdjoint (h : A.Hom B f) : ‖B.vec A (A.polarisationAdjoint B f)‖ = ‖A.vec B f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_vec_sq, norm_vec_sq, h.euc_realAdjoint_eq_transpose, Finset.sum_comm]; rfl

variable {u : Matrix κ ι ℤ}

theorem adj (h : A.Hom B (intMat ℝ u)) : B.Hom A (intMat ℝ (adj A.ψ B.ψ u)) := by rw [int_adj]; exact h.hom_polarisationAdjoint

theorem inner_eq_trace_adj_mul (h : A.Hom B (intMat ℝ u)) (u') : ⟪A.intMatrixToEuclidean B u, A.intMatrixToEuclidean B u'⟫ = (Order.adj A.ψ B.ψ u * u').trace := by
  rw [int_trace, int_mul, int_adj]; exact h.inner _

theorem nsq (h : A.Hom B (intMat ℝ u)) : (nsq A.ψ B.ψ u : ℝ) = ‖A.intMatrixToEuclidean B u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, h.inner_eq_trace_adj_mul]; rfl

theorem norm_adj (h : A.Hom B (intMat ℝ u)) : ‖B.intMatrixToEuclidean A (Order.adj A.ψ B.ψ u)‖ = ‖A.intMatrixToEuclidean B u‖ := by
  rw [intVec_eq_vec_intMat, int_adj]; exact h.norm_vec_realAdjoint

theorem one_le (h : A.Hom B (intMat ℝ u)) (ne : A.intMatrixToEuclidean B u ≠ 0) : 1 ≤ ‖A.intMatrixToEuclidean B u‖ := by
  have : (0 : ℝ) < Order.nsq A.ψ B.ψ u := by rw [h.nsq]; positivity
  have : (1 : ℝ) ≤ Order.nsq A.ψ B.ψ u := by exact_mod_cast this
  rw [h.nsq] at this
  exact (one_le_sq_iff₀ (norm_nonneg _)).1 this

end Hom

def len (A : Pol ι) (a : ι → ℝ) : ℝ := (A.J *ᵥ a) ⬝ᵥ intMat ℝ A.ψ *ᵥ a

theorem dot_eq (M N : Matrix κ ι ℝ) (a b : ι → ℝ) : (M *ᵥ a) ⬝ᵥ N *ᵥ b = a ⬝ᵥ (Mᵀ * N) *ᵥ b := by
  rw [← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]

theorem len_eq (A : Pol ι) (a) : A.len a = (A.Q *ᵥ a) ⬝ᵥ A.Q *ᵥ a := by rw [len, dot_eq, dot_eq, gram]

theorem Hom.similar (h : A.Hom B f) {c : ℝ} (e : ∀ a, B.len (f *ᵥ a) = c * A.len a) : A.polarisationAdjoint B f * f = c • 1 := by
  refine A.euclidean_injective A ?_
  have e' (a) : a ⬝ᵥ ((A.euc B f)ᵀ * A.euc B f) *ᵥ a = c * a ⬝ᵥ a := by
    have := e (A.Q⁻¹ *ᵥ a)
    simp only [len_eq, mulVec_mulVec, mul_nonsing_inv _ A.Q_unit, one_mulVec, ← Matrix.mul_assoc] at this
    rwa [dot_eq] at this
  rw [A.euclidean_mul B, h.euc_realAdjoint_eq_transpose, show A.euc A (c • 1) = c • A.euc A 1 by simp [euc], euclidean_one]
  have s : ((A.euc B f)ᵀ * A.euc B f).IsSymm := by simp [IsSymm]
  generalize (A.euc B f)ᵀ * A.euc B f = G at e' s
  have d (i) : G i i = c := by simpa using e' (Pi.single i 1)
  ext i j
  by_cases ij : i = j
  · simp [ij, d]
  have := e' (Pi.single i 1 + Pi.single j 1)
  simp [mulVec_add, d, ij, Ne.symm ij, s.apply i j] at this ⊢
  linarith

theorem len_le (A : Pol ι) (B : Pol κ) (f : Matrix κ ι ℝ) (a) : B.len (f *ᵥ a) ≤ ‖A.vec B f‖ ^ 2 * A.len a := by
  have : B.Q *ᵥ f *ᵥ a = A.euc B f *ᵥ A.Q *ᵥ a := by
    rw [mulVec_mulVec, mulVec_mulVec, euc, nonsing_inv_mul_cancel_right _ _ A.Q_unit]
  rw [len_eq, len_eq, this, norm_vec_sq, Finset.sum_mul]
  generalize A.Q *ᵥ a = b
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [dotProduct, ← sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq ..

theorem norm_sq_le {c : ℝ} (h : ∀ a, B.len (f *ᵥ a) ≤ c * A.len a) : ‖A.vec B f‖ ^ 2 ≤ Fintype.card ι * c := by
  rw [norm_vec_sq, Finset.sum_comm, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun b _ => ?_
  have := h (A.Q⁻¹ *ᵥ Pi.single b 1)
  simp only [len_eq, mulVec_mulVec, mul_nonsing_inv _ A.Q_unit, one_mulVec, ← Matrix.mul_assoc, dotProduct_single] at this
  simpa [dotProduct, sq, euc] using this

end Pol

variable {h g g' : ℕ} {c₀ : ℝ} {w : Weil h c₀}

theorem exists_conj (w : Weil h c₀) : ∃ r : ℝ[X], w.P.map (Int.castRingHom ℝ) ∣ X * r - (w.p : ℝ[X]) ∧
    w.P.map (Int.castRingHom ℝ) ∣ w.j.comp r + w.j := by
  have root (z : ℂ) : aeval z (w.P.map (Int.castRingHom ℝ)) = aeval z w.P := aeval_map_algebraMap ℝ z w.P
  have p0 : (w.p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 w.prime.ne_zero
  have ne (z : ℂ) (e : aeval z w.P = 0) : z ≠ 0 := by
    rintro rfl; exact p0 (by simpa using (w.ordinary.weil 0 e).symm)
  obtain ⟨a, b, e⟩ : IsCoprime X (w.P.map (Int.castRingHom ℝ)) :=
    (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℝ ℂ _ _).2 fun z => by
      rw [root, aeval_X]; have := ne z; tauto
  have d : w.P.map (Int.castRingHom ℝ) ∣ X * (a * (w.p : ℝ[X])) - (w.p : ℝ[X]) :=
    ⟨-b * w.p, by linear_combination (w.p : ℝ[X]) * e⟩
  refine ⟨a * w.p, d, ?_⟩
  generalize a * (w.p : ℝ[X]) = r at d
  have sep : ((w.P.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ)).Separable := by
    have := w.ordinary.separable.map (f := algebraMap ℚ ℂ)
    rw [Polynomial.map_map] at this ⊢
    convert this using 2
    exact RingHom.ext_int _ _
  by_cases z : w.j.comp r + w.j = 0
  · simp [z]
  rw [← map_dvd_map' (algebraMap ℝ ℂ)]
  refine (IsAlgClosed.splits _).dvd_of_roots_le_roots sep.ne_zero ((Multiset.le_iff_subset (nodup_roots sep)).2 fun x hx => ?_)
  have hx : aeval x (w.P.map (Int.castRingHom ℝ)) = 0 := (mem_aroots.1 hx).2
  refine mem_aroots.2 ⟨z, ?_⟩
  have h1 := aeval_eq_zero_of_dvd_aeval_eq_zero d hx
  have h2 := aeval_eq_zero_of_dvd_aeval_eq_zero w.sq hx
  rw [root] at hx
  have : aeval x r = starRingEnd ℂ x := mul_left_cancel₀ (ne x hx) (by
    rw [Complex.mul_conj, ← Complex.sq_norm, w.ordinary.weil x hx]
    simpa [sub_eq_zero] using h1)
  rw [map_add, aeval_comp, this, aeval_conj]
  have : aeval x w.j ^ 2 = Complex.I ^ 2 := by simpa [add_eq_zero_iff_eq_neg] using h2
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with e | e <;> simp [e]

theorem real_root (D : DeligneModule g w.p w.P w.j) : aeval (intMat ℝ D.F) (w.P.map (Int.castRingHom ℝ)) = 0 :=
  (aeval_map_algebraMap ℝ _ w.P).trans (by rw [← int_aeval, D.root, int_zero])

def pol (D : DeligneModule g w.p w.P w.j) : Pol (HomologyBasisIndex g) where
  ψ := D.ψ
  J := aeval (intMat ℝ D.F) w.j
  unit := D.principal ▸ isUnit_one
  alt := D.alternating
  pos := by
    refine .of_dotProduct_mulVec_pos ?_ fun a ha => by simpa only [Pol.dot_eq, star_trivial] using D.positive a ha
    obtain ⟨r, a, b⟩ := exists_conj w
    have z {q} (d : w.P.map (Int.castRingHom ℝ) ∣ q) : aeval (intMat ℝ D.F) q = 0 := by
      obtain ⟨q, rfl⟩ := d; rw [map_mul, real_root, zero_mul]
    have a := z a
    have b := z b
    rw [map_sub, map_mul, aeval_X, map_natCast, sub_eq_zero] at a
    rw [map_add, aeval_comp, add_eq_zero_iff_eq_neg] at b
    have s := congrArg (intMat ℝ) D.similitude
    rw [int_mul, int_mul, int_nsmul, int_transpose] at s
    have e : (intMat ℝ D.F)ᵀ * intMat ℝ D.ψ = intMat ℝ D.ψ * aeval (intMat ℝ D.F) r := by
      refine smul_right_injective _ (Nat.cast_ne_zero (R := ℝ).2 w.prime.ne_zero) ?_
      simp only [Nat.cast_smul_eq_nsmul]
      rw [← smul_mul_assoc _ (intMat ℝ D.ψ), ← s, mul_assoc _ (intMat ℝ D.F), a, nsmul_eq_mul']
    have t : (aeval (intMat ℝ D.F) w.j)ᵀ = aeval (intMat ℝ D.F)ᵀ w.j := by
      simp [aeval_eq_sum_range, transpose_sum]
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    rw [transpose_mul, transpose_transpose, t, aeval_semiconj e, b, ← int_transpose, D.alternating, int_neg, neg_mul, mul_neg]

@[simp] theorem pol_ψ (D : DeligneModule g w.p w.P w.j) : (pol D).ψ = D.ψ := rfl

theorem hom_of_commute_frobenius {A : DeligneModule g w.p w.P w.j} {D : DeligneModule g' w.p w.P w.j} {f}
    (e : intMat ℝ D.F * f = f * intMat ℝ A.F) : (pol A).Hom (pol D) f := aeval_semiconj e _

theorem hom {A : DeligneModule g w.p w.P w.j} {D : DeligneModule g' w.p w.P w.j} {f : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ}
    (e : D.F * f = f * A.F) : (pol A).Hom (pol D) (intMat ℝ f) := hom_of_commute_frobenius (by rw [← int_mul, e, int_mul])

end ShtukaTheory.Abelian.Order.Lifts
