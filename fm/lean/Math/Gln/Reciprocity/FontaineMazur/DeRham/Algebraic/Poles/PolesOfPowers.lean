import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Poles.GelfondLemmaFactor
import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.Eigenvalues

noncomputable section

open Finset Polynomial FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Size
open scoped Nat

namespace FontaineMazurTheory.DeRham.Algebraic

namespace Poles

variable {A B K ι : Type} [CommRing A] [CommRing B] [Algebra A B] [Field K] [CharZero K] [Algebra A K] [Fintype ι]
  {J : ℕ}

theorem isIntegral_of_sums {α : ι → K}
    (h : ∀ k < Fintype.card ι, IsIntegral A ((∑ i, α i ^ (k + 1)) / (Fintype.card ι)!)) (i₀ : ι) :
    IsIntegral A (α i₀) := by
  classical
  have sign (k : ℕ) : IsIntegral A ((-1 : K) ^ k) := isIntegral_one.neg.pow k
  have esymm (k) (le : k ≤ Fintype.card ι) : IsIntegral A ((univ.val.map α).esymm k) := by
    induction k using Nat.strong_induction_on with | _ k ih
    rcases k.eq_zero_or_pos with rfl | pos
    · simpa [Multiset.esymm] using isIntegral_one
    obtain ⟨c, hc⟩ := Nat.dvd_factorial pos le
    have ne : (c : K) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hc ▸ Nat.factorial_ne_zero _))
    have ne' : (k : K) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
    have newton := congrArg (MvPolynomial.aeval α) (MvPolynomial.mul_esymm_eq_sum ι ℤ k)
    simp only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one, MvPolynomial.psum,
      MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.aeval_X] at newton
    rw [← mul_div_cancel_left₀ (Multiset.esymm _ k) ne', newton, mul_div_assoc, sum_div]
    refine (sign _).mul (.sum _ fun ⟨a, b⟩ mem => ?_)
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal] at mem
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [mul_div_assoc]
    refine ((sign _).mul (ih a mem.2 (by omega))).mul ?_
    refine (congrArg (IsIntegral A (A := K)) ?_).mpr ((h b (by omega)).nsmul c)
    rw [hc, nsmul_eq_mul, Nat.cast_mul]
    field_simp
  have : Nonempty ι := ⟨i₀⟩
  have card : (univ.val.map α).card = Fintype.card ι := by simp
  have deg := (natDegree_multiset_prod_X_sub_C_eq_card (univ.val.map α)).trans card
  refine .of_aeval_monic_of_isIntegral_coeff (monic_multisetProd_X_sub_C (univ.val.map α))
    (deg ▸ Fintype.card_ne_zero) ?_ fun k => ?_
  · rw [eval_multiset_prod, Multiset.prod_eq_zero (by simpa using ⟨i₀, sub_self _⟩)]
    exact isIntegral_zero
  rcases le_or_gt k (Fintype.card ι) with le | gt
  · rw [Multiset.prod_X_sub_C_coeff _ (card ▸ le)]
    exact (sign _).mul (esymm _ (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (deg ▸ gt)]
    exact isIntegral_zero

theorem isIntegral_mul_sum_pow [IsAlgClosed K] (pos : 0 < J) {c : K} {α : ι → K} (h : ∀ i, IsIntegral A (c * α i ^ J)) :
    IsIntegral A (c * (∑ i, α i) ^ J) := by
  obtain ⟨u, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c pos
  simp only [← mul_pow, mul_sum] at h ⊢
  exact (IsIntegral.sum _ fun i _ => (h i).of_pow pos).pow _

variable [IsDomain B] [DecidableEq ι]

variable (B) in
theorem exists_closure [CharZero B] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra B Ω), IsAlgClosed Ω ∧ CharZero Ω ∧ FaithfulSMul B Ω :=
  ⟨AlgebraicClosure (FractionRing B), inferInstance, inferInstance, inferInstance, inferInstance, .trans B (FractionRing B) _⟩

theorem isIntegral_trace_pow [CharZero B] (pos : 0 < J) {c : A} {M : Matrix ι ι B}
    (h : ∀ k < Fintype.card ι, IsIntegral A (algebraMap A B c * (M ^ (J * (k + 1))).trace)) :
    IsIntegral A (algebraMap A B ((Fintype.card ι)! * c) * M.trace ^ J) := by
  obtain ⟨Ω, _, _, _, _, _⟩ := exists_closure B
  let _ := ((algebraMap B Ω).comp (algebraMap A B)).toAlgebra
  obtain ⟨f, inj⟩ : ∃ f : B →ₐ[A] Ω, Function.Injective f :=
    ⟨⟨algebraMap B Ω, fun _ => rfl⟩, FaithfulSMul.algebraMap_injective B Ω⟩
  obtain ⟨α, hα⟩ := Eigenvalues.exists_charpoly_eq_prod (f.mapMatrix M)
  have tr j : f (M ^ j).trace = ∑ i, α i ^ j := by
    rw [← Eigenvalues.trace_pow hα, ← map_pow]; exact AddMonoidHom.map_trace ..
  rw [← isIntegral_algHom_iff f inj, map_mul, map_pow, ← pow_one M, tr, f.commutes]
  refine isIntegral_mul_sum_pow pos (isIntegral_of_sums fun k lt => ?_)
  have ne : ((Fintype.card ι)! : Ω) ≠ 0 := mod_cast Nat.factorial_ne_zero _
  refine (congrArg (IsIntegral A (A := Ω)) ?_).mpr
    (((isIntegral_algebraMap (x := (Fintype.card ι)! * c)).pow k).mul ((h k lt).map f))
  simp only [map_mul, tr, f.commutes, map_natCast, mul_pow, ← mul_sum, pow_one, ← pow_mul]
  field_simp; ring

variable [IsDomain A] [FaithfulSMul A B] {y t g : A} {z : B}

theorem isIntegral_iff_scaleRoots (ne : y ≠ 0) :
    IsIntegral A z ↔ ∃ P : A[X], P.Monic ∧ aeval (algebraMap A B y * z) (P.scaleRoots y) = 0 :=
  exists_congr fun P => by simp [aeval_def, scaleRoots_eval₂_mul, ne]

variable [IsIntegrallyClosed A]

theorem dvd_of_isIntegral (ne : y ≠ 0) (h : IsIntegral A z) (e : algebraMap A B y * z = algebraMap A B t) : y ∣ t := by
  obtain ⟨P, monic, root⟩ := (isIntegral_iff_scaleRoots ne).1 h
  rw [e, aeval_algebraMap_apply, FaithfulSMul.algebraMap_eq_zero_iff] at root
  obtain ⟨w, hw⟩ : algebraMap A (FractionRing A) y ∣ algebraMap A _ t := (Ne.isUnit (by simpa)).dvd
  obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1
    ((isIntegral_iff_scaleRoots (z := w) ne).2 ⟨P, monic, by rw [← hw, aeval_algebraMap_apply, root, map_zero]⟩)
  exact ⟨w, IsFractionRing.injective A (FractionRing A) (by rw [hw, map_mul])⟩

theorem dvd_trace_pow [CharZero A] (b : Module.Basis ι A B) (pos : 0 < J) (ne : y ≠ 0) {P : A[X]} (monic : P.Monic)
    (root : aeval (algebraMap A B g * z ^ J) (P.scaleRoots y) = 0) : y ∣ g * Algebra.trace A B z ^ J := by
  have := b.index_nonempty
  obtain ⟨Ω, _, _, _, _, _⟩ := exists_closure A
  have ne' : algebraMap A Ω y ≠ 0 := by simpa
  let f := (Algebra.ofId A Ω).mapMatrix.comp (Algebra.leftMulMatrix b)
  obtain ⟨α, hα⟩ := Eigenvalues.exists_charpoly_eq_prod (f z)
  have tr : algebraMap A Ω (Algebra.trace A B z) = ∑ i, α i := by
    have := Eigenvalues.trace_pow hα 1
    simp only [pow_one] at this
    rw [← this, Algebra.trace_eq_matrix_trace b]; exact AddMonoidHom.map_trace ..
  have roots (Q : A[X]) (h : aeval z Q = 0) i : aeval (α i) Q = 0 := by
    have := spectrum.subset_polynomial_aeval (f z) (Q.map (algebraMap A Ω)) ⟨α i,
      Matrix.mem_spectrum_iff_isRoot_charpoly.2 (by rw [hα, isRoot_prod]; exact ⟨i, by simp⟩), rfl⟩
    rw [aeval_map_algebraMap, aeval_algHom_apply, h, map_zero] at this
    simpa using this
  refine dvd_of_isIntegral ne (isIntegral_mul_sum_pow pos (c := algebraMap A Ω g / algebraMap A Ω y) (α := α) fun i =>
    (isIntegral_iff_scaleRoots ne).2 ⟨P, monic, ?_⟩) (by rw [map_mul, map_pow, tr]; field_simp)
  rw [← mul_assoc, mul_div_cancel₀ _ ne']
  have := roots ((P.scaleRoots y).comp (C g * X ^ J)) (by simpa [aeval_comp] using root) i
  rwa [aeval_comp, aeval_mul, aeval_C, aeval_X_pow] at this

theorem discr_ne_zero [CharZero A] (b : Module.Basis ι A B) : (Algebra.traceMatrix A b).det ≠ 0 := by
  have := Module.Finite.of_basis b
  have := b.index_nonempty
  rw [Algebra.traceMatrix_of_basis]
  refine (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1
    ((Algebra.traceForm_isSymm (R := A) (S := B)).isRefl.nondegenerate_iff_separatingLeft.2 fun z h => ?_)
  by_contra ne
  obtain ⟨f, f0, w, e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := A) z).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ne)
  have := h w
  rw [Algebra.traceForm_apply, ← e, Algebra.trace_algebraMap_of_basis b] at this
  simp [f0] at this

theorem exists_of_pow_dvd {d : ℕ} {y g t : Poly d} (y0 : y ≠ 0) (g0 : g ≠ 0) (lt : g.degreeOf 0 < J)
    (dvd : y ^ J ∣ g * t ^ J) : ∃ c : Poly d, c ≠ 0 ∧ c.degreeOf 0 ≤ 0 ∧ y ∣ c * t := by
  obtain ⟨y, t, z, coprime, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors y y0 t
  rw [mul_pow, mul_pow, mul_left_comm, mul_dvd_mul_iff_left (pow_ne_zero _ (left_ne_zero_of_mul y0))] at dvd
  have := degreeOf_le_of_dvd (coprime.pow.dvd_of_dvd_mul_right dvd) g0 0
  rw [MvPolynomial.degreeOf_pow_eq _ _ _ (right_ne_zero_of_mul y0)] at this
  exact ⟨y, right_ne_zero_of_mul y0, by nlinarith, t, by ring⟩

end Poles

namespace FreeOrder

open Poles

variable {ℓ d J c : ℕ} [Fact ℓ.Prime] (O : FreeOrder ℓ d) {a : ℤ_[ℓ]}

def IsRegular (a : ℤ_[ℓ]) : Prop := ∃ (J : ℕ) (g : Poly d), g ≠ 0 ∧ g.degreeOf 0 < J ∧ O.θ.IsIntegralElem (O.θ g * a ^ J)

theorem faithful : letI := O.θ.toAlgebra; FaithfulSMul (Poly d) ℤ_[ℓ] :=
  letI := O.θ.toAlgebra
  (faithfulSMul_iff_algebraMap_injective ..).2 ((injective_iff_map_eq_zero _).2 fun _ => not_imp_not.1 O.order.θ_ne_zero)

theorem exists_subalgebra : letI := O.θ.toAlgebra
    ∃ (B : Subalgebra (Poly d) ℤ_[ℓ]) (b : Module.Basis O.ι (Poly d) B), (∀ i, b i = O.e i) ∧
      ∀ v, b.equivFun.symm v = O.order.val v := by
  let _ := O.θ.toAlgebra
  have free : LinearIndependent (Poly d) O.e := Fintype.linearIndependent_iff.2 fun v h => congrFun (O.independent v h)
  let B := (Submodule.span (Poly d) (Set.range O.e)).toSubalgebra (Submodule.subset_span ⟨_, O.e_one⟩) fun x y hx hy => by
    refine (?_ : _ * _ ≤ Submodule.span (Poly d) _) (Submodule.mul_mem_mul hx hy)
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun _).2 (O.exists_mul i j)
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis O.ι (Poly d) B, ∀ i, b i = O.e i :=
    ⟨Module.Basis.span free, fun i => congrArg Subtype.val (Module.Basis.span_apply free i)⟩
  exact ⟨B, b, hb, fun v => by simp [hb]; rfl⟩

variable {O}

theorem isIntegralElem_of_mem (h : a ∈ O.order.val.range) : O.θ.IsIntegralElem a := by
  let _ := O.θ.toAlgebra
  obtain ⟨B, b, -, e⟩ := O.exists_subalgebra
  obtain ⟨v, rfl⟩ := h
  have := Module.Finite.of_basis b
  exact e v ▸ (IsIntegral.of_finite (Poly d) _).map B.val

theorem isRegular_trace {r : ℕ} {M : Matrix (Fin r) (Fin r) ℤ_[ℓ]} (lt : r * c < J)
    (h : ∀ k < r, O.HasDenominator (M ^ (J * (k + 1))).trace c) : O.IsRegular M.trace := by
  let _ := O.θ.toAlgebra
  choose! g g0 deg mem using h
  refine ⟨J, (Fintype.card (Fin r))! * ∏ k ∈ range r, g k, mul_ne_zero (mod_cast Nat.factorial_ne_zero _)
    (prod_ne_zero_iff.2 fun k hk => g0 k (mem_range.1 hk)), lt.trans_le' ?_,
    isIntegral_trace_pow (by omega) fun k hk => ?_⟩
  · grw [← MvPolynomial.C_eq_coe_nat, MvPolynomial.degreeOf_C_mul_le, MvPolynomial.degreeOf_prod_le]
    simpa using sum_le_card_nsmul _ _ _ fun k hk => deg k (mem_range.1 hk)
  · rw [Fintype.card_fin] at hk
    rw [← prod_erase_mul _ _ (mem_range.2 hk), map_mul, mul_assoc]
    exact isIntegral_algebraMap.mul (isIntegralElem_of_mem (mem k hk))

theorem IsRegular.ne_one (h : O.IsRegular a) : O.θ (.X 0) * (1 + ℓ * a) ≠ 1 := by
  let _ := O.θ.toAlgebra
  have := O.faithful
  obtain ⟨J, g, g0, lt, integral⟩ := h
  intro e
  have X0 : (.X 0 : Poly d) ≠ 0 := MvPolynomial.X_ne_zero _
  have dvd : (.X 0 : Poly d) ^ J ∣ g * (1 - .X 0) ^ J := by
    refine dvd_of_isIntegral (pow_ne_zero _ X0) (IsIntegral.nsmul (R := Poly d) integral (ℓ ^ J)) ?_
    change O.θ _ * _ = O.θ _
    rw [map_mul, map_pow, map_pow, map_sub, map_one, show 1 - O.θ (.X 0) = O.θ (.X 0) * ℓ * a by linear_combination -e]
    simp only [nsmul_eq_mul]; push_cast; ring
  have := degreeOf_le_of_dvd ((IsCoprime.pow ⟨1, 1, by ring⟩).dvd_of_dvd_mul_right dvd) g0 0
  simp [MvPolynomial.degreeOf_pow_eq _ _ _ X0] at this; omega

end FreeOrder

open Poles in
theorem Stage.exists_conductor {R : Rep} {d ω : ℕ} (s : Stage R d ω) : ∃ δ : Poly d, δ ≠ 0 ∧
    Bounded δ (2 * (4 * s.S) ^ 2) (2 * (4 * s.S) ^ 2) ∧
    ∀ {a h}, s.IsFraction a h → s.IsRegular a → s.HasDenominator (s.θ δ * a) 0 := by
  let _ := s.θ.toAlgebra
  have := s.faithful
  have card := s.card_le
  obtain ⟨B, b, hb, val⟩ := s.exists_subalgebra
  refine ⟨_, discr_ne_zero b, bounded_det (fun i j => ?_) (by omega), ?_⟩
  · rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.trace_eq_matrix_trace b]
    refine (Bounded.sum (D := s.S + s.S) (H := s.S + s.S + Fintype.card s.ι) (fun k _ => ?_)
      (card.trans Nat.lt_two_pow_self.le)).mono (by omega) (by omega)
    obtain ⟨v, e, hv⟩ := (s.holds_mul i j).mul_of_basis (s.holds_mul k)
    have : b i * b j * b k = b.equivFun.symm v := Subtype.ext (by rw [val, e]; simp [hb, mul_comm])
    rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, this, ← b.equivFun_apply, LinearEquiv.apply_symm_apply]
    exact hv k
  rintro a h ⟨y, y0, -, v, e, -⟩ ⟨J, g, g0, lt, integral⟩
  refine FreeOrder.hasDenominator_of_dvd (c := 0) y0 e fun i => exists_of_pow_dvd y0 g0 lt ?_
  have := Module.Finite.of_basis b
  set G := Algebra.traceMatrix (Poly d) b
  obtain ⟨w, hw⟩ : ∃ w, G.det * v i = Algebra.trace (Poly d) B (b.equivFun.symm v * w) := by
    refine ⟨∑ k, G.adjugate i k • b k, ?_⟩
    have := congr(G.adjugate.mulVec $(Algebra.traceMatrix_of_basis_mulVec b (b.equivFun.symm v)) i)
    rw [Matrix.mulVec_mulVec, G.adjugate_mul, LinearEquiv.apply_symm_apply, Matrix.smul_mulVec, Matrix.one_mulVec] at this
    simp only [mul_sum, map_sum, mul_smul_comm, map_smul]
    exact this
  obtain ⟨P, monic, root⟩ := (isIntegral_iff_scaleRoots (pow_ne_zero J y0)).1
    (IsIntegral.mul (R := Poly d) integral (((IsIntegral.of_finite (Poly d) w).map B.val).pow J))
  rw [hw]
  refine dvd_trace_pow b (by omega) (pow_ne_zero J y0) monic (Subtype.ext (Eq.trans ?_ root))
  rw [← Subalgebra.aeval_coe]
  congr 2
  change s.θ g * (((b.equivFun.symm v : B) : ℤ_[R.ℓ]) * w) ^ J = s.θ (y ^ J) * (_ * (w : ℤ_[R.ℓ]) ^ J)
  rw [val, e, map_pow]; ring

end FontaineMazurTheory.DeRham.Algebraic
