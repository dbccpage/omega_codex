import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.MahlerCompactness
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.PeriodMatrix
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.LatticeWithoutShortVector

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian Matrix Polynomial
open SiegelFamily (sym siegel pos)
open SiegelFamily.MahlerCompactnessTori SiegelFamily.SymplecticPeriodMatrix
open scoped MatrixOrder

namespace HermiteReductionSmallBasis
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem gram (A : Matrix ι ι ℝ) (a b : ι → ℝ) : (A *ᵥ a) ⬝ᵥ A *ᵥ b = a ⬝ᵥ (Aᵀ * A) *ᵥ b := by
  rw [← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]

omit [DecidableEq ι] in
theorem dot_le {x : ι → ℝ} {c : ℝ} (h : ∀ i, |x i| ≤ c) : x ⬝ᵥ x ≤ Fintype.card ι * c ^ 2 := by
  refine (Finset.sum_le_sum (g := fun _ => c ^ 2) fun i _ => ?_).trans (by simp)
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

theorem form_sq_le {A ψ K : Matrix ι ι ℝ} (hA : Aᵀ * A = ψ * K) (hψ : ψᵀ = -ψ) (hK : K * K = -1) (a b : ι → ℝ) :
    (a ⬝ᵥ ψ *ᵥ b) ^ 2 ≤ ((A *ᵥ a) ⬝ᵥ A *ᵥ a) * ((A *ᵥ b) ⬝ᵥ A *ᵥ b) := by
  have h1 : (A *ᵥ a) ⬝ᵥ A *ᵥ K *ᵥ b = -(a ⬝ᵥ ψ *ᵥ b) := by
    rw [gram, mulVec_mulVec, hA, Matrix.mul_assoc, hK, Matrix.mul_neg, Matrix.mul_one, neg_mulVec, dotProduct_neg]
  have h2 : Kᵀ * (Aᵀ * A) * K = Aᵀ * A := by
    have := congrArg transpose hA
    rw [transpose_mul, transpose_transpose, transpose_mul, hψ] at this
    conv_rhs => rw [this]
    rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, hK, Matrix.mul_neg ψ, Matrix.mul_one]
  have h3 : (A *ᵥ K *ᵥ b) ⬝ᵥ A *ᵥ K *ᵥ b = (A *ᵥ b) ⬝ᵥ A *ᵥ b := by
    rw [gram, gram, form_mul, h2]
  rw [← neg_sq, ← h1, ← h3]
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A *ᵥ a) (A *ᵥ K *ᵥ b)

theorem lattice : ∃ C : ℕ, ∀ (p : ℕ) (j : ℝ[X]) (ψ F : Matrix ι ι ℤ) (A : Matrix ι ι ℝ), 2 ≤ p → ψᵀ = -ψ →
    Fᵀ * ψ * F = p • ψ → aeval (intMat ℝ F) j * aeval (intMat ℝ F) j = -1 → Aᵀ * A = intMat ℝ ψ * aeval (intMat ℝ F) j →
    |A.det| = 1 → ∃ U : Matrix ι ι ℤ, IsUnit U ∧ ∀ i k,
      ((Uᵀ * ψ * U) i k).natAbs ≤ p ^ C ∧ ((Uᵀ * ψ * F * U) i k).natAbs ≤ p ^ C := by
  obtain ⟨K, H⟩ := Curves.exists_short (ι := ι) 1 one_pos
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card ι := ⟨_, rfl⟩
  refine ⟨n + (n + 1) * K * 2 + 1, fun p j ψ F A hp hψ hF hK hA hd => ?_⟩
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have p1 : (1 : ℝ) ≤ p := by linarith
  have np : (n : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < p)).le
  have hψ' : (intMat ℝ ψ)ᵀ = -intMat ℝ ψ := by
    rw [← transpose_map, hψ]
    ext i k
    simp
  have hF' : (intMat ℝ F)ᵀ * intMat ℝ ψ * intMat ℝ F = (p : ℝ) • intMat ℝ ψ := by
    rw [← transpose_map, ← intMat_mul, ← intMat_mul, hF]
    ext i k
    simp only [map_apply, Matrix.smul_apply]
    simp
  have comm : aeval (intMat ℝ F) j * intMat ℝ F = intMat ℝ F * aeval (intMat ℝ F) j := by
    simpa using congrArg (aeval (intMat ℝ F)) (mul_comm j X)
  obtain ⟨q, hq⟩ : ∃ q : (ι → ℝ) → ℝ, ∀ a, q a = (A *ᵥ a) ⬝ᵥ A *ᵥ a := ⟨_, fun _ => rfl⟩
  have q0 (a) : 0 ≤ q a := by
    rw [hq]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have qF (a) : q (intMat ℝ F *ᵥ a) = p * q a := by
    rw [hq, hq, gram, gram, form_mul, hA, Matrix.mul_assoc, Matrix.mul_assoc, comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hF', Matrix.smul_mul, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have qk (k : ℕ) (a) : q ((intMat ℝ F ^ k) *ᵥ a) = (p : ℝ) ^ k * q a := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, qF, ih, pow_succ', mul_assoc]
  have cs (a b) : (a ⬝ᵥ intMat ℝ ψ *ᵥ b) ^ 2 ≤ q a * q b := by
    rw [hq, hq]
    exact form_sq_le hA hψ' hK a b
  have cast (M : Matrix ι ι ℤ) (s t : ι → ℤ) :
      ((s ⬝ᵥ M *ᵥ t : ℤ) : ℝ) = (fun i => (s i : ℝ)) ⬝ᵥ intMat ℝ M *ᵥ fun i => (t i : ℝ) := by
    simp [dotProduct, mulVec]
  have cpow (k : ℕ) : intMat ℝ (F ^ k) = intMat ℝ F ^ k := (Int.castRingHom ℝ).mapMatrix.map_pow F k
  obtain ⟨U, hU, le⟩ := H A hd ((p : ℝ) ^ (n + 1)) (p2.trans (le_self_pow₀ p1 (by omega))) fun t ht => by
    obtain ⟨k, kn, hk⟩ : ∃ k, k ≤ n ∧ t ⬝ᵥ (ψ * F ^ k) *ᵥ t ≠ 0 := by
      by_contra! h
      have h0 : q (fun i => t i) = 0 := by
        have dg : (j %ₘ (intMat ℝ F).charpoly).natDegree < n + 1 := by
          have := natDegree_modByMonic_le j (intMat ℝ F).charpoly_monic
          rw [charpoly_natDegree_eq_dim] at this
          omega
        rw [hq, gram, hA, aeval_eq_aeval_mod_charpoly, aeval_eq_sum_range' dg, Finset.mul_sum, sum_mulVec, dotProduct_sum]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Matrix.mul_smul, smul_mulVec, dotProduct_smul, ← cpow, ← intMat_mul, ← cast,
          h k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), Int.cast_zero, smul_zero]
      rw [hq, dotProduct_self_eq_zero] at h0
      have := eq_zero_of_mulVec_eq_zero (abs_pos.1 (hd ▸ one_pos)) h0
      exact ht (funext fun i => by simpa using congrFun this i)
    have h1 : (1 : ℝ) ≤ ((t ⬝ᵥ (ψ * F ^ k) *ᵥ t : ℤ) : ℝ) ^ 2 := by
      exact_mod_cast (sq_pos_of_ne_zero hk : 0 < (t ⬝ᵥ (ψ * F ^ k) *ᵥ t) ^ 2)
    rw [cast, intMat_mul, cpow, ← mulVec_mulVec] at h1
    generalize (fun i => (t i : ℝ)) = a at h1 ⊢
    have h2 := h1.trans (cs _ _)
    rw [qk] at h2
    have h3 : q a ≤ (p : ℝ) ^ n * ‖A *ᵥ a‖ ^ 2 := by
      rw [hq]
      refine (dot_le fun i => norm_le_pi_norm (A *ᵥ a) i).trans ?_
      rw [← hn]
      gcongr
    have h4 := q0 a
    refine (one_le_pow_iff_of_nonneg (by positivity) (by norm_num : 4 ≠ 0)).1 (h2.trans ?_)
    calc _ ≤ (p : ℝ) ^ n * ‖A *ᵥ a‖ ^ 2 * ((p : ℝ) ^ (2 * n + 4) * ((p : ℝ) ^ n * ‖A *ᵥ a‖ ^ 2)) := by
          gcongr
          omega
      _ = _ := by ring
  refine ⟨U, (isUnit_iff_isUnit_det _).2 hU, fun i k => ?_⟩
  have up (i) : q (fun l => U l i) ≤ (p : ℝ) ^ (n + (n + 1) * K * 2) := by
    rw [hq]
    refine (dot_le (c := ((p : ℝ) ^ (n + 1)) ^ K) fun l => le l i).trans ?_
    rw [← hn, pow_add (p : ℝ) n ((n + 1) * K * 2), pow_mul, pow_mul]
    gcongr
  have key (e : ℕ) (he : e ≤ 2) : ((Uᵀ * (ψ * F ^ e) * U) i k).natAbs ≤ p ^ (n + (n + 1) * K * 2 + 1) := by
    have e1 : (Uᵀ * (ψ * F ^ e) * U) i k = (fun l => U l i) ⬝ᵥ (ψ * F ^ e) *ᵥ fun l => U l k := by
      rw [Matrix.mul_assoc]
      rfl
    rw [← Nat.cast_le (α := ℝ), Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow, e1, cast, intMat_mul, cpow, ← mulVec_mulVec]
    refine abs_le_of_sq_le_sq' ((cs _ _).trans ?_) (by positivity) |> abs_le.2
    rw [qk]
    have := up i
    have := up k
    have := q0 fun l => U l k
    calc _ ≤ (p : ℝ) ^ (n + (n + 1) * K * 2) * ((p : ℝ) ^ 2 * (p : ℝ) ^ (n + (n + 1) * K * 2)) := by gcongr
      _ = _ := by ring
  exact ⟨by simpa using key 0 (by omega), by simpa [Matrix.mul_assoc] using key 1 (by omega)⟩
end

variable {g : ℕ} {τ : sym g} {K : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℝ}

theorem coords (h : ∀ a, pos τ (K *ᵥ a) = Complex.I • pos τ a) (a : HomologyBasisIndex g → ℝ) :
    matrixRealPart τ.1 *ᵥ ((K *ᵥ a) ∘ .inl) + (K *ᵥ a) ∘ .inr = -(mim τ.1 *ᵥ (a ∘ .inl)) ∧
      mim τ.1 *ᵥ ((K *ᵥ a) ∘ .inl) = matrixRealPart τ.1 *ᵥ (a ∘ .inl) + a ∘ .inr := by
  have h1 : periodPoint₂ τ.1 (K *ᵥ a) = Complex.I • periodPoint₂ τ.1 a := h a
  generalize K *ᵥ a = b at h1 ⊢
  rw [elim_eta a, elim_eta b, periodPoint_elim, periodPoint_elim] at h1
  constructor
  · ext i
    simpa [rl] using congrArg Complex.re (congrFun h1 i)
  · ext i
    simpa [rl] using congrArg Complex.im (congrFun h1 i)

theorem im_pos (hτ : τ ∈ siegel g) (x : Fin g → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ mim τ.1 *ᵥ x := by
  simpa [mim, mulVec, dotProduct, Finset.mul_sum, mul_assoc] using hτ x hx

theorem sq_eq (hτ : τ ∈ siegel g) (h : ∀ a, pos τ (K *ᵥ a) = Complex.I • pos τ a) : K * K = -1 := by
  have (a : HomologyBasisIndex g → ℝ) : K *ᵥ K *ᵥ a = -a := by
    obtain ⟨h1, h2⟩ := coords h a
    obtain ⟨h3, h4⟩ := coords h (K *ᵥ a)
    generalize K *ᵥ K *ᵥ a = c at h3 h4 ⊢
    have h5 : c ∘ .inl = -(a ∘ .inl) := by
      rw [← add_eq_zero_iff_eq_neg]
      by_contra h0
      have := im_pos hτ _ h0
      rw [mulVec_add, h4, h1, neg_add_cancel, dotProduct_zero] at this
      exact lt_irrefl _ this
    rw [h5, h2, mulVec_neg, neg_add, add_right_inj] at h3
    ext (i | i)
    · exact congrFun h5 i
    · exact congrFun h3 i
  exact form_ext fun a b => by rw [← mulVec_mulVec, this, neg_mulVec, one_mulVec]

theorem metric (h : ∀ a, pos τ (K *ᵥ a) = Complex.I • pos τ a) (a b : HomologyBasisIndex g → ℝ) : b ⬝ᵥ (J (Fin g) ℝ * K) *ᵥ a =
    ((K *ᵥ a) ∘ .inl) ⬝ᵥ mim τ.1 *ᵥ ((K *ᵥ b) ∘ .inl) + (b ∘ .inl) ⬝ᵥ mim τ.1 *ᵥ (a ∘ .inl) := by
  have hX : (matrixRealPart τ.1)ᵀ = matrixRealPart τ.1 := by
    ext i j
    simp [matrixRealPart, τ.2 i j]
  obtain ⟨h1, -⟩ := coords h a
  rw [(coords h b).2, ← mulVec_mulVec, ← neg_eq_iff_eq_neg.2 h1]
  generalize K *ᵥ a = c
  conv_lhs => rw [elim_eta b, elim_eta c, form_elim]
  rw [dotProduct_neg, dotProduct_add, dotProduct_add, dotProduct_mulVec (b ∘ Sum.inl), ← mulVec_transpose, hX,
    dotProduct_comm (matrixRealPart τ.1 *ᵥ _), dotProduct_comm (b ∘ Sum.inr)]
  ring

theorem exists_root (hτ : τ ∈ siegel g) (h : ∀ a, pos τ (K *ᵥ a) = Complex.I • pos τ a) :
    ∃ A : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℝ, Aᵀ * A = J (Fin g) ℝ * K ∧ |A.det| = 1 := by
  have hY : (mim τ.1)ᵀ = mim τ.1 := by
    ext i j
    simp [mim, τ.2 i j]
  have sy (x y : Fin g → ℝ) : x ⬝ᵥ mim τ.1 *ᵥ y = y ⬝ᵥ mim τ.1 *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hY, dotProduct_comm]
  have nn (x : Fin g → ℝ) : 0 ≤ x ⬝ᵥ mim τ.1 *ᵥ x := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (im_pos hτ x hx).le
  have ps : (J (Fin g) ℝ * K).PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      refine form_ext fun a b => ?_
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, metric h, metric h, sy, sy (b ∘ .inl)]
    · rw [star_trivial, metric h]
      exact add_nonneg (nn _) (nn _)
  obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ps.nonneg
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hA
  refine ⟨A, hA.symm, ?_⟩
  have d1 := J_det_mul_J_det (Fin g) ℝ
  have d2 : K.det * K.det = 1 := by rw [← det_mul, sq_eq hτ h, ← J_squared, det_mul, d1]
  have d3 := congrArg det hA
  rw [det_mul, det_mul, det_transpose] at d3
  have d4 : |A.det| ^ 4 = 1 := by
    rw [Even.pow_abs (by decide)]
    calc _ = A.det * A.det * (A.det * A.det) := by ring
      _ = (J (Fin g) ℝ).det * (J (Fin g) ℝ).det * (K.det * K.det) := by rw [← d3]; ring
      _ = 1 := by rw [d1, d2, one_mul]
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by norm_num)).1 d4

end HermiteReductionSmallBasis
open HermiteReductionSmallBasis

theorem aSmall : ASmall := by
  intro g
  obtain ⟨C, H⟩ := lattice (ι := HomologyBasisIndex g)
  refine ⟨C, fun p j τ F hp hτ hF h => ?_⟩
  obtain ⟨A, hA, hd⟩ := exists_root hτ h
  refine H p j _ F A hp (J_transpose _ _) hF (sq_eq hτ h) (hA.trans ?_) hd
  congr 1
  exact (map_J _ (Int.castRingHom ℝ)).symm

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
