import Gln.Motives.Shtukas.AbelianVarieties.Statement.Moduli

noncomputable section
namespace AbelianMotives.ClassicalResults₂
open Matrix Polynomial ShtukaTheory.Abelian

section Norm
variable {E F E' F' : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E']
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [FiniteDimensional ℂ F']
  [CompleteSpace E] [CompleteSpace F] [CompleteSpace E'] [CompleteSpace F']
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem exists_eigenvalue_norm [Nontrivial E] {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) :
    ∃ (r : ℝ) (z : E), |r| = ‖T‖ ∧ z ≠ 0 ∧ T z = r • z := by
  have key {r : ℝ} (h : r ∈ spectrum ℝ T) : ∃ z : E, z ≠ 0 ∧ T z = r • z := by
    by_contra n
    refine spectrum.mem_iff.1 h (ContinuousLinearMap.isUnit_iff_bijective.2 ?_)
    have inj : Function.Injective (algebraMap ℝ (E →L[ℂ] E) r - T) := by
      refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
      by_contra z0
      refine n ⟨z, z0, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one, _root_.sub_apply, sub_eq_zero] at hz
      exact hz.symm
    exact ⟨inj, (LinearMap.injective_iff_surjective (f := (algebraMap ℝ (E →L[ℂ] E) r - T).toLinearMap)).1 inj⟩
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum (a := T) hT with h | h
  · obtain ⟨z, hz⟩ := key h
    exact ⟨_, z, abs_norm T, hz⟩
  · obtain ⟨z, hz⟩ := key h
    exact ⟨_, z, by rw [abs_neg, abs_norm], hz⟩

theorem exists_mulVec_eq_smul_iff {M : Matrix ι ι ℝ} {r : ℝ} :
    (∃ a, a ≠ 0 ∧ M *ᵥ a = r • a) ↔ M.charpoly.eval r = 0 := by
  rw [eval_charpoly, ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  rw [sub_mulVec, sub_eq_zero, eq_comm]
  have : scalar ι r *ᵥ a = r • a := by ext i; simp [mulVec_diagonal]
  rw [this]

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
theorem norm_le_of_charpoly_eq {T : E →L[ℂ] E} {T' : E' →L[ℂ] E'} (hT : IsSelfAdjoint T')
    (π : (ι → ℝ) ≃ₗ[ℝ] E) (π' : (ι → ℝ) ≃ₗ[ℝ] E') {M M' : Matrix ι ι ℝ} (h : ∀ a, T (π a) = π (M *ᵥ a))
    (h' : ∀ a, T' (π' a) = π' (M' *ᵥ a)) (e : M'.charpoly = M.charpoly) : ‖T'‖ ≤ ‖T‖ := by
  rcases subsingleton_or_nontrivial E' with _ | _
  · rw [Subsingleton.elim T' 0, norm_zero]; exact norm_nonneg _
  obtain ⟨r, z, hr, z0, hz⟩ := exists_eigenvalue_norm hT
  obtain ⟨b, rfl⟩ := π'.surjective z
  rw [h', ← map_smul, π'.injective.eq_iff] at hz
  have root := exists_mulVec_eq_smul_iff.1 ⟨b, fun n => z0 (by rw [n, map_zero]), hz⟩
  rw [e] at root
  obtain ⟨a, a0, ha⟩ := exists_mulVec_eq_smul_iff.2 root
  have le := T.le_opNorm (π a)
  rw [h, ha, map_smul, norm_smul, Real.norm_eq_abs, hr] at le
  exact le_of_mul_le_mul_right le (norm_pos_iff.2 (π.map_ne_zero_iff.2 a0))

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [DecidableEq ι] in
theorem adjoint_comp_period (π : (ι → ℝ) ≃ₗ[ℝ] E) (ρ : (κ → ℝ) ≃ₗ[ℝ] F) {ψ M : Matrix ι ι ℝ} {φ : Matrix κ κ ℝ}
    {f : Matrix κ ι ℝ} {L : E →L[ℂ] F} (hψ : ∀ a b, (inner ℂ (π a) (π b)).im = a ⬝ᵥ ψ *ᵥ b)
    (hφ : ∀ a b, (inner ℂ (ρ a) (ρ b)).im = a ⬝ᵥ φ *ᵥ b) (hL : ∀ a, L (π a) = ρ (f *ᵥ a))
    (hM : ψ * M = fᵀ * φ * f) (a) : (ContinuousLinearMap.adjoint L ∘L L) (π a) = π (M *ᵥ a) := by
  have im (w : E) : (inner ℂ w ((ContinuousLinearMap.adjoint L ∘L L) (π a))).im = (inner ℂ w (π (M *ᵥ a))).im := by
    obtain ⟨b, rfl⟩ := π.surjective w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hL, hL, hφ, hψ, mulVec_mulVec,
      mulVec_mulVec, hM, Matrix.mul_assoc, ← mulVec_mulVec _ fᵀ, dotProduct_mulVec b, vecMul_transpose]
  refine ext_inner_left ℂ fun w => Complex.ext ?_ (im w)
  simpa [inner_smul_left] using im (Complex.I • w)

end Norm

theorem charpoly_eq_of_pairing {R : Type} [CommRing R] {g g' : ℕ} {B ψ M : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) R}
    {C φ : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g') R} {u f : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) R} {c : R} (hB : IsUnit B)
    (pB : Bᵀ * J (Fin g) R * B = c • ψ) (pC : Cᵀ * J (Fin g') R * C = c • φ) (hu : u * B = C * f)
    (hM : ψ * M = fᵀ * φ * f) : M.charpoly = (-J (Fin g) R * (uᵀ * J (Fin g') R * u)).charpoly := by
  have hT : IsUnit Bᵀ := by rwa [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
  have h : J (Fin g) R * (B * M) = uᵀ * J (Fin g') R * u * B := by
    refine hT.mul_left_cancel ?_
    calc Bᵀ * (J (Fin g) R * (B * M)) = Bᵀ * J (Fin g) R * B * M := by simp only [Matrix.mul_assoc]
      _ = fᵀ * (c • φ) * f := by rw [pB, Matrix.smul_mul, hM, Matrix.mul_smul, Matrix.smul_mul]
      _ = (C * f)ᵀ * J (Fin g') R * (C * f) := by rw [← pC, transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hu, transpose_mul]; simp only [Matrix.mul_assoc]
  have k : -J (Fin g) R * (uᵀ * J (Fin g') R * u) * B = B * M := by
    rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, Matrix.neg_mul, J_squared, neg_neg, Matrix.one_mul]
  obtain ⟨B, rfl⟩ := hB
  rw [(Units.eq_mul_inv_iff_mul_eq B).2 k, charpoly_mul_comm, Units.inv_mul_cancel_left]

theorem intMat_mul' {ι κ ν : Type} [Fintype κ] (R : Type) [Ring R] (A : Matrix ι κ ℤ) (B : Matrix κ ν ℤ) :
    intMat R (A * B) = intMat R A * intMat R B := Matrix.map_mul (f := Int.castRingHom R)

variable {ℓ : ℕ} [Fact ℓ.Prime] {g g' : ℕ} {X : Family ℓ g} {Y : Family ℓ g'}
  {x : Fin X.m → Qbar} {y : Fin Y.m → Qbar} {u : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ_[ℓ]}

variable (X x) in
def PairedAt (e : Qbar →+* ℂ) (c : ℤ_[ℓ]) : Prop :=
  ∃ ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ, ψ.det = 1 ∧
    (∀ a b, (inner ℂ (X.period (e ∘ x) a) (X.period (e ∘ x) b)).im = a ⬝ᵥ intMat ℝ ψ *ᵥ b) ∧
    (X.betti x e)ᵀ * J (Fin g) ℤ_[ℓ] * X.betti x e = c • intMat ℤ_[ℓ] ψ

theorem exists_rosati {e : Qbar →+* ℂ} {k : ℤ_[ℓ]} (hB : IsUnit (X.betti x e)) (hx : PairedAt X x e k)
    (hy : PairedAt Y y e k) {f : Matrix (HomologyBasisIndex g') (HomologyBasisIndex g) ℤ}
    {L : EuclideanSpace ℂ (Fin g) →L[ℂ] EuclideanSpace ℂ (Fin g')}
    (hL : ∀ a, L (X.period (e ∘ x) a) = Y.period (e ∘ y) (intMat ℝ f *ᵥ a))
    (hu : u * X.betti x e = Y.betti y e * intMat ℤ_[ℓ] f) :
    ∃ M : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ,
      (∀ a, (ContinuousLinearMap.adjoint L ∘L L) (X.period (e ∘ x) a) = X.period (e ∘ x) (intMat ℝ M *ᵥ a)) ∧
      M.charpoly.map (Int.castRingHom ℤ_[ℓ]) = (-J (Fin g) ℤ_[ℓ] * (uᵀ * J (Fin g') ℤ_[ℓ] * u)).charpoly := by
  obtain ⟨ψ, d, hψ, pB⟩ := hx
  obtain ⟨φ, -, hφ, pC⟩ := hy
  have hM (R : Type) [Ring R] :
      intMat R ψ * intMat R (ψ⁻¹ * (fᵀ * φ * f)) = (intMat R f)ᵀ * intMat R φ * intMat R f := by
    rw [← intMat_mul', mul_nonsing_inv_cancel_left _ _ (d ▸ isUnit_one), intMat_mul', intMat_mul']; rfl
  refine ⟨ψ⁻¹ * (fᵀ * φ * f), adjoint_comp_period _ _ hψ hφ hL (hM ℝ), ?_⟩
  rw [← charpoly_map]
  exact charpoly_eq_of_pairing hB pB pC hu (hM ℤ_[ℓ])

theorem isHomAt_of_pairedAt {e e' : Qbar →+* ℂ} {k k' : ℤ_[ℓ]} {c c' : ℝ} (hB : IsUnit (X.betti x e))
    (hB' : IsUnit (X.betti x e')) (hx : PairedAt X x e k) (hy : PairedAt Y y e k) (hx' : PairedAt X x e' k')
    (hy' : PairedAt Y y e' k') (h : X.IsHomAt Y x y e c u) (h' : X.IsHomAt Y x y e' c' u) :
    X.IsHomAt Y x y e' c u := by
  obtain ⟨f, L, le, hL, hu⟩ := h
  obtain ⟨f', L', -, hL', hu'⟩ := h'
  refine ⟨f', L', le_trans ?_ le, hL', hu'⟩
  obtain ⟨M, a, b⟩ := exists_rosati hB hx hy hL hu
  obtain ⟨M', a', b'⟩ := exists_rosati hB' hx' hy' hL' hu'
  have same : M'.charpoly = M.charpoly :=
    Polynomial.map_injective _ (Int.castRingHom ℤ_[ℓ]).injective_int (b'.trans b.symm)
  have sa : IsSelfAdjoint (ContinuousLinearMap.adjoint L' ∘L L') := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have := norm_le_of_charpoly_eq sa _ _ a a' 
    (by rw [charpoly_map, charpoly_map, same] :
        (M'.map (Int.castRingHom ℝ)).charpoly = (M.map (Int.castRingHom ℝ)).charpoly)
  rw [ContinuousLinearMap.norm_adjoint_comp_self, ContinuousLinearMap.norm_adjoint_comp_self] at this
  exact (mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _)).2 this

end AbelianMotives.ClassicalResults₂
