import Mathlib
section

open Matrix Polynomial

namespace PhiModuleTheory.N
def SymmetricSkewProductInseparable : Prop := ∀ (F : Type) [Field F] [CharZero F] (N : ℕ) (X A B : Matrix (Fin N) (Fin N) F), 2 ≤ N →
  Xᵀ = X → X.det ≠ 0 → Aᵀ * X = -(X * A) → Bᵀ * X = -(X * B) → ¬ (A * B).charpoly.Separable
def AlternatingSkewProductSeparable : Prop := ∀ (F : Type) [Field F] [CharZero F] (N : ℕ) (X : Matrix (Fin N) (Fin N) F),
  Xᵀ = -X → X.det ≠ 0 → ∃ A B : Matrix (Fin N) (Fin N) F, Aᵀ * X = -(X * A) ∧ Bᵀ * X = -(X * B) ∧
    (A * B).det ≠ 0 ∧ (A * B).charpoly.Separable
end PhiModuleTheory.N
end
section

open Matrix Polynomial

namespace PhiModuleTheory.N.SkewPairVanishing

theorem dot_eq_zero_of_basis {K : Type*} [Field K] {N : ℕ} {ι : Type*}
    (b : Module.Basis ι K (Fin N → K)) (w : Fin N → K) (h : ∀ i, b i ⬝ᵥ w = 0) : w = 0 := by
  let f : (Fin N → K) →ₗ[K] K :=
    { toFun := fun x => x ⬝ᵥ w
      map_add' := fun x y => add_dotProduct x y w
      map_smul' := fun c x => by simp [smul_dotProduct] }
  have hf : f = 0 := b.ext fun i => by simpa [f] using h i
  funext k
  have := LinearMap.congr_fun hf (Pi.single k 1)
  simpa [f] using this

theorem mulVec_eq_zero_of_basis {K : Type*} [Field K] {N : ℕ} {ι : Type*}
    (b : Module.Basis ι K (Fin N → K)) (S : Matrix (Fin N) (Fin N) K)
    (h : ∀ j, S *ᵥ b j = 0) : S = 0 := by
  have : Matrix.toLin' S = 0 := b.ext fun j => by simpa using h j
  exact Matrix.toLin'.map_eq_zero_iff.mp this

theorem exists_eigvec {K : Type*} [Field K] {N : ℕ} (M : Matrix (Fin N) (Fin N) K) (μ : K)
    (hμ : M.charpoly.IsRoot μ) : ∃ v : Fin N → K, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  have hd : (Matrix.scalar (Fin N) μ - M).det = 0 := by rw [← eval_charpoly]; exact hμ
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  refine ⟨v, hv, ?_⟩
  rw [sub_mulVec, sub_eq_zero, scalar_apply] at h
  rw [← h]
  ext i
  simp [mulVec_diagonal]

theorem pair_zero {K : Type*} [Field K] {N : ℕ} (M S : Matrix (Fin N) (Fin N) K) (h2 : (2 : K) ≠ 0)
    (hS : Sᵀ = -S) (hMS : Mᵀ * S = S * M) (u v : Fin N → K) (a c : K) (hu : M *ᵥ u = a • u)
    (hv : M *ᵥ v = c • v) (hne : a ≠ c ∨ u = v) : u ⬝ᵥ (S *ᵥ v) = 0 := by
  rcases hne with hne | rfl
  · have h1 : u ⬝ᵥ ((S * M) *ᵥ v) = c * (u ⬝ᵥ (S *ᵥ v)) := by
      rw [← mulVec_mulVec, hv, mulVec_smul, dotProduct_smul, smul_eq_mul]
    have h3 : u ⬝ᵥ ((Mᵀ * S) *ᵥ v) = a * (u ⬝ᵥ (S *ᵥ v)) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hu, smul_dotProduct, smul_eq_mul]
    rw [hMS, h1] at h3
    have h4 : (a - c) * (u ⬝ᵥ (S *ᵥ v)) = 0 := by rw [sub_mul, h3, sub_self]
    exact (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr hne)
  · have h5 : u ⬝ᵥ (S *ᵥ u) = -(u ⬝ᵥ (S *ᵥ u)) := by
      conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hS, neg_mulVec, neg_dotProduct,
        dotProduct_comm]
    have h6 : (2 : K) * (u ⬝ᵥ (S *ᵥ u)) = 0 := by linear_combination h5
    exact (mul_eq_zero.mp h6).resolve_left h2

theorem skew_eq_zero {K : Type*} [Field K] [IsAlgClosed K] {N : ℕ}
    (M S : Matrix (Fin N) (Fin N) K) (h2 : (2 : K) ≠ 0) (hS : Sᵀ = -S)
    (hMS : Mᵀ * S = S * M) (hsep : M.charpoly.Separable) : S = 0 := by
  classical
  set R := M.charpoly.roots.toFinset with hR
  have hroot : ∀ μ : R, M.charpoly.IsRoot μ := fun μ =>
    (mem_roots (Matrix.charpoly_monic M).ne_zero).mp (Multiset.mem_toFinset.mp μ.2)
  choose v hv0 hv using fun μ : R => exists_eigvec M μ (hroot μ)
  have hli : LinearIndependent K v :=
    Module.End.eigenvectors_linearIndependent' (Matrix.toLin' M) (fun μ : R => (μ : K))
      Subtype.coe_injective v (fun μ => Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hv μ), hv0 μ⟩)
  have hcard : Fintype.card R = Module.finrank K (Fin N → K) := by
    rw [Module.finrank_fin_fun, Fintype.card_coe, hR,
      Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      charpoly_natDegree_eq_dim, Fintype.card_fin]
  let bs := basisOfLinearIndependentOfCardEqFinrank' v hli hcard
  have hb : ∀ μ, bs μ = v μ := fun μ => by simp [bs]
  apply mulVec_eq_zero_of_basis bs
  intro j
  apply dot_eq_zero_of_basis bs
  intro i
  rw [hb, hb]
  by_cases hij : i = j
  · subst hij
    exact pair_zero M S h2 hS hMS _ _ _ _ (hv i) (hv i) (Or.inr rfl)
  · exact pair_zero M S h2 hS hMS _ _ _ _ (hv i) (hv j) (Or.inl fun h => hij (Subtype.ext h))

end PhiModuleTheory.N.SkewPairVanishing
end
section

open Matrix Polynomial

namespace PhiModuleTheory.N.SkewIntertwiningInseparable

theorem not_sep_X_pow {F : Type} [Field F] {N : ℕ} (hN : 2 ≤ N) :
    ¬ ((X : F[X]) ^ N).Separable := by
  intro h
  have hd : X * X ∣ (X : F[X]) ^ N := by
    rw [← pow_two]; exact pow_dvd_pow X hN
  exact not_isUnit_X (h.squarefree X hd)

theorem intertwine {F : Type} [Field F] {N : ℕ} (Q A B : Matrix (Fin N) (Fin N) F)
    (hA : Aᵀ * Q = -(Q * A)) (hB : Bᵀ * Q = -(Q * B)) :
    (A * B)ᵀ * (Q * B) = (Q * B) * (A * B) := by
  rw [transpose_mul]
  calc Bᵀ * Aᵀ * (Q * B) = Bᵀ * (Aᵀ * Q) * B := by simp only [Matrix.mul_assoc]
    _ = -((Bᵀ * Q) * (A * B)) := by
        rw [hA]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = (Q * B) * (A * B) := by rw [hB, Matrix.neg_mul, neg_neg]

theorem skew {F : Type} [Field F] {N : ℕ} (Q B : Matrix (Fin N) (Fin N) F) (hQ : Qᵀ = Q)
    (hB : Bᵀ * Q = -(Q * B)) : (Q * B)ᵀ = -(Q * B) := by
  rw [transpose_mul, hQ, hB]

end PhiModuleTheory.N.SkewIntertwiningInseparable

namespace PhiModuleTheory.N

theorem symmetricSkewProductInseparable_holds : SymmetricSkewProductInseparable := by
  intro F _ _ N Q A B hN hQ hdet hA hB hsep
  let f : F →+* AlgebraicClosure F := algebraMap F (AlgebraicClosure F)
  have hf : Function.Injective f := f.injective
  have h2 : (2 : AlgebraicClosure F) ≠ 0 := by
    have : f 2 ≠ 0 := fun h => two_ne_zero (hf (h.trans f.map_zero.symm))
    rwa [map_ofNat] at this
  have hS : ((Q * B).map f)ᵀ = -((Q * B).map f) := by
    show ((Q * B)ᵀ).map f = _
    rw [SkewIntertwiningInseparable.skew Q B hQ hB]
    exact map_neg f.mapMatrix (Q * B)
  have hMS : ((A * B).map f)ᵀ * (Q * B).map f = (Q * B).map f * (A * B).map f := by
    show ((A * B)ᵀ).map f * _ = _
    rw [← Matrix.map_mul, ← Matrix.map_mul, SkewIntertwiningInseparable.intertwine Q A B hA hB]
  have hsep' : ((A * B).map f).charpoly.Separable := by
    rw [charpoly_map]; exact hsep.map
  have h0 := SkewPairVanishing.skew_eq_zero _ _ h2 hS hMS hsep'
  have hQB : Q * B = 0 :=
    Matrix.map_injective hf (h0.trans (Matrix.map_zero f (map_zero f)).symm)
  have hB0 : B = 0 := by
    have hu : IsUnit Q.det := isUnit_iff_ne_zero.mpr hdet
    calc B = Q⁻¹ * (Q * B) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hu, Matrix.one_mul]
      _ = 0 := by rw [hQB, Matrix.mul_zero]
  rw [hB0, Matrix.mul_zero, charpoly_zero, Fintype.card_fin] at hsep
  exact SkewIntertwiningInseparable.not_sep_X_pow hN hsep

end PhiModuleTheory.N
end
section

open Matrix

namespace PhiModuleTheory.N.DiagonalCongruence

theorem entry_eq {K : Type*} [Field K] {N : ℕ} (G : Matrix (Fin N) (Fin N) K)
    (w : Fin N → Fin N → K) (i j : Fin N) :
    ((Matrix.of fun a b => w b a)ᵀ * G * Matrix.of fun a b => w b a) i j = w i ⬝ᵥ (G *ᵥ w j) := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, transpose_apply, of_apply, dotProduct, mulVec]

theorem congr_diag {K : Type*} [Field K] [CharZero K] {N : ℕ} (G : Matrix (Fin N) (Fin N) K)
    (hG : Gᵀ = G) :
    ∃ P : Matrix (Fin N) (Fin N) K, IsUnit P ∧ ∃ d : Fin N → K, Pᵀ * G * P = diagonal d := by
  classical
  have : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hsymm : (Matrix.toBilin' G).IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hG
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp hsymm)
  let w := v.reindex (finCongr (Module.finrank_fin_fun K))
  refine ⟨Matrix.of fun a b => w b a, ?_, fun i => w i ⬝ᵥ (G *ᵥ w i), ?_⟩
  · rw [← linearIndependent_cols_iff_isUnit]
    have hc : (Matrix.of fun a b => w b a).col = ⇑w := by
      funext j i
      rfl
    rw [hc]
    exact w.linearIndependent
  · ext i j
    rw [entry_eq]
    by_cases hij : i = j
    · subst hij
      simp
    · rw [diagonal_apply_ne _ hij]
      have hne : (finCongr (Module.finrank_fin_fun K)).symm i ≠
          (finCongr (Module.finrank_fin_fun K)).symm j := fun h => hij (Equiv.injective _ h)
      have := hv hne
      simpa [w, Matrix.toBilin'_apply'] using this

end PhiModuleTheory.N.DiagonalCongruence
end
section

open Matrix Polynomial

namespace PhiModuleTheory.N.SkewProductSignLemmas

theorem entries_inj {F : Type} [Field F] [CharZero F] {N : ℕ} :
    Function.Injective (fun i : Fin N => ((i : ℕ) : F) + 1) := by
  intro i j h
  simp only [add_left_inj, Nat.cast_inj] at h
  exact Fin.ext h

end PhiModuleTheory.N.SkewProductSignLemmas

namespace PhiModuleTheory.N

theorem alternatingSkewProductSeparable_holds : AlternatingSkewProductSeparable := by
  intro F _ _ N Q hQ hdet
  obtain ⟨P, hP, d, hd⟩ := DiagonalCongruence.congr_diag (Qᵀ * Q) (by rw [transpose_mul, transpose_transpose])
  have hPd : IsUnit P.det := (isUnit_iff_isUnit_det P).mp hP
  have hdet2 : (Pᵀ * (Qᵀ * Q) * P).det ≠ 0 := by
    rw [det_mul, det_mul, det_mul, det_transpose, det_transpose]
    exact mul_ne_zero (mul_ne_zero hPd.ne_zero (mul_ne_zero hdet hdet)) hPd.ne_zero
  have hd0 : ∀ i, d i ≠ 0 := by
    rw [hd, det_diagonal] at hdet2
    exact fun i => Finset.prod_ne_zero_iff.mp hdet2 i (Finset.mem_univ i)
  let e : Fin N → F := fun i => ((i : ℕ) : F) + 1
  let D := P * diagonal (fun i => e i / d i) * Pᵀ
  have hD : Dᵀ = D := by
    simp only [D, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  have hPG : Pᵀ * (Qᵀ * Q) = diagonal d * P⁻¹ := by
    rw [← hd, Matrix.mul_assoc _ P, Matrix.mul_nonsing_inv P hPd, Matrix.mul_one]
  have hfe : (fun i => e i / d i * d i) = e := funext fun i => div_mul_cancel₀ _ (hd0 i)
  have hAB : -(D * Q) * Q = P * diagonal e * P⁻¹ := by
    have h1 : -(D * Q) * Q = D * (Qᵀ * Q) := by
      rw [hQ]
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    rw [h1]
    calc D * (Qᵀ * Q) = P * diagonal (fun i => e i / d i) * (Pᵀ * (Qᵀ * Q)) := by
          simp only [D, Matrix.mul_assoc]
      _ = P * (diagonal (fun i => e i / d i) * diagonal d) * P⁻¹ := by
          rw [hPG]; simp only [Matrix.mul_assoc]
      _ = P * diagonal e * P⁻¹ := by rw [diagonal_mul_diagonal, hfe]
  refine ⟨-(D * Q), Q, ?_, ?_, ?_, ?_⟩
  · rw [transpose_neg, transpose_mul, hQ, hD]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  · rw [hQ, Matrix.neg_mul]
  · rw [hAB, det_conj hP, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_add_one_ne_zero _
  · rw [hAB, show P * diagonal e * P⁻¹ = (hP.unit : Matrix (Fin N) (Fin N) F) * diagonal e *
        (hP.unit : Matrix (Fin N) (Fin N) F)⁻¹ by rw [IsUnit.unit_spec],
      charpoly_units_conj, charpoly_diagonal]
    exact separable_prod_X_sub_C_iff.mpr SkewProductSignLemmas.entries_inj

end PhiModuleTheory.N

namespace PhiModuleTheory.N.SkewProductSignLemmas

theorem both : SymmetricSkewProductInseparable ∧ AlternatingSkewProductSeparable := ⟨symmetricSkewProductInseparable_holds, alternatingSkewProductSeparable_holds⟩

end PhiModuleTheory.N.SkewProductSignLemmas
end
