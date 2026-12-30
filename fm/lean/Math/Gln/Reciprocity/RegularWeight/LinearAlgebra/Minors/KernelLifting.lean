import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
section

open Matrix Finset

namespace SemistableCompatibility.KernelLiftNilIdeal
variable {T : Type} [CommRing T] {n : ℕ}

theorem unit_of_nil (I : Ideal T) (hI : ∀ t ∈ I, IsNilpotent t) (t : T)
    (h : IsUnit (Ideal.Quotient.mk I t)) : IsUnit t := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : T ⧸ I)
  have h1 : t * s - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hs, ← hu, Units.mul_inv, map_one, sub_self]
  have h2 := (hI _ h1).isUnit_one_add
  rw [add_sub_cancel] at h2
  exact isUnit_of_mul_isUnit_left h2

omit [CommRing T] in
theorem sub_blocks {r : ℕ} (X : Matrix (Fin n) (Fin n) T) (f g : Fin r → Fin n) (i j : Fin n) :
    X.submatrix (Sum.elim f fun _ : Fin 1 => i) (Sum.elim g fun _ : Fin 1 => j) =
      fromBlocks (X.submatrix f g) (of fun a _ => X (f a) j) (of fun _ b => X i (g b)) (of fun _ _ => X i j) := by
  ext (a | a) (b | b) <;> rfl

theorem eq_rows {r : ℕ} (X : Matrix (Fin n) (Fin n) T) (f g : Fin r → Fin n)
    (hu : IsUnit (X.submatrix f g).det) (h : ∀ r' c : Fin (r + 1) → Fin n, (X.submatrix r' c).det = 0) :
    X = X.submatrix id g * (X.submatrix f g)⁻¹ * X.submatrix f id := by
  ext i j
  let _ := (X.submatrix f g).invertibleOfIsUnitDet hu
  have h1 := h ((Sum.elim f fun _ : Fin 1 => i) ∘ finSumFinEquiv.symm) ((Sum.elim g fun _ : Fin 1 => j) ∘ finSumFinEquiv.symm)
  rw [← submatrix_submatrix, det_submatrix_equiv_self, sub_blocks, det_fromBlocks₁₁, det_fin_one,
    invOf_eq_nonsing_inv] at h1
  have h2 := hu.mul_right_eq_zero.1 h1
  rw [Matrix.sub_apply, of_apply, sub_eq_zero] at h2
  rw [h2]
  simp only [mul_apply, of_apply, submatrix_apply, id]

theorem ker_lift [Algebra ℚ T] (I : Ideal T) (hI : ∀ t ∈ I, IsNilpotent t) (X : Matrix (Fin n) (Fin n) T)
    (X0 : Matrix (Fin n) (Fin n) ℚ) (hX : X.map (Ideal.Quotient.mk I) = X0.map (algebraMap ℚ (T ⧸ I)))
    (h : ∀ r c : Fin (X0.rank + 1) → Fin n, (X.submatrix r c).det = 0) (w : Fin n → ℚ) (hw : X0 *ᵥ w = 0) :
    ∃ v : Fin n → T, X *ᵥ v = 0 ∧ Ideal.Quotient.mk I ∘ v = algebraMap ℚ (T ⧸ I) ∘ w := by
  obtain ⟨f, g, h1⟩ := TameTaylorWilesSystems.TameRingJordanTypes.ex_minor X0 le_rfl
  have hu : IsUnit (X.submatrix f g).det := unit_of_nil I hI _ (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, hX, submatrix_map,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (isUnit_iff_ne_zero.2 h1).map _)
  have hX' := eq_rows X f g hu h
  have hPE : X.submatrix f id * (1 : Matrix (Fin n) (Fin n) T).submatrix id g = X.submatrix f g := by
    rw [← submatrix_mul _ _ f id g Function.bijective_id, mul_one]
  let w' : Fin n → T := fun i => algebraMap ℚ T (w i)
  refine ⟨w' - (1 : Matrix (Fin n) (Fin n) T).submatrix id g *ᵥ ((X.submatrix f g)⁻¹ *ᵥ
    (X.submatrix f id *ᵥ w')), ?_, ?_⟩
  · have h2 : X.submatrix f id *ᵥ (w' - (1 : Matrix (Fin n) (Fin n) T).submatrix id g *ᵥ
        ((X.submatrix f g)⁻¹ *ᵥ (X.submatrix f id *ᵥ w'))) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, hPE, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, sub_self]
    generalize w' - _ = u at h2 ⊢
    have e3 := congrArg (fun M => M *ᵥ u) hX'
    rw [e3, ← mulVec_mulVec, h2, mulVec_zero]
  · have h3 : ∀ {m k : Type} [Fintype k] (B : Matrix m k T) (u), Ideal.Quotient.mk I ∘ u = 0 →
        Ideal.Quotient.mk I ∘ (B *ᵥ u) = 0 :=
      fun B u hu => by ext i; rw [Function.comp, RingHom.map_mulVec, hu]; simp
    have hw' : Ideal.Quotient.mk I ∘ w' = algebraMap ℚ (T ⧸ I) ∘ w :=
      funext fun i => Ideal.Quotient.mk_algebraMap _ _ _
    have h4 : Ideal.Quotient.mk I ∘ (X.submatrix f id *ᵥ w') = 0 := by
      ext i
      rw [Function.comp_apply, RingHom.map_mulVec, hw', ← submatrix_map, hX]
      have := congrFun hw (f i)
      simp only [mulVec, dotProduct, submatrix_apply, map_apply, Function.comp_apply, id] at this ⊢
      rw [Pi.zero_apply] at this ⊢
      rw [← map_zero (algebraMap ℚ (T ⧸ I)), ← this, map_sum]
      simp only [map_mul]
    ext i
    have e1 := congrFun (h3 ((1 : Matrix (Fin n) (Fin n) T).submatrix id g) _ (h3 (X.submatrix f g)⁻¹ _ h4)) i
    simp only [Function.comp_apply, Pi.zero_apply] at e1
    rw [Function.comp_apply, Pi.sub_apply, map_sub, e1, sub_zero]
    exact congrFun hw' i

end SemistableCompatibility.KernelLiftNilIdeal
end
section

open Matrix Finset

namespace SemistableCompatibility.FittingJordanModel
open TameTaylorWilesSystems.TameRingJordanTypes
variable {T : Type} [CommRing T] {n : ℕ}

theorem M_zero (μ : Sh n) (S : Type) [CommRing S] : μ.M (fun _ => (0 : S)) = μ.J S 1 := by
  rw [Sh.M]; ext x y; simp

theorem F_zero (σ : Matrix (Fin n) (Fin n) T) (m : ℕ) : Sh.F σ (fun _ => 0) 0 m = σ ^ m := by
  simp [Sh.F]

theorem exists_unit_conj_eq_jordan_of_minors [Algebra ℚ T] (I : Ideal T) (hI : ∀ t ∈ I, IsNilpotent t) (μ : Sh n)
    (N : Matrix (Fin n) (Fin n) T) (hN : N.map (Ideal.Quotient.mk I) = μ.J (T ⧸ I) 1)
    (hr : ∀ m (r c : Fin (μ.r m + 1) → Fin n), ((N ^ m).submatrix r c).det = 0) :
    ∃ u : Matrix (Fin n) (Fin n) T, IsUnit u ∧ u.map (Ideal.Quotient.mk I) = 1 ∧ N * u = u * μ.J T 1 := by
  have key : ∀ i : μ.κ, ∃ v : Fin n → T, N ^ μ.ν i *ᵥ v = 0 ∧
      Ideal.Quotient.mk I ∘ v = algebraMap ℚ (T ⧸ I) ∘ fun x => (1 : Matrix (Fin n) (Fin n) ℚ) x (μ.top i) := by
    intro i
    refine KernelLiftNilIdeal.ker_lift I hI _ (μ.J ℚ (μ.ν i)) ?_ (by rw [μ.rank_J ℚ]; exact hr _) _ ?_
    · rw [Matrix.map_pow, hN, Sh.J_pow, Sh.J_map]
    · refine μ.ker_J.2 fun x hx => ?_
      rw [one_apply, if_neg]
      rintro rfl
      have := μ.lev_top i
      omega
  choose v hv hv' using key
  have hm : (μ.intertwinerOfGenerators N (fun _ => 0) v).map (Ideal.Quotient.mk I) = 1 := by
    rw [Sh.map_bld_eq_bld_map, hN]
    have e1 : (fun i => Ideal.Quotient.mk I ∘ v i) =
        fun i x => (1 : Matrix (Fin n) (Fin n) (T ⧸ I)) x (μ.top i) := by
      funext i x
      have := congrFun (hv' i) x
      simp only [Function.comp_apply] at this
      rw [Function.comp_apply, this, one_apply, one_apply]
      split_ifs <;> simp
    have e2 : (Ideal.Quotient.mk I ∘ fun _ : ℕ => (0 : T)) = fun _ => 0 := by funext; simp
    rw [e1, e2, ← M_zero]
    exact (μ.eq_bld_of_mul_eq_mul_M (σ := μ.M fun _ => 0) (X := 1) (c := fun _ => 0) (by rw [one_mul, mul_one])).symm
  refine ⟨μ.intertwinerOfGenerators N (fun _ => 0) v, (isUnit_iff_isUnit_det _).2 (KernelLiftNilIdeal.unit_of_nil I hI _ ?_), hm, ?_⟩
  · rw [RingHom.map_det, RingHom.mapMatrix_apply, hm, det_one]; exact isUnit_one
  · rw [← M_zero]
    exact μ.mul_bld_eq_bld_mul_M _ _ _ fun i => by rw [F_zero]; exact hv i

end SemistableCompatibility.FittingJordanModel
end
