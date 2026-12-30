import Gln.Reciprocity.RegularWeight.GaloisCohomology.CentralExtensions.GaloisFixedElement
section

open scoped Matrix

noncomputable section
namespace FramedDeformation.LpInA

theorem sVar_nil {O : Type} [CommRing O] (x : O) (N : ℕ) : IsNilpotent (FramedDeformation.LinearPaths.sVar x N) := by
  refine ⟨N, ?_⟩
  unfold FramedDeformation.LinearPaths.sVar
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow (Ideal.subset_span (by simp)) N

theorem unit_lift {R : Type} [CommRing R] {d : R} (hd : IsNilpotent d) {u : R}
    (hu : IsUnit (Ideal.Quotient.mk (Ideal.span {d}) u)) : IsUnit u := by
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {d})), Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at hw
  obtain ⟨e, he⟩ := hw
  have h1 : IsUnit (u * v) := by
    rw [show u * v = 1 + d * e by rw [← he]; ring]
    exact ((Commute.all d e).isNilpotent_mul_right hd).isUnit_one_add
  exact isUnit_of_mul_isUnit_left h1

theorem cong_iff {R : Type} [CommRing R] {n : Type} (d : R) (A B : Matrix n n R) :
    (∀ i j, d ∣ A i j - B i j) ↔
      A.map (Ideal.Quotient.mk (Ideal.span {d})) = B.map (Ideal.Quotient.mk (Ideal.span {d})) := by
  constructor
  · intro h; ext i j
    simp only [Matrix.map_apply]
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact h i j
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.map_apply] at this
    rwa [Ideal.Quotient.eq, Ideal.mem_span_singleton] at this

theorem det_map {R Q : Type} [CommRing R] [CommRing Q] {n : Type} [Fintype n] [DecidableEq n]
    (g : R →+* Q) (M : Matrix n n R) : (M.map g).det = g M.det := (RingHom.map_det g M).symm

theorem det_unit {R O : Type} [CommRing R] [CommRing O] {n : Type} [Fintype n] [DecidableEq n]
    (φ : O →+* R) {d : R} (hd : IsNilpotent d) (X : Matrix n n R) (A : Matrix n n O)
    (h : ∀ i j, d ∣ X i j - φ (A i j)) (hA : IsUnit A.det) : IsUnit X.det := by
  apply unit_lift hd
  have e := (cong_iff d X (A.map φ)).mp h
  rw [← det_map, e, det_map, det_map]
  exact (hA.map φ).map _

theorem smul_one_map {S T : Type} [CommRing S] [CommRing T] {n : Type} [DecidableEq n] (g : S →+* T) (k : S) :
    (k • (1 : Matrix n n S)).map g = g k • 1 := by
  ext i j; simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem cancel_cong {R O : Type} [CommRing R] [CommRing O] {n : Type} [Fintype n] [DecidableEq n]
    (φ : O →+* R) (d : R) (X Y : Matrix n n R) (A C : Matrix n n O) (k : O)
    (h : ∀ i j, d ∣ X i j - φ (A i j)) (hA : IsUnit A.det) (hXY : X * Y = φ k • 1) (hAC : A * C = k • 1) :
    ∀ i j, d ∣ Y i j - φ (C i j) := by
  set f := Ideal.Quotient.mk (Ideal.span {d})
  have e := (cong_iff d X (A.map φ)).mp h
  refine (cong_iff d Y (C.map φ)).mpr ?_
  have h1 := congrArg (fun M => M.map f) hXY
  have h2 := congrArg (fun M => (M.map φ).map f) hAC
  simp only [Matrix.map_mul, smul_one_map] at h1 h2
  rw [e] at h1
  have hu : IsUnit ((A.map φ).map f).det := by
    rw [det_map, det_map]; exact (hA.map φ).map _
  have h3 := h1.trans h2.symm
  calc Y.map f = ((A.map φ).map f)⁻¹ * ((A.map φ).map f * Y.map f) :=
        (Matrix.nonsing_inv_mul_cancel_left _ _ hu).symm
    _ = _ := by rw [h3, Matrix.nonsing_inv_mul_cancel_left _ _ hu]

def matrixInterpolation {O R : Type} [CommRing O] [CommRing R] {m : ℕ} (φ : O →+* R) (s : R) (A e : Matrix (Fin m) (Fin m) O) :
    Matrix (Fin m) (Fin m) R := fun i j => φ (A i j) - s * φ (e i j)

theorem dvd_matrixInterpolation_sub {O R : Type} [CommRing O] [CommRing R] {m : ℕ} (φ : O →+* R) (s : R)
    (A e : Matrix (Fin m) (Fin m) O) : ∀ i j, s ∣ matrixInterpolation φ s A e i j - φ (A i j) :=
  fun i j => ⟨-φ (e i j), by simp only [matrixInterpolation]; ring⟩

theorem sub_sq_dvd_matrixInterpolation_sub {O R : Type} [CommRing O] [CommRing R] {m : ℕ} (φ : O →+* R) (s : R) (x : O)
    (A A' e : Matrix (Fin m) (Fin m) O) (he : ∀ i j, A i j - A' i j = x ^ 2 * e i j) :
    ∀ i j, (s - φ x ^ 2) ∣ matrixInterpolation φ s A e i j - φ (A' i j) := by
  intro i j
  refine ⟨-φ (e i j), ?_⟩
  have : φ (A' i j) = φ (A i j) - φ x ^ 2 * φ (e i j) := by
    rw [← map_pow, ← map_mul, ← he i j, map_sub]; ring
  simp only [matrixInterpolation, this]; ring

theorem ex_e {O : Type} [CommRing O] {m : ℕ} (x : O) (A A' : Matrix (Fin m) (Fin m) O)
    (h : ∀ i j, x ^ 2 ∣ A i j - A' i j) : ∃ e : Matrix (Fin m) (Fin m) O, ∀ i j, A i j - A' i j = x ^ 2 * e i j :=
  ⟨fun i j => (h i j).choose, fun i j => (h i j).choose_spec⟩

theorem ex_e_symm {O : Type} [CommRing O] {m : ℕ} (x : O) (A A' : Matrix (Fin m) (Fin m) O)
    (h : ∀ i j, x ^ 2 ∣ A i j - A' i j) (hA : Aᵀ = A) (hA' : A'ᵀ = A') :
    ∃ e : Matrix (Fin m) (Fin m) O, eᵀ = e ∧ ∀ i j, A i j - A' i j = x ^ 2 * e i j := by
  obtain ⟨e, he⟩ := ex_e x A A' h
  refine ⟨Matrix.of fun i j => if i ≤ j then e i j else e j i, ?_, fun i j => ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [if_neg (not_le.mpr hij), if_pos hij.le]
    · rfl
    · rw [if_pos hij.le, if_neg (not_le.mpr hij)]
  · simp only [Matrix.of_apply]
    split_ifs
    · exact he i j
    · rw [← he j i]
      have e1 := congrFun (congrFun hA i) j
      have e2 := congrFun (congrFun hA' i) j
      simp only [Matrix.transpose_apply] at e1 e2
      rw [e1, e2]

theorem ex_e_scal {O : Type} [CommRing O] {m : ℕ} (x z z' : O)
    (h : ∀ i j, x ^ 2 ∣ (z • (1 : Matrix (Fin m) (Fin m) O)) i j - (z' • (1 : Matrix (Fin m) (Fin m) O)) i j) :
    ∃ d : O, ∀ i j, (z • (1 : Matrix (Fin m) (Fin m) O)) i j - (z' • (1 : Matrix (Fin m) (Fin m) O)) i j =
      x ^ 2 * (d • (1 : Matrix (Fin m) (Fin m) O)) i j := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; exact ⟨0, fun i => Fin.elim0 i⟩
  · obtain ⟨d, hd⟩ := h ⟨0, hm⟩ ⟨0, hm⟩
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hd
    refine ⟨d, fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij; simp [hd]
    · simp [Matrix.one_apply_ne hij]

theorem orth_diag {R : Type} [CommRing R] {m : ℕ} (a : R) (P Q : Matrix (Fin m) (Fin m) R) :
    Matrix.fromBlocks P 0 0 Q * FramedDeformation.SplitSymmetricForm m R * (Matrix.fromBlocks P 0 0 Q)ᵀ = a • FramedDeformation.SplitSymmetricForm m R ↔
      P * Qᵀ = a • 1 := by
  simp only [FramedDeformation.SplitSymmetricForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul,
    Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add,
    smul_zero, Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨-, h, -, -⟩; exact h
  · intro h
    refine ⟨trivial, h, ?_, trivial⟩
    have := congrArg Matrix.transpose h
    simpa [Matrix.transpose_mul] using this

theorem orth_anti {R : Type} [CommRing R] {m : ℕ} (a : R) (P Q : Matrix (Fin m) (Fin m) R) :
    Matrix.fromBlocks 0 P Q 0 * FramedDeformation.SplitSymmetricForm m R * (Matrix.fromBlocks 0 P Q 0)ᵀ = a • FramedDeformation.SplitSymmetricForm m R ↔
      P * Qᵀ = a • 1 := by
  simp only [FramedDeformation.SplitSymmetricForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul,
    Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, add_zero, zero_add,
    smul_zero, Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨-, h, -, -⟩; exact h
  · intro h
    refine ⟨trivial, h, ?_, trivial⟩
    have := congrArg Matrix.transpose h
    simpa [Matrix.transpose_mul] using this

end FramedDeformation.LpInA
end
end
section

open scoped Matrix

noncomputable section
namespace FramedDeformation.LpInB
open FramedDeformation.LpInA

def shp {R : Type} [CommRing R] {m : ℕ} (e : Prop) (P Q : Matrix (Fin m) (Fin m) R) : FramedDeformation.BlockMatrix₃ m R :=
  @ite _ e (Classical.propDecidable e) (Matrix.fromBlocks P 0 0 Q) (Matrix.fromBlocks 0 P Q 0)

theorem exists_eq_shp_of_Shp {R : Type} [CommRing R] {m : ℕ} {pol e : Prop} {a : R} {r : FramedDeformation.BlockMatrix₃ m R}
    (h : FramedDeformation.LinearPaths.HasGradingAndMultiplier pol e a r) : ∃ P Q, r = shp e P Q := by
  have h0 := Matrix.fromBlocks_toBlocks r
  by_cases he : e
  · obtain ⟨h1, h2⟩ := h.1 he
    rw [h1, h2] at h0
    exact ⟨_, _, by rw [shp, if_pos he, h0]⟩
  · obtain ⟨h1, h2⟩ := h.2.1 he
    rw [h1, h2] at h0
    exact ⟨_, _, by rw [shp, if_neg he, h0]⟩

theorem shp_orthogonal_iff {R : Type} [CommRing R] {m : ℕ} (e : Prop) (a : R) (P Q : Matrix (Fin m) (Fin m) R) :
    shp e P Q * FramedDeformation.SplitSymmetricForm m R * (shp e P Q)ᵀ = a • FramedDeformation.SplitSymmetricForm m R ↔ P * Qᵀ = a • 1 := by
  unfold shp; split_ifs
  · exact orth_diag a P Q
  · exact orth_anti a P Q

theorem Shp_shp_iff {R : Type} [CommRing R] {m : ℕ} (pol e : Prop) (a : R) (P Q : Matrix (Fin m) (Fin m) R) :
    FramedDeformation.LinearPaths.HasGradingAndMultiplier pol e a (shp e P Q) ↔ (pol → P * Qᵀ = a • 1) := by
  rw [FramedDeformation.LinearPaths.HasGradingAndMultiplier, ← forall_congr' fun _ => shp_orthogonal_iff e a P Q]
  unfold shp
  by_cases he : e
  · simp [he]
  · simp [he]

theorem dvd_shp_sub_map_shp {O R : Type} [CommRing O] [CommRing R] {m : ℕ} (φ : O →+* R) (d : R) (e : Prop)
    (X Y : Matrix (Fin m) (Fin m) R) (P Q : Matrix (Fin m) (Fin m) O)
    (hX : ∀ i j, d ∣ X i j - φ (P i j)) (hY : ∀ i j, d ∣ Y i j - φ (Q i j)) :
    ∀ i j, d ∣ shp e X Y i j - φ (shp e P Q i j) := by
  unfold shp
  split_ifs
  · rintro (i | i) (j | j) <;> simp [hX, hY]
  · rintro (i | i) (j | j) <;> simp [hX, hY]

theorem isUnit_det_of_isUnit_shp {R : Type} [CommRing R] {m : ℕ} (e : Prop) (P Q : Matrix (Fin m) (Fin m) R)
    (h : IsUnit (shp e P Q)) : IsUnit P.det ∧ IsUnit Q.det := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp h
  have h1 := Matrix.mul_nonsing_inv _ hd
  rw [← Matrix.fromBlocks_toBlocks (shp e P Q)⁻¹] at h1
  unfold shp at h1
  split_ifs at h1
  · simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, add_zero, zero_add, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_inj] at h1
    exact ⟨IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, h1.1, Matrix.det_one]),
      IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, h1.2.2.2, Matrix.det_one])⟩
  · simp only [Matrix.fromBlocks_multiply, Matrix.zero_mul, add_zero, zero_add, ← Matrix.fromBlocks_one,
      Matrix.fromBlocks_inj] at h1
    exact ⟨IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, h1.1, Matrix.det_one]),
      IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, h1.2.2.2, Matrix.det_one])⟩

theorem blk_dvd {R : Type} [CommRing R] {m : ℕ} (e : Prop) (d : R) (P Q P' Q' : Matrix (Fin m) (Fin m) R)
    (h : ∀ i j, d ∣ shp e P Q i j - shp e P' Q' i j) :
    (∀ i j, d ∣ P i j - P' i j) ∧ (∀ i j, d ∣ Q i j - Q' i j) := by
  unfold shp at h
  split_ifs at h
  · exact ⟨fun i j => by simpa using h (Sum.inl i) (Sum.inl j), fun i j => by simpa using h (Sum.inr i) (Sum.inr j)⟩
  · exact ⟨fun i j => by simpa using h (Sum.inl i) (Sum.inr j), fun i j => by simpa using h (Sum.inr i) (Sum.inl j)⟩

theorem pth_shp_of_dvd {O : Type} [CommRing O] {m : ℕ} (x : O) (N : ℕ) (pol e : Prop) (a : O)
    (P Q P' Q' : Matrix (Fin m) (Fin m) O) (X Y : Matrix (Fin m) (Fin m) (FramedDeformation.LinearPaths.Lam O x N))
    (ho : pol → X * Yᵀ = algebraMap O (FramedDeformation.LinearPaths.Lam O x N) a • 1)
    (h1 : ∀ i j, FramedDeformation.LinearPaths.sVar x N ∣ X i j - algebraMap O (FramedDeformation.LinearPaths.Lam O x N) (P i j))
    (h2 : ∀ i j, FramedDeformation.LinearPaths.sVar x N ∣ Y i j - algebraMap O (FramedDeformation.LinearPaths.Lam O x N) (Q i j))
    (h3 : ∀ i j, (FramedDeformation.LinearPaths.sVar x N - algebraMap O (FramedDeformation.LinearPaths.Lam O x N) x ^ 2) ∣ X i j - algebraMap O (FramedDeformation.LinearPaths.Lam O x N) (P' i j))
    (h4 : ∀ i j, (FramedDeformation.LinearPaths.sVar x N - algebraMap O (FramedDeformation.LinearPaths.Lam O x N) x ^ 2) ∣ Y i j - algebraMap O (FramedDeformation.LinearPaths.Lam O x N) (Q' i j)) :
    FramedDeformation.LinearPaths.Pth x N pol e a (shp e P Q) (shp e P' Q') (shp e X Y) :=
  ⟨(Shp_shp_iff pol e _ X Y).mpr ho, dvd_shp_sub_map_shp _ _ e X Y P Q h1 h2, dvd_shp_sub_map_shp _ _ e X Y P' Q' h3 h4⟩

theorem pol_blk {O R : Type} [CommRing O] [CommRing R] {m : ℕ} (φ : O →+* R) (s c : R) (hn : IsNilpotent s)
    (a : O) (P Q P' Q' : Matrix (Fin m) (Fin m) O) (X : Matrix (Fin m) (Fin m) R)
    (hP : IsUnit P.det) (hP' : IsUnit P'.det) (hPQ : P * Qᵀ = a • 1) (hPQ' : P' * Q'ᵀ = a • 1)
    (h1 : ∀ i j, s ∣ X i j - φ (P i j)) (h3 : ∀ i j, c ∣ X i j - φ (P' i j)) :
    X * (φ a • X⁻¹ᵀ)ᵀ = φ a • 1 ∧ (∀ i j, s ∣ (φ a • X⁻¹ᵀ) i j - φ (Q i j)) ∧
    (∀ i j, c ∣ (φ a • X⁻¹ᵀ) i j - φ (Q' i j)) := by
  have hX : IsUnit X.det := det_unit φ hn X P h1 hP
  have ho : X * (φ a • X⁻¹ᵀ)ᵀ = φ a • 1 := by
    rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hX]
  refine ⟨ho, fun i j => ?_, fun i j => ?_⟩
  · have := cancel_cong φ s X (φ a • X⁻¹ᵀ)ᵀ P Qᵀ a h1 hP ho hPQ j i
    simpa only [Matrix.transpose_apply] using this
  · have := cancel_cong φ c X (φ a • X⁻¹ᵀ)ᵀ P' Q'ᵀ a h3 hP' ho hPQ' j i
    simpa only [Matrix.transpose_apply] using this

theorem clause1 {O : Type} [CommRing O] {m : ℕ} (x : O) (N : ℕ) (pol e : Prop) (a : O) (r r' : FramedDeformation.BlockMatrix₃ m O)
    (hu : IsUnit r) (hu' : IsUnit r') (hs : FramedDeformation.LinearPaths.HasGradingAndMultiplier pol e a r) (hs' : FramedDeformation.LinearPaths.HasGradingAndMultiplier pol e a r')
    (hx : ∀ i j, x ^ 2 ∣ r i j - r' i j) : ∃ γ, FramedDeformation.LinearPaths.Pth x N pol e a r r' γ := by
  obtain ⟨P, Q, rfl⟩ := exists_eq_shp_of_Shp hs
  obtain ⟨P', Q', rfl⟩ := exists_eq_shp_of_Shp hs'
  obtain ⟨hP, hQ⟩ := blk_dvd e _ P Q P' Q' hx
  obtain ⟨e1, he1⟩ := ex_e x P P' hP
  obtain ⟨e2, he2⟩ := ex_e x Q Q' hQ
  set X := matrixInterpolation (algebraMap O (FramedDeformation.LinearPaths.Lam O x N)) (FramedDeformation.LinearPaths.sVar x N) P e1
  have h1 := dvd_matrixInterpolation_sub (algebraMap O (FramedDeformation.LinearPaths.Lam O x N)) (FramedDeformation.LinearPaths.sVar x N) P e1
  have h3 := sub_sq_dvd_matrixInterpolation_sub (algebraMap O (FramedDeformation.LinearPaths.Lam O x N)) (FramedDeformation.LinearPaths.sVar x N) x P P' e1 he1
  by_cases hp : pol
  · obtain ⟨ho, h2, h4⟩ := pol_blk (algebraMap O (FramedDeformation.LinearPaths.Lam O x N)) (FramedDeformation.LinearPaths.sVar x N) _ (sVar_nil x N) a P Q P' Q' X (isUnit_det_of_isUnit_shp e P Q hu).1 (isUnit_det_of_isUnit_shp e P' Q' hu').1
      ((Shp_shp_iff pol e a P Q).mp hs hp) ((Shp_shp_iff pol e a P' Q').mp hs' hp) h1 h3
    exact ⟨_, pth_shp_of_dvd x N pol e a P Q P' Q' X _ (fun _ => ho) h1 h2 h3 h4⟩
  · exact ⟨_, pth_shp_of_dvd x N pol e a P Q P' Q' X _ (fun h => absurd h hp) h1
      (dvd_matrixInterpolation_sub _ _ Q e2) h3 (sub_sq_dvd_matrixInterpolation_sub _ _ x Q Q' e2 he2)⟩

end FramedDeformation.LpInB
end
end
section

open scoped Matrix

noncomputable section
namespace FramedDeformation.LpInC
open FramedDeformation.LpInA FramedDeformation.LpInB

theorem matrixInterpolation_smul_one {O R : Type} [CommRing O] [CommRing R] {m : ℕ} (φ : O →+* R) (s : R) (z d : O) :
    matrixInterpolation φ s (z • (1 : Matrix (Fin m) (Fin m) O)) (d • 1) = (φ z - s * φ d) • 1 := by
  ext i j
  simp only [matrixInterpolation, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem inv_scal {R : Type} [CommRing R] {m : ℕ} (u : R) (h : IsUnit (u • (1 : Matrix (Fin m) (Fin m) R)).det) :
    ∃ v : R, (u • (1 : Matrix (Fin m) (Fin m) R))⁻¹ = v • 1 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; exact ⟨0, Subsingleton.elim _ _⟩
  · rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h
    have hu : IsUnit u := (isUnit_pow_iff hm.ne').mp h
    refine ⟨↑hu.unit⁻¹, Matrix.inv_eq_right_inv ?_⟩
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, IsUnit.mul_val_inv, one_smul]

theorem toBlocks_diag_shape_of_pos {R : Type} [CommRing R] {m : ℕ} {e : Prop} (he : e) (P Q : Matrix (Fin m) (Fin m) R) :
    (shp e P Q).toBlocks₁₁ = P ∧ (shp e P Q).toBlocks₂₂ = Q := by
  unfold shp; rw [if_pos he]; exact ⟨Matrix.toBlocks_fromBlocks₁₁ _ _ _ _, Matrix.toBlocks_fromBlocks₂₂ _ _ _ _⟩

theorem clause2 {O : Type} [CommRing O] {m : ℕ} (x : O) (N : ℕ) (pol e : Prop) (a : O) (r r' : FramedDeformation.BlockMatrix₃ m O)
    (hu : IsUnit r) (hu' : IsUnit r') (hs : FramedDeformation.LinearPaths.HasGradingAndMultiplier pol e a r) (hs' : FramedDeformation.LinearPaths.HasGradingAndMultiplier pol e a r')
    (hx : ∀ i j, x ^ 2 ∣ r i j - r' i j) (he : e) (hb : FramedDeformation.LinearPaths.HasScalarDiagonalBlocks r) (hb' : FramedDeformation.LinearPaths.HasScalarDiagonalBlocks r') :
    ∃ γ, FramedDeformation.LinearPaths.Pth x N pol e a r r' γ ∧ FramedDeformation.LinearPaths.HasScalarDiagonalBlocks γ := by
  obtain ⟨P, Q, rfl⟩ := exists_eq_shp_of_Shp hs
  obtain ⟨P', Q', rfl⟩ := exists_eq_shp_of_Shp hs'
  obtain ⟨z, w, hz, hw⟩ := hb
  obtain ⟨z', w', hz', hw'⟩ := hb'
  rw [(toBlocks_diag_shape_of_pos he P Q).1] at hz
  rw [(toBlocks_diag_shape_of_pos he P Q).2] at hw
  rw [(toBlocks_diag_shape_of_pos he P' Q').1] at hz'
  rw [(toBlocks_diag_shape_of_pos he P' Q').2] at hw'
  subst hz hw hz' hw'
  obtain ⟨hP, hQ⟩ := blk_dvd e _ _ _ _ _ hx
  obtain ⟨d, hd⟩ := ex_e_scal x z z' hP
  obtain ⟨d', hd'⟩ := ex_e_scal x w w' hQ
  set φ := algebraMap O (FramedDeformation.LinearPaths.Lam O x N)
  set s := FramedDeformation.LinearPaths.sVar x N
  have h1 := dvd_matrixInterpolation_sub (m := m) φ s (z • 1) (d • 1)
  have h3 := sub_sq_dvd_matrixInterpolation_sub (m := m) φ s x (z • 1) (z' • 1) (d • 1) hd
  have hX := matrixInterpolation_smul_one φ s z d (m := m)
  by_cases hp : pol
  · obtain ⟨ho, h2, h4⟩ := pol_blk φ s _ (sVar_nil x N) a _ _ _ _ _ (isUnit_det_of_isUnit_shp e _ _ hu).1
      (isUnit_det_of_isUnit_shp e _ _ hu').1 ((Shp_shp_iff pol e a _ _).mp hs hp) ((Shp_shp_iff pol e a _ _).mp hs' hp) h1 h3
    refine ⟨_, pth_shp_of_dvd x N pol e a _ _ _ _ _ _ (fun _ => ho) h1 h2 h3 h4, ?_⟩
    have hdet : IsUnit (matrixInterpolation φ s (z • 1) (d • 1)).det := det_unit φ (sVar_nil x N) _ _ h1 (isUnit_det_of_isUnit_shp e _ _ hu).1
    rw [hX] at hdet
    obtain ⟨v, hv⟩ := inv_scal _ hdet
    refine ⟨φ z - s * φ d, φ a * v, (toBlocks_diag_shape_of_pos he _ _).1.trans hX, (toBlocks_diag_shape_of_pos he _ _).2.trans ?_⟩
    rw [hX, hv, Matrix.transpose_smul, Matrix.transpose_one, smul_smul]
  · refine ⟨_, pth_shp_of_dvd x N pol e a _ _ _ _ _ _ (fun h => absurd h hp) h1
      (dvd_matrixInterpolation_sub (m := m) φ s (w • 1) (d' • 1)) h3 (sub_sq_dvd_matrixInterpolation_sub (m := m) φ s x _ _ _ hd'), ?_⟩
    exact ⟨_, _, (toBlocks_diag_shape_of_pos he _ _).1.trans hX, (toBlocks_diag_shape_of_pos he _ _).2.trans (matrixInterpolation_smul_one (m := m) φ s w d')⟩

theorem anti_sq {R : Type} [CommRing R] {m : ℕ} {e : Prop} (he : ¬ e) (P Q : Matrix (Fin m) (Fin m) R) :
    shp e P Q * shp e P Q = 1 ↔ P * Q = 1 ∧ Q * P = 1 := by
  unfold shp
  rw [if_neg he, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj]
  simp

theorem sym_of {R : Type} [CommRing R] {m : ℕ} (P Q : Matrix (Fin m) (Fin m) R) (h1 : P * Q = 1)
    (h2 : Q * P = 1) (h3 : P * Qᵀ = 1) : Pᵀ = P := by
  have hQ : Qᵀ = Q := by
    calc Qᵀ = (Q * P) * Qᵀ := by rw [h2, Matrix.one_mul]
      _ = Q := by rw [Matrix.mul_assoc, h3, Matrix.mul_one]
  calc Pᵀ = Pᵀ * (Q * P) := by rw [h2, Matrix.mul_one]
    _ = (Q * P)ᵀ * P := by rw [← Matrix.mul_assoc, Matrix.transpose_mul, hQ]
    _ = P := by rw [h2, Matrix.transpose_one, Matrix.one_mul]

theorem matrixInterpolation_transpose {O R : Type} [CommRing O] [CommRing R] {m : ℕ} (φ : O →+* R) (s : R)
    (P e : Matrix (Fin m) (Fin m) O) (hP : Pᵀ = P) (he : eᵀ = e) : (matrixInterpolation φ s P e)ᵀ = matrixInterpolation φ s P e := by
  ext i j
  have a1 := congrFun (congrFun hP i) j
  have a2 := congrFun (congrFun he i) j
  simp only [Matrix.transpose_apply] at a1 a2 ⊢
  simp only [matrixInterpolation, a1, a2]

theorem clause3 {O : Type} [CommRing O] {m : ℕ} (x : O) (N : ℕ) (pol e : Prop) (a : O) (r r' : FramedDeformation.BlockMatrix₃ m O)
    (hs : FramedDeformation.LinearPaths.HasGradingAndMultiplier pol e a r) (hs' : FramedDeformation.LinearPaths.HasGradingAndMultiplier pol e a r')
    (hx : ∀ i j, x ^ 2 ∣ r i j - r' i j) (he : ¬ e) (hr : r * r = 1) (hr' : r' * r' = 1) (ha : pol → a = 1) :
    ∃ γ, FramedDeformation.LinearPaths.Pth x N pol e a r r' γ ∧ γ * γ = 1 := by
  obtain ⟨P, Q, rfl⟩ := exists_eq_shp_of_Shp hs
  obtain ⟨P', Q', rfl⟩ := exists_eq_shp_of_Shp hs'
  obtain ⟨hPQ, hQP⟩ := (anti_sq he P Q).mp hr
  obtain ⟨hPQ', hQP'⟩ := (anti_sq he P' Q').mp hr'
  have hPu : IsUnit P.det := IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, hPQ, Matrix.det_one])
  have hPu' : IsUnit P'.det := IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, hPQ', Matrix.det_one])
  obtain ⟨hP, -⟩ := blk_dvd e _ P Q P' Q' hx
  set φ := algebraMap O (FramedDeformation.LinearPaths.Lam O x N)
  set s := FramedDeformation.LinearPaths.sVar x N
  obtain ⟨e1, hsym, he1⟩ : ∃ e1 : Matrix (Fin m) (Fin m) O, (pol → e1ᵀ = e1 ∧ Pᵀ = P) ∧
      ∀ i j, P i j - P' i j = x ^ 2 * e1 i j := by
    by_cases hp : pol
    · have h1 : P * Qᵀ = 1 := by
        have := (Shp_shp_iff pol e a P Q).mp hs hp; rwa [ha hp, one_smul] at this
      have h1' : P' * Q'ᵀ = 1 := by
        have := (Shp_shp_iff pol e a P' Q').mp hs' hp; rwa [ha hp, one_smul] at this
      have sP := sym_of P Q hPQ hQP h1
      obtain ⟨e1, he1s, he1⟩ := ex_e_symm x P P' hP sP (sym_of P' Q' hPQ' hQP' h1')
      exact ⟨e1, fun _ => ⟨he1s, sP⟩, he1⟩
    · obtain ⟨e1, he1⟩ := ex_e x P P' hP
      exact ⟨e1, fun h => absurd h hp, he1⟩
  set X := matrixInterpolation φ s P e1
  have h1 := dvd_matrixInterpolation_sub φ s P e1
  have h3 := sub_sq_dvd_matrixInterpolation_sub φ s x P P' e1 he1
  have hX : IsUnit X.det := det_unit φ (sVar_nil x N) X P h1 hPu
  have hXX : X * X⁻¹ = φ 1 • 1 := by rw [map_one, one_smul, Matrix.mul_nonsing_inv _ hX]
  have h2 := cancel_cong φ s X X⁻¹ P Q 1 h1 hPu hXX (by rw [one_smul, hPQ])
  have h4 := cancel_cong φ (s - φ x ^ 2) X X⁻¹ P' Q' 1 h3 hPu' hXX (by rw [one_smul, hPQ'])
  refine ⟨shp e X X⁻¹, pth_shp_of_dvd x N pol e a P Q P' Q' X X⁻¹ ?_ h1 h2 h3 h4, ?_⟩
  · intro hp
    have hXs : Xᵀ = X := matrixInterpolation_transpose φ s P e1 (hsym hp).2 (hsym hp).1
    rw [Matrix.transpose_nonsing_inv, hXs, Matrix.mul_nonsing_inv _ hX, ha hp, map_one, one_smul]
  · exact (anti_sq he X X⁻¹).mpr ⟨Matrix.mul_nonsing_inv _ hX, Matrix.nonsing_inv_mul _ hX⟩

end FramedDeformation.LpInC
end
end
section

open scoped Matrix

noncomputable section
namespace FramedDeformation.LpInD
open FramedDeformation.LpInA FramedDeformation.LpInB

theorem blk_cong {O R : Type} [CommRing O] [CommRing R] {m : ℕ} (φ : O →+* R) (e : Prop) (d : R)
    (X Y : Matrix (Fin m) (Fin m) R) (P Q : Matrix (Fin m) (Fin m) O)
    (h : ∀ i j, d ∣ shp e X Y i j - φ (shp e P Q i j)) :
    (∀ i j, d ∣ X i j - φ (P i j)) ∧ (∀ i j, d ∣ Y i j - φ (Q i j)) := by
  unfold shp at h
  split_ifs at h
  · exact ⟨fun i j => by simpa using h (Sum.inl i) (Sum.inl j), fun i j => by simpa using h (Sum.inr i) (Sum.inr j)⟩
  · exact ⟨fun i j => by simpa using h (Sum.inl i) (Sum.inr j), fun i j => by simpa using h (Sum.inr i) (Sum.inl j)⟩

theorem cong_add {O R : Type} [CommRing O] [CommRing R] {m : ℕ} (φ : O →+* R) (d t : R) (hdt : d ∣ t)
    (M0 W : Matrix (Fin m) (Fin m) R) (A : Matrix (Fin m) (Fin m) O) (h : ∀ i j, d ∣ M0 i j - φ (A i j)) :
    ∀ i j, d ∣ (M0 + t • W) i j - φ (A i j) := by
  intro i j
  have : (M0 + t • W) i j - φ (A i j) = (M0 i j - φ (A i j)) + t * W i j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [this]; exact dvd_add (h i j) (dvd_mul_of_dvd_left hdt _)

theorem k_facts {R : Type} [CommRing R] {m : ℕ} (s t : R) (hn : IsNilpotent s) (hst : s ∣ t)
    (X : Matrix (Fin m) (Fin m) R) :
    IsUnit (1 + t • X).det ∧ (1 + t • X)⁻¹ = 1 - t • ((1 + t • X)⁻¹ * X) := by
  have hu : IsUnit (1 + t • X).det := by
    refine det_unit (RingHom.id R) hn _ 1 (fun i j => ?_) (by simp)
    have : (1 + t • X) i j - (RingHom.id R) ((1 : Matrix (Fin m) (Fin m) R) i j) = t * X i j := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    rw [this]; exact dvd_mul_of_dvd_left hst _
  refine ⟨hu, ?_⟩
  have h1 := Matrix.nonsing_inv_mul _ hu
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at h1
  exact eq_sub_of_add_eq h1

theorem orth_k {R : Type} [CommRing R] {m : ℕ} (G1 G2 k : Matrix (Fin m) (Fin m) R) (hk : IsUnit k.det) :
    G1 * k * (G2 * k⁻¹ᵀ)ᵀ = G1 * G2ᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc k,
    Matrix.mul_nonsing_inv _ hk, Matrix.one_mul]

theorem mul_k {R : Type} [CommRing R] {m : ℕ} (t : R) (G X : Matrix (Fin m) (Fin m) R) :
    G * (1 + t • X) = G + t • (G * X) := by rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]

theorem mul_inv_transpose_eq_add_smul {R : Type} [CommRing R] {m : ℕ} (t : R) (G X k : Matrix (Fin m) (Fin m) R)
    (hkinv : k⁻¹ = 1 - t • (k⁻¹ * X)) : G * k⁻¹ᵀ = G + t • (-(G * (k⁻¹ * X)ᵀ)) := by
  conv_lhs => rw [hkinv]
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, smul_neg, sub_eq_add_neg]

theorem clause4 {O : Type} [CommRing O] {m : ℕ} (x : O) (N : ℕ) (pol e : Prop) (a : O) (r r' : FramedDeformation.BlockMatrix₃ m O)
    (hu : IsUnit r) (hs : FramedDeformation.LinearPaths.HasGradingAndMultiplier pol e a r) (hs' : FramedDeformation.LinearPaths.HasGradingAndMultiplier pol e a r') :
    ∀ γ, FramedDeformation.LinearPaths.Pth x N pol e a r r' γ → IsUnit γ ∧ (e → IsUnit γ.toBlocks₁₁ ∧
      ∀ X : Matrix (Fin m) (Fin m) (FramedDeformation.LinearPaths.Lam O x N), ∃ γ', FramedDeformation.LinearPaths.Pth x N pol e a r r' γ' ∧
        γ'.toBlocks₁₁ = γ.toBlocks₁₁ * (1 + (FramedDeformation.LinearPaths.sVar x N * (FramedDeformation.LinearPaths.sVar x N -
          algebraMap O (FramedDeformation.LinearPaths.Lam O x N) x ^ 2)) • X)) := by
  intro γ hγ
  set φ := algebraMap O (FramedDeformation.LinearPaths.Lam O x N)
  set s := FramedDeformation.LinearPaths.sVar x N
  have hdr : IsUnit r.det := (Matrix.isUnit_iff_isUnit_det r).mp hu
  refine ⟨(Matrix.isUnit_iff_isUnit_det γ).mpr (det_unit φ (sVar_nil x N) γ r hγ.2.1 hdr), fun he => ?_⟩
  obtain ⟨P, Q, rfl⟩ := exists_eq_shp_of_Shp hs
  obtain ⟨P', Q', rfl⟩ := exists_eq_shp_of_Shp hs'
  obtain ⟨G1, G2, rfl⟩ := exists_eq_shp_of_Shp hγ.1
  obtain ⟨h1, h2⟩ := blk_cong φ e s G1 G2 P Q hγ.2.1
  obtain ⟨h3, h4⟩ := blk_cong φ e (s - φ x ^ 2) G1 G2 P' Q' hγ.2.2
  have hPu := (isUnit_det_of_isUnit_shp e P Q hu).1
  rw [(FramedDeformation.LpInC.toBlocks_diag_shape_of_pos he G1 G2).1]
  refine ⟨(Matrix.isUnit_iff_isUnit_det G1).mpr (det_unit φ (sVar_nil x N) G1 P h1 hPu), fun X => ?_⟩
  set t := s * (s - φ x ^ 2)
  obtain ⟨hk, hkinv⟩ := k_facts s t (sVar_nil x N) (dvd_mul_right s _) X
  set k := 1 + t • X
  have hG1k : G1 * k = G1 + t • (G1 * X) := mul_k t G1 X
  have c1 : ∀ i j, s ∣ (G1 * k) i j - φ (P i j) := fun i j => by
    rw [hG1k]; exact cong_add φ s t (dvd_mul_right _ _) _ _ _ h1 i j
  have c3 : ∀ i j, (s - φ x ^ 2) ∣ (G1 * k) i j - φ (P' i j) := fun i j => by
    rw [hG1k]; exact cong_add φ _ t (dvd_mul_left _ _) _ _ _ h3 i j
  by_cases hp : pol
  · have hG2k : G2 * k⁻¹ᵀ = G2 + t • (-(G2 * (k⁻¹ * X)ᵀ)) := mul_inv_transpose_eq_add_smul t G2 X k hkinv
    refine ⟨shp e (G1 * k) (G2 * k⁻¹ᵀ), pth_shp_of_dvd x N pol e a P Q P' Q' _ _ ?_ c1 ?_ c3 ?_, ?_⟩
    · intro _; rw [orth_k G1 G2 k hk]; exact (Shp_shp_iff pol e _ G1 G2).mp hγ.1 hp
    · intro i j; rw [hG2k]; exact cong_add φ s t (dvd_mul_right _ _) _ _ _ h2 i j
    · intro i j; rw [hG2k]; exact cong_add φ _ t (dvd_mul_left _ _) _ _ _ h4 i j
    · exact (FramedDeformation.LpInC.toBlocks_diag_shape_of_pos he _ _).1
  · refine ⟨shp e (G1 * k) G2, pth_shp_of_dvd x N pol e a P Q P' Q' _ _ (fun h => absurd h hp) c1 h2 c3 h4, ?_⟩
    exact (FramedDeformation.LpInC.toBlocks_diag_shape_of_pos he _ _).1

end FramedDeformation.LpInD
end
end
section

open scoped Matrix

noncomputable section
namespace FramedDeformation.LpInL

theorem dvd_mat {m : ℕ} {R : Type} [CommRing R] (c : R) (A : Matrix (Fin m) (Fin m) R)
    (h : ∀ i j, c ∣ A i j) : ∃ D : Matrix (Fin m) (Fin m) R, A = c • D :=
  ⟨fun i j => (h i j).choose, by ext i j; exact (h i j).choose_spec⟩

theorem det_smul_mem {m : ℕ} {R : Type} [CommRing R] (r : Fin m × Fin m → Matrix (Fin m) (Fin m) R)
    (M : Matrix (Fin m) (Fin m) R) : (FramedDeformation.LinearPaths.coordinateMatrix₃ r).det • M ∈ Submodule.span R (Set.range r) := by
  set C := FramedDeformation.LinearPaths.coordinateMatrix₃ r
  let v : Fin m × Fin m → R := fun q => M q.1 q.2
  have key : (v ᵥ* C.adjugate) ᵥ* C = C.det • v := by
    rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]
  have e : C.det • M = ∑ k, (v ᵥ* C.adjugate) k • r k := by
    ext i j
    have := congrFun key (i, j)
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    rw [← this]
    rfl
  rw [e]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem pow_smul_mem {m a₁ : ℕ} {R : Type} [CommRing R] (x : R) (r : Fin m × Fin m → Matrix (Fin m) (Fin m) R)
    (hd : (FramedDeformation.LinearPaths.coordinateMatrix₃ r).det ∣ x ^ a₁) (M : Matrix (Fin m) (Fin m) R) :
    x ^ a₁ • M ∈ Submodule.span R (Set.range r) := by
  obtain ⟨c, hc⟩ := hd
  rw [hc, mul_comm, mul_smul]
  exact Submodule.smul_mem _ _ (det_smul_mem r M)

theorem smul_span_mem {m : ℕ} {R : Type} [CommRing R] (c : R) (r : Fin m × Fin m → Matrix (Fin m) (Fin m) R)
    (S : Submodule R (Matrix (Fin m) (Fin m) R)) (h : ∀ k, c • r k ∈ S) :
    ∀ y ∈ Submodule.span R (Set.range r), c • y ∈ S := by
  intro y hy
  have : Submodule.span R (Set.range r) ≤ S.comap (c • LinearMap.id) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simpa using h k
  simpa using this hy

theorem t_mem {m : ℕ} {R : Type} [CommRing R] (t : R) (S : Submodule R (Matrix (Fin m) (Fin m) R))
    (g : Matrix (Fin m) (Fin m) R) (hg : IsUnit g) (h0 : g ∈ S)
    (h1 : ∀ i j, g * (1 + t • Matrix.single i j 1) ∈ S) (M : Matrix (Fin m) (Fin m) R) : t • M ∈ S := by
  have hE : ∀ i j, t • (g * Matrix.single i j 1) ∈ S := by
    intro i j
    have e : t • (g * Matrix.single i j 1) = g * (1 + t • Matrix.single i j 1) - g := by
      rw [mul_add, mul_one, Matrix.mul_smul]; abel
    rw [e]; exact S.sub_mem (h1 i j) h0
  have hM : ∀ N : Matrix (Fin m) (Fin m) R, t • (g * N) ∈ S := by
    intro N
    rw [Matrix.matrix_eq_sum_single N]
    simp only [Matrix.mul_sum, Finset.smul_sum]
    refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
    have : Matrix.single i j (N i j) = N i j • Matrix.single i j (1 : R) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [this, Matrix.mul_smul, smul_comm]
    exact S.smul_mem _ (hE i j)
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hg
  simpa [Matrix.mul_nonsing_inv_cancel_left _ _ hd] using hM (g⁻¹ * M)

theorem spanL : FramedDeformation.LinearPaths.SpanOfLifts := by
  intro m a₁ Λ _ x s 𝒮 g g' r r' hmem hcong hd hd' hu X
  set S := Submodule.span Λ 𝒮
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [Subsingleton.elim (x ^ (a₁ + 2) • X) 0]
    exact S.zero_mem
  set t := s * (s - x ^ 2)
  let k₀ : Fin m × Fin m := (⟨0, hm⟩, ⟨0, hm⟩)
  have ht : ∀ M : Matrix (Fin m) (Fin m) Λ, t • M ∈ S := fun M =>
    t_mem t S (g k₀) (hu k₀).1 (Submodule.subset_span (hmem k₀).1)
      (fun i j => Submodule.subset_span ((hu k₀).2 i j)) M
  have h1 : ∀ k, (s - x ^ 2) • r k ∈ S := by
    intro k
    obtain ⟨D, hD⟩ := dvd_mat s (g k - r k) fun i j => (hcong k i j).1
    have e : (s - x ^ 2) • r k = (s - x ^ 2) • g k - t • D := by
      rw [show t • D = (s - x ^ 2) • (s • D) by rw [smul_smul, mul_comm], ← hD, smul_sub]; abel
    rw [e]; exact S.sub_mem (S.smul_mem _ (Submodule.subset_span (hmem k).1)) (ht D)
  have h2 : ∀ k, s • r' k ∈ S := by
    intro k
    obtain ⟨D, hD⟩ := dvd_mat (s - x ^ 2) (g' k - r' k) fun i j => (hcong k i j).2
    have e : s • r' k = s • g' k - t • D := by
      rw [show t • D = s • ((s - x ^ 2) • D) by rw [smul_smul], ← hD, smul_sub]; abel
    rw [e]; exact S.sub_mem (S.smul_mem _ (Submodule.subset_span (hmem k).2)) (ht D)
  have a1 := smul_span_mem _ r S h1 _ (pow_smul_mem x r hd X)
  have a2 := smul_span_mem _ r' S h2 _ (pow_smul_mem x r' hd' X)
  have e : x ^ (a₁ + 2) • X = s • x ^ a₁ • X - (s - x ^ 2) • x ^ a₁ • X := by
    rw [← sub_smul, sub_sub_cancel, smul_smul, ← pow_add, add_comm]
  rw [e]; exact S.sub_mem a2 a1

end FramedDeformation.LpInL
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation.LpInW
variable {m : ℕ} {Λ : Type} [CommRing Λ]

theorem coord_basis_apply (pol : Prop) (x y : FramedDeformation.Omg m pol) :
    FramedDeformation.blockCoordinate₂ pol (FramedDeformation.bas pol Λ y) x = if x = y then 1 else 0 := by
  obtain ⟨⟨b, i, j⟩, hx⟩ := x
  obtain ⟨⟨b', k, l⟩, hy⟩ := y
  cases b <;> cases b'
  · simp [FramedDeformation.blockCoordinate₂, FramedDeformation.bas, Matrix.single_apply, eq_comm]
  · simp [FramedDeformation.blockCoordinate₂, FramedDeformation.bas, FramedDeformation.lie]
    rw [if_neg fun hp => absurd (hx hp) (by simp)]; rfl
  · simp [FramedDeformation.blockCoordinate₂, FramedDeformation.bas]
  · simp [FramedDeformation.blockCoordinate₂, FramedDeformation.bas, FramedDeformation.lie, Matrix.single_apply, eq_comm]

theorem bas_diag (pol : Prop) (y : FramedDeformation.Omg m pol) :
    ∃ A D : Matrix (Fin m) (Fin m) Λ, FramedDeformation.bas pol Λ y = Matrix.fromBlocks A 0 0 D := by
  unfold FramedDeformation.bas FramedDeformation.lie; split_ifs <;> exact ⟨_, _, rfl⟩

theorem scal_comm (z z' : Λ) (A D : Matrix (Fin m) (Fin m) Λ) :
    Matrix.fromBlocks (z • 1) 0 0 (z' • 1) * Matrix.fromBlocks A 0 0 D =
      Matrix.fromBlocks A 0 0 D * Matrix.fromBlocks (z • 1) 0 0 (z' • 1) := by
  simp [Matrix.fromBlocks_multiply]

theorem recon (pol : Prop) (A D : Matrix (Fin m) (Fin m) Λ) (hD : pol → D = -Aᵀ) :
    ∑ y : FramedDeformation.Omg m pol, FramedDeformation.blockCoordinate₂ pol (Matrix.fromBlocks A 0 0 D) y • FramedDeformation.bas pol Λ y =
      Matrix.fromBlocks A 0 0 D := by
  ext p q
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rcases p with i | i <;> rcases q with j | j
  · rw [Finset.sum_eq_single ⟨(true, i, j), fun _ => rfl⟩]
    · simp [FramedDeformation.blockCoordinate₂, FramedDeformation.bas, FramedDeformation.lie]
    · rintro ⟨⟨b, k, l⟩, hy⟩ _ hne
      cases b
      · simp [FramedDeformation.bas]
      · simp only [FramedDeformation.bas, FramedDeformation.lie, if_true, Matrix.fromBlocks_apply₁₁, Matrix.single_apply]
        split_ifs with h
        · exact absurd (by obtain ⟨rfl, rfl⟩ := h; rfl) hne
        · simp
    · simp
  · refine Finset.sum_eq_zero fun y _ => ?_
    obtain ⟨⟨b, k, l⟩, hy⟩ := y
    cases b <;> simp [FramedDeformation.bas, FramedDeformation.lie]
  · refine Finset.sum_eq_zero fun y _ => ?_
    obtain ⟨⟨b, k, l⟩, hy⟩ := y
    cases b <;> simp [FramedDeformation.bas, FramedDeformation.lie]
  · by_cases hp : pol
    · rw [Finset.sum_eq_single ⟨(true, j, i), fun _ => rfl⟩]
      · simp [FramedDeformation.blockCoordinate₂, FramedDeformation.bas, FramedDeformation.lie, hp, hD hp]
      · rintro ⟨⟨b, k, l⟩, hy⟩ _ hne
        cases b
        · exact absurd (hy hp) (by simp)
        · simp only [FramedDeformation.bas, FramedDeformation.lie, if_true, if_pos hp, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
            Matrix.transpose_apply, Matrix.single_apply]
          split_ifs with h
          · exact absurd (by obtain ⟨rfl, rfl⟩ := h; rfl) hne
          · simp
      · simp
    · rw [Finset.sum_eq_single ⟨(false, i, j), fun h => absurd h hp⟩]
      · simp [FramedDeformation.blockCoordinate₂, FramedDeformation.bas]
      · rintro ⟨⟨b, k, l⟩, hy⟩ _ hne
        cases b
        · simp only [FramedDeformation.bas, Bool.false_eq_true, if_false, Matrix.fromBlocks_apply₂₂, Matrix.single_apply]
          split_ifs with h
          · exact absurd (by obtain ⟨rfl, rfl⟩ := h; rfl) hne
          · simp
        · simp [FramedDeformation.bas, FramedDeformation.lie, hp]
      · simp

theorem adjointMatrix_mulVec (pol : Prop) (rt : G → FramedDeformation.BlockMatrix₃ m Λ) (g : G) (v : FramedDeformation.Omg m pol → Λ) :
    FramedDeformation.adW pol rt g *ᵥ v = FramedDeformation.blockCoordinate₂ pol (rt g * (∑ y, v y • FramedDeformation.bas pol Λ y) * rt g⁻¹) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, FramedDeformation.adW, Matrix.of_apply, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  unfold FramedDeformation.blockCoordinate₂
  split_ifs <;> simp [Matrix.sum_apply, mul_comm]

theorem adjointMatrix_mulVec_coord_lie (pol : Prop) (rt : G → FramedDeformation.BlockMatrix₃ m Λ) (g : G) (Y : Matrix (Fin m) (Fin m) Λ) :
    FramedDeformation.adW pol rt g *ᵥ FramedDeformation.blockCoordinate₂ pol (FramedDeformation.lie pol Y) = FramedDeformation.blockCoordinate₂ pol (rt g * FramedDeformation.lie pol Y * rt g⁻¹) := by
  rw [adjointMatrix_mulVec]
  unfold FramedDeformation.lie
  rw [recon pol Y _ (fun hp => by rw [if_pos hp])]

theorem lie_add (pol : Prop) (X Y : Matrix (Fin m) (Fin m) Λ) :
    FramedDeformation.lie pol (X + Y) = FramedDeformation.lie pol X + FramedDeformation.lie pol Y := by
  unfold FramedDeformation.lie; split_ifs <;> simp [Matrix.fromBlocks_add, add_comm]

theorem lie_smul (pol : Prop) (c : Λ) (X : Matrix (Fin m) (Fin m) Λ) :
    FramedDeformation.lie pol (c • X) = c • FramedDeformation.lie pol X := by
  unfold FramedDeformation.lie; split_ifs <;> simp [Matrix.fromBlocks_smul]

theorem lieCoord_add₂ (pol : Prop) (X Y : FramedDeformation.BlockMatrix₃ m Λ) : FramedDeformation.blockCoordinate₂ pol (X + Y) = FramedDeformation.blockCoordinate₂ pol X + FramedDeformation.blockCoordinate₂ pol Y := by
  funext x; simp only [FramedDeformation.blockCoordinate₂, Pi.add_apply]; split_ifs <;> rfl

theorem lieCoord_smul₂ (pol : Prop) (c : Λ) (X : FramedDeformation.BlockMatrix₃ m Λ) : FramedDeformation.blockCoordinate₂ pol (c • X) = c • FramedDeformation.blockCoordinate₂ pol X := by
  funext x; simp only [FramedDeformation.blockCoordinate₂, Pi.smul_apply]; split_ifs <;> rfl

def lin (pol : Prop) (rt : G → FramedDeformation.BlockMatrix₃ m Λ) (g : G) : Matrix (Fin m) (Fin m) Λ →ₗ[Λ] (FramedDeformation.Omg m pol → Λ) where
  toFun X := FramedDeformation.adW pol rt g *ᵥ FramedDeformation.blockCoordinate₂ pol (FramedDeformation.lie pol X)
  map_add' X Y := by rw [lie_add, lieCoord_add₂, Matrix.mulVec_add]
  map_smul' c X := by rw [lie_smul, lieCoord_smul₂, Matrix.mulVec_smul]; rfl

end FramedDeformation.LpInW
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation.LpInW2
open FramedDeformation.LpInW

theorem inv_one' {m : ℕ} {Λ : Type} [CommRing Λ] {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → Λ}
    {rt : G → FramedDeformation.BlockMatrix₃ m Λ} (hr : FramedDeformation.IsBlockInducedHom pol L H a rt) {g : G} (hg : g ∈ H) : rt g * rt g⁻¹ = 1 := by
  rw [← hr.hom g hg g⁻¹ (H.inv_mem hg), mul_inv_cancel, hr.one]

theorem part2 {m : ℕ} {Λ : Type} [CommRing Λ] {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → Λ}
    {rt : G → FramedDeformation.BlockMatrix₃ m Λ} (hr : FramedDeformation.IsBlockInducedHom pol L H a rt) (σ : G) (hσ : σ ∈ H) (hσL : σ ∈ Gal L)
    (hb : FramedDeformation.LinearPaths.HasScalarDiagonalBlocks (rt σ)) : FramedDeformation.adW pol rt σ = 1 ∧
      ∀ g ∈ H, g ∈ Gal L → rt (σ * g * σ⁻¹ * g⁻¹) = 1 := by
  obtain ⟨z, z', h1, h2⟩ := hb
  have eσ : rt σ = Matrix.fromBlocks (z • 1) 0 0 (z' • 1) := by
    have := Matrix.fromBlocks_toBlocks (rt σ)
    rw [h1, h2, (hr.ev σ hσ hσL).1, (hr.ev σ hσ hσL).2] at this
    exact this.symm
  have hcomm : ∀ A D : Matrix (Fin m) (Fin m) Λ,
      rt σ * Matrix.fromBlocks A 0 0 D = Matrix.fromBlocks A 0 0 D * rt σ := by
    intro A D; rw [eσ, scal_comm]
  refine ⟨?_, fun g hg hgL => ?_⟩
  · ext x y
    obtain ⟨A, D, hb⟩ := bas_diag (Λ := Λ) pol y
    have : rt σ * FramedDeformation.bas pol Λ y * rt σ⁻¹ = FramedDeformation.bas pol Λ y := by
      rw [hb, hcomm, mul_assoc, inv_one' hr hσ, mul_one]
    simp only [FramedDeformation.adW, Matrix.of_apply, this, coord_basis_apply, Matrix.one_apply]
  · have eg : rt g = Matrix.fromBlocks (rt g).toBlocks₁₁ 0 0 (rt g).toBlocks₂₂ := by
      have := Matrix.fromBlocks_toBlocks (rt g)
      rw [(hr.ev g hg hgL).1, (hr.ev g hg hgL).2] at this
      exact this.symm
    have m1 : σ * g ∈ H := H.mul_mem hσ hg
    have m2 : σ * g * σ⁻¹ ∈ H := H.mul_mem m1 (H.inv_mem hσ)
    rw [hr.hom _ m2 _ (H.inv_mem hg), hr.hom _ m1 _ (H.inv_mem hσ), hr.hom _ hσ _ hg]
    have hc : rt σ * rt g = rt g * rt σ := by rw [eg]; exact hcomm _ _
    rw [hc, mul_assoc (rt g), inv_one' hr hσ, mul_one, inv_one' hr hg]

theorem part1 {m : ℕ} {Λ : Type} [CommRing Λ] {pol : Prop} {L : Fld} {H : Subgroup G} {a : G → Λ}
    {rt : G → FramedDeformation.BlockMatrix₃ m Λ} (hr : FramedDeformation.IsBlockInducedHom pol L H a rt) (u : ℕ) (h : Fin u → G) (β : Λ)
    (hc : ∃ c ∈ H, c ∉ Gal L)
    (hspan : ∀ X : Matrix (Fin m) (Fin m) Λ,
      β • X ∈ Submodule.span Λ (Set.range fun i => (rt (h i)).toBlocks₁₁)) (w : FramedDeformation.Omg m pol → Λ) :
    β • w ∈ Submodule.span Λ
      {y | ∃ g ∈ H, ∃ i b, y = FramedDeformation.adW pol rt g *ᵥ FramedDeformation.eW pol (fun _ : Fin 1 => 1) rt (h i) b} := by
  set T := Submodule.span Λ
      {y | ∃ g ∈ H, ∃ i b, y = FramedDeformation.adW pol rt g *ᵥ FramedDeformation.eW pol (fun _ : Fin 1 => 1) rt (h i) b}
  have key : ∀ g ∈ H, ∀ X, β • (FramedDeformation.adW pol rt g *ᵥ FramedDeformation.blockCoordinate₂ pol (FramedDeformation.lie pol X)) ∈ T := by
    intro g hg X
    have e : β • (FramedDeformation.adW pol rt g *ᵥ FramedDeformation.blockCoordinate₂ pol (FramedDeformation.lie pol X)) = lin pol rt g (β • X) := by
      rw [LinearMap.map_smul]; rfl
    rw [e]
    have h1 : lin pol rt g (β • X) ∈ (Submodule.span Λ (Set.range fun i => (rt (h i)).toBlocks₁₁)).map
        (lin pol rt g) := Submodule.mem_map_of_mem (hspan X)
    rw [Submodule.map_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨g, hg, i, 0, by simp [lin, FramedDeformation.eW]⟩
  have h1 : ∀ X, FramedDeformation.adW pol rt 1 *ᵥ FramedDeformation.blockCoordinate₂ pol (FramedDeformation.lie pol X) = FramedDeformation.blockCoordinate₂ pol (FramedDeformation.lie pol X) := by
    intro X; rw [adjointMatrix_mulVec_coord_lie, inv_one, hr.one, one_mul, mul_one]
  let X₁ : Matrix (Fin m) (Fin m) Λ := fun k l => w ⟨(true, k, l), fun _ => rfl⟩
  by_cases hp : pol
  · have ew : w = FramedDeformation.blockCoordinate₂ pol (FramedDeformation.lie pol X₁) := by
      funext ⟨⟨b, k, l⟩, hy⟩
      cases b
      · exact absurd (hy hp) (by simp)
      · rfl
    rw [ew, ← h1]; exact key 1 H.one_mem X₁
  · obtain ⟨c, hcH, hcL⟩ := hc
    have hcL' : c⁻¹ ∉ Gal L := fun h' => hcL (by simpa using (Gal L).inv_mem h')
    have ec : ∀ d ∈ H, d ∉ Gal L → rt d = Matrix.fromBlocks 0 (rt d).toBlocks₁₂ (rt d).toBlocks₂₁ 0 := by
      intro d hd hdL
      have := Matrix.fromBlocks_toBlocks (rt d)
      rw [(hr.od d hd hdL).1, (hr.od d hd hdL).2] at this
      exact this.symm
    set Q := (rt c).toBlocks₂₁
    set P' := (rt c⁻¹).toBlocks₁₂
    have hQP : Q * P' = 1 := by
      have := inv_one' hr hcH
      rw [ec c hcH hcL, ec c⁻¹ (H.inv_mem hcH) hcL', Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at this
      simpa using (Matrix.fromBlocks_inj.mp this).2.2.2
    let Z : Matrix (Fin m) (Fin m) Λ := fun k l => w ⟨(false, k, l), fun h' => absurd h' hp⟩
    have e2 : FramedDeformation.adW pol rt c *ᵥ FramedDeformation.blockCoordinate₂ pol (FramedDeformation.lie pol (P' * Z * Q)) =
        FramedDeformation.blockCoordinate₂ pol (Matrix.fromBlocks 0 0 0 Z) := by
      rw [adjointMatrix_mulVec_coord_lie, ec c hcH hcL, ec c⁻¹ (H.inv_mem hcH) hcL']
      unfold FramedDeformation.lie
      rw [if_neg hp]
      simp only [Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
      have e3 : (rt c).toBlocks₂₁ * (P' * Z * Q) * (rt c⁻¹).toBlocks₁₂ = Z := by
        change Q * (P' * Z * Q) * P' = Z
        simp only [← Matrix.mul_assoc, hQP, Matrix.one_mul]
        rw [Matrix.mul_assoc, hQP, Matrix.mul_one]
      rw [e3]
    have ew : w = FramedDeformation.blockCoordinate₂ pol (FramedDeformation.lie pol X₁) + FramedDeformation.blockCoordinate₂ pol (Matrix.fromBlocks 0 0 0 Z) := by
      funext ⟨⟨b, k, l⟩, hy⟩
      cases b
      · simp only [FramedDeformation.blockCoordinate₂, FramedDeformation.lie, if_neg hp, Pi.add_apply, Bool.false_eq_true, if_false, Matrix.add_apply,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_add]
        try rfl
      · simp only [FramedDeformation.blockCoordinate₂, FramedDeformation.lie, if_neg hp, Pi.add_apply, if_true, Matrix.add_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, add_zero]
        try rfl
    rw [ew, smul_add, ← h1, ← e2]
    exact T.add_mem (key 1 H.one_mem X₁) (key c hcH _)

theorem spanW : FramedDeformation.LinearPaths.FirstBlockSpansLieAlgebra := fun _ _ _ _ _ _ _ _ hr =>
  ⟨fun u h β hc hs w => part1 hr u h β hc hs w, fun σ hσ hσL hb => part2 hr σ hσ hσL hb⟩

end FramedDeformation.LpInW2
end
end
section

theorem FramedDeformation.LinearPaths.interp_holds : FramedDeformation.LinearPaths.Interp := by
  intro m O _ x N pol e a r r' hu hu' hs hs' hx
  exact ⟨FramedDeformation.LpInB.clause1 x N pol e a r r' hu hu' hs hs' hx,
    fun he hb hb' => FramedDeformation.LpInC.clause2 x N pol e a r r' hu hu' hs hs' hx he hb hb',
    fun he hr hr' ha => FramedDeformation.LpInC.clause3 x N pol e a r r' hs hs' hx he hr hr' ha,
    FramedDeformation.LpInD.clause4 x N pol e a r r' hu hs hs'⟩

theorem FramedDeformation.LinearPaths.spanOfLifts_holds : FramedDeformation.LinearPaths.SpanOfLifts := FramedDeformation.LpInL.spanL

theorem FramedDeformation.LinearPaths.firstBlockSpansLieAlgebra_holds : FramedDeformation.LinearPaths.FirstBlockSpansLieAlgebra := FramedDeformation.LpInW2.spanW

end
