import Gln.PadicHodgeTheory.PeriodRings.DeRhamPeriodRing

open WittVector Matrix
noncomputable section
namespace PeriodRingTheory

variable {d : ℕ}

local notation "Mat" => Matrix (Fin d) (Fin d)

theorem exists_bases_aux {A B : Type} [CommRing A] [CommRing B] (ι : A →+* B) (σ : ℤ → A →+* A)
    (h0 : ∀ x, σ 0 x = x) (hσ : ∀ i j x, σ i (σ j x) = σ (i + j) x) {ξ : A}
    (hu : ∀ i ≠ 0, IsUnit (ι (σ i ξ)))
    (hL : ∀ M M' : Mat B, M * M' = ι ξ • 1 → ∃ (U : Mat A) (γ : Mat B), IsUnit γ ∧
      U.map ι = M * γ ∧ ∀ (X : Mat A) Y, X.map ι = M * Y → ∃ Z, X = U * Z)
    {M M' : Mat B} (h : M * M' = ι ξ • 1) (n : ℕ) : ∃ U U' : Mat A,
      U * U' = (∏ i ∈ Finset.range n, σ (-i) ξ) • 1 ∧
      (∀ i < n, ∃ γ, IsUnit γ ∧ (U.map (σ i)).map ι = M * γ) ∧
      ∀ X : Mat A, (∀ i < n, ∃ Y, (X.map (σ i)).map ι = M * Y) → ∃ Z, X = U * Z := by
  have mm : ∀ i j (X : Mat A), (X.map (σ j)).map (σ i) = X.map (σ (i + j)) := fun i j X => by
    ext
    simp [hσ]
  have un : ∀ {X X' : Mat A} {a : A} (f : A →+* B), X * X' = a • 1 → IsUnit (f a) →
      IsUnit (X.map f) := fun {X X' a} f e ha => by
    have : X.map f * X'.map f = f a • 1 := by
      rw [← Matrix.map_mul, e]
      ext i j
      by_cases hij : i = j <;> simp [hij]
    refine (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left (y := (X'.map f).det) ?_)
    rw [← det_mul, this]
    simpa using ha.pow d
  induction n with
  | zero => exact ⟨1, 1, by simp, by simp, fun X _ => ⟨X, by simp⟩⟩
  | succ n ih =>
    obtain ⟨U, U', h1, h2, h3⟩ := ih
    obtain ⟨T, hT⟩ : IsUnit ((U.map (σ n)).map ι) := un (ι.comp (σ n)) h1 (by
      rw [map_prod, IsUnit.prod_iff]
      intro i hi
      rw [RingHom.comp_apply, hσ]
      exact hu _ (by rw [Finset.mem_range] at hi; omega))
    obtain ⟨V, γ, hγ, hV, sat⟩ := hL (T⁻¹.1 * M) (M' * T) (by
      rw [mul_assoc, ← mul_assoc M, h]
      simp)
    obtain ⟨V', hV'⟩ := sat (ξ • 1) (M' * T) (by
      rw [mul_assoc, ← mul_assoc M, h]
      ext i j
      by_cases hij : i = j <;> simp [hij])
    refine ⟨U * V.map (σ (-n)), V'.map (σ (-n)) * U', ?_, fun i hi => ?_, fun X hX => ?_⟩
    · have : (ξ • (1 : Mat A)).map (σ (-n)) = σ (-n) ξ • 1 := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      rw [mul_assoc, ← mul_assoc _ _ U', ← Matrix.map_mul, ← hV', this, smul_mul_assoc, one_mul,
        mul_smul_comm, h1, smul_smul, Finset.prod_range_succ, mul_comm]
    · rw [Matrix.map_mul, Matrix.map_mul, mm]
      rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hi
      · refine ⟨γ, hγ, ?_⟩
        rw [← hT, add_neg_cancel, show ⇑(σ 0) = id from funext h0, Matrix.map_id, hV]
        simp [← mul_assoc]
      · obtain ⟨δ, hδ, e⟩ := h2 i hi
        exact ⟨_, hδ.mul (un (ι.comp (σ (i + -n))) hV'.symm (hu _ (by omega))), by
          rw [e, mul_assoc]
          rfl⟩
    · obtain ⟨Z, rfl⟩ := h3 X fun i hi => hX i (by omega)
      obtain ⟨Y, hY⟩ := hX n n.lt_succ_self
      obtain ⟨Z', hZ⟩ := sat (Z.map (σ n)) Y (by
        rw [mul_assoc, ← hY, Matrix.map_mul, Matrix.map_mul, ← hT]
        simp)
      refine ⟨Z'.map (σ (-n)), ?_⟩
      rw [mul_assoc, ← Matrix.map_mul, ← hZ, mm, neg_add_cancel, show ⇑(σ 0) = id from funext h0,
        Matrix.map_id]

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact (¬ IsUnit (p : R))]
  (C : Type) [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C]

include C

theorem exists_lattice_basis {n : ℕ} {M : Mat (DeRhamPeriodRingPlus₂ p R)} (h : M.det ∉ fil p R n) :
    ∃ (U : Mat (Ainf p R)) (γ : Mat (DeRhamPeriodRingPlus₂ p R)), IsUnit γ ∧ U.map (iota p R) = M * γ ∧
      ∀ (X : Mat (Ainf p R)) Y, X.map (iota p R) = M * Y → ∃ Z, X = U * Z := by
  obtain ⟨ξ, hξ, h0, -⟩ := exists_uniformizer_deRhamPlus p R C
  have hfil : ∀ {x}, x ∈ fil p R 1 ↔ iota p R ξ ∣ x := by
    simp [fil_eq_span C hξ, Ideal.mem_span_singleton]
  induction n generalizing M with
  | zero => simp [fil_eq_span C hξ] at h
  | succ n ih =>
    by_cases hM : M.det ∈ fil p R 1
    swap
    · have hu := isUnit_of_not_mem_fil C hM
      exact ⟨1, M⁻¹, by simpa [isUnit_iff_isUnit_det] using hu, by simp [mul_nonsing_inv _ hu],
        fun X _ _ => ⟨X, by simp⟩⟩
    rw [mem_fil_one (C := C), RingHom.map_det, ← exists_vecMul_eq_zero_iff] at hM
    obtain ⟨w, hw0, hw⟩ := hM
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hw0
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖w j‖) ⟨j₀, Finset.mem_univ _⟩
    have hwi : w i ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 hj₀).trans_le (hi _ (Finset.mem_univ _)))
    choose x hx using fun j => exists_sharp (p := p) (R := R) (w j / w i) (by
      rw [norm_div]
      exact div_le_one_of_le₀ (hi _ (Finset.mem_univ _)) (norm_nonneg _))
    let a : Fin d → Ainf p R := Function.update (fun j => teichmuller p (x j)) i 1
    have ha : ∀ j, theta p R C (a j) = w j / w i := fun j => by
      by_cases hj : j = i
      · simp [a, hj, hwi]
      · simpa [a, hj, sharp_def] using hx j
    let g : Mat (Ainf p R) := updateRow 1 i a
    have hg : IsUnit g.det := by
      rw [← det_transpose, ← updateCol_transpose, transpose_one, ← cramer_apply, cramer_one]
      simp [a]
    let D : Mat (Ainf p R) := diagonal (Function.update 1 i ξ)
    have hD : ∀ {S : Type} [CommRing S] (f : Ainf p R →+* S) (X : Mat S), (∀ j, f ξ ∣ X i j) →
        ∃ X₁, X = D.map f * X₁ := fun f X hX => by
      choose y hy using hX
      refine ⟨updateRow X i y, ?_⟩
      ext l j
      by_cases hl : l = i <;> simp [D, diagonal_map, hl, hy]
    have hDdet : (D.map (iota p R)).det = iota p R ξ := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      simp [D, Finset.prod_update_of_mem]
    obtain ⟨M₁, hM₁⟩ := hD (iota p R) (g.map (iota p R) * M) fun j => by
      rw [← hfil, mem_fil_one (C := C)]
      have := congrFun hw j
      simp only [vecMul, dotProduct, RingHom.mapMatrix_apply, map_apply, Pi.zero_apply] at this
      simp [g, mul_apply, ha, div_mul_eq_mul_div, ← Finset.sum_div, this]
    obtain ⟨U, γ, hγ, hU, sat⟩ := ih (M := M₁) fun h1 => h (by
      have h2 := congrArg det hM₁
      rw [det_mul, det_mul, hDdet, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h2
      rw [← Ideal.unit_mul_mem_iff_mem _ (hg.map (iota p R)), h2, fil_eq_pow C, pow_succ',
        ← fil_eq_pow C n]
      exact Ideal.mul_mem_mul (hfil.2 dvd_rfl) h1)
    have hgi : g⁻¹.map (iota p R) * g.map (iota p R) = 1 := by
      rw [← Matrix.map_mul, nonsing_inv_mul _ hg]
      simp
    refine ⟨g⁻¹ * (D * U), γ, hγ, ?_, fun X Y hX => ?_⟩
    · rw [Matrix.map_mul, Matrix.map_mul, hU, ← mul_assoc _ M₁, ← hM₁, ← mul_assoc, ← mul_assoc, hgi,
        one_mul]
    · have h1 : (g * X).map (iota p R) = D.map (iota p R) * (M₁ * Y) := by
        rw [Matrix.map_mul, hX, ← mul_assoc, hM₁, mul_assoc]
      obtain ⟨X₁, hX₁⟩ := hD (RingHom.id _) (g * X) fun j => by
        rw [RingHom.id_apply, ← Ideal.mem_span_singleton, ← hξ, ← pow_one (kerTheta p R),
          ← iota_mem_fil C, hfil]
        exact ⟨(M₁ * Y) i j, (congrFun (congrFun h1 i) j).trans (by simp [D, diagonal_map])⟩
      rw [RingHom.coe_id, Matrix.map_id] at hX₁
      obtain ⟨Z, rfl⟩ := sat X₁ Y (by
        rw [hX₁, Matrix.map_mul] at h1
        refine Matrix.ext fun l j => ?_
        have := congrFun (congrFun h1 l) j
        by_cases hl : l = i
        · subst hl
          exact (mul_cancel_left_mem_nonZeroDivisors h0).1 (by simpa [D, diagonal_map] using this)
        · simpa [D, diagonal_map, hl] using this)
      exact ⟨Z, by rw [mul_assoc, mul_assoc, ← hX₁, nonsing_inv_mul_cancel_left _ _ hg]⟩

theorem exists_bases {ξ : Ainf p R} (hξ : kerTheta p R = Ideal.span {ξ}) (N : ℕ)
    (M M' : Mat (DeRhamPeriodRingPlus₂ p R)) (h : M * M' = iota p R ξ ^ N • 1) (n : ℕ) :
    ∃ U U' Φ Φ' : Mat (Ainf p R),
      U * U' = (∏ i ∈ Finset.range (n + 1), (frobeniusEquiv p _).symm^[i] ξ) ^ N • 1 ∧
      (∀ i ≤ n, ∃ γ, IsUnit γ ∧ (U.map frobenius^[i]).map (iota p R) = M * γ) ∧
      U * Φ = (frobeniusEquiv p _).symm^[n] ξ ^ N • U.map frobenius ∧
      U.map frobenius * Φ' = frobenius ξ ^ N • U := by
  have := isDomain_tilt (p := p) (R := R) C
  have := isDomain_deRhamPlus (p := p) (R := R) C
  let e : RingAut (Ainf p R) := frobeniusEquiv p _
  let σ : ℤ → Ainf p R →+* Ainf p R := fun i => (e ^ i : RingAut _)
  have hσ : ∀ i j x, σ i (σ j x) = σ (i + j) x := fun i j x => by
    simp only [σ, _root_.zpow_add]
    rfl
  have hpos : ∀ i : ℕ, frobenius^[i] = σ i := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      ext1 x
      rw [Function.iterate_succ_apply, ih, Nat.cast_succ, ← hσ]
      rfl
  have hneg : ∀ (i : ℕ) x, (frobeniusEquiv p _).symm^[i] x = σ (-i) x := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro x
      rw [Function.iterate_succ_apply, ih, Nat.cast_succ, neg_add, ← hσ]
      rfl
  have hu : ∀ i ≠ 0, IsUnit (iota p R (σ i (ξ ^ N))) := fun i hi => by
    obtain ⟨ϖ, hϖ⟩ := exists_sharp (p := p) (R := R) (p : C) (IsC.norm_p R).le
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 ((kerTheta_eq_span_sub hϖ).symm.trans hξ)
    have ht : ∀ j : ℕ, σ j (teichmuller p ϖ) = teichmuller p ϖ ^ p ^ j := fun j => by
      induction j with
      | zero => exact (pow_one _).symm
      | succ j ih =>
        have : σ 1 (teichmuller p ϖ) = teichmuller p ϖ ^ p := by
          rw [← map_pow]
          exact (congr($(frobenius_eq_map_frobenius p) _)).trans (map_teichmuller _ _ _)
        rw [Nat.cast_succ, ← hσ, this, map_pow, ih, ← pow_mul, pow_succ]
    have hp : ∀ j : ℕ, j ≠ 0 → (p : C) ^ p ^ j ≠ p := fun j hj h => by
      have := pow_lt_self_of_lt_one₀ (norm_p_pos p C) (IsC.norm_p R)
        (Nat.one_lt_pow hj (Fact.out : p.Prime).one_lt)
      rw [← norm_pow, h] at this
      exact this.false
    rw [map_pow, map_pow, ← hu, map_mul, map_mul]
    refine ((isUnit_of_not_mem_fil C fun h => ?_).mul ((u.isUnit.map _).map _)).pow N
    rw [mem_fil_one (C := C), thetaP_iota, map_sub, map_sub, sub_eq_zero, map_natCast,
      map_natCast] at h
    obtain ⟨j, rfl | rfl⟩ := i.eq_nat_or_neg
    · exact hp j (by omega) (by rwa [ht, map_pow, ← sharp_def, hϖ] at h)
    · refine hp j (by omega) ?_
      nth_rewrite 1 [← h]
      rw [← map_pow, ← map_pow, ← ht, hσ, neg_add_cancel]
      exact hϖ
  obtain ⟨U, U', h1, h2, sat⟩ := exists_bases_aux (iota p R) σ (fun _ => rfl) hσ hu
    (fun M M' h => by
      obtain ⟨m, hm⟩ : ∃ m, M.det ∉ fil p R m := by
        by_contra! h'
        have := congrArg det h
        rw [det_mul, eq_zero_of_mem_fil h', zero_mul, det_smul, det_one, mul_one] at this
        obtain ⟨ξ', h0, hξ'⟩ := exists_xi p R C
        have := (map_eq_zero_iff _ (iota_injective C)).1 (pow_eq_zero_iff'.1 this.symm).1
        rw [pow_eq_zero_iff'.1 this |>.1, hξ', Ideal.span_singleton_zero,
          Ideal.span_singleton_eq_bot] at hξ
        exact h0 hξ
      exact exists_lattice_basis C hm) (by rwa [map_pow]) (n + 1)
  have key : ∀ (j l : ℤ) (i : ℕ), (i + j = 0 ∨ ∃ m < n + 1, i + l = (m : ℕ)) → ∃ Y,
      ((σ j (ξ ^ N) • U.map (σ l)).map (σ i)).map (iota p R) = M * Y := fun j l i hi => by
    have : ((σ j (ξ ^ N) • U.map (σ l)).map (σ i)).map (iota p R) =
        iota p R (σ (i + j) (ξ ^ N)) • (U.map (σ (i + l))).map (iota p R) := by
      refine Matrix.ext fun _ _ => ?_
      simp only [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hσ]
    rw [this]
    rcases hi with hi | ⟨m, hm, hi⟩
    · refine ⟨M' * (U.map (σ (i + l))).map (iota p R), ?_⟩
      rw [← mul_assoc, h, hi, smul_mul_assoc, one_mul, ← map_pow]
      rfl
    · obtain ⟨γ, -, hγ⟩ := h2 m hm
      exact ⟨_, by rw [hi, hγ, ← mul_smul_comm]⟩
  obtain ⟨Φ, hΦ⟩ := sat _ fun i hi => key (-n) 1 i (by
    rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hi
    · exact .inl (add_neg_cancel _)
    · exact .inr ⟨i + 1, by omega, rfl⟩)
  obtain ⟨Φ', hΦ'⟩ := sat _ fun i hi => key 0 (-1) i (by
    rcases i with _ | i
    · exact .inl rfl
    · exact .inr ⟨i, by omega, by omega⟩)
  refine ⟨U, U', Φ, Φ'.map frobenius, ?_, fun i hi => hpos i ▸ h2 i (by omega), ?_, ?_⟩
  · simp only [h1, hneg, map_pow, Finset.prod_pow]
  · rw [← hΦ, hneg, map_pow]
    rfl
  · rw [← Matrix.map_mul, ← hΦ']
    ext1 i j
    change σ 1 (ξ ^ N * σ (-1) (U i j)) = σ 1 ξ ^ N * σ 0 (U i j)
    rw [map_mul, map_pow, hσ, add_neg_cancel]

end PeriodRingTheory
