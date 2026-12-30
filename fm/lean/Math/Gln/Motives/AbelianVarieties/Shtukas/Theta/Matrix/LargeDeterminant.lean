import Mathlib

noncomputable section
namespace ShtukaTheory.Theta.Mx.Peak
open Filter Topology Polynomial Matrix Finset
open Real (exp exp_pos exp_add)

variable {n p : Type} [Fintype n] [DecidableEq n] [Fintype p]

theorem exists_minor {K : Type} [Field K] (v : AbsoluteValue K ℝ) (A : Matrix n n K) {α β γ τ : ℝ} (hα : 0 ≤ α)
    (hγ : 0 ≤ γ) (hA : ∀ i j, v (A i j) ≤ exp α) (hn : Fintype.card n ≤ exp γ) (hd : exp (-β) ≤ v A.det) :
    ∃ (m : Fin (Fintype.card n + 1)) (l : Matrix (Fin m) (Fin m) K) (ρ σ : Fin m → n), l * A.submatrix ρ σ = 1 ∧
      (∀ i j, v (l i j) ≤ exp τ) ∧ (Fintype.card n - m) * τ ≤ Fintype.card n * (α + γ) + β := by
  let f (x : Σ m : Fin (Fintype.card n + 1), (Fin m → n) × (Fin m → n)) := v (A.submatrix x.2.1 x.2.2).det * exp (x.1 * τ)
  let e := (Fintype.equivFin n).symm
  have : Nonempty (Σ m : Fin (Fintype.card n + 1), (Fin m → n) × (Fin m → n)) := ⟨⟨.last _, e, e⟩⟩
  obtain ⟨⟨⟨m, hm⟩, ρ, σ⟩, h⟩ := Finite.exists_max f
  have top : v A.det * exp (Fintype.card n * τ) ≤ v (A.submatrix ρ σ).det * exp (m * τ) := by
    rw [← det_submatrix_equiv_self e]; exact h ⟨.last _, e, e⟩
  have pos : 0 < v (A.submatrix ρ σ).det :=
    pos_of_mul_pos_left ((mul_pos ((exp_pos _).trans_le hd) (exp_pos _)).trans_le top) (exp_pos _).le
  refine ⟨⟨m, hm⟩, (A.submatrix ρ σ)⁻¹, ρ, σ, nonsing_inv_mul _ (v.pos_iff.1 pos).isUnit, fun i j => ?_, ?_⟩
  · cases m with
    | zero => exact i.elim0
    | succ m =>
      have k : v (A.submatrix (ρ ∘ Fin.succAbove j) (σ ∘ Fin.succAbove i)).det * exp (m * τ) ≤
        v (A.submatrix ρ σ).det * exp ((m + 1 : ℕ) * τ) := h ⟨⟨m, by omega⟩, _, _⟩
      rw [Nat.cast_succ, add_mul, one_mul, add_comm _ τ, exp_add, ← mul_assoc] at k
      rw [Matrix.inv_def, Matrix.smul_apply, adjugate_fin_succ_eq_det_submatrix, Ring.inverse_eq_inv, smul_eq_mul, map_mul,
        map_inv₀, inv_mul_le_iff₀ pos, map_mul, map_pow, v.map_neg, map_one, one_pow, one_mul]
      exact le_of_mul_le_mul_right k (exp_pos _)
  · have le : (m : ℝ) ≤ Fintype.card n := by exact_mod_cast Nat.lt_succ_iff.1 hm
    have k : v (A.submatrix ρ σ).det ≤ exp γ ^ m * exp α ^ m := by
      refine (det_le (abv := v) fun i j => hA (ρ i) (σ j)).trans ?_
      rw [Fintype.card_fin, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ m.cast_nonneg (le.trans hn) m)) (by positivity)
      exact_mod_cast m.factorial_le_pow
    have := ((mul_le_mul_of_nonneg_right hd (exp_pos _).le).trans top).trans (mul_le_mul_of_nonneg_right k (exp_pos _).le)
    simp only [← Real.exp_nat_mul, ← exp_add, Real.exp_le_exp] at this
    dsimp only
    nlinarith

theorem exists_approx {K : Type} [Field K] {f : K →+* ℂ} (hf : DenseRange f) {T : Matrix p n ℂ} {U : Matrix n p ℂ}
    {E : ℝ} (τ : ℝ) (hE : 0 < E) (hn : Fintype.card n ≤ exp E) (hp : Fintype.card p ≤ exp E) (hT : ∀ i j, ‖T i j‖ ≤ 1)
    (hU : ∀ i j, ‖U i j‖ ≤ exp (3 * E)) (hd : exp (-(Fintype.card n * E)) ≤ ‖(U * T).det‖) {V} (hV : V ∈ 𝓝 T) :
    ∃ (T' : Matrix p n K) (m : Fin (Fintype.card n + 1)) (l : Matrix (Fin m) p K) (σ : Fin m → n), T'.map f ∈ V ∧
      l * T'.submatrix id σ = 1 ∧ (∀ i j, ‖f (l i j)‖ ≤ exp (τ + 5 * E)) ∧
      (Fintype.card n - m) * τ ≤ 8 * Fintype.card n * E + 1 := by
  have d {a b : Type} : DenseRange fun M : Matrix a b K => M.map f := DenseRange.piMap fun _ => .piMap fun _ => hf
  have ev {a b : Type} [Finite a] [Finite b] {M : Matrix a b ℂ} {x : ℝ} (h : ∀ i j, ‖M i j‖ < x) :
      ∀ᶠ N : Matrix a b ℂ in 𝓝 M, ∀ i j, ‖N i j‖ ≤ x :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      ((continuous_id.matrix_elem i j).norm.tendsto M).eventually_le_const (h i j)
  have h1 := (Eventually.and hV (ev fun i j => (hT i j).trans_lt (Real.one_lt_exp_iff.2 hE))).prod_nhds
    (ev (x := exp (4 * E)) fun i j => (hU i j).trans_lt (by gcongr; norm_num))
  have h2 := ((continuous_snd.matrix_mul continuous_fst).matrix_det.norm.tendsto (T, U)).eventually_const_le
    (u := exp (-(Fintype.card n * E + 1))) (lt_of_lt_of_le (Real.exp_lt_exp.2 (by linarith)) hd)
  obtain ⟨⟨T', U'⟩, ⟨⟨mem, hT⟩, hU⟩, hd⟩ := (d.prodMap d).mem_nhds (h1.and h2)
  let v := (NormedField.toAbsoluteValue ℂ).comp f.injective
  have mul {a b c : Type} [Fintype b] {M : Matrix a b K} {N : Matrix b c K} {x y : ℝ} (hb : Fintype.card b ≤ exp E)
      (hM : ∀ i j, v (M i j) ≤ exp x) (hN : ∀ i j, v (N i j) ≤ exp y) (i j) : v ((M * N) i j) ≤ exp (E + (x + y)) := by
    refine (v.sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun m _ =>
      (v.map_mul _ _).trans_le (mul_le_mul (hM i m) (hN m j) (v.nonneg _) (exp_pos _).le)).trans ?_)
    rw [nsmul_eq_mul, exp_add, exp_add]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  obtain ⟨m, l, ρ, σ, e, hl, le⟩ := exists_minor v (U' * T') (τ := τ) (by positivity) hE.le (mul hp hU hT) hn
    (hd.trans_eq (congrArg norm ((f.map_det _).trans (congrArg det Matrix.map_mul)).symm))
  refine ⟨T', m, l * U'.submatrix ρ id, σ, mem, (Matrix.mul_assoc ..).trans e, fun i j => ?_, by linarith⟩
  refine (mul (N := U'.submatrix ρ id) (le_trans ?_ hn) hl (fun i j => hU (ρ i) j) i j).trans_eq (congrArg exp (by ring))
  simpa using m.is_le

theorem exists_eval (P : ℂ[X]) (m : ℕ) : ∃ t : ℂ, ‖t‖ = 1 ∧ ‖P.coeff m‖ ≤ ‖P.eval t‖ := by
  obtain ⟨t, ht, h⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn ⟨1, by simp⟩ P.continuous.norm.continuousOn
  have e (m : ℕ) : iteratedDeriv m (fun z => P.eval z) = fun z => (derivative^[m] P).eval z := by
    induction m with
    | zero => simp
    | succ m ih => rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']; exact funext fun _ => Polynomial.deriv _
  have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m one_pos P.differentiable.diffContOnCl h
  simp only [e, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul,
    norm_mul, Complex.norm_natCast, one_pow, div_one] at this
  exact ⟨t, by simpa using ht, le_of_mul_le_mul_left this (by positivity)⟩

theorem coeff_le {t : ℂ} (ht : ‖t‖ = 1) {φ : PowerSeries ℂ} {b : ℕ → ℝ} (hb : Monotone b) (h : ∀ m, ‖φ.coeff m‖ ≤ b m)
    (s m : ℕ) : ‖((((C 2⁻¹ * (X - C t)) ^ s : ℂ[X]) : PowerSeries ℂ) * φ).coeff m‖ ≤ b m := by
  induction s generalizing m with
  | zero => simpa using h m
  | succ s ih =>
    rw [pow_succ', Polynomial.coe_mul, mul_assoc]
    generalize (((C 2⁻¹ * (X - C t)) ^ s : ℂ[X]) : PowerSeries ℂ) * φ = ψ at ih
    have : ‖(PowerSeries.X * ψ).coeff m‖ ≤ b m := by
      cases m with
      | zero => simpa using (norm_nonneg _).trans (h 0)
      | succ m => simpa using (ih m).trans (hb m.le_succ)
    have k := norm_sub_le ((PowerSeries.X * ψ).coeff m) (t * ψ.coeff m)
    rw [norm_mul, ht] at k
    simp only [Polynomial.coe_mul, Polynomial.coe_sub, coe_C, coe_X, mul_assoc, sub_mul, PowerSeries.coeff_C_mul, map_sub,
      norm_mul, norm_inv, Complex.norm_ofNat]
    linarith [ih m]

theorem exists_columns {d k k' : ℕ} (Θ : Matrix (Fin d) (Fin d) ℂ[X]) {x E : ℝ} (hx : x ≤ E) (hk : k ≤ E)
    (deg : ∀ z i, k' + (Θ z i).natDegree ≤ k) {m} (hd : exp (-(x * d)) ≤ ‖Θ.det.coeff m‖) :
    ∃ (w : Fin k' → ℂ[X]) (U : Matrix (Fin d × Fin k') (Fin d × Fin k) ℂ), (∀ s z i, (w s * Θ z i).natDegree < k) ∧
      (∀ (φ : PowerSeries ℂ) (b : ℕ → ℝ), Monotone b → (∀ m, ‖φ.coeff m‖ ≤ exp (x + b m)) →
        ∀ s m, ‖((w s : PowerSeries ℂ) * φ).coeff m‖ ≤ exp (b m)) ∧ (∀ i j, ‖U i j‖ ≤ exp (3 * E)) ∧
      exp (-(Fintype.card (Fin d × Fin k') * E)) ≤
        ‖(U * Matrix.of fun (i : Fin d × Fin k) (z : Fin d × Fin k') => (w z.2 * Θ z.1 i.1).coeff i.2).det‖ := by
  obtain ⟨t, ht, le⟩ := exists_eval Θ.det m
  let w (s : Fin k') : ℂ[X] := (C 2⁻¹ * (X - C t)) ^ (s : ℕ) * C ((exp x : ℂ)⁻¹)
  have hw (s z i) : (w s * Θ z i).natDegree < k := by
    have : (w s).natDegree ≤ s * 1 :=
      (natDegree_mul_C_le _ _).trans (natDegree_pow_le_of_le _ ((natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)))
    have := deg z i
    exact natDegree_mul_le.trans_lt (by omega)
  let U : Matrix (Fin d × Fin k') (Fin d × Fin k) ℂ := .of fun u i =>
    if u.1 = i.1 then 2 ^ (u.2 : ℕ) * (exp x : ℂ) * ((X + C t) ^ (i.2 : ℕ)).coeff u.2 else 0
  refine ⟨w, U, hw, fun φ b hb h s m => ?_, fun u i => ?_, ?_⟩
  · rw [Polynomial.coe_mul, mul_assoc]
    refine coeff_le ht (Real.exp_monotone.comp hb) (fun m => ?_) s m
    rw [coe_C, PowerSeries.coeff_C_mul, norm_mul, norm_inv, Complex.norm_of_nonneg (exp_pos _).le,
      inv_mul_le_iff₀ (exp_pos _)]
    exact (h m).trans_eq (exp_add _ _)
  · have two {a : ℕ} (h : a ≤ k) : (2 : ℝ) ^ a ≤ exp E :=
      (pow_le_pow_left₀ zero_le_two (b := exp 1) (by linarith [Real.add_one_le_exp 1]) a).trans
        (by rw [Real.exp_one_pow]; gcongr; exact (Nat.cast_le.2 h).trans hk)
    simp only [U, of_apply]
    split_ifs
    · rw [coeff_X_add_C_pow, show 3 * E = E + E + E by ring, exp_add, exp_add]
      simp only [norm_mul, norm_pow, ht, one_pow, one_mul, Complex.norm_of_nonneg (exp_pos _).le, Complex.norm_ofNat,
        Complex.norm_natCast]
      have := deg u.1 u.1
      gcongr
      · exact two (by omega)
      · exact le_trans (by exact_mod_cast Nat.choose_le_two_pow _ _) (two i.2.2.le)
    · simpa using (exp_pos _).le
  · set A := U * Matrix.of fun (i : Fin d × Fin k) (z : Fin d × Fin k') => (w z.2 * Θ z.1 i.1).coeff i.2
    have hA (u z) : A u z = 2 ^ (u.2 : ℕ) * 2⁻¹ ^ (z.2 : ℕ) * (X ^ (z.2 : ℕ) * taylor t (Θ z.1 u.1)).coeff u.2 := by
      have e : A u z = 2 ^ (u.2 : ℕ) * (exp x : ℂ) * (taylor t (w z.2 * Θ z.1 u.1)).coeff u.2 := by
        rw [as_sum_range' _ _ (hw z.2 z.1 u.1), map_sum, finsetSum_coeff, mul_sum, sum_range]
        simp only [A, U, Matrix.mul_apply, Fintype.sum_prod_type_right, of_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ,
          ite_true, taylor_monomial, coeff_C_mul]
        exact sum_congr rfl fun _ _ => by ring
      have : taylor t (w z.2 * Θ z.1 u.1) = C (2⁻¹ ^ (z.2 : ℕ) * (exp x : ℂ)⁻¹) * (X ^ (z.2 : ℕ) * taylor t (Θ z.1 u.1)) := by
        simp only [w, taylor_mul, taylor_pow, map_sub, taylor_C, taylor_X, add_sub_cancel_right, C_mul, C_pow, mul_pow]
        ring
      have ne : (exp x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (exp_pos _).ne'
      rw [e, this, coeff_C_mul]
      field_simp
    have tri : Aᵀ.BlockTriangular Prod.snd := fun z u h => by
      rw [transpose_apply, hA, coeff_X_pow_mul', ite_eq_right (Nat.not_le.2 h), mul_zero]
    let B := blockDiagonal fun _ : Fin k' => Θ.map (eval t)
    have e : Aᵀ.det = B.det := by
      rw [tri.det_fintype, (blockTriangular_blockDiagonal _).det_fintype]
      refine prod_congr rfl fun s _ => congrArg det (Matrix.ext ?_)
      rintro ⟨⟨z, s₁⟩, h⟩ ⟨⟨u, s₂⟩, h'⟩
      obtain rfl : s₁ = s₂ := h.trans h'.symm
      simp [toSquareBlock_def, hA, coeff_X_pow_mul']
    rw [← det_transpose, e, det_blockDiagonal, prod_const, norm_pow,
      show (Θ.map (eval t)).det = Θ.det.eval t from ((evalRingHom t).map_det Θ).symm]
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le (hd.trans le) _)
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    simp only [Fintype.card_prod, Fintype.card_fin, card_univ, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ d * k')]

theorem dense_of_sq {K : Type} [Field K] (f : K →+* ℂ) {i : K} (h : i ^ 2 = -1) : DenseRange f := by
  rcases Complex.subfield_eq_of_closed f.fieldRange.isClosed_topologicalClosure with e | e
  · obtain ⟨x, hx⟩ : f i ∈ Complex.ofRealHom.fieldRange := e ▸ f.fieldRange.le_topologicalClosure ⟨i, rfl⟩
    have : (x : ℂ) ^ 2 = -1 := by rw [show (x : ℂ) = f i from hx, ← map_pow, h, map_neg, map_one]
    have : x ^ 2 = -1 := by exact_mod_cast this
    nlinarith
  · exact fun z => (e ▸ Subfield.mem_top z : z ∈ f.fieldRange.topologicalClosure)

end ShtukaTheory.Theta.Mx.Peak
