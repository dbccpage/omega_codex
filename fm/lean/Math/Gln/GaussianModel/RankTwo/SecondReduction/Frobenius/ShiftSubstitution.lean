import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.WordsInProjections

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open GaussianFoundations Maass Planes Polynomial Finset
open scoped Kronecker

variable {m n c h k : ℕ} {f g g' : Fld[X]} {A : Type} [CommRing A] {ξ : A}

theorem subst_mulMod (a : Fld) (l : c ≤ n) : subst n a * mulMod n ((X - C a) ^ c) g = cut n c * ofCols n n (taylor a g * X ^ ·) * subst n a := by
  have o := (monic_X_sub_C a).pow c
  rw [mulMod_eq, subst_mul_ofCols _ fun _ _ => degree_mod_lt o (by simpa) _, subst_eq, mul_assoc]
  erw [ofCols_mul (.mulLeft Fld _) fun _ _ => by rw [degree_taylor]; simpa]
  ext u v; simp only [cut, ofCols, Matrix.diagonal_mul, Matrix.of_apply]
  split_ifs with h
  · simp [modByMonic_eq_sub_mul_div, coeff_X_pow_mul', h.not_ge]
  · simpa using coeff_eq_zero_of_degree_lt ((degree_taylor ..).trans_lt (degree_mod_lt o (by simpa using h) _))

theorem mulMod_eq_cut (l : c ≤ n) : mulMod n (X ^ c) g = cut n c * ofCols n n (g * X ^ ·) := by simpa using subst_mulMod (g := g) 0 l

theorem shiftMatrix_eq : shiftMatrix m n f g = blow (mulMod n f) (subst m g) := rfl

theorem shiftMatrix_cancel (l : h ≤ n) :
    shiftMatrix m n (X ^ h) (-g) * ((1 : Matrix (Fin m) (Fin m) Fld) ⊗ₖ cut n h * shiftMatrix m n (X ^ n) g) = 1 ⊗ₖ cut n h := by
  let φ : Fld[X] →ₙₐ[Fld] _ := ⟨⟨⟨mulMod n (X ^ h), (mulModLin n _).map_smul⟩, by simp, (mulModLin n _).map_add⟩, fun _ _ => (mulMod_mul (monic_X_pow h) (by simpa)).symm⟩
  have : (1 : Matrix (Fin m) (Fin m) Fld) ⊗ₖ cut n h * shiftMatrix m n (X ^ n) g = blow φ (subst m g) := by
    simpa [mulMod_eq_cut le_rfl, cut_of_le le_rfl, ← mulMod_eq_cut l] using! mul_blow_mul (mulMod n (X ^ n)) (subst m g) (cut n h) 1
  rw [this]; refine (blow_mul φ (subst m (-g)) _).symm.trans ?_
  rw [subst_mul, neg_add_cancel, subst_zero, ← Matrix.diagonal_one, blow_scalar]; congr 1
  simpa using! mulMod_one 0 l

theorem cut_subst_shift (z : ξ ^ k = 0) (l : h + k ≤ n) (φ : Fld →+* A) :
    ((1 : Matrix (Fin m) (Fin m) Fld) ⊗ₖ cut n h).map φ * (1 : Matrix (Fin m) (Fin m) A) ⊗ₖ subst n ξ * (shiftMatrix m n (X ^ n) X).map φ =
      ((1 : Matrix (Fin m) (Fin m) Fld) ⊗ₖ cut n h).map φ * (shiftMatrix m n (X ^ n) X).map φ * subst m ξ ⊗ₖ subst n ξ := by
  have s : (shiftMatrix m n (X ^ n) X).map φ = .of fun u v => ofCols n n (subst m (X : A[X]) u.1 v.1 * X ^ ·) u.2 v.2 := by
    ext; simp only [shiftMatrix_eq, Matrix.map_apply, blow_apply, mulMod_eq_cut le_rfl, cut_of_le le_rfl, one_mul, ofCols, Matrix.of_apply, ← coeff_map]
    simp [subst, -coeff_map]
  rw [s, cut, ← Matrix.diagonal_one (α := Fld), Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_map φ.map_zero, mul_assoc, mul_assoc]
  ext ⟨c, u⟩ ⟨d, v⟩; simp only [Matrix.diagonal_mul]
  split; swap; · simp
  have left (p : A[X]) : ∑ w, subst n ξ u w * p.coeff w = (taylor ξ p).coeff u := by
    induction p using Polynomial.induction_on' with
    | add _ _ a b => simp [mul_add, sum_add_distrib, a, b]
    | monomial w a =>
      refine (sum_range fun x => x.choose u • ξ ^ (x - u) * (monomial w a).coeff x).symm.trans ?_
      obtain b | b := lt_or_ge w n
      · simp [coeff_monomial, b, coeff_X_add_C_pow]; ring
      · simp [coeff_monomial, coeff_X_add_C_pow, pow_eq_zero_of_le (by omega : k ≤ w - u) z]
  have right (p : A[X]) : ∑ w, ofCols n n (p * X ^ ·) u w * subst n ξ w v = (p * taylor ξ (X ^ v.1)).coeff u := by
    rw [subst_eq]; exact congrFun₂ (ofCols_mul (.mulLeft A p) fun v l => (degree_taylor ..).trans_lt ((degree_X_pow_le _).trans_lt (mod_cast l))) u v
  have mul : taylor ξ (subst m X c d) = ∑ e, subst m ξ e d • subst m (X : A[X]) c e := by
    simpa [Matrix.mul_apply, subst, smul_eq_C_mul, mul_comm, taylor_apply] using (congrFun₂ (subst_mul (m := m) X (C ξ)) c d).symm
  congr 1; trans (taylor ξ (subst m X c d * X ^ v.1)).coeff u
  · rw [← left]; simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, ofCols]
  · simp only [taylor_mul, mul, sum_mul, finsetSum_coeff, smul_mul_assoc, coeff_smul, ← right]
    simp [Matrix.mul_apply, Fintype.sum_prod_type, mul_sum, mul_left_comm]

theorem dvd_cut_subst_shift {x : A} (z : x ∣ ξ ^ k) (l : h + k ≤ n) (φ : Fld →+* A) (u v) :
    x ∣ (((1 : Matrix (Fin m) (Fin m) Fld) ⊗ₖ cut n h).map φ * (1 : Matrix (Fin m) (Fin m) A) ⊗ₖ subst n ξ * (shiftMatrix m n (X ^ n) X).map φ -
      ((1 : Matrix (Fin m) (Fin m) Fld) ⊗ₖ cut n h).map φ * (shiftMatrix m n (X ^ n) X).map φ * subst m ξ ⊗ₖ subst n ξ) u v := by
  let π := Ideal.Quotient.mk (Ideal.span {x})
  have e (a : Matrix (Fin m) (Fin m) A) (b : Matrix (Fin n) (Fin n) A) : (a ⊗ₖ b).map π = a.map π ⊗ₖ b.map π := by ext; simp
  rw [← Ideal.mem_span_singleton, Matrix.sub_apply, ← Ideal.Quotient.eq, ← Matrix.map_apply (f := π), ← Matrix.map_apply (f := π)]
  simp only [Matrix.map_mul, e, subst_map, Matrix.map_map, Matrix.map_one _ π.map_zero π.map_one, ← RingHom.coe_comp]
  rw [cut_subst_shift (by rwa [← map_pow, Ideal.Quotient.eq_zero_iff_dvd]) l]

variable {τ : Scale} {α β : τ → Type} {Q Q' : Width τ}

theorem Digits.sum {n : τ → ℕ} {x : ∀ i, α i × β i → Fin (n i) → Fld} (h : Short n) (k : Digits x) : Digits fun i u v => ∑ j, x i (u, v) j :=
  (Adic.Admissible.mul k (one (β := fun _ => Unit)) (small_fin h).poly).of_entries (.of_forall fun i u v => .inr ⟨(u, v), (), by simp [Matrix.mul_apply]⟩)

theorem Digits.coeff_pow (g : Fld[X]) {n : τ → ℕ} {e w : ∀ i, α i → β i → ℕ} (h : Short n) (l : ∀ i u v, e i u v ≤ n i) :
    Digits fun i u v => (g ^ e i u v).coeff (w i u v) := by
  let P (g : Fld[X]) := ∀ {α β : τ → Type} (e w : ∀ i, α i → β i → ℕ), (∀ i u v, e i u v ≤ n i) → Digits fun i u v => (g ^ e i u v).coeff (w i u v)
  suffices ∀ f, P f → P (g + f) by
    refine add_zero g ▸ this 0 (fun e w l => ?_) e w l
    simpa only [← C_0 (R := Fld), ← C_pow, coeff_C] using (pow 0 h l).ite
  refine g.induction_on' (fun a b x y f k => add_assoc a b f ▸ x _ (y f k)) fun m a f k α β e w l => ?_
  have s : Short fun i => n i + 1 := h.add ⟨1, .of_forall fun i => by simpa using! τ.N_pos i⟩
  have c := int (x := fun i (p : α i × β i) (j : Fin (n i + 1)) => (e i p.1 p.2).choose j) two_pos h <|
    .of_forall fun i p j => mod_cast (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right two_pos (l ..))
  convert sum s (((c.mul (pow a h fun _ _ j => Fin.is_le j)).mul (k (fun i p j => e i p.1 p.2 - j.1) (fun i p j => w i p.1 p.2 - m * j.1)
    fun _ _ _ => (Nat.sub_le ..).trans (l ..))).ite (p := fun i p j => m * j.1 ≤ w i p.1 p.2)) using 4 with i u v
  rw [add_pow, sum_subset (range_mono (Nat.succ_le_succ (l i u v))) fun j _ h => by simp [Nat.choose_eq_zero_of_lt (by simpa using h : e i u v < j)],
    finsetSum_coeff, sum_range]
  refine sum_congr rfl fun j _ => ?_
  simp only [coeff_mul_natCast, monomial_pow, mul_assoc (C _), ← C_mul_X_pow_eq_monomial (n := m * j.1), coeff_C_mul, coeff_X_pow_mul']
  split <;> push_cast <;> ring

theorem admissible_shift (s : Short Q) (s' : Short Q') (a : Fld) (g : Fld[X]) {c : τ → ℕ} (l : ∀ i, c i ≤ Q' i) :
    Adic.Admissible fun i => shiftMatrix (Q i) (Q' i) ((X - C a) ^ c i) g := by
  have mid : Adic.Admissible fun i => blow (fun g => ofCols (Q' i) (Q' i) (taylor a g * X ^ ·)) (subst (Q i) g) :=
    Adic.Admissible.congr (Digits.ite (p := fun i (u v : Fin (Q i) × Fin (Q' i)) => v.2 ≤ u.2) (.mul ((Digits.subst 1 s).submatrix (fun _ => Prod.fst) fun _ => Prod.fst)
      (.coeff_pow (taylor a g) (e := fun _ u v => v.1 - u.1.1) (w := fun _ u v => u.2 - v.2.1) s (by omega))))
      (.of_forall fun _ => by ext; simp [ofCols, subst, coeff_mul_X_pow', taylor_apply])
  refine ((Adic.Admissible.one.kronecker ((Digits.subst (-a) s').mul (Digits.cut (c := c)) Small.poly)).mul mid Small.poly |>.mul
    (Adic.Admissible.one.kronecker (Digits.subst a s')) Small.poly).congr (.of_forall fun i => ?_)
  rw [mul_blow_mul, shiftMatrix_eq]; congr 1; funext g
  rw [mul_assoc (subst _ _), mul_assoc, ← subst_mulMod a (l i), ← mul_assoc, subst_mul]; simp

end RankTwoForms.Integers.Frobenius
