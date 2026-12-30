import Gln.GaussianModel.SteinbergForms.Deformation.Shells.SuccessiveMinima
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.SimpleAlgebra
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.InertSubfield

noncomputable section

namespace SteinbergForms.Deform.Shell

open SteinbergRankThree.Half IsUltrametricDist Matrix SteinbergForms.Lam IsLocalRing
open scoped NNReal Matrix.Norms.Elementwise

variable [Datum] {τ : M →+* Cl}

def chr (τ : M →+* Cl) (k : Fin n) : M →+* Cl := τ.comp (frob ^ k.1 : M ≃ₐ[F] M)

theorem chr_apply (τ k x) : chr τ k x = τ ((frob ^ k.1) x) := rfl

@[simp] theorem chr_algebraMap (τ k a) : chr τ k (algebraMap F M a) = τ (algebraMap F M a) := by rw [chr_apply, AlgEquiv.commutes]

theorem chr_chr (τ j k) : chr (chr τ j) k = chr τ (j + k) := by
  ext; simp only [chr_apply, Fin.val_add, ← pow_eq_pow_mod _ frob_pow_n, pow_add, AlgEquiv.mul_apply]

theorem integral_le (τ : M →+* Cl) {x} (h : IsIntegral ℤ x) : ‖τ x‖₊ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation (K := Cl))).mem_of_integral (h.map τ.toIntAlgHom).tower_top

theorem pow_sub_lt {x y : Cl} (l : ‖y‖₊ ≤ 1) (h : ‖x - y‖₊ < 1) (k : ℕ) : ‖x ^ k - y ^ k‖₊ < 1 := by
  rw [← geom_sum₂_mul, nnnorm_mul]; refine mul_lt_of_le_one_of_lt (nnnorm_sum_le_of_forall_le fun i _ => ?_) h
  simp only [nnnorm_mul, nnnorm_pow]; exact mul_le_one' (pow_le_one' ((le_congr h.le).2 l) _) (pow_le_one' l _)

theorem frob_near (τ : M →+* Cl) {x} (h : IsIntegral ℤ x) (k : ℕ) : ‖τ ((frob ^ k) x) - τ x ^ ℓ ^ k‖₊ < 1 := by
  induction k with
  | zero => simp
  | succ k e =>
    rw [pow_succ', AlgEquiv.mul_apply, pow_succ, pow_mul, ← sub_add_sub_cancel _ (τ ((frob ^ k) x) ^ ℓ)]
    refine add_lt ?_ (pow_sub_lt (by simpa using pow_le_one' (integral_le τ h) _) e _)
    have := integral_le τ (frob_spec _ (h.map (frob ^ k)))
    rw [map_div₀, map_natCast, map_sub, map_pow, nnnorm_div, nnnorm_ell, ← lev_one, div_le_one lev_pos] at this
    exact this.trans_lt (lev_lt_one.2 one_pos)

theorem sum_pow_near {α : Type} [Fintype α] {a : α → ℚ_[ℓ]} {x : α → Cl} (p : ∀ j, ‖a j‖₊ ≤ 1) (q : ∀ j, ‖x j‖₊ ≤ 1) (k : ℕ) :
    ‖∑ j, x j ^ ℓ ^ k * algebraMap _ _ (a j) - (∑ j, x j * algebraMap _ _ (a j)) ^ ℓ ^ k‖₊ < 1 := by
  obtain ⟨x, rfl⟩ := exists_valuationIntegers_lift q
  obtain ⟨b, e⟩ := exists_valuationIntegers_lift (f := fun j => algebraMap _ Cl (a j)) fun j => (nnnorm_algebraMap' ..).trans_le (p j)
  replace e := congrFun e
  have f (j) : residue _ (b j) ^ ℓ ^ k = residue _ (b j) := by
    obtain ⟨t, -, h⟩ := PadicInt.exists_mem_range (⟨a j, p j⟩ : ℤ_[ℓ])
    have : residue _ (b j - t) = 0 := residue_eq_zero.2 <| by
      push_cast; rw [← e, ← map_natCast (algebraMap ℚ_[ℓ] Cl), ← map_sub, nnnorm_algebraMap']; exact PadicInt.mem_nonunits.1 h
    rw [map_sub, sub_eq_zero, map_natCast] at this; rw [this]; exact map_natCast (iterateFrobenius _ ℓ k) t
  simp only [e]
  simpa using (residue_eq_zero (x := ∑ j, x j ^ ℓ ^ k * b j - (∑ j, x j * b j) ^ ℓ ^ k)).1 (by simp [sum_pow_char_pow, mul_pow, f])

def Separated (τ : M →+* Cl) : Prop := ∀ j k, (∀ x, IsIntegral ℤ x → ‖chr τ j x - chr τ k x‖₊ < 1) → j = k

theorem exists_unit_smul {v : Fin n → Cl} (h : v ≠ 0) : ∃ c : Cl, c ≠ 0 ∧ ‖c • v‖₊ = 1 := by
  obtain ⟨j, -, e : ‖v‖₊ = _⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty (‖v ·‖₊)
  exact ⟨(v j)⁻¹, nnnorm_ne_zero_iff.1 (by simpa [← e]), by simp [nnnorm_smul, ← e, h]⟩

theorem nnnorm_vecMul_le {A : Mat Cl} (h : ∀ j k, ‖A j k‖₊ ≤ 1) (v : Fin n → Cl) (k) : ‖(v ᵥ* A) k‖₊ ≤ ‖v‖₊ :=
  nnnorm_sum_le_of_forall_le (s := .univ) (f := fun j => v j * A j k) fun j _ => (nnnorm_mul ..).trans_le (mul_le_of_le_of_le_one (nnnorm_le_pi_nnnorm v j) (h j k))

theorem Separated.orthonormal (s : Separated τ) {v : Mat Cl} (o : ∀ k, ‖v k‖₊ = 1)
    (h : ∀ x, IsIntegral ℤ x → ∃ A : Mat Cl, (∀ j k, ‖A j k‖₊ ≤ 1) ∧ ∀ j k, ‖(v * A) j k - chr τ j x * v j k‖₊ < 1) :
    ∃ V : GL (Fin n) Cl, V.1 = v ∧ ∀ j k, ‖V⁻¹.1 j k‖₊ ≤ 1 := by
  have key (c : Fin n → Cl) : ‖c‖₊ ≤ ‖c ᵥ* v‖₊ := by
    wlog u : ‖c‖₊ = 1 with H
    · obtain rfl | z := eq_or_ne c 0
      · simp
      obtain ⟨t, z, e⟩ := exists_unit_smul z
      simpa [smul_vecMul, nnnorm_smul, z] using H s o h _ e
    refine u ▸ not_lt.1 fun l => u.not_lt ((pi_nnnorm_lt_iff one_pos).2 fun k => ?_)
    have (T : Finset (Fin n)) (m : k ∉ T) : ∃ d : Fin n → Cl, (∀ j, ‖d j‖₊ ≤ 1) ∧ ‖d ᵥ* v‖₊ < 1 ∧ ‖d k‖₊ = ‖c k‖₊ ∧ ∀ j ∈ T, d j = 0 := by
      induction T using Finset.induction with
      | empty => exact ⟨c, pi_nnnorm_le_iff.1 u.le, l, rfl, by simp⟩
      | insert t T _ H =>
        rw [Finset.mem_insert, not_or] at m
        obtain ⟨d, a, b, e, z⟩ := H m.2
        obtain ⟨x, i, w⟩ := not_forall₂.1 (mt (s k t) m.1)
        obtain ⟨A, p, q⟩ := h x i
        have le (j) := sub_le (integral_le (chr τ j) i) (integral_le (chr τ t) i)
        refine ⟨fun j => d j * (chr τ j x - chr τ t x), fun j => (nnnorm_mul ..).trans_le (mul_le_one' (a j) (le j)), (pi_nnnorm_lt_iff one_pos).2 fun r => ?_,
          by rw [nnnorm_mul, (le k).eq_of_not_lt w, mul_one, e], by simp +contextual [z]⟩
        have : ((fun j => d j * (chr τ j x - chr τ t x)) ᵥ* v) r =
            (d ᵥ* v ᵥ* A) r - chr τ t x * (d ᵥ* v) r - ∑ j, d j * ((v * A) j r - chr τ j x * v j r) := by
          rw [vecMul_vecMul]; simp only [vecMul, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]; congr! 1; ring
        rw [this]
        exact sub_lt (sub_lt ((nnnorm_vecMul_le p ..).trans_lt b) ((nnnorm_mul ..).trans_lt (mul_lt_of_le_one_of_lt (integral_le _ i)
          ((nnnorm_le_pi_nnnorm ..).trans_lt b)))) (sum_lt one_pos fun j _ => (nnnorm_mul ..).trans_lt (mul_lt_of_le_one_of_lt (a j) (q j r)))
    obtain ⟨d, -, b, e, z⟩ := this {k}ᶜ (by simp)
    rwa [vecMul_eq_sum, Finset.sum_eq_single_of_mem k (Finset.mem_univ _) fun j _ n => by simp [z j, n], nnnorm_smul, o, mul_one, e] at b
  obtain ⟨V, rfl⟩ := (vecMul_injective_iff_isUnit (A := v)).1 fun a b e => by simpa [sub_vecMul, e, sub_eq_zero] using key (a - b)
  refine ⟨V, rfl, fun j => pi_nnnorm_le_iff.1 ((key _).trans (pi_nnnorm_le_iff.2 fun k => ?_))⟩
  rw [← mul_apply_eq_vecMul, Units.inv_mul, Matrix.one_apply]; split_ifs <;> simp

theorem Separated.exists_point (s : Separated τ) {v : Fin n → Cl} (z : v ≠ 0) {k}
    (h : ∀ x, IsIntegral ℤ x → ∃ A : Mat ℚ_[ℓ], (∀ j k, ‖A j k‖₊ ≤ 1) ∧ v ᵥ* A.map (algebraMap _ Cl) = chr τ k x • v) :
    ∃ y ∈ region (Hs m) 0, v = v (.last m) • y.vec := by
  wlog u : ‖v‖₊ = 1 with H
  · obtain ⟨t, w, e⟩ := exists_unit_smul z
    obtain ⟨y, r, e⟩ := H s (smul_ne_zero w z) (k := k) (fun x i => (h x i).imp fun A a => ⟨a.1, by rw [smul_vecMul, a.2, smul_comm]⟩) e
    exact ⟨y, r, smul_right_injective _ w (e.trans (mul_smul ..))⟩
  have l := pi_nnnorm_le_iff.1 u.le
  have s' : Separated (chr τ k) := fun i j => by simpa only [chr_chr, add_right_inj] using s (k + i) (k + j)
  obtain ⟨W, e, w⟩ := s'.orthonormal (v := .of fun t j => v j ^ ℓ ^ t.1)
    (fun t => by simpa only [eq_iff_le_not_lt, pi_nnnorm_le_iff, pi_nnnorm_lt_iff one_pos, of_apply, nnnorm_pow,
      pow_le_one_iff_of_nonneg (M₀ := ℝ≥0) zero_le (NeZero.ne (ℓ ^ t.1)), pow_lt_one_iff_of_nonneg (M₀ := ℝ≥0) zero_le (NeZero.ne (ℓ ^ t.1))] using u) fun x i => by
      obtain ⟨A, a, e⟩ := h x i
      refine ⟨A.map (algebraMap _ Cl), fun j k => (nnnorm_algebraMap' ..).trans_le (a j k), fun t j => ?_⟩
      rw [← sub_add_sub_cancel _ ((v ᵥ* A.map (algebraMap _ Cl)) j ^ ℓ ^ t.1)]; refine add_lt (sum_pow_near (a · j) l t) ?_
      rw [e, Pi.smul_apply, smul_eq_mul, mul_pow, of_apply, ← sub_mul, nnnorm_mul, ← neg_sub, nnnorm_neg, nnnorm_pow]
      exact mul_lt_of_lt_of_le_one (frob_near _ i t) (pow_le_one' (l j) _)
  have N (a : Fin n → ℚ_[ℓ]) : ‖∑ j, a j • v j‖₊ = ‖a‖₊ := by
    obtain rfl | z := eq_or_ne a 0
    · simp
    obtain ⟨c, z, o⟩ := exists_norm_smul z
    suffices ‖∑ j, (c • a) j • v j‖₊ = ‖c • a‖₊ by simpa [mul_smul, ← Finset.smul_sum, nnnorm_smul, z] using this
    replace o : ‖c • a‖₊ = 1 := NNReal.eq o
    generalize c • a = a at o
    have p := pi_nnnorm_le_iff.1 o.le
    refine o ▸ (nnnorm_sum_le_of_forall_le fun j _ => (nnnorm_smul ..).trans_le (mul_le_one' (p j) (l j))).eq_of_not_lt fun q => ?_
    have b : ‖W.1 *ᵥ (algebraMap _ Cl ∘ a)‖₊ < 1 := e ▸ (pi_nnnorm_lt_iff one_pos).2 fun t => (lt_congr (sum_pow_near p l t)).2 <| by
      simpa only [nnnorm_pow, Algebra.smul_def, mul_comm] using pow_lt_one₀ zero_le q (NeZero.ne (ℓ ^ t.1))
    refine o.not_lt ((pi_nnnorm_lt_iff one_pos).2 fun j => ?_)
    simpa only [vecMul_transpose, mulVec_mulVec, Units.inv_mul, one_mulVec, Function.comp, nnnorm_algebraMap'] using
      (nnnorm_vecMul_le (A := W⁻¹.1ᵀ) (fun _ _ => w _ _) _ j).trans_lt b
  have o : ‖v (.last m)‖₊ = 1 := by simpa [Pi.single_apply, Pi.nnnorm_single] using N (Pi.single (.last m) 1)
  refine ⟨.of v (Fintype.linearIndependent_iff.2 fun a e => congrFun (by simpa [e] using (N a).symm : a = 0)), mem_region_zero.2 fun a => ?_,
    (smul_inv_smul₀ (nnnorm_ne_zero_iff.1 (ne_zero_of_eq_one o)) v).symm⟩
  simp only [Hs.form_apply, Hs.of, Pi.smul_apply, smul_comm (a _), ← Finset.smul_sum, nnnorm_smul, nnnorm_inv, o, N, inv_one, one_mul]

def baseChangeMatrixHom (i : Fin 2) : D' →+* Mat Cl := (algebraMap ℚ_[ℓ] Cl).mapMatrix.comp (matL i)

theorem baseChangeMatrixHom_apply (i δ j k) : baseChangeMatrixHom i δ j k = algebraMap _ _ (matL i δ j k) := rfl

structure IsEigen (i : Fin 2) (τ : M →+* Cl) (V : GL (Fin n) Cl) : Prop where
  mul (x) : baseChangeMatrixHom i (ofM x) * V.1 = V.1 * diagonal (chr τ · x)
  col (k) : ∃ y ∈ region (Hs m) 0, ∀ j, V.1 j k = y.vec j
  row (k) : ∃ y ∈ region (Hs m) 0, ∃ c : Cl, ‖c‖₊ = 1 ∧ V⁻¹.1 k = c • y.vec

theorem Separated.exists_eigen (s : Separated τ) {i} (h : ∀ a, τ (algebraMap F M a) = algebraMap _ _ (embL i a)) : ∃ V, IsEigen i τ V := by
  have (k : Fin n) : ∃ y ∈ region (Hs m) 0, ∀ x, y.vec ᵥ* (baseChangeMatrixHom i (ofM x))ᵀ = chr τ k x • y.vec := by
    obtain ⟨f, e⟩ : ∃ f : Mat Cl ≃ₐ[Cl] Mat Cl, ∀ δ : D', f (τ.mapMatrix (matM δ)) = baseChangeMatrixHom i δ := by
      let _ := (τ.comp (algebraMap F M)).toAlgebra
      have o (a) : algebraMap F Cl a = τ (algebraMap F M a) := rfl
      let p : D' →ₐ[F] Mat Cl := ⟨τ.mapMatrix.comp matM.toRingHom, fun a => by simp [algebraMap_eq_diagonal, o]⟩
      let q : D' →ₐ[F] Mat Cl := ⟨baseChangeMatrixHom i, fun a => by simp [baseChangeMatrixHom, algebraMap_eq_diagonal, o, h]⟩
      exact ⟨(Alg.equivOf p).symm.trans (Alg.equivOf q), fun δ =>
        (congrArg (Alg.equivOf q) ((Alg.equivOf p).symm_apply_eq.2 (Alg.equivOf_of p δ).symm)).trans (Alg.equivOf_of q δ)⟩
    obtain ⟨j, z⟩ : ∃ j, (f (single k k 1))ᵀ j ≠ 0 := Function.ne_iff.1 fun e => by
      simpa using congr($((map_eq_zero_iff f f.injective).1 (transpose_eq_zero.1 e)) k k)
    have E (x) : (f (single k k 1))ᵀ j ᵥ* (baseChangeMatrixHom i (ofM x))ᵀ = chr τ k x • (f (single k k 1))ᵀ j := by
      have : τ.mapMatrix (matM (ofM x : D')) * single k k 1 = chr τ k x • single k k 1 := by
        ext a b; simp only [matM_ofM, RingHom.mapMatrix_apply, diagonal_map τ.map_zero, diagonal_mul, Matrix.smul_apply]
        by_cases e : k = a <;> simp [e, chr_apply]
      rw [← mul_apply_eq_vecMul, ← transpose_mul, ← e, ← map_mul, this, map_smul]; rfl
    generalize (f (single k k 1))ᵀ j = v at z E
    obtain ⟨y, r, e⟩ := s.exists_point z fun x a => ⟨(matL i (ofM x))ᵀ, fun _ _ => norm_matL_ofM i a _ _, E x⟩
    refine ⟨y, r, fun x => smul_right_injective _ (left_ne_zero_of_smul (e ▸ z : v (.last m) • y.vec ≠ 0)) ?_⟩
    dsimp only; rw [← smul_vecMul, smul_comm, ← e, E]
  choose y r e using this
  have o (k) : ‖(y k).vec‖₊ = 1 := by simp [Pi.nnnorm_def, Hs.nnnorm_vec_eq_one (r k), Finset.sup_const]
  obtain ⟨W, w, l⟩ := s.orthonormal (v := .of fun k => (y k).vec) o fun x a =>
    ⟨(baseChangeMatrixHom i (ofM x))ᵀ, fun j k => (nnnorm_algebraMap' Cl (matL i (ofM x) k j)).trans_le (norm_matL_ofM i a k j), fun j k =>
      (nnnorm_eq_zero.2 (sub_eq_zero.2 (congrFun (e j x) k))).trans_lt one_pos⟩
  let V : GL (Fin n) Cl := ⟨W.1ᵀ, W⁻¹.1ᵀ, by rw [← transpose_mul, W.inv_mul, transpose_one], by rw [← transpose_mul, W.mul_inv, transpose_one]⟩
  have col (j k) : V.1 j k = (y k).vec j := congr($w k j)
  have mul (x) : baseChangeMatrixHom i (ofM x) * V.1 = V.1 * diagonal (chr τ · x) := by
    ext j k; rw [mul_diagonal]; simpa [Matrix.mul_apply, col, vecMul, dotProduct, mul_comm] using congrFun (e k x) j
  refine ⟨V, mul, fun k => ⟨_, r k, (col · k)⟩, fun k => ?_⟩
  have u : ‖V⁻¹.1 k‖₊ = 1 := ((pi_nnnorm_le_iff (x := V⁻¹.1 k)).2 fun j => l j k).antisymm <| by
    simpa only [← mul_apply_eq_vecMul, Units.inv_mul, one_apply_eq, nnnorm_one] using
      nnnorm_vecMul_le (A := V.1) (by simp [col, Hs.nnnorm_vec_eq_one (r _)]) (V⁻¹.1 k) k
  obtain ⟨z, r, e⟩ := s.exists_point (k := k) (nnnorm_ne_zero_iff.1 (ne_zero_of_eq_one u)) fun x a => ⟨matL i (ofM x), norm_matL_ofM i a,
    funext fun j => congr($(SemiconjBy.units_inv_symm_left (mul x).symm) k j).trans (diagonal_mul ..)⟩
  refine ⟨z, r, _, ?_, e⟩
  rw [e, nnnorm_smul] at u; simpa [Pi.nnnorm_def, Hs.nnnorm_vec_eq_one r, Finset.sup_const] using u

theorem Separated.exists_diagonal (s : Separated τ) {ρ σ : D' →+* Mat Cl} (p : ∀ x, ρ (ofM x) = diagonal (chr τ · x)) (q : ∀ x, σ (ofM x) = diagonal (chr τ · x)) :
    ∃ e : Fin n → Cl, (∀ c, e c ≠ 0) ∧ ∀ δ j k, e j * ρ δ j k = σ δ j k * e k := by
  choose x hx using fun (δ : D') (j : Fin n) => Cyclic.exists_sum (Cyclic.gen ^ j.1 * δ)
  have key {ρ : D' →+* Mat Cl} (p : ∀ x, ρ (ofM x) = diagonal (chr τ · x)) : ∃ e : Fin n → Cl, (∀ c, e c ≠ 0) ∧ ∀ δ j k, e j * ρ δ j k = chr τ 0 (x δ j k) * e k := by
    have z (j k : Fin n) (n : k ≠ j) : ρ (Cyclic.gen ^ j.1) 0 k = 0 := by_contra fun z => n <| s _ _ fun x _ => by
      have := congr(ρ $(Cyclic.gen_pow_mul (B := D') j x) 0 k)
      rw [map_mul, map_mul, p, p, mul_diagonal, diagonal_mul, mul_comm, mul_left_inj' z] at this
      rw [this]; simp [chr_apply]
    have r (j : Fin n) (δ k) : ρ (Cyclic.gen ^ j.1 * δ) 0 k = ρ (Cyclic.gen ^ j.1) 0 j * ρ δ j k := by
      rw [map_mul]; exact Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun k _ n => mul_eq_zero_of_left (z j k n) _
    refine ⟨fun j => ρ (Cyclic.gen ^ j.1) 0 j, fun j => left_ne_zero_of_mul_eq_one ((r j (Cyclic.gen ^ j.1)⁻¹ 0).symm.trans ?_), fun δ j k => ?_⟩
    · rw [mul_inv_cancel₀ (pow_ne_zero _ Cyclic.gen_ne_zero), map_one, one_apply_eq]
    rw [← r, ← hx]; simp only [map_sum, Matrix.sum_apply, map_mul, p, diagonal_mul]
    exact Finset.sum_eq_single_of_mem k (Finset.mem_univ _) fun j _ n => mul_eq_zero_of_right _ (z j k n.symm)
  obtain ⟨e, a, p⟩ := key p
  obtain ⟨f, b, q⟩ := key q
  refine ⟨e / f, fun c => div_ne_zero (a c) (b c), fun δ j k => ?_⟩
  have := b j; have := b k
  simp only [Pi.div_apply]; field_simp; linear_combination f k * p δ j k - e k * q δ j k

end SteinbergForms.Deform.Shell
