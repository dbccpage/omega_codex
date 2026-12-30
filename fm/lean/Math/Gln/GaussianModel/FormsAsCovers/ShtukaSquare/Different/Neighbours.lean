import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.LatticeNeighbours
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Analysis.Matrix.Normed
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section
namespace FormsAsCovers.Blur.Different
open Finset Matrix Function Hodge
open scoped Matrix.Norms.Elementwise

variable {q k : ℕ} [prime : Fact q.Prime]

theorem card_eigen (o : Fin k) (odd : 2 < q) {X : Matrix (Fin k) (Fin k) (ZMod q)} (h : ∀ t : ZMod q, X ≠ t • 1) :
    q * #{s : Fin k → ZMod q | X *ᵥ update s o 1 = (X *ᵥ update s o 1) o • update s o 1} ≤ 2 * q ^ k := by
  obtain ⟨s₀, i, ne⟩ : ∃ s i, (X *ᵥ update s o 1) i ≠ (X *ᵥ update s o 1) o * update s o 1 i := by
    by_contra! e
    have key (j) (n : j ≠ o) (t : ZMod q) (i) : X i o + X i j * t = (X o o + X o j * t) * ((if i = o then 1 else 0) + if i = j then t else 0) := by
      have : update (Pi.single j t) o 1 = (Pi.single o 1 + Pi.single j t : Fin k → ZMod q) := by ext i; by_cases i = o <;> simp [*, n.symm]
      simpa [this, mulVec_add, Pi.single_apply, mul_comm t] using e (Pi.single j t) i
    have two : (2 : ZMod q) ≠ 0 := mod_cast (ZMod.natCast_eq_zero_iff 2 q).not.2 (Nat.not_dvd_of_pos_of_lt two_pos odd)
    have col (j) (n : j ≠ o) : X j o = 0 := by simpa [n] using key j n 0 j
    have row (j) (n : j ≠ o) : X o j = 0 := mul_left_cancel₀ two (by have a := key j n 1 j; have b := key j n (-1) j; simp [n, col j n] at a b; linear_combination -a - b)
    refine h (X o o) (Matrix.ext fun i j => ?_)
    obtain rfl | n := eq_or_ne j o
    · by_cases i = j <;> simp [*]
    obtain rfl | m := eq_or_ne i o
    · simp [row j n, n.symm]
    · simpa [m, row j n, col i m, one_apply] using key j n 1 i
  let ℓ : Fin k → MvPolynomial (Fin k) (ZMod q) := update .X o 1
  let Y (i) := ∑ j, X i j • ℓ j
  have evℓ (s j) : (ℓ j).eval s = update s o 1 j := by by_cases j = o <;> simp [ℓ, *]
  have ev (s) : (Y i - Y o * ℓ i).eval s = (X *ᵥ update s o 1) i - (X *ᵥ update s o 1) o * update s o 1 i := by simp [Y, evℓ, mulVec, dotProduct]
  have dℓ (j) : (ℓ j).totalDegree ≤ 1 := by by_cases j = o <;> simp [ℓ, *]
  have dY (i) : (Y i).totalDegree ≤ 1 := MvPolynomial.totalDegree_finsetSum_le fun j _ => (MvPolynomial.totalDegree_smul_le ..).trans (dℓ j)
  have deg : (Y i - Y o * ℓ i).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub ..).trans (max_le ((dY i).trans one_le_two) ((MvPolynomial.totalDegree_mul ..).trans (add_le_add (dY o) (dℓ i))))
  have := MvPolynomial.schwartz_zippel_totalDegree (p := Y i - Y o * ℓ i) (fun z => ne (sub_eq_zero.1 (by rw [← ev, z, map_zero]))) univ
  have pos : (0 : ℚ≥0) < q := by positivity
  simp only [ev, Fintype.piFinset_univ, card_univ, ZMod.card, div_le_div_iff₀ (pow_pos pos k) pos] at this
  norm_cast at this
  refine le_trans ?_ (this.trans (Nat.mul_le_mul_right _ deg))
  rw [mul_comm]; gcongr 3 with s; exact fun e => sub_eq_zero.2 (congrFun e i)

abbrev Mat (q k : ℕ) [Fact q.Prime] := Matrix (Fin k) (Fin k) ℚ_[q]

instance : IsUltrametricDist (Mat q k) := inferInstanceAs (IsUltrametricDist (Fin k → Fin k → ℚ_[q]))

variable {X Y : Mat q k} {r : ℝ} {ℓ ξ : Fin k → ℚ_[q]}

theorem norm_mulVec (X : Mat q k) (y) : ‖X *ᵥ y‖ ≤ ‖X‖ * ‖y‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
  (norm_dot_le _ _).trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm (of.symm X) i) (norm_nonneg _))

theorem norm_mul_le (X Y : Mat q k) : ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ := (norm_le_iff (by positivity)).2 fun i j =>
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := univ) (C := ‖X‖ * ‖Y‖) (f := fun l => X i l * Y l j) (by positivity) fun l _ => by
    grw [norm_mul, X.norm_entry_le_entrywise_sup_norm, Y.norm_entry_le_entrywise_sup_norm]

theorem norm_one_le : ‖(1 : Mat q k)‖ ≤ 1 := (norm_le_iff zero_le_one).2 fun i j => by rw [one_apply]; split_ifs <;> simp

theorem norm_le_one (h : ‖X - 1‖ ≤ 1) : ‖X‖ ≤ 1 := by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h norm_one_le)

structure Leans (r : ℝ) (X : Mat q k) : Prop where
  pos : 0 < r
  le : ‖X‖ ≤ r
  far (t : ℚ_[q]) : r ≤ ‖X - t • 1‖

theorem Leans.norm (h : Leans r X) : ‖X‖ = r := h.le.antisymm (by simpa using h.far 0)

theorem toZMod_eq_zero {x : ℤ_[q]} : x.toZMod = 0 ↔ ‖x‖ < 1 := by rw [← RingHom.mem_ker, PadicInt.ker_toZMod]; exact PadicInt.mem_nonunits

theorem Leans.card_ray (h : Leans 1 X) (o : Fin k) (odd : 2 < q) : q * #{s : Fin k → Fin q | ‖X *ᵥ ray o s - (X *ᵥ ray o s) o • ray o s‖ < 1} ≤ 2 * q ^ k := by
  obtain ⟨Z, rfl⟩ : ∃ Z : Matrix (Fin k) (Fin k) ℤ_[q], Z.map PadicInt.Coe.ringHom = X := ⟨fun i j => ⟨X i j, X.norm_entry_le_entrywise_sup_norm.trans h.le⟩, rfl⟩
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn (fun s i => ((s i).1 : ZMod q)) (fun s m => ?_) fun s _ s' _ e => ?_))
    (card_eigen o odd (X := Z.map PadicInt.toZMod) fun t e => (h.far t.val).not_gt ((norm_lt_iff one_pos).2 fun i j => ?_))
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at m ⊢
    let v : Fin k → ℤ_[q] := update (fun i => (s i).1) o 1
    have map {A : Type} [CommRing A] (φ : ℤ_[q] →+* A) (i) : φ ((Z *ᵥ v) i - (Z *ᵥ v) o * v i) =
        let v := update (fun i => ((s i).1 : A)) o 1; (Z.map φ *ᵥ v - (Z.map φ *ᵥ v) o • v) i := by
      have : update (fun i => ((s i).1 : A)) o 1 = φ ∘ v := by ext i; by_cases i = o <;> simp [v, *]
      simp [this, RingHom.map_mulVec]
    exact sub_eq_zero.1 (funext fun i => (map _ i).symm.trans (toZMod_eq_zero.2 ((congrArg Norm.norm (map PadicInt.Coe.ringHom i)).trans_lt ((norm_le_pi_norm _ i).trans_lt m))))
  · ext i; simpa [Nat.mod_eq_of_lt] using congrArg ZMod.val (congrFun e i)
  · have := (toZMod_eq_zero (x := Z i j - if i = j then (t.val : ℤ_[q]) else 0)).1 (by
      rw [map_sub, sub_eq_zero]; refine (congrFun₂ e i j).trans ?_
      split_ifs with e
      · rw [map_natCast]; simp [e]
      · simp [e])
    by_cases e : i = j <;> simpa [e, show ∀ x : ℤ_[q], PadicInt.Coe.ringHom x = x from fun _ => rfl, PadicInt.norm_def,
      -PadicInt.padic_norm_e_of_padicInt, -ZMod.natCast_val] using this

theorem Leans.card (h : Leans r X) (o : Fin k) (odd : 2 < q) :
    q * #{p : (Fin k → Fin q) × (Fin k → Fin q) | ‖wall o p.1 p.2 ⬝ᵥ X *ᵥ ray o p.1‖ < r} ≤ 3 * (q ^ k) ^ 2 := by
  wlog one : r = 1 generalizing r X
  · obtain ⟨i, j, l⟩ : ∃ i j, r ≤ ‖X i j‖ := by simpa using (norm_lt_iff h.pos).not.1 h.norm.not_lt
    have e : ‖X i j‖ = r := (X.norm_entry_le_entrywise_sup_norm.trans h.le).antisymm l
    have ne : X i j ≠ 0 := norm_pos_iff.1 (e ▸ h.pos)
    simpa [smul_mulVec, e, inv_mul_lt_one₀ h.pos] using this (r := 1) (X := (X i j)⁻¹ • X) ⟨one_pos, by simp [norm_smul, e, h.norm, h.pos.ne'], fun t => by
      rw [← inv_smul_smul₀ ne (t • 1), ← smul_sub, norm_smul, norm_inv, e, one_le_inv_mul₀ h.pos, smul_smul]; exact h.far _⟩ rfl
  subst one
  have key (s) : q * #{r | ‖wall o s r ⬝ᵥ X *ᵥ ray o s‖ < 1} ≤ (if ‖X *ᵥ ray o s - (X *ᵥ ray o s) o • ray o s‖ < 1 then q * q ^ k else 0) + q ^ k := by
    split_ifs with b
    · grw [card_le_univ]; simp
    · simpa only [wall_dot, zero_add, Fintype.card_fin] using card_affine (a := 0) (.inr (not_lt.1 b))
  grw [card_pairs, mul_sum, sum_le_sum fun s _ => key s, sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, ← mul_assoc, mul_comm _ q, h.card_ray o odd]
  simp; exact le_of_eq (by ring)

theorem norm_det_sub_le (x : ‖X‖ ≤ 1) (y : ‖Y‖ ≤ 1) : ‖X.det - Y.det‖ ≤ ‖X - Y‖ := by
  simp only [det_apply', ← sum_sub_distrib, ← mul_sub]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun σ _ => ?_
  grw [norm_mul, Padic.norm_int_le_one, one_mul]
  induction (univ : Finset (Fin k)) using Finset.induction with
  | empty => simp
  | insert i s n l =>
    rw [prod_insert n, prod_insert n, ← sub_add_sub_cancel _ (X (σ i) i * ∏ i ∈ s, Y (σ i) i), ← mul_sub, ← sub_mul, ← Matrix.sub_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · grw [norm_mul, l, X.norm_entry_le_entrywise_sup_norm, x, one_mul]
    · grw [norm_mul, (X - Y).norm_entry_le_entrywise_sup_norm, norm_prod, prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => Y.norm_entry_le_entrywise_sup_norm.trans y, mul_one]

theorem leans_of_det (big : ¬q ∣ k) (det : X.det = 1) (pos : 0 < ‖X - 1‖) (lt : ‖X - 1‖ < 1) : Leans ‖X - 1‖ (X - 1) := by
  refine ⟨pos, le_rfl, fun t => not_lt.1 fun near => ?_⟩
  have : NeZero k := ⟨by rintro rfl; simp at big⟩
  have scalar (t : ℚ_[q]) : ‖t • (1 : Mat q k)‖ = ‖t‖ := by simp [norm_smul]
  have e : ‖t‖ = ‖X - 1‖ := by simpa [scalar] using (IsUltrametricDist.norm_eq_of_add_norm_lt_max (x := X - 1) (y := -(t • 1)) (lt_max_of_lt_left (by rwa [← sub_eq_add_neg]))).symm
  have := norm_det_sub_le (Y := (1 + t) • 1) (norm_le_one lt.le) (norm_le_one (by simp [add_smul, scalar, e, lt.le]))
  rw [det, det_smul, det_one, mul_one, Fintype.card_fin, add_smul, one_smul, ← sub_sub, norm_sub_rev, ← geom_sum_mul, add_sub_cancel_left, norm_mul, e] at this
  obtain ⟨u, rfl⟩ : ∃ u : ℤ_[q], u = t := ⟨⟨t, e.trans_le lt.le⟩, rfl⟩
  have := (toZMod_eq_zero (x := ∑ i ∈ range k, (1 + u) ^ i)).2 (by
    rw [PadicInt.norm_def]; push_cast [PadicInt.coe_sum]; exact (mul_lt_iff_lt_one_left pos).1 (this.trans_lt near))
  simp [toZMod_eq_zero.2 (e.trans_lt lt), ZMod.natCast_eq_zero_iff, big] at this

variable (z : ξ ⬝ᵥ ℓ = 0) (a : ‖ℓ‖ = 1) (b : ‖ξ‖ ≤ 1)
include a b

theorem norm_outer_le : ‖(q : ℚ_[q])⁻¹ • vecMulVec ℓ ξ‖ ≤ q := (norm_le_iff q_pos.le).2 fun i j => by
  simpa [vecMulVec_apply] using mul_le_of_le_one_right (q_pos (q := q)).le (mul_le_one₀ ((norm_le_pi_norm ℓ i).trans a.le) (norm_nonneg _) ((norm_le_pi_norm ξ j).trans b))

theorem norm_conj_le (X : Mat q k) : ‖(shear ℓ ξ z).1 * X * (shear ℓ ξ z)⁻¹.1‖ ≤ q ^ 2 * ‖X‖ := by
  have l := max_le (norm_one_le (q := q) (k := k) |>.trans (Nat.one_le_cast.2 prime.out.one_le)) (norm_outer_le a b)
  have x : ‖(shear ℓ ξ z).1‖ ≤ q := (IsUltrametricDist.norm_add_le_max _ _).trans l
  have y : ‖(shear ℓ ξ z)⁻¹.1‖ ≤ q := (ultra_sub _ _).trans l
  grw [norm_mul_le, norm_mul_le, x, y]; exact le_of_eq (by ring)

theorem Leans.conj (h : Leans r X) (sees : r ≤ ‖ξ ⬝ᵥ X *ᵥ ℓ‖) : Leans (q ^ 2 * r) ((shear ℓ ξ z).1 * X * (shear ℓ ξ z)⁻¹.1) := by
  have one : (1 : ℝ) < q := Nat.one_lt_cast.2 prime.out.one_lt
  have pos := h.pos
  refine ⟨by positivity, h.norm ▸ norm_conj_le z a b X, fun t => not_lt.1 fun small => ?_⟩
  have n := norm_outer_le a b
  change ‖(1 + _) * X * (1 - _) - _‖ < _ at small
  have act (y) : ((q : ℚ_[q])⁻¹ • vecMulVec ℓ ξ) *ᵥ y = ((q : ℚ_[q])⁻¹ * (ξ ⬝ᵥ y)) • ℓ := by simp [smul_mulVec, vecMulVec_mulVec, smul_smul]
  generalize (q : ℚ_[q])⁻¹ • vecMulVec ℓ ξ = N at n small act
  have low : ‖X + N * X - X * N‖ ≤ q * r := (ultra_sub _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (by nlinarith [h.le]) (by grw [norm_mul_le, n, h.le]))) (by grw [norm_mul_le, n, h.le, mul_comm]))
  have top : ‖N * X * N + t • 1‖ < q ^ 2 * r := by
    convert (ultra_sub _ _).trans_lt (max_lt (low.trans_lt (by gcongr; nlinarith)) small) using 2; noncomm_ring
  have x : ‖t‖ < q ^ 2 * r := top.trans_le' <| by
    have := norm_mulVec (N * X * N + t • 1) ℓ
    rw [add_mulVec, ← mulVec_mulVec, act, smul_mulVec] at this; simpa [z, norm_smul, a] using this
  have y := (ultra_sub _ (t • 1)).trans_lt (max_lt top (by grw [norm_smul, norm_one_le, mul_one]; exact x))
  have := (norm_mulVec (N * X * N) (X *ᵥ ℓ)).trans (mul_le_mul_of_nonneg_left (norm_mulVec X ℓ) (norm_nonneg _))
  rw [add_sub_cancel_right] at y
  rw [← mulVec_mulVec, act, mulVec_smul, ← mulVec_mulVec, act] at this
  simp only [norm_smul, norm_mul, norm_inv, Padic.norm_p, inv_inv, a, h.norm, mul_one] at this
  have : q * r * (q * r) ≤ _ := le_trans (by gcongr) this
  linarith [mul_lt_mul_of_pos_right y pos]

end FormsAsCovers.Blur.Different
