import Gln.Reciprocity.FontaineMazur.EllipticCurves.FiniteField.DegreeMultiplicative
import Gln.Reciprocity.FontaineMazur.EllipticCurves.FiniteField.DegreeQuadraticForm
import Gln.Reciprocity.FontaineMazur.EllipticCurves.FiniteField.FrobeniusDegree
import Gln.Reciprocity.FontaineMazur.Local.Periods.TateCurve.Basis

open WeierstrassCurve Matrix Polynomial Map
open scoped Classical

namespace FontaineMazurTheory.Elliptic

section

variable {κ : Type} [Field κ] [IsAlgClosed κ] {W : WeierstrassCurve κ} [W.IsElliptic] {π : W.toAffine.Point →+ W.toAffine.Point} {a q : ℤ}
  {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {b : ℕ → (Fin 2 → ℤ_[ℓ]) →+ W.toAffine.Point} {A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]}

def HasNormForm (π : W.toAffine.Point →+ W.toAffine.Point) (a q : ℤ) : Prop :=
  ∀ u v : ℤ, HasDegree (u • AddMonoidHom.id _ + v • π) (u ^ 2 + a * u * v + q * v ^ 2)

omit [IsAlgClosed κ] [W.IsElliptic] in
theorem HasNormForm.sq_le (h : HasNormForm π a q) : a ^ 2 ≤ 4 * q := by linarith [(h a (-2)).degree_nonneg]

theorem HasNormForm.equation (h : HasNormForm π a q) (m : ℤ) (P : W.toAffine.Point) : (m * (a - m)) • (a • π P - π (π P) - q • P) = 0 := by
  have all := ((h 0 1).comp (h a (-1))).combination (h (m * (a - m)) 0) (f := (q - m * (a - m)) ^ 2) (by
    convert (h (-m) 1).comp (h (a - m) (-1)) using 1
    · ext Q
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
        _root_.map_add, map_zsmul]
      module
    · ring) (m * (a - m)) (-q)
  have vanishes {ψ : W.toAffine.Point →+ W.toAffine.Point} {d} (k : HasDegree ψ d) (zero : d = 0) := (zero ▸ k).apply_eq_zero P
  refine Eq.trans ?_ (vanishes all (by ring))
  simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, _root_.map_add, map_zsmul]
  module

theorem HasNormForm.two_mul_scalar (h : HasNormForm π a q) (hb : Inputs.IsTateBasis b) {c : ℤ_[ℓ]} (scalar : ∀ n v, π (b n v) = b n (c • v)) :
    2 * c = a := by
  obtain ⟨n, large⟩ := pow_unbounded_of_one_lt (2 * |a| + 4 * q) (Nat.one_lt_cast.2 hℓ.out.one_lt)
  obtain ⟨z, near, small⟩ : ∃ z : ℤ, z = c.toZModPow n ∧ 2 * |z| ≤ (ℓ ^ n : ℕ) :=
    ⟨_, ZMod.coe_valMinAbs _, by have := ZMod.natAbs_valMinAbs_le (c.toZModPow n); rw [Int.abs_eq_natAbs]; omega⟩
  have kills (n v) : (z • AddMonoidHom.id _ + (-1 : ℤ) • π : W.toAffine.Point →+ _) (b n v) = 0 ↔ b n (z • v) = b n (c • v) := by
    rw [map_zsmul, ← scalar]
    simp [add_neg_eq_zero]
  have zero : z ^ 2 + a * z * -1 + q * (-1) ^ 2 = 0 := by
    by_contra ne
    have count := (h z (-1)).card_le ne (S := Finset.univ.image fun v : Fin 2 → ZMod (ℓ ^ n) => b n fun i => ((v i).val : ℕ))
      (Finset.forall_mem_image.2 fun v _ => (kills ..).2 (hb.eq_iff.2 fun i => by simp [near]))
    rw [Finset.card_image_of_injective _ fun v w eq => _root_.funext fun i => by
      simpa only [map_natCast, ZMod.natCast_zmod_val] using hb.eq_iff.1 eq i, Finset.card_univ, Fintype.card_pi_const, ZMod.card] at count
    push_cast at count small
    have one : (1 : ℤ) ≤ ℓ ^ n := one_le_pow₀ (mod_cast hℓ.out.one_le)
    have nonneg : 0 ≤ q := by linarith [h.sq_le, sq_nonneg a]
    have cross := abs_mul a z ▸ neg_le_abs (a * z)
    linarith [mul_lt_mul_of_pos_left large (one_pos.trans_le one), mul_le_mul_of_nonneg_left one nonneg,
      mul_le_mul_of_nonneg_left small (abs_nonneg a), pow_le_pow_left₀ (by positivity) small 2, sq_abs z]
  obtain rfl : z = c := PadicInt.ext_of_toZModPow.1 fun n => by
    simpa using hb.eq_iff.1 ((kills n 1).1 ((zero ▸ h z (-1)).apply_eq_zero _)) 0
  exact mod_cast sub_eq_zero.1 ((sq_nonpos_iff (2 * z - a)).1 (by linarith [h.sq_le]))

theorem HasNormForm.trace_det (h : HasNormForm π a q) (hb : Inputs.IsTateBasis b) (hA : ∀ n v, π (b n v) = b n (A *ᵥ v)) :
    A.trace = a ∧ A.det = q := by
  obtain ⟨m, ne⟩ : ∃ m : ℤ, m * (a - m) ≠ 0 := ⟨a.natAbs + 1, mul_ne_zero (by omega) (by omega)⟩
  have equation : (m * (a - m)) • (a • A - A * A - q • 1) = 0 := hb.matrix_ext fun n v => by
    simpa only [smul_mulVec, sub_mulVec, ← mulVec_mulVec, one_mulVec, zero_mulVec, map_zsmul, _root_.map_sub, _root_.map_zero, hA]
      using h.equation m (b n v)
  have entry (i j) : a * A i j - (A i 0 * A 0 j + A i 1 * A 1 j) - q * (1 : Matrix _ _ ℤ_[ℓ]) i j = 0 := by
    have eq := congrFun₂ equation i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at eq
    simpa only [zsmul_eq_mul] using (smul_eq_zero.1 eq).resolve_left ne
  simp only [Fin.forall_fin_two, one_apply_eq, one_apply_ne zero_ne_one, one_apply_ne one_ne_zero] at entry
  rw [trace_fin_two, det_fin_two]
  suffices trace : A 0 0 + A 1 1 = a from ⟨trace, by linear_combination entry.1.1 + A 0 0 * trace⟩
  by_contra other
  have upper : A 0 1 = 0 := mul_left_cancel₀ (sub_ne_zero.2 other) (by linear_combination -entry.1.2)
  have lower : A 1 0 = 0 := mul_left_cancel₀ (sub_ne_zero.2 other) (by linear_combination -entry.2.1)
  have same : A 1 1 = A 0 0 := mul_left_cancel₀ (sub_ne_zero.2 other) (by linear_combination entry.1.1 - entry.2.2)
  rw [same, ← two_mul] at other
  refine other (h.two_mul_scalar hb fun n v => (hA n v).trans (congrArg _ ?_))
  simp [funext_iff, mulVec, dotProduct, upper, lower, same]

end

variable {k κ : Type} [Field k] [Finite k] [Field κ] [IsAlgClosed κ] [Algebra k κ] (W : WeierstrassCurve k) [W.IsElliptic] {φ : κ →ₐ[k] κ}

theorem hasNormForm_frobenius (hφ : ∀ x, φ x = x ^ Nat.card k) :
    HasNormForm (ptMap W φ) (Nat.card k + 1 - Nat.card W.toAffine.Point) (Nat.card k) := fun u v => by
  convert hasDegree_id.combination (hasDegree_frobenius W hφ) (hasDegree_id_sub_frobenius W hφ) u v using 1
  ring

theorem hasse : (Nat.card k + 1 - Nat.card W.toAffine.Point : ℤ) ^ 2 ≤ 4 * Nat.card k :=
  have := Fintype.ofFinite k
  (hasNormForm_frobenius W (φ := FiniteField.frobeniusAlgHom k (AlgebraicClosure k)) (by simp)).sq_le

theorem trace_det_frobenius (hφ : ∀ x, φ x = x ^ Nat.card k) {ℓ : ℕ} [Fact ℓ.Prime] {b : ℕ → (Fin 2 → ℤ_[ℓ]) →+ Pt W κ} (hb : Inputs.IsTateBasis b)
    {A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]} (hA : ∀ n v, ptMap W φ (b n v) = b n (A *ᵥ v)) :
    A.trace = Nat.card k + 1 - Nat.card W.toAffine.Point ∧ A.det = Nat.card k := by
  simpa using (hasNormForm_frobenius W hφ).trace_det hb hA

end FontaineMazurTheory.Elliptic
