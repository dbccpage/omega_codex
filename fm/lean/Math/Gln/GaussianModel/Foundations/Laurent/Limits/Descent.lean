import Gln.GaussianModel.Foundations.Laurent.Series.Substitution
import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.OperatorGaloisTheory

namespace GaussianFoundations.Laurent
open Set Function
open Galois (SubField)
variable {F L E : Type} [OpField F] [OpField L] [OpField E] {J : Sort*} {φ : F →ₒ L} {σ τ : J → L →ₒ E}

theorem Op.range_le_iff {M : Lin} {e x : Op M} (i : e * e = e) : x.range ≤ e.range ↔ e * x = x :=
  ⟨fun h => Op.ext fun a => (Op.mem_range_idem i).1 (h (x := fun _ => x a) (by simp)), fun h => h ▸ Op.range_mul_le⟩

theorem HasProducts.exists_proj {M : Lin} [Tensor M] [Complete M] {N : SubField M} (h : HasProducts N) {X : M.Sub Unit} (k : N X) :
    ∃ e : Op M, N e.graph ∧ e * e = e ∧ e.range = X := by
  have := h.lin
  obtain ⟨X, rfl⟩ := N.exists_incl k
  obtain ⟨e, i, r, -⟩ := Op.exists_proj (exists_isCompl X).choose_spec
  exact ⟨Op.mapHom N.incl.toHom e, by simp, by rw [← map_mul, i], by simp [r]⟩

theorem OpHom.SameConstants.exists_idem (c : φ.SameConstants) (f : ∀ x j, σ j (φ x) = τ j (φ x)) {x : L} (i : x * x = x)
    (h : ∀ j, σ j x * τ j x = τ j x ∧ τ j x * σ j x = σ j x) : ∃ e, (∀ j, σ j e = τ j e) ∧ x * e = e ∧ e * x = x := by
  have r (σ : L →ₒ E) : σ.toLin (toOp L x).range = (toOp E (σ x)).range := by simp [OpHom.toLin]
  have le {L : Type} [OpField L] {e x : L} (i : e * e = e) : (toOp L x).range ≤ (toOp L e).range ↔ e * x = x := by
    rw [Op.range_le_iff (by rw [← map_mul, i]), ← map_mul, (toOp L).injective.eq_iff]
  obtain ⟨e, n, j, k⟩ := ((OpHom.sameConstants_iff.1 c).hasProducts (N := ⨅ j, .equalizer (σ j).toLin (τ j).toLin)
    (φ.range_toLin_le (by simp [f]))).exists_proj (X := (toOp L x).range) (by simp [r, le_antisymm_iff, le, ← map_mul, i, h])
  obtain ⟨e, rfl⟩ := toOp_surjective e
  exact ⟨e, by simpa [(toOp E).injective.eq_iff] using n, (le i).1 k.le, (le ((toOp L).injective (by rwa [map_mul]))).1 k.ge⟩

namespace Ser

theorem exists_normal_idem {P : Ser L} {e : L} (i : P * P = P) (v : P ∈ Val 0) (h : coeff 0 P * e = e) (k : e * coeff 0 P = coeff 0 P) :
    ∃ Q ∈ Val 0, P * Q = Q ∧ Q * P = P ∧ Q * C e = Q ∧ C e * Q = C e := by
  have j : e * e = e := by nth_rw 2 [← h]; rw [← mul_assoc, k, h]
  have j' : C e * C e = C e := by rw [← map_mul, j]
  have w : coeff 0 (1 - P + C e * P) = 1 := by simp [coeff_C_mul (Val.series v), k]
  obtain ⟨V, u, l, -⟩ := Val.exists_inverse (X := 1 - P + C e * P) (by val) (w ▸ isUnit_one)
  have o : coeff 0 V = 1 := by have := congrArg (coeff 0) l; rw [coeff_zero_mul u (by val), w] at this; simpa
  have a : P * (P * V * C e) = P * V * C e := by simp [← mul_assoc, i]
  have b : P * V * C e * P = P := by linear_combination (norm := noncomm_ring) P * l * P + (P * V - P * V * C e + 1) * i
  have c : P * V * C e * C e = P * V * C e := by rw [mul_assoc, j']
  have q : P * V * C e ∈ Val 0 := by val
  have z : coeff 0 (P * V * C e) = e := by rw [coeff_mul_C (by is_series), coeff_zero_mul v u, o, mul_one, h]
  generalize P * V * C e = Q at *
  refine ⟨Q, q, a, b, c, (sub_eq_zero.1 (Val.idem_eq_zero (mem_val_one.2 ⟨by val, by simp [coeff_C_mul (Val.series q), z, j]⟩) ?_ one_pos)).symm⟩
  have : Q * Q = Q := by nth_rw 2 [← a]; rw [← mul_assoc, b, a]
  linear_combination (norm := noncomm_ring) j' * (1 - Q) - C e * c * (1 - Q) + C e * this

variable (c : φ.SameConstants) (f : ∀ x, x ∈ range φ ↔ ∀ j, σ j x = τ j x) {X : Ser L}
include c f

theorem exists_image_descends (h : ∀ j, map (σ j) X = map (τ j) X) : ∃ Q Y, map φ Q * X = X ∧ map φ Q = X * Y := by
  obtain ⟨Y, r, v⟩ := exists_image X
  have i : X * Y * (X * Y) = X * Y := by rw [← mul_assoc, r]
  have same {σ τ : L →ₒ E} (h : map σ X = map τ X) {Q} (k : Q * X = X) (Y) : map σ Q * map τ (X * Y) = map τ (X * Y) := by
    rw [map_mul, ← mul_assoc, ← h, ← map_mul, k]
  have low {σ τ : L →ₒ E} (h : map σ X = map τ X) : σ (coeff 0 (X * Y)) * τ (coeff 0 (X * Y)) = τ (coeff 0 (X * Y)) := by
    simpa only [coeff_zero_mul (Val.map v) (Val.map v), coeff_map _ (Val.series v)] using congrArg (coeff 0) (same h r Y)
  obtain ⟨e, n, a, b⟩ := c.exists_idem (fun x => (f _).1 ⟨x, rfl⟩) (coeff_idem i v) fun j => ⟨low (h j), low (h j).symm⟩
  obtain ⟨Q, q, a, b, k, l⟩ := exists_normal_idem i v a b
  replace b : Q * X = X := by rw [← r, ← mul_assoc, b]
  rw [mul_assoc] at a
  have this (j : J) : map (σ j) Q = map (τ j) Q := calc
    map (σ j) Q = map (σ j) Q * map (τ j) (C e * Q) := by rw [l, map_C, ← n, ← map_C, ← map_mul, k]
    _ = _ := by rw [map_mul, map_C, ← n, ← map_C, ← mul_assoc, ← map_mul, k]; exact a ▸ same (h j) (a.symm ▸ b) _
  obtain ⟨Q, rfl⟩ := exists_map_eq φ (Val.series q) fun n => (f _).2 fun j => by simpa [Val.series q] using congrArg (coeff n) (this j)
  exact ⟨Q, _, b, a.symm⟩

theorem mem_range_map : X ∈ range (map φ) ↔ ∀ j, map (σ j) X = map (τ j) X := by
  have fix (Z j) : map (σ j) (map φ Z) = map (τ j) (map φ Z) := by simp only [map_map]; congr 2; ext x; exact (f _).1 ⟨x, rfl⟩ j
  refine ⟨fun ⟨Z, e⟩ => e ▸ fix Z, fun h => (?_ : X ∈ (map φ).toRingHom.range)⟩
  have old (Z) : map φ Z ∈ (map φ).toRingHom.range := ⟨Z, rfl⟩
  have graph {X p} (h : ∀ j, map (σ j) X = map (τ j) X) (a : X * map φ p = X) (b : map φ p * X = map φ p) : X ∈ (map φ).toRingHom.range := by
    obtain ⟨Q, Y, k, l⟩ := exists_image_descends c f h
    obtain ⟨y, r⟩ := OpField.regular (p * Q)
    have u : X * map φ (p * Q) = map φ Q := by rw [map_mul, l, ← mul_assoc _ X, b, ← mul_assoc, a]
    have v : map φ (p * Q) * X = map φ p := by rw [map_mul, mul_assoc, k, b]
    exact ⟨Q * y * p, calc
      map φ (Q * y * p) = X * map φ (p * Q * y * (p * Q)) * X := by rw [map_mul, map_mul, ← u, ← v]; simp only [map_mul, mul_assoc]
      _ = X := by rw [r, u, k]⟩
  obtain ⟨e, m, s, -⟩ := exists_matrix_units (Ser F) Bool
  have m' (i j k l) : map φ (e i j) * map φ (e k l) = if j = k then map φ (e i l) else 0 := by rw [← map_mul, m]; split_ifs <;> simp
  have m'' (Z i j k l) := (mul_assoc Z ..).trans (congrArg (Z * ·) (m' i j k l))
  rw [show X = ∑ j, ∑ i, map φ (e i i) * X * map φ (e j j) by simp only [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, s, map_one, mul_one, one_mul]]
  refine sum_mem fun j _ => sum_mem fun i _ => ?_
  have := graph (X := map φ (e false i) * X * map φ (e j true) + map φ (e true true)) (p := e true true) (by simp only [map_add, map_mul, fix, h, implies_true])
    (by simp [add_mul, m', m'']) (by simp [mul_add, ← mul_assoc, m'])
  convert mul_mem (mul_mem (old (e i false)) (sub_mem this (old (e true true)))) (old (e true j)) using 1
  simp [← mul_assoc, m', m'']

end Ser
end GaussianFoundations.Laurent
