import Gln.GaussianModel.QuaternionForms.Length.Packing.Basic
import Gln.GaussianModel.QuaternionForms.ValuedField.Field

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Function
open Matrix hiding rank_mul_le_left rank_mul_le_right

variable {A B k : Type} [NRing A] [HasRank A] [Bezout A] [NRing B] [HasRank B] [Bezout B] [OpField k] {a b e f : A}

instance (priority := 90) OpField.bezout {K : Type} [OpField K] : Bezout K := ⟨K, K, _, _, .id K, .id K, injective_id, fun _ => rfl, fun x => by
  obtain ⟨y, h⟩ := OpField.regular x
  have i : x * y * (x * y) = x * y := by rw [← mul_assoc, h]
  exact ⟨_, _, _, i, i, i, img_eq_img.2 ⟨⟨y, rfl⟩, x, h.symm⟩⟩⟩

namespace Bezout
variable (A)

def Small : Type := (out (A := A)).choose

def Large : Type := (out (A := A)).choose_spec.choose

instance : OpField (Small A) := (out (A := A)).choose_spec.choose_spec.choose
instance : OpField (Large A) := (out (A := A)).choose_spec.choose_spec.choose_spec.choose

theorem exists_homs : ∃ (c : Small A →ᵣ A) (φ : A →ᵣ Large A), Injective φ ∧ (∀ a, ‖φ a‖ = rkOf a) ∧
    ∀ x, ∃ (e : Small A) (a b : A), e * e = e ∧ b * a = c e ∧ a * c e = a ∧ img (φ a) = img x :=
  (out (A := A)).choose_spec.choose_spec.choose_spec.choose_spec

variable {A}

def const : Small A →ᵣ A := (exists_homs A).choose
def incl : A →ᵣ Large A := (exists_homs A).choose_spec.choose

theorem incl_injective : Injective (incl (A := A)) := (exists_homs A).choose_spec.choose_spec.1
theorem rkOf_eq (a : A) : rkOf a = ‖incl a‖ := ((exists_homs A).choose_spec.choose_spec.2.1 a).symm

theorem exists_basis (x : Large A) : ∃ (e : Small A) (a b : A), e * e = e ∧ b * a = const e ∧ a * const e = a ∧ img (incl a) = img x :=
  (exists_homs A).choose_spec.choose_spec.2.2 x

end Bezout
open Bezout

@[simp] theorem rkOf_nonneg (a : A) : 0 ≤ rkOf a := by simp [rkOf_eq (A := A)]
@[simp] theorem rkOf_le_one (a : A) : rkOf a ≤ 1 := by simp [rkOf_eq (A := A), GaussianFoundations.Laurent.rank_le_one]
@[simp] theorem rkOf_zero : rkOf (0 : A) = 0 := by simp [rkOf_eq (A := A)]
@[simp] theorem rkOf_one : rkOf (1 : A) = 1 := by simp [rkOf_eq (A := A)]
@[simp] theorem rkOf_copy (g : 𝔖) (a : A) : rkOf (g • a) = rkOf a := by simp [rkOf_eq (A := A)]
@[simp] theorem rkOf_eq_zero : rkOf a = 0 ↔ a = 0 := by simp [rkOf_eq (A := A), map_eq_zero_iff _ incl_injective]
theorem rkOf_mul_le_left (a b : A) : rkOf (a * b) ≤ rkOf a := by simp [rkOf_eq (A := A), rank_mul_le_left]
theorem rkOf_mul_le_right (a b : A) : rkOf (a * b) ≤ rkOf b := by simp [rkOf_eq (A := A), rank_mul_le_right]
theorem rkOf_le_of_dvd : a ∣ b → rkOf b ≤ rkOf a := fun ⟨_, h⟩ => h ▸ rkOf_mul_le_left ..

theorem rkOf_one_sub (i : e * e = e) : rkOf (1 - e) = 1 - rkOf e := by
  simpa [rkOf_eq (A := A)] using rank_one_sub (IsIdempotentElem.map i incl)

theorem rkOf_mul (h : a ⫫ b) : rkOf (a * b) = rkOf a * rkOf b := by
  simpa [rkOf_eq (A := A)] using Apart.rank_mul (x := incl a) (y := incl b) (by apart)

namespace Bezout

theorem rkOf_quasi (h : a * b * a = a) : rkOf (a * b) = rkOf a ∧ rkOf (b * a) = rkOf a := by
  have h := congrArg incl h
  simp only [rkOf_eq (A := A), map_mul] at h ⊢
  exact ⟨rank_mul_quasi h, rank_quasi_mul h⟩

theorem rkOf_hom (c : k →+* A) (x : k) : rkOf (c x) = ‖x‖ := (rkOf_eq _).trans (rank_ringHom (incl.toRingHom.comp c) x)

theorem exists_image (x : Large A) : ∃ e : A, e * e = e ∧ rkOf e = ‖x‖ ∧ incl e * x = x ∧ x ∣ incl e := by
  obtain ⟨e, a, b, -, p, q, h⟩ := exists_basis x
  rw [← p, ← mul_assoc] at q
  obtain ⟨d, y, rfl⟩ := img_eq_img.1 h
  refine ⟨a * b, by rw [← mul_assoc, q], ?_, by rw [← mul_assoc, ← map_mul, q], by simpa using d.mul_right _⟩
  rw [(rkOf_quasi q).1, rkOf_eq]; exact (rkOf_le_of_dvd d).antisymm (rank_mul_le_left ..)

theorem exists_kernel (x : Large A) : ∃ e : A, e * e = e ∧ rkOf e = 1 - ‖x‖ ∧ x * incl e = 0 := by
  obtain ⟨y, h⟩ := OpField.regular x
  obtain ⟨e, i, r, -, z, d⟩ := exists_image (1 - y * x)
  refine ⟨e, i, ?_, by simp [d, ← mul_assoc, mul_sub, h]⟩
  rw [r, rank_one_sub (by rw [mul_assoc, ← mul_assoc x, h]), rank_quasi_mul h]

theorem exists_const (i : e * e = e) : ∃ (c : Small A) (a b : A), c * c = c ∧ a * b = e ∧ b * a = const c ∧ a * b * a = a := by
  obtain ⟨c, a, b, j, p, q, h⟩ := exists_basis (incl e)
  rw [← p, ← mul_assoc] at q
  obtain ⟨⟨x, s⟩, y, t⟩ := img_eq_img.1 h
  have s : e * a = a := incl_injective (by rw [map_mul, s, ← mul_assoc, ← map_mul, i])
  have t : a * b * e = e := incl_injective (by rw [map_mul, t, ← mul_assoc, ← map_mul, q])
  exact ⟨c, a, b * e, j, by rw [← mul_assoc, t], by rw [mul_assoc, s, p], by rw [← mul_assoc, t, s]⟩

theorem rkOf_const {c : k →+* A} {x : k} (p : b * a = c x) (q : a * b * a = a) : rkOf (a * b) = ‖x‖ := by
  rw [(rkOf_quasi q).1, ← (rkOf_quasi q).2, p, rkOf_hom]

theorem exists_equiv (i : e * e = e) (j : f * f = f) (r : rkOf e = rkOf f) : ∃ a b, a * b = e ∧ b * a = f := by
  obtain ⟨c, a, b, ic, rfl, p, q⟩ := exists_const i
  obtain ⟨d, a', b', id, rfl, p', q'⟩ := exists_const j
  rw [rkOf_const (c := const.toRingHom) p q, rkOf_const (c := const.toRingHom) p' q'] at r
  obtain ⟨x, y, xy, yx, -, xd, -, yc⟩ := exists_equivalent ic id r
  have h {a b a' b' : A} {c d x y} (p : b * a = const c) (q : a * b * a = a) (p' : b' * a' = const d) (xy : x * y = c) (xd : x * d = x) :
      a * const x * b' * (a' * const y * b) = a * b :=
    calc _ = a * const (x * d * y) * b := by simp only [map_mul, ← p', mul_assoc]
      _ = _ := by rw [xd, xy, ← p, ← mul_assoc, q]
  exact ⟨_, _, h p q p' xy xd, h p' q' p yx yc⟩

theorem conj_of_equiv {A : Type} [Ring A] {e f a b a' b' : A} (i : e * e = e) (j : f * f = f) (p : a * b = e) (q : b * a = f) (p' : a' * b' = 1 - e)
    (q' : b' * a' = 1 - f) : ∃ u, IsUnit u ∧ e * u = u * f := by
  have g {e f a b : A} (i : e * e = e) (p : a * b = e) (q : b * a = f) : a * f * (f * b) = e :=
    calc _ = e * e * e := by simp only [← p, ← q, mul_assoc]
      _ = _ := by rw [i, i]
  have s {e f a b : A} (p : a * b = e) (q : b * a = f) : a * f = e * a := by rw [← p, ← q, mul_assoc]
  have h {e f a b a' b' : A} (i : IsIdempotentElem e) (j : IsIdempotentElem f) (p : a * b = e) (q : b * a = f) (p' : a' * b' = 1 - e) (q' : b' * a' = 1 - f) :
      (a * f + a' * (1 - f)) * (b * e + b' * (1 - e)) = 1 := by
    rw [s q p, s q' p', add_mul, mul_add, mul_add, g i p q, g i.one_sub p' q', mul_assoc, ← mul_assoc f, j.mul_one_sub_self, mul_assoc,
      ← mul_assoc _ f, j.one_sub_mul_self]
    simp
  refine ⟨_, ⟨⟨_, _, h i j p q p' q', h j i q p q' p'⟩, rfl⟩, ?_⟩
  trans a * f
  · rw [Units.val_mk, s p q, s p' q', mul_add, ← mul_assoc, ← mul_assoc, i, IsIdempotentElem.mul_one_sub_self i]; simp
  · simp [add_mul, mul_assoc, sub_mul, j]

theorem exists_conj (i : e * e = e) (j : f * f = f) (r : rkOf e = rkOf f) : ∃ u, IsUnit u ∧ e * u = u * f :=
  let ⟨_, _, p, q⟩ := exists_equiv i j r
  let ⟨_, _, p', q'⟩ := exists_equiv (IsIdempotentElem.one_sub i) (IsIdempotentElem.one_sub j) (by simp [rkOf_one_sub, i, j, r])
  conj_of_equiv i j p q p' q'

theorem exists_unit_of_le {x : Large A} (j : f * f = f) (l : ‖x‖ + rkOf f ≤ 1) : ∃ u, IsUnit u ∧ x * incl (u * f) = 0 := by
  obtain ⟨q, i, r, z⟩ := exists_kernel x
  obtain ⟨p, -, qp, -, s⟩ := exists_part (IsIdempotentElem.map i incl) (rkOf_nonneg f) (by rw [← rkOf_eq]; linarith)
  obtain ⟨e, i, t, -, y, d⟩ := exists_image p
  exact (exists_conj i j (t.trans s)).imp fun u h => ⟨h.1, by rw [← h.2, map_mul, d, ← qp]; simp [← mul_assoc, z]⟩

theorem exists_echelon (x y : Large A) : ∃ U : Matrix (Fin 2) (Fin 2) A, IsUnit U ∧ x * incl (U 0 1) + y * incl (U 1 1) = 0 := by
  let φ := (incl (A := A)).toRingHom.mapMatrix (m := Fin 2)
  let p : Matrix (Fin 2) (Fin 2) A := !![0, 0; 0, 1]
  obtain ⟨S, b, s, h⟩ := Mx.exists_scalar (incl.comp const) ![!![x, y; 0, 0], φ p]
  obtain ⟨S, s, h⟩ : ∃ S, S * S = 1 ∧ ∀ n, φ S * ![!![x, y; 0, 0], φ p] n * φ S = scalar _ (b n) :=
    ⟨const.toRingHom.mapMatrix S, by rw [← map_mul, s, map_one], h⟩
  have c m : S * (S * m) = m := by rw [← mul_assoc, s, one_mul]
  have c' m : φ S * (φ S * m) = m := by rw [← mul_assoc, ← map_mul, s, map_one, one_mul]
  have d a : φ (scalar _ a) = scalar _ (incl a) := by simp [φ]
  obtain ⟨f, k⟩ : ∃ f, scalar _ f = S * p * S := by
    have k : φ (S * p * S) = scalar _ (b 1) := by simpa only [map_mul] using! h 1
    exact ⟨(S * p * S) 0 0, map_injective incl_injective ((d _).trans ((congrArg _ (congrFun₂ k 0 0)).trans k.symm))⟩
  replace h : scalar _ (b 0) = φ S * !![x, y; 0, 0] * φ S := (h 0).symm
  have i : p * p = p := by ext i j; fin_cases i <;> fin_cases j <;> simp [p]
  have i : f * f = f := (scalar_inj (n := Fin 2)).1 (by simp only [map_mul, k, mul_assoc, c]; rw [← mul_assoc p, i])
  have z : incl f * b 0 = 0 := (scalar_inj (n := Fin 2)).1 <| by
    have : φ p * !![x, y; 0, 0] = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [φ, p, mul_apply]
    simp only [map_mul, ← d, k, h, mul_assoc, c']; rw [← mul_assoc (φ p), this]; simp
  obtain ⟨u, n, z⟩ := exists_unit_of_le (x := b 0) i (by simpa [z, ← rkOf_eq, add_comm] using rank_sylvester (incl f) (b 0))
  have t : IsUnit S := ⟨⟨S, S, s, s⟩, rfl⟩
  refine ⟨_, (t.mul (n.map (scalar _))).mul t, ?_⟩
  have : !![x, y; 0, 0] * φ (S * scalar _ u * S) * φ p = 0 := by
    have := congrArg (fun w => φ S * scalar _ w * (φ S * 1)) z
    simp only [map_mul, ← d, k, h, mul_assoc, c'] at this ⊢
    simpa using this
  generalize S * scalar _ u * S = U at this
  simpa [mul_apply, φ, p, -cons_mul] using congrFun₂ this 0 1

theorem exists_row (a b : A) : ∃ d, img a ⊔ img b = img d := by
  obtain ⟨_, ⟨⟨U, V, h, _⟩, rfl⟩, z⟩ := exists_echelon (incl a) (incl b)
  replace z : a * U 0 1 + b * U 1 1 = 0 := incl_injective (by simpa using z)
  have k : ![a, b] = ![a, b] ᵥ* U ᵥ* V := by rw [vecMul_vecMul, h, vecMul_one]
  have k j : ![a, b] j ∈ img (a * U 0 0 + b * U 1 0) := mem_img.2 ⟨V 0 j, by simpa [vecMul, dotProduct, z] using congrFun k j⟩
  exact ⟨_, (sup_le (img_le.2 (k 0)) (img_le.2 (k 1))).antisymm (img_le.2 (mem_img_sup_img.2 ⟨_, _, rfl⟩))⟩

theorem exists_fraction (x : Large A) : ∃ a d : A, IsUnit (incl d) ∧ x * incl d = incl a := by
  obtain ⟨_, ⟨⟨U, V, _, h⟩, rfl⟩, z⟩ := exists_echelon (-1) x
  replace z : incl (U 0 1) = x * incl (U 1 1) := by simpa [neg_add_eq_zero] using z
  refine ⟨_, _, .of_mul_eq_one_right (incl (V 1 0) * x + incl (V 1 1)) ?_, z.symm⟩
  simpa [mul_apply, add_mul, mul_assoc, z] using congrArg incl (congrFun₂ h 1 1)

end Bezout

theorem exists_eq_img {I : RIdeal A} (g : I.FG) : ∃ a, I = img a := by
  induction I, g using Submodule.fg_induction with
  | singleton a => exact ⟨a, rfl⟩
  | sup _ _ _ _ p q => obtain ⟨a, rfl⟩ := p; obtain ⟨b, rfl⟩ := q; exact exists_row a b

variable {F : Type*} [FunLike F A B] [RingHomClass F A B]

theorem rkOf_map_idem (φ : F) (i : e * e = e) : rkOf (φ e) = rkOf e := by
  obtain ⟨c, a, b, -, rfl, p, q⟩ := exists_const i
  rw [rkOf_const (c := const.toRingHom) p q, map_mul]
  exact rkOf_const (c := (RingHomClass.toRingHom φ).comp const.toRingHom) (by simpa using congrArg φ p) (by simpa using congrArg φ q)

theorem Bezout.exists_support (a : A) : ∃ e, e * e = e ∧ rkOf e = rkOf a ∧ e * a = a :=
  (exists_image (incl a)).imp fun _ ⟨i, r, h, _⟩ => ⟨i, r.trans (rkOf_eq a).symm, incl_injective (by simpa)⟩

theorem rkOf_map_le (φ : F) (a : A) : rkOf (φ a) ≤ rkOf a := by
  obtain ⟨e, i, r, h⟩ := exists_support a
  rw [← r, ← rkOf_map_idem φ i]; exact rkOf_le_of_dvd (map_dvd φ ⟨a, h.symm⟩)

end QuaternionForms
