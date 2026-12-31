import Gln.GaussianModel.QuaternionForms.Rings.RightIdeal

noncomputable section
namespace QuaternionForms

variable {B Z κ : Type} [Ring B] [Ring Z] [Fintype κ]

structure IsBasisMod (C : B →+* Z) (I : RIdeal Z) (e : κ → B) (ι : κ → Z) : Prop where
  idem (i) : e i * e i = e i
  mul (i) : ι i * C (e i) = ι i
  span (f : Z) : ∃ r : κ → B, f - ∑ i, ι i * C (r i) ∈ I
  free (r : κ → B) : ∑ i, ι i * C (r i) ∈ I → ∀ i, e i * r i = 0

namespace IsBasisMod
variable {C : B →+* Z} {I : RIdeal Z} {e : κ → B} {ι : κ → Z} (h : IsBasisMod C I e ι) {f a b : Z} {r : κ → B}

include h in
theorem sum_idem (r : κ → B) : ∑ i, ι i * C (e i * r i) = ∑ i, ι i * C (r i) := by simp [← mul_assoc, h.mul]

def remFun (f : Z) (i : κ) : B := e i * (h.span f).choose i

theorem remFun_eq (m : f - ∑ i, ι i * C (r i) ∈ I) (i) : h.remFun f i = e i * r i := by
  have := h.free ((h.span f).choose - r) (by simpa [mul_sub] using sub_mem m (h.span f).choose_spec) i
  rwa [Pi.sub_apply, mul_sub, sub_eq_zero] at this

def rem : Z →+ κ → B := .mk' h.remFun fun f g => funext fun i =>
  (h.remFun_eq (r := (h.span f).choose + (h.span g).choose) (by
    simpa [mul_add, Finset.sum_add_distrib, sub_add_sub_comm] using add_mem (h.span f).choose_spec (h.span g).choose_spec) i).trans (mul_add ..)

theorem rem_eq (m : f - ∑ i, ι i * C (r i) ∈ I) (i) : h.rem f i = e i * r i := h.remFun_eq m i
theorem sub_rem (f : Z) : f - ∑ i, ι i * C (h.rem f i) ∈ I := by have := (h.span f).choose_spec; rwa [← h.sum_idem] at this
theorem idem_rem (f i) : e i * h.rem f i = h.rem f i := (h.rem_eq (h.sub_rem f) i).symm
theorem rem_eq_zero : h.rem f = 0 ↔ f ∈ I := ⟨fun k => by simpa [k] using h.sub_rem f, fun k => funext fun i => by simpa using h.rem_eq (r := 0) (by simpa) i⟩
theorem rem_congr (m : a - b ∈ I) : h.rem a = h.rem b := by rwa [← sub_eq_zero, ← map_sub, rem_eq_zero]

@[simp] theorem rem_mul (f c i) : h.rem (f * C c) i = h.rem f i * c := by
  rw [h.rem_eq (r := fun i => h.rem f i * c) (by simpa [sub_mul, Finset.sum_mul, mul_assoc] using RIdeal.mul_mem (h.sub_rem f) (C c)), ← mul_assoc, idem_rem]

theorem rem_basis [DecidableEq κ] (i j) : h.rem (ι j) i = if i = j then e i else 0 := by
  simpa using h.rem_eq (f := ι j) (r := fun i => if i = j then 1 else 0) (by simp) i

def matrix (a : Z) : Matrix κ κ B := .of fun i j => h.rem (a * ι j) i

theorem matrix_apply (i j) : h.matrix a i j = h.rem (a * ι j) i := rfl
@[simp] theorem matrix_add : h.matrix (a + b) = h.matrix a + h.matrix b := by ext; simp [matrix_apply, add_mul]
@[simp] theorem matrix_one [DecidableEq κ] : h.matrix 1 = .diagonal e := by ext; simp [matrix_apply, rem_basis, Matrix.diagonal_apply]

theorem rem_stab (s : a ∈ RIdeal.stab I) (f) : h.rem (a * f) = (h.matrix a).mulVec (h.rem f) := by
  rw [h.rem_congr (mul_sub a .. ▸ s _ (h.sub_rem f))]
  ext i; simp [Finset.mul_sum, ← mul_assoc, Matrix.mulVec, dotProduct, matrix_apply]

theorem matrix_mul (s : a ∈ RIdeal.stab I) : h.matrix (a * b) = h.matrix a * h.matrix b := by
  ext i j; rw [matrix_apply, mul_assoc, h.rem_stab s]; rfl

theorem rem_map {B' Z' : Type} [Ring B'] [Ring Z'] {C' : B' →+* Z'} {I' : RIdeal Z'} {e' ι'} (k : IsBasisMod C' I' e' ι') (φ : B →+* B') (Φ : Z →+* Z')
    (c : ∀ b, Φ (C b) = C' (φ b)) (m : ∀ f ∈ I, Φ f ∈ I') (he : ∀ i, φ (e i) = e' i) (hι : ∀ i, Φ (ι i) = ι' i) (f i) : k.rem (Φ f) i = φ (h.rem f i) := by
  rw [k.rem_eq (r := fun i => φ (h.rem f i)) (by simpa [c, hι] using m _ (h.sub_rem f)), ← he, ← map_mul, idem_rem]

end IsBasisMod
end QuaternionForms
