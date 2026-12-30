import Gln.GaussianModel.QuaternionForms.Specialisation.Place.Basis

noncomputable section
namespace QuaternionForms.Special
open GaussianFoundations.Laurent Set Function Place

variable {L E B : Type} [CField L] [OpField E] [Ring B] {R : CSubring L} {a b : L}

namespace Place

def HasValue (x : R.Ty →ᵣ E) (f : R.Ty →+* B) (a : L) (y : B) : Prop := ∃ q p : R.Ty, IsUnit (x q) ∧ a * q = p ∧ y * f q = f p

variable {x : R.Ty →ᵣ E} {f : R.Ty →+* B} {y y' : B}

theorem hasValue_coe (a : R.Ty) : HasValue x f a (f a) := ⟨1, a, by simp⟩

theorem HasValue.of_mul {q : R.Ty} (u : IsUnit (x q)) : HasValue x f (a * q) (y * f q) → HasValue x f a y :=
  fun ⟨r, p, w, e⟩ => ⟨q * r, p, by simpa using u.mul w, by simpa [mul_assoc] using e⟩

theorem HasValue.smul {y : E} (g : 𝔖) : HasValue x x.toRingHom a y → HasValue x x.toRingHom (g • a) (g • y) :=
  fun ⟨q, p, u, e, k⟩ => ⟨g • q, g • p, by simpa, by simp [← e], by simpa using congrArg (g • ·) k⟩

variable (h : R.Resolves) (hf : ∀ q, IsUnit (x q) → IsUnit (f q))

include hf in
theorem HasValue.resolvent {γ ρ : R.Ty} (r : ρ * a = (1 + ρ * γ : R.Ty)) : HasValue x f a y → IsUnit (x ρ) ∧ f ρ * y = f (1 + ρ * γ) := by
  rintro ⟨q, p, u, e, k⟩
  have : ρ * p = (1 + ρ * γ) * q := by ext; simp only [CSubring.Ty.coe_mul, ← r, ← e, mul_assoc]
  exact ⟨isUnit_of_mul_isUnit_left (y := x (p - γ * q)) (by rw [← map_mul, mul_sub, this]; simpa [add_mul, mul_assoc]),
    (hf q u).mul_right_cancel (by rw [assoc k, ← map_mul, this, map_mul])⟩

section
include h hf

theorem HasValue.unique (p : HasValue x f a y) (q : HasValue x f a y') : y = y' :=
  let ⟨_, ρ, _, r⟩ := exists_resolvent h a
  (hf ρ (p.resolvent hf r).1).mul_left_cancel ((p.resolvent hf r).2.trans (q.resolvent hf r).2.symm)

theorem hasValue_of_left {q p : R.Ty} (u : IsUnit (x q)) (e : q * a = p) (k : f q * y = f p) : HasValue x f a y := by
  obtain ⟨γ, ρ, r, -⟩ := exists_resolvent h a
  have : p * ρ = q * (1 + γ * ρ) := by ext; simp only [CSubring.Ty.coe_mul, ← r, ← e, mul_assoc]
  exact ⟨ρ, _, isUnit_of_mul_isUnit_right (x := x (p - q * γ)) (by rw [← map_mul, sub_mul, this]; simpa [mul_add, mul_assoc]), r,
    (hf q u).mul_left_cancel (by rw [← mul_assoc, k, ← map_mul, this, map_mul])⟩

theorem HasValue.affine (k : HasValue x f a y) (p q : R.Ty) : HasValue x f (a * p + q) (y * f p + f q) := by
  obtain ⟨γ, ρ, -, r⟩ := exists_resolvent h a
  obtain ⟨u, e⟩ := k.resolvent hf r
  exact hasValue_of_left h hf u (p := (1 + ρ * γ) * p + ρ * q) (by simp [mul_add, ← mul_assoc, r]) (by simp [mul_add, ← mul_assoc, e])

theorem HasValue.mul (k : HasValue x f a y) : HasValue x f b y' → HasValue x f (a * b) (y * y') :=
  fun ⟨_, p, u, e, e'⟩ => .of_mul u (by simpa [mul_assoc, e, e'] using k.affine h hf p 0)

theorem HasValue.add (k : HasValue x f a y) : HasValue x f b y' → HasValue x f (a + b) (y + y') :=
  fun ⟨q, p, u, e, e'⟩ => .of_mul u (by simpa [add_mul, e, e'] using k.affine h hf q p)

end

variable (x)

def fractions : CSubring L where
  carrier := {a | ∃ y, HasValue x x.toRingHom a y}
  mul_mem' := fun ⟨_, p⟩ ⟨_, q⟩ => ⟨_, p.mul h (fun _ => id) q⟩
  add_mem' := fun ⟨_, p⟩ ⟨_, q⟩ => ⟨_, p.add h (fun _ => id) q⟩
  one_mem' := ⟨_, hasValue_coe 1⟩
  zero_mem' := ⟨_, hasValue_coe 0⟩
  neg_mem' := fun ⟨y, p⟩ => ⟨-y, by simpa using p.affine h (fun _ => id) (-1) 0⟩
  const_le c m := ⟨_, hasValue_coe (.mk c (R.const_mem m))⟩
  smul_mem' g _ := fun ⟨_, p⟩ => ⟨_, p.smul g⟩

open Classical in
def value (a : L) : E := if k : ∃ y, HasValue x x.toRingHom a y then k.choose else 0

variable {x}

include h in
theorem HasValue.eq {y : E} (k : HasValue x x.toRingHom a y) : value x a = y :=
  (dite_eq_left ⟨y, k⟩).trans ((Exists.choose_spec ⟨y, k⟩).unique h (fun _ => id) k)

end Place

def extend (h : R.Resolves) (x : R.Ty →ᵣ E) : Special L E where
  finite := fractions x h
  toFun := value x
  junk n := dite_eq_right n
  map_one := ((hasValue_coe 1).eq h).trans (map_one _)
  map_add := fun ⟨_, p⟩ ⟨_, q⟩ => by rw [p.eq h, q.eq h, (p.add h (fun _ => id) q).eq h]
  map_mul := fun ⟨_, p⟩ ⟨_, q⟩ => by rw [p.eq h, q.eq h, (p.mul h (fun _ => id) q).eq h]
  map_smul g a := by
    by_cases m : a ∈ fractions x h
    · obtain ⟨y, p⟩ := m; rw [p.eq h, (p.smul g).eq h]
    · rw [show value x a = 0 from dite_eq_right m, smul_zero]; exact dite_eq_right (mt ((fractions x h).smul_mem_iff g).1 m)
  exists_inverse {a} u := by
    obtain ⟨y, k⟩ : a ∈ fractions x h := by_contra fun n => u.ne_zero (dite_eq_right n)
    rw [k.eq h] at u
    obtain ⟨q, p, w, e, k⟩ := k
    have up : IsUnit (x p) := (show y * x q = x p from k) ▸ u.mul w
    obtain ⟨a, rfl⟩ := isUnit_of_mul_isUnit_left (e ▸ isUnit_of_map h x up)
    obtain ⟨y, rfl⟩ := u
    exact ⟨↑a⁻¹, ⟨↑y⁻¹, p, q, up, by simp [← e], by rw [← k]; simp⟩, by simp⟩
  resolves a := let ⟨γ, m, ρ, n, e⟩ := h a; ⟨γ, m, ρ, ⟨_, hasValue_coe (.mk ρ n)⟩, e⟩

theorem le_extend (h : R.Resolves) (x : R.Ty →ᵣ E) : R ≤ (extend h x).finite := fun a m => ⟨_, hasValue_coe (.mk a m)⟩
@[simp] theorem extend_coe (h : R.Resolves) (x : R.Ty →ᵣ E) (a : R.Ty) : extend h x a = x a := (hasValue_coe a).eq h

attribute [irreducible] extend

end QuaternionForms.Special
