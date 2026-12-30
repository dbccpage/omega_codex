import Gln.GaussianModel.Ramanujan.Tube.WittVectors.Parahoric

noncomputable section
namespace RamanujanBound.Witt
open Matrix
variable {F : Local} {R I : Type} [CommRing R] {ι κ : F.𝔽 →+* R} {e : ℕ} {J : Ideal R} {x y : Witt ι}

variable (ι J) in
def ideal : Ideal (Witt ι) := RingHom.ker (map (ι := ι) (κ := (Ideal.Quotient.mk J).comp ι) (Ideal.Quotient.mk J) fun _ => rfl)

theorem mem_ideal : x ∈ ideal ι J ↔ ∀ i, x.coeff i ∈ J := by
  rw [ideal, RingHom.mem_ker, Witt.ext_iff, funext_iff]; exact forall_congr' fun _ => Ideal.Quotient.eq_zero_iff_mem

theorem res_mem (h : x ∈ ideal ι J) : res x ∈ J := mem_ideal.1 h 0
theorem teich_mem {a : R} (h : a ∈ J) : teich ι a ∈ ideal ι J := mem_ideal.2 (by rintro (_ | _); exacts [h, zero_mem _])

open MvPolynomial in
theorem teich_add {a b : R} (h : a * b = 0) : teich ι (a + b) = teich ι a + teich ι b := by
  let P := MvPolynomial Bool F.𝔽
  let t := teich (C : F.𝔽 →+* P)
  have d (u v : P) (i) : v ∣ (t (u + v) - (t u + t v)).coeff i := Ideal.mem_span_singleton.1 <| mem_ideal.1 (by
    rw [ideal, RingHom.mem_ker, map_sub, map_teich, map_add _ (t u), map_teich, map_teich]; simp) i
  let g : P →+* R := eval₂Hom ι (cond · a b)
  have c (c) : g (C c) = ι c := eval₂_C ..
  have : map g c (t (X true + X false) - (t (X true) + t (X false))) = 0 := by
    ext i
    obtain ⟨u, e⟩ := d (X true) (X false) i
    have := d (X false) (X true) i
    rw [add_comm, add_comm (t _), e] at this
    obtain ⟨v, rfl⟩ := (X_prime.dvd_or_dvd this).resolve_left (by simp)
    rw [coeff_map, e, map_mul, map_mul, eval₂Hom_X', eval₂Hom_X', ← mul_assoc]; simp [mul_comm b, h]
  rwa [map_sub, map_add (map g c), map_teich, map_teich, map_teich, map_add g, eval₂Hom_X', eval₂Hom_X', sub_eq_zero] at this

theorem Step.δ_mem (s : Step ι κ e) (h : x ∈ ideal ι J) : s.δ x ∈ ideal κ J :=
  mem_ideal.2 fun _ => J.pow_mem_of_mem (mem_ideal.1 h _) _ (pow_pos F.p_pos _)

variable (J) in
def SqZero : Prop := ∀ a ∈ J, ∀ b ∈ J, a * b = 0

variable (J) in
def Tiny (X : Matrix I I (Witt ι)) : Prop := ∀ i j, X i j ∈ ideal ι J

variable [Fintype I] [DecidableEq I] {T : Finset I} {X Y : Matrix I I (Witt ι)}

namespace Tiny
theorem add (h : Tiny J X) (h' : Tiny J Y) : Tiny J (X + Y) := fun i j => add_mem (h i j) (h' i j)
theorem sub (h : Tiny J X) (h' : Tiny J Y) : Tiny J (X - Y) := fun i j => sub_mem (h i j) (h' i j)
theorem mul_left (h : Tiny J X) (Y : Matrix I I (Witt ι)) : Tiny J (Y * X) := fun _ j => sum_mem fun l _ => Ideal.mul_mem_left _ _ (h l j)
theorem mul_right (h : Tiny J X) (Y : Matrix I I (Witt ι)) : Tiny J (X * Y) := fun i _ => sum_mem fun l _ => Ideal.mul_mem_right _ _ (h i l)
end Tiny

namespace SqZero
variable (sq : SqZero J) (s : Step ι κ e)
include sq

theorem nil {a : R} (h : a ∈ J) : IsNilpotent a := ⟨2, (pow_two a).trans (sq a h a h)⟩

theorem pow_p {a : R} (h : a ∈ J) : a ^ F.p = 0 := pow_eq_zero_of_le F.p_prime.two_le ((pow_two a).trans (sq a h a h))

theorem φ_eq (h : x ∈ ideal ι J) : s.φ x = 0 := by ext i; simp [pow_succ', pow_mul, sq.pow_p (mem_ideal.1 h i)]

theorem mul_eq (a : Witt ι) (h : x ∈ ideal ι J) : a * x = teich ι (res a) * x := by
  have s : Step ι ((frob ι 1).comp ι) 0 := fun _ => rfl
  have := s.δ_mul x (y := a - teich ι (res a)) (by simp)
  rw [← sub_eq_zero, ← sub_mul, mul_comm]
  ext (_ | i)
  · rw [← res_apply]; simp
  · simpa [sq.φ_eq s h] using congr(($this).coeff i)

theorem mul_teich (a : Witt ι) {b : R} (h : b ∈ J) : a * teich ι b = teich ι (res a * b) := by rw [sq.mul_eq a (teich_mem h), map_mul]

theorem mul_eq_zero {a : Witt ι} (z : ∀ b ∈ J, res a * b = 0) (h : x ∈ ideal ι J) : a * x = 0 := by
  ext i
  obtain ⟨c, e⟩ := dvd_pow_self (res a) (pow_pos F.p_pos i).ne'
  rw [sq.mul_eq a h, coeff_teich_mul, e, mul_right_comm, z _ (mem_ideal.1 h i)]; simp

theorem δ_add (h : x ∈ ideal ι J) (h' : y ∈ ideal ι J) : s.δ (x + y) = s.δ x + s.δ y := by
  rw [← s.δ_sub_teich, map_add, teich_add (sq _ (res_mem h) _ (res_mem h')), add_sub_add_comm, s.δ_add (by simp) (by simp),
    s.δ_sub_teich, s.δ_sub_teich]

theorem δ_mul (a : Witt ι) (h : x ∈ ideal ι J) : s.δ (a * x) = s.φ a * s.δ x := by
  rw [← s.δ_sub_teich, map_mul res, ← sq.mul_teich a (res_mem h), ← mul_sub, s.δ_mul _ (by simp), s.δ_sub_teich]

theorem mul (h : Tiny J X) (h' : Tiny J Y) : X * Y = 0 :=
  Matrix.ext fun i j => Finset.sum_eq_zero fun l _ => sq.mul_eq_zero (sq _ (res_mem (h i l))) (h' l j)

theorem conj_apply (h : Tiny J X) (i j : I) : s.conj T X i j = if i ∈ T ∧ j ∉ T then s.δ (X i j) else 0 := by
  by_cases a : i ∈ T <;> by_cases b : j ∈ T <;> simp [s.conj_apply, a, b, sq.φ_eq s (h i j)]

theorem tiny_conj (h : Tiny J X) : Tiny J (s.conj T X) := fun i j => by
  rw [sq.conj_apply s h]; split; exacts [s.δ_mem (h i j), zero_mem _]

theorem conj_add (h : Tiny J X) (h' : Tiny J Y) : s.conj T (X + Y) = s.conj T X + s.conj T Y := by
  ext1 i j; simp only [sq.conj_apply s (h.add h'), Matrix.add_apply, sq.conj_apply s h, sq.conj_apply s h', sq.δ_add s (h i j) (h' i j)]
  split <;> simp

theorem conj_eq_zero (h : Tiny J X) (z : ∀ i ∈ T, ∀ j ∉ T, ∃ a, X i j = teich ι a) : s.conj T X = 0 := by
  ext1 i j; rw [sq.conj_apply s h]; split_ifs with m
  · obtain ⟨a, e⟩ := z i m.1 j m.2; simp [e]
  · rfl

theorem exists_unit (h : Tiny J X) (m : X ∈ ParahoricSubring ι T) : ∃ g : (ParahoricSubring ι T)ˣ, g.1.1 = 1 + X :=
  ⟨(IsNilpotent.isUnit_one_add (r := (⟨X, m⟩ : ParahoricSubring ι T)) ⟨2, Subtype.ext ((pow_two X).trans (sq.mul h h))⟩).unit, rfl⟩

theorem Φ_inv {g : (ParahoricSubring ι T)ˣ} (h : Tiny J X) (e : g.1.1 = 1 + X) : s.Φ g⁻¹.1 = 1 - s.conj T X := by
  have a : s.Φ (g.1 - 1) = s.conj T X := by simp [-map_sub, Step.Φ_apply, e]
  rw [map_sub, map_one, sub_eq_iff_eq_add] at a
  refine left_inv_eq_right_inv (a := s.Φ g.1) (by rw [← map_mul]; simp) ?_
  simp [a, mul_sub, add_mul, sq.mul (sq.tiny_conj s h) (sq.tiny_conj s h)]

end SqZero
end RamanujanBound.Witt
