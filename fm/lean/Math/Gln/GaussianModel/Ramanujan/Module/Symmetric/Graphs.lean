import Gln.GaussianModel.Ramanujan.Module.Symmetric.DescentMonomials
import Mathlib.Algebra.Polynomial.Homogenize

noncomputable section
namespace RamanujanBound.Symmetric
open MvPolynomial Axes Finset

abbrev Pairs (r : ℕ) := MvPolynomial (Fin r × Fin 2) (Poly r)

variable {r : ℕ} {K : Type} [CommRing K]

abbrev second : Poly r →+* Pairs r := map (Int.castRingHom _)

def form (l : Fin r × Fin 2 → K) (i : Fin r) : Polynomial K := .C (l (i, 0)) + .C (l (i, 1)) * .X

theorem map_elementary (f : Poly r →+* K) (k) : f (elementary r k) = (∏ i, form (f <| X ·) i).coeff k := by
  rw [elementary, ← Polynomial.coeff_map, Polynomial.map_prod]; simp [form]

def cross (i j : Fin r) : Pairs r := X (i, 0) * C (X (j, 1)) - X (i, 1) * C (X (j, 0))

def sameSum (r k : ℕ) : Pairs r := second (elementary r k) - C (elementary r k)

def matched (D : Finset (Fin r)) (w : Equiv.Perm (Fin r)) : Ideal (Pairs r) := .span (.range (sameSum r) ∪ (fun i => cross i (w i)) '' D)

variable {D : Finset (Fin r)} {w : Equiv.Perm (Fin r)} {i j : Fin r} {k : ℕ}

theorem sameSum_mem (k) : sameSum r k ∈ matched D w := Ideal.subset_span (.inl ⟨k, rfl⟩)

theorem cross_mem (h : i ∈ D) : cross i (w i) ∈ matched D w := Ideal.subset_span (.inr ⟨i, h, rfl⟩)

theorem matched_sup (hi : i ∉ D) (hj : j ∉ D) : matched D w ⊔ .span {cross i (w j)} = matched (insert i D) (w * .swap i j) := by
  rw [matched, matched, ← Ideal.span_union, Set.union_assoc, Set.union_singleton, coe_insert, Set.image_insert_eq]
  refine congrArg (fun S => Ideal.span (_ ∪ S)) (congrArg₂ insert (by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]) ?_)
  exact Set.image_congr fun l h => by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne] <;> grind

theorem unimodular (f : Poly r →+* K) (u : IsUnit (f (elementary r k))) (i) : IsCoprime (f (X (i, 0))) (f (X (i, 1))) := by
  obtain ⟨c, h⟩ := u.exists_left_inv
  obtain ⟨G, e⟩ := dvd_prod_of_mem (form (f <| X ·)) (mem_univ i)
  rw [map_elementary, e, form, add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul] at h
  exact ⟨c * G.coeff k, c * (.X * G).coeff k, by linear_combination h⟩

section
variable {q : Pairs r →+* K} (u : IsUnit (q (C (elementary r k)))) (h : ∀ p ∈ matched D w, q p = 0)
include u h

omit u in
theorem second_elementary (k) : q (second (elementary r k)) = q (C (elementary r k)) := sub_eq_zero.1 ((map_sub ..).symm.trans (h _ (sameSum_mem k)))

theorem exists_ratio (c : q (cross i j) = 0) : ∃ l : Kˣ, ∀ b, q (X (i, b)) = l * q (C (X (j, b))) := by
  obtain ⟨a, b, e⟩ := unimodular (q.comp C) u j
  obtain ⟨a', b', e'⟩ := unimodular (q.comp second) (k := k) (by rwa [← second_elementary h] at u) i
  simp only [cross, map_sub, map_mul, RingHom.comp_apply, map_X] at c e e'
  obtain ⟨l, h0, h1⟩ : ∃ l, q (X (i, 0)) = l * q (C (X (j, 0))) ∧ q (X (i, 1)) = l * q (C (X (j, 1))) :=
    ⟨a * q (X (i, 0)) + b * q (X (i, 1)), by linear_combination b * c - q (X (i, 0)) * e, by linear_combination -a * c - q (X (i, 1)) * e⟩
  rw [h0, h1] at e'
  exact ⟨.mkOfMulEqOne l (a' * q (C (X (j, 0))) + b' * q (C (X (j, 1)))) (by linear_combination e'), Fin.forall_fin_two.2 ⟨h0, h1⟩⟩

theorem exists_ratios : ∃ l : Fin r → Kˣ, (∀ i ∈ D, ∀ b, q (X (i, b)) = l i * q (C (X (w i, b)))) ∧
    .C (∏ i ∈ D, (l i : K)) * ∏ i ∈ Dᶜ, form (q <| X ·) i = ∏ i ∈ Dᶜ, form (q <| C <| X ·) (w i) := by
  choose! l hl using fun i (m : i ∈ D) => exists_ratio u h (h _ (cross_mem m))
  have a (k) := map_elementary (q.comp C) k; have b (k) := map_elementary (q.comp second) k
  simp only [RingHom.comp_apply, map_X] at a b
  have e : ∏ i, form (q <| X ·) i = ∏ i, form (q <| C <| X ·) i := Polynomial.ext fun k => by rw [← a, ← b, second_elementary h]
  have n := Polynomial.mem_nonzeroDivisors_of_coeff_mem k (a k ▸ u).mem_nonZeroDivisors
  rw [← Equiv.prod_comp w (form (q <| C <| X ·)), ← prod_mul_prod_compl D] at e n
  refine ⟨l, hl, (mul_cancel_left_mem_nonZeroDivisors (mul_mem_nonZeroDivisors.1 n).1).1 ?_⟩
  rw [prod_mul_prod_compl, ← e, ← mul_assoc, map_prod, ← prod_mul_distrib]
  exact congr($(prod_congr rfl fun i m => by simp only [form, hl i m, map_mul]; ring) * _)

theorem prod_cross_eq_zero (hi : i ∉ D) : q (∏ j ∈ Dᶜ, cross i (w j)) = 0 := by
  obtain ⟨l, -, e⟩ := exists_ratios u h
  have H (l : Fin r × Fin 2 → K) (w : Fin r → Fin r) : eval ![q (X (i, 0)), -q (X (i, 1))] ((∏ j ∈ Dᶜ, form l (w j)).homogenize (∑ _ ∈ Dᶜ, 1)) =
      ∏ j ∈ Dᶜ, (q (X (i, 0)) * l (w j, 1) - q (X (i, 1)) * l (w j, 0)) := by
    rw [Polynomial.homogenize_finsetProd fun j _ => by unfold form; compute_degree, map_prod]
    exact prod_congr rfl fun j _ => by simp [form]; ring
  have := congr(eval ![q (X (i, 0)), -q (X (i, 1))] (Polynomial.homogenize $e (∑ _ ∈ Dᶜ, 1)))
  rw [Polynomial.homogenize_C_mul, map_mul, H _ fun j => j, H, prod_eq_zero (mem_compl.2 hi) (by ring), mul_zero] at this
  simpa [cross] using this.symm

theorem resultant_eq_zero (c : q (cross i j) = 0) {S : Finset (Fin r)} (g : q (∏ l ∈ S, cross i (w l)) = 0) :
    q (C (∏ l ∈ S, (X (j, 0) * X (w l, 1) - X (j, 1) * X (w l, 0)))) = 0 := by
  obtain ⟨l, hl⟩ := exists_ratio u h c
  simp only [map_prod, cross, map_sub, map_mul, hl, mul_assoc, ← mul_sub, prod_mul_distrib, prod_const] at g ⊢
  exact (l.isUnit.pow _).mul_right_eq_zero.1 g
end

theorem resultant_ne_zero (h : i ≠ j) : (X (i, 0) * X (j, 1) - X (i, 1) * X (j, 0) : Poly r) ≠ 0 := fun e => by
  simpa [h.symm] using congr(eval (fun s => if s = (i, 1) then 0 else 1) $e)

variable (A : Type) {P : Type} [CommRing A] [CommRing P] [Algebra A P]

def Split (J : Ideal P) : Prop := ∃ π : P →ₗ[A] P, (∀ p ∈ J, π p = 0) ∧ ∀ p, p - π p ∈ J

variable {A}

theorem Split.mul [IsDomain A] [Module.Free A P] {J : Ideal P} {x g : P} (s : Split A (J ⊔ .span {x})) (t : Split A (J ⊔ .span {g})) {d : A}
    (n : d ≠ 0) (h : algebraMap A P d ∈ J ⊔ .span {g} ⊔ .span {x}) : Split A (J ⊔ .span {x * g}) ∧
      ∃ ρ : P →ₗ[A] P, (∀ p ∈ J ⊔ .span {x * g}, ρ p = 0) ∧ ∀ p, p - ρ (x * p) ∈ J ⊔ .span {g} := by
  obtain ⟨π, π0, π1⟩ := s
  obtain ⟨τ, τ0, τ1⟩ := t
  have mem {J : Ideal P} {x p : P} : p ∈ J ⊔ .span {x} ↔ ∃ c, p - x * c ∈ J := by
    rw [sup_comm, Ideal.mem_span_singleton_sup]
    exact exists_congr fun c => by simp [← eq_sub_iff_add_eq', mul_comm]
  let b := Module.Free.chooseBasis A P
  choose c hc using fun i => mem.1 (π1 (b i))
  obtain ⟨κ, hκ⟩ : ∃ κ : P →ₗ[A] P, ∀ p, p - π p - x * κ p ∈ J := by
    have : (J.restrictScalars A).mkQ ∘ₗ (.id - π - .mulLeft A x ∘ₗ b.constr A c) = 0 := b.ext fun i =>
      (Submodule.Quotient.mk_eq_zero _).2 (by simpa using hc i)
    exact ⟨b.constr A c, fun p => (Submodule.Quotient.mk_eq_zero (J.restrictScalars A)).1 congr($this p)⟩
  have key {p c} (m : p - x * c ∈ J) : τ (κ p) = τ c := by
    obtain ⟨a, ha⟩ := mem.1 h
    rw [← sub_eq_zero, ← map_sub, ← smul_eq_zero_iff_right n, ← map_smul, Algebra.smul_def]
    apply τ0
    convert add_mem (Ideal.mul_mem_right (κ p - c) _ ha) (Ideal.mem_sup_left (J.mul_mem_left a (sub_mem m (hκ p)))) using 1
    rw [π0 p (mem.2 ⟨c, m⟩)]; ring
  have zero (p) (m : p ∈ J ⊔ .span {x * g}) : π p = 0 ∧ τ (κ p) = 0 := by
    obtain ⟨c, m⟩ := mem.1 m
    rw [mul_assoc] at m
    exact ⟨π0 p (mem.2 ⟨_, m⟩), (key m).trans (τ0 _ (mem.2 ⟨c, by simp⟩))⟩
  refine ⟨⟨π + .mulLeft A x ∘ₗ τ ∘ₗ κ, fun p m => by simp [zero p m], fun p => ?_⟩, τ ∘ₗ κ, fun p m => (zero p m).2, fun p => ?_⟩
  · obtain ⟨c, m⟩ := mem.1 (τ1 (κ p))
    refine mem.2 ⟨c, ?_⟩
    convert add_mem (hκ p) (J.mul_mem_left x m) using 1
    simp; ring
  · rw [LinearMap.comp_apply, key (c := p) (by simp)]; exact τ1 p

end RamanujanBound.Symmetric
