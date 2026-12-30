import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.Poincare
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.Automorphisms
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.Place

noncomputable section
namespace SteinbergForms.Abelian
open MvPowerSeries
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι]

namespace Majorant

theorem exists_weights {S : Set (ι →₀ ℕ)} (n : S.Nonempty) : ∃ w : ι → ℕ, (∀ i, w i ≠ 0) ∧ ∃ e ∈ S, ∀ d ∈ S, d.weight w ≤ e.weight w → d = e := by
  classical
  suffices ∀ s : Finset ι, ∃ w : ι → ℕ, (∀ i, w i ≠ 0) ∧ ∃ e ∈ S, ∀ d ∈ S, d.weight w ≤ e.weight w → d.weight w = e.weight w ∧ ∀ i ∈ s, d i = e i from
    let ⟨w, p, e, m, h⟩ := this .univ; ⟨w, p, e, m, fun d m l => Finsupp.ext fun i => (h d m l).2 i (by simp)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨1, by simp, _, Function.argminOn_mem (Finsupp.weight (1 : ι → ℕ)) S n, fun d m l => ⟨l.antisymm (Function.argminOn_le _ _ m), by simp⟩⟩
  | insert j s _ ih =>
    obtain ⟨w, p, e, m, h⟩ := ih
    obtain ⟨f, ⟨a, b⟩, c⟩ := (measure fun d : ι →₀ ℕ => d j).wf.has_min {d | d ∈ S ∧ d.weight w ≤ e.weight w} ⟨e, m, le_rfl⟩
    have k (d : ι →₀ ℕ) : d.weight ((f j + 1) • w + Pi.single j 1) = (f j + 1) * d.weight w + d j := by
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply, mul_left_comm (f j + 1)]
    refine ⟨(f j + 1) • w + Pi.single j 1, by simp [p], f, a, fun d m l => ?_⟩
    simp only [k, (h f a b).1] at l ⊢
    have t : d.weight w ≤ e.weight w := by by_contra! t; nlinarith [Nat.zero_le (d j)]
    have : ¬d j < f j := c d ⟨m, t⟩
    rw [(h d m t).1] at l ⊢
    exact ⟨by omega, (Finset.forall_mem_insert ..).2 ⟨by omega, fun i n => ((h d m t).2 i n).trans ((h f a b).2 i n).symm⟩⟩

variable {R : Type} [CommRing R] (w : ι → ℕ) {j k : ℕ} {F G : MvPowerSeries ι R}

def heavy (n : ℕ) : Ideal (MvPowerSeries ι R) where
  carrier := {f | n ≤ f.weightedOrder w}
  zero_mem' := by simp
  add_mem' a b := (le_min a b).trans (min_weightedOrder_le_add w)
  smul_mem' _ _ a := (le_add_left a).trans (le_weightedOrder_mul w)

def light (n : ℕ) (F : MvPowerSeries ι R) : MvPowerSeries ι R := fun d => if d.weight w < n then coeff d F else 0

theorem coeff_light (n d) : coeff d (light w n F) = if d.weight w < n then coeff d F else 0 := rfl

variable {w}

theorem mem_eisensteinTheoremIdeal : F ∈ heavy w k ↔ ∀ d : ι →₀ ℕ, d.weight w < k → coeff d F = 0 :=
  ⟨fun h _ l => coeff_eq_zero_of_lt_weightedOrder w ((Nat.cast_lt.2 l).trans_le h), nat_le_weightedOrder w⟩

theorem mul_mem_eisensteinTheoremIdeal (a : F ∈ heavy w j) (b : G ∈ heavy w k) {n} (l : n ≤ j + k) : F * G ∈ heavy w n :=
  (Nat.cast_le.2 l).trans ((add_le_add a b).trans (le_weightedOrder_mul w))

theorem mem_heavy_of_le (a : F ∈ heavy w j) (l : k ≤ j) : F ∈ heavy w k := mem_eisensteinTheoremIdeal.2 fun d h => mem_eisensteinTheoremIdeal.1 a d (h.trans_le l)

variable (w) in
structure Recursion {α : Type} [Fintype α] (e : ι →₀ ℕ) (D : α → ι →₀ ℕ) (K E : α → ℕ) (c : α → R) (F : MvPowerSeries ι R) : Prop where
  order : F ∈ heavy w (e.weight w + 1)
  weight (x : α) : (D x).weight w + K x * (e.weight w + 1) = 2 * (e.weight w + 1) + E x
  eq : monomial e 1 * F = ∑ x, monomial (D x) (c x) * F ^ K x

namespace Recursion
variable {α : Type} [Fintype α] {e : ι →₀ ℕ} {D : α → ι →₀ ℕ} {K E : α → ℕ}

theorem coeff_eq {c} (h : Recursion w e D K E c F) {n} {d : ι →₀ ℕ} (l : d.weight w < n + 1) :
    coeff d F = coeff (e + d) (∑ x, monomial (D x) (c x) * light w n F ^ K x) := by
  rw [← one_mul (coeff d F), ← coeff_add_monomial_mul e, h.eq, ← sub_eq_zero, ← map_sub, ← Finset.sum_sub_distrib]
  refine (mem_eisensteinTheoremIdeal (w := w) (k := e.weight w + 1 + n)).1 (sum_mem fun x _ => ?_) _ (by rw [map_add]; omega)
  have a : F - light w n F ∈ heavy w n := mem_eisensteinTheoremIdeal.2 (by simp +contextual [coeff_light])
  have b : light w n F ∈ heavy w (e.weight w + 1) := mem_eisensteinTheoremIdeal.2 fun d l => by simp [coeff_light, mem_eisensteinTheoremIdeal.1 h.order d l]
  have p (k : ℕ) : F ^ k ∈ heavy w (k * (e.weight w + 1)) ∧ F ^ k - light w n F ^ k ∈ heavy w (n + k * (e.weight w + 1) - (e.weight w + 1)) := by
    induction k with
    | zero => simp [mem_eisensteinTheoremIdeal]
    | succ k ih =>
      rw [pow_succ, pow_succ, add_one_mul]; refine ⟨mul_mem_eisensteinTheoremIdeal ih.1 h.order le_rfl, ?_⟩
      rw [← sub_add_sub_cancel _ (F ^ k * light w n F), ← mul_sub, ← sub_mul]; exact add_mem (mul_mem_eisensteinTheoremIdeal ih.1 a (by omega)) (mul_mem_eisensteinTheoremIdeal ih.2 b (by omega))
  rw [← mul_sub]
  exact mul_mem_eisensteinTheoremIdeal (j := (D x).weight w) (mem_eisensteinTheoremIdeal.2 fun d l => coeff_monomial_ne (by rintro rfl; simp at l) _) (p _).2 (by have := h.weight x; omega)

theorem map {c} (h : Recursion w e D K E c F) {S : Type} [CommRing S] (j : R →+* S) : Recursion w e D K E (j ∘ c) (F.map j) :=
  ⟨mem_eisensteinTheoremIdeal.2 fun d l => by simp [mem_eisensteinTheoremIdeal.1 h.order d l], h.weight, by simpa using congrArg (MvPowerSeries.map j) h.eq⟩

theorem scale {L : Type} [Field L] {c} {F : MvPowerSeries ι L} (h : Recursion w e D K E c F) {r : L} (n : r ≠ 0) :
    ∃ G, Recursion w e D K E (fun x => r ^ E x * (r * c x)) G ∧ ∀ d, r ^ d.weight w * coeff d F = r ^ (e.weight w + 1) * coeff d G := by
  classical
  obtain ⟨G, g⟩ : ∃ G, rescale (r ^ w ·) F = r ^ (e.weight w + 1) • G := ⟨_, (smul_inv_smul₀ (pow_ne_zero _ n) _).symm⟩
  have k (F d) : coeff d (rescale (r ^ w ·) F) = r ^ d.weight w * coeff d F := by
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Finsupp.prod_fintype, ← pow_mul', Finset.prod_pow_eq_pow_sum]
  have m (d c) : rescale (r ^ w ·) (monomial d c) = r ^ d.weight w • monomial d c := by ext e; rw [k]; by_cases h : e = d <;> simp [coeff_monomial, h]
  have t (d) : r ^ d.weight w * coeff d F = r ^ (e.weight w + 1) * coeff d G := by rw [← k, g, coeff_smul]
  refine ⟨G, ⟨mem_eisensteinTheoremIdeal.2 fun d l => by simpa [mem_eisensteinTheoremIdeal.1 h.order d l, n] using t d, h.weight, smul_right_injective _ (pow_ne_zero (e.weight w + (e.weight w + 1)) n) ?_⟩, t⟩
  have := congrArg (rescale (r ^ w ·)) h.eq
  simp only [map_mul, map_sum, map_pow, m, g, smul_pow, smul_mul_smul, ← pow_mul', ← pow_add, h.weight] at this
  simp only [this, Finset.smul_sum]; simp only [← smul_mul_assoc, ← map_smul, smul_eq_mul]; congr! 3; ring

theorem mem {c} (h : Recursion w e D K E c F) (S : Subring R) (m : ∀ x, c x ∈ S) (d) : coeff d F ∈ S := by
  induction d using (measure fun d : ι →₀ ℕ => d.weight w).wf.induction with | _ d ih
  have l : light w (d.weight w) F ∈ (MvPowerSeries.map S.subtype).range :=
    ⟨fun e => ⟨coeff e (light w (d.weight w) F), by rw [coeff_light]; split_ifs with l; exacts [ih e l, S.zero_mem]⟩, rfl⟩
  obtain ⟨G, e⟩ := (MvPowerSeries.map S.subtype).range.sum_mem (t := .univ) fun x _ =>
    Subring.mul_mem _ (RingHom.mem_range.2 ⟨monomial (D x) (⟨_, m x⟩ : S), map_monomial ..⟩) (pow_mem l (K x))
  exact (h.coeff_eq (lt_add_one _)).trans (congrArg _ e.symm) ▸ (coeff _ G).2

theorem norm_le {c} {F : MvPowerSeries ι ℂ} (h : Recursion w e D K E c F) (l : ∑ x, ‖c x‖ ≤ 1) (d) : ‖coeff d F‖ ≤ 1 := by
  classical
  have mon (m) (d : ι →₀ ℕ) (c : ℂ) : size m 1 (monomial d c) ≤ ‖c‖ := by simp [size, coeff_monomial, apply_ite norm]; split_ifs <;> simp
  have k (n m) : size m 1 (light w n F) ≤ 1 := by
    induction n generalizing m with
    | zero => simp [size, coeff_light]
    | succ n ih =>
      refine le_trans ?_ ((Finset.le_sum_of_subadditive (size (e.degree + m) 1) (by simp [size]) (fun _ _ => size_add zero_le_one) .univ
        fun x => monomial (D x) (c x) * light w n F ^ K x).trans ((Finset.sum_le_sum fun x _ => ?_).trans l))
      · refine Finset.sum_le_sum_of_injOn (e + ·) (add_right_injective e).injOn (Finset.image_subset_iff.2 (by simp)) (fun d _ => ?_) (by simp)
        rw [coeff_light]; split_ifs with l; rw [h.coeff_eq l]; all_goals simp
      induction K x with
      | zero => simpa using mon ..
      | succ k h => rw [pow_succ, ← mul_assoc]; exact (size_mul zero_le_one).trans ((mul_le_of_le_one_right (size_nonneg zero_le_one) (ih _)).trans h)
  simpa [coeff_light] using (Finset.single_le_sum (by simp) (mem_low.2 le_rfl)).trans (k (d.weight w + 1) d.degree)

theorem eisenstein {c} {F : MvPowerSeries ι Qbar} (h : Recursion w e D K E c F) (p : MvPolynomial ι Qbar) : Eisenstein (F + p.toMvPowerSeries) := by
  classical
  obtain ⟨s, l, normal⟩ := QPlace.exists_normal (insert 0 (p.coeffs ∪ Finset.univ.image c))
  have u (x) : c x ∈ s := l (by simp)
  have v (d) : p.coeff d ∈ s := l (by by_cases z : p.coeff d = 0 <;> simp [z, p.coeff_mem_coeffs d])
  have : Algebra.IsAlgebraic ℚ Qbar := by convert AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic ℤ Qbar := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 this
  obtain ⟨N, z, i⟩ : ∃ N : ℕ, 0 < N ∧ ∀ x ∈ s, IsIntegral ℤ (N * x) :=
    let ⟨N, z, i⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ s
    ⟨N.natAbs, by simpa, fun x m => by obtain e | e := abs_choice N <;> simpa [e] using i x m⟩
  obtain ⟨G, r, g⟩ := h.scale (r := N) (by simpa using z.ne')
  obtain ⟨W, t⟩ : ∃ W, ∀ d : ι →₀ ℕ, d.weight w < W * (d.degree + 1) := ⟨∑ i, w i + 1, fun d => by
    have : d.weight w ≤ d.degree * ∑ i, w i := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (d.le_degree i)
    nlinarith [Nat.zero_le (∑ i, w i), Nat.zero_le d.degree]⟩
  refine ⟨⟨s, fun d => add_mem ?_ (Subfield.subset_closure (v d))⟩, ⟨N ^ W, by positivity, fun d => ?_⟩, ?_⟩
  · have n := natCast_mem (Subfield.closure (s : Set Qbar)) N
    have q (x) := mul_mem (pow_mem n (E x)) (mul_mem n (Subfield.subset_closure (u x)))
    have q : coeff d G ∈ Subfield.closure (s : Set Qbar) := r.mem (Subfield.closure (s : Set Qbar)).toSubring q d
    have := div_mem (mul_mem (pow_mem n (e.weight w + 1)) q) (pow_mem n (d.weight w))
    rwa [← g, mul_div_cancel_left₀ _ (by simp [z.ne'])] at this
  · obtain ⟨k, e'⟩ := Nat.exists_eq_add_of_lt (t d)
    have n : IsIntegral ℤ (N : Qbar) := natCast_mem (integralClosure ℤ Qbar) N
    have q : IsIntegral ℤ (coeff d G) := r.mem (integralClosure ℤ Qbar).toSubring (fun x => (n.pow (E x)).mul (i (c x) (u x))) d
    have q := (((n.pow (e.weight w + 1)).mul q).mul (n.pow (k + 1))).add ((n.pow (d.weight w + k)).mul (i _ (v d)))
    refine Eq.subst (motive := IsIntegral ℤ) ?_ q
    rw [← g, Nat.cast_pow, ← pow_mul, e', map_add, MvPolynomial.coeff_coe]; ring
  obtain ⟨B, o, b⟩ := (s.finite_toSet.image toC).isBounded.exists_pos_norm_le
  replace b (j : Qbar →+* ℂ) {x} (m : x ∈ s) : ‖j x‖ ≤ B := by
    let σ := toC.rangeRestrictFieldEquiv.symm.toRingHom.comp (j.codRestrict _ fun x => mem_range_toComplex ((Algebra.IsAlgebraic.isAlgebraic x).algHom j.toRatAlgHom))
    exact b _ ⟨_, normal σ x m, toC.rangeRestrictFieldEquiv_apply_symm_apply _⟩
  obtain ⟨C, a, q⟩ : ∃ C : ℝ, 1 ≤ C ∧ Fintype.card α * B ≤ C := exists_ge_ge ..
  refine ⟨C ^ W * (1 + B), fun j d => ?_⟩
  have z := one_pos.trans_le a
  have n : ‖(C⁻¹ : ℂ)‖ = C⁻¹ := by simp [z.le]
  have o (k) : C⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ a)
  obtain ⟨G, r, g⟩ := (h.map j).scale (r := (C : ℂ)⁻¹) (by simpa using z.ne')
  have k := r.norm_le ((Finset.sum_le_card_nsmul _ _ (1 * (C⁻¹ * B)) fun x _ => by simp only [norm_mul, norm_pow, n]; gcongr; exacts [o _, b j (u x)]).trans
    (by rwa [one_mul, ← mul_smul_comm, inv_mul_le_one₀ z, nsmul_eq_mul])) d
  replace k := (congrArg norm (g d)).trans_le (norm_mul_le_of_le (r₁ := 1) (by rw [norm_pow, n]; exact o _) k)
  rw [norm_mul, norm_pow, n, inv_pow, mul_one, inv_mul_le_one₀ (by positivity), coeff_map] at k
  grw [map_add, map_add, norm_add_le, MvPolynomial.coeff_coe, b j (v d), k, pow_le_pow_right₀ a (t d).le, mul_pow, ← pow_mul,
    ← le_self_pow₀ (a := 1 + B) (by linarith) d.degree.succ_ne_zero]
  nlinarith [one_le_pow₀ (n := W * (d.degree + 1)) a]

end Recursion
end Majorant

open Majorant in
theorem eisenstein_of_isAlgebraic {F : MvPowerSeries ι Qbar} (h : IsAlgebraic (MvPolynomial ι Qbar) F) : Eisenstein F := by
  classical
  have coe (a : MvPolynomial ι Qbar) : algebraMap _ (MvPowerSeries ι Qbar) a = a := rfl
  obtain ⟨p, z, n⟩ : ∃ p : Polynomial (MvPolynomial ι Qbar), p.aeval F = 0 ∧ p.derivative.aeval F ≠ 0 := by
    obtain ⟨p, n, e⟩ := h
    induction p using Polynomial.degree_lt_wf.induction with | _ p ih
    by_cases z : p.derivative.aeval F = 0; swap; exact ⟨p, e, z⟩
    refine ih _ (Polynomial.degree_derivative_lt n) (fun d => ?_) z
    rw [Polynomial.eq_C_of_derivative_eq_zero d] at n e
    exact n (by simpa [coe] using e)
  obtain ⟨w, pos, e, c, min⟩ := exists_weights ((ne_zero_iff_exists_coeff_ne_zero _).1 n)
  obtain ⟨u, y, rfl, o⟩ : ∃ u, ∃ y : MvPolynomial ι Qbar, F = u + y ∧ u ∈ heavy w (e.weight w + 2) :=
    ⟨_, truncFinset _ (Finsupp.finite_of_nat_weight_le w pos (e.weight w + 2)).toFinset F, (sub_add_cancel ..).symm, mem_eisensteinTheoremIdeal.2 fun d l => by simp [coeff_truncFinset, l.le]⟩
  obtain ⟨q, z, t⟩ : ∃ q : Polynomial (MvPolynomial ι Qbar), q.aeval u = monomial e 1 * u ∧ q.derivative.aeval u ∈ heavy w (e.weight w + 1) := by
    refine ⟨.C (.monomial e 1) * .X - .C (.C (coeff e (p.derivative.aeval (u + (y : MvPowerSeries ι Qbar))))⁻¹) * p.comp (.X + .C y),
      by simp [Polynomial.aeval_comp, coe, z], mem_eisensteinTheoremIdeal.2 fun d l => ?_⟩
    obtain rfl | k := eq_or_ne d e
    · simp [Polynomial.derivative_comp, Polynomial.aeval_comp, coe, inv_mul_cancel₀ c]
    · simp [Polynomial.derivative_comp, Polynomial.aeval_comp, coe, coeff_monomial_ne k, not_not.1 fun m => k (min d m (by omega))]
  have one : (q.coeff 1 : MvPowerSeries ι Qbar) ∈ heavy w (e.weight w + 1) := by
    rw [← q.derivative.divX_mul_X_add, map_add, map_mul, Polynomial.aeval_X, add_mem_cancel_left (Ideal.mul_mem_left _ _ (mem_heavy_of_le o (by omega)))] at t
    simpa [coe, Polynomial.coeff_derivative] using t
  have zero : (q.coeff 0 : MvPowerSeries ι Qbar) ∈ heavy w (2 * (e.weight w + 1)) := by
    rw [← q.divX_mul_X_add, ← q.divX.divX_mul_X_add] at z
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, coe, Polynomial.coeff_divX, add_mul, mul_assoc] at z
    rw [eq_sub_of_add_eq' z]
    exact sub_mem (mul_mem_eisensteinTheoremIdeal (j := e.weight w) (mem_eisensteinTheoremIdeal.2 fun d l => coeff_monomial_ne (by rintro rfl; simp at l) _) o (by omega))
      (add_mem (Ideal.mul_mem_left _ _ (mul_mem_eisensteinTheoremIdeal o o (by omega))) (mul_mem_eisensteinTheoremIdeal one o (by omega)))
  refine Recursion.eisenstein (w := w) (e := e) (α := Σ k : q.support, (q.coeff k).support) (D := fun x => x.2) (K := fun x => x.1) (c := fun x => (q.coeff x.1).coeff x.2)
    ⟨mem_heavy_of_le o (by omega), fun x => (Nat.add_sub_cancel' ?_).symm, ?_⟩ y
  · obtain ⟨⟨_ | _ | k, _⟩, d, m⟩ := x
    · simpa using mt (mem_eisensteinTheoremIdeal.1 zero d) (MvPolynomial.mem_support_iff.1 m)
    · have := mt (mem_eisensteinTheoremIdeal.1 one d) (MvPolynomial.mem_support_iff.1 m); simp; omega
    · exact le_add_left (Nat.mul_le_mul_right _ (by simp))
  rw [← z, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, Fintype.sum_sigma, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [(q.coeff k).as_sum, map_sum, Finset.sum_mul, ← Finset.sum_coe_sort]
  simp [coe]

end SteinbergForms.Abelian
