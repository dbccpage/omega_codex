import Mathlib

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix

namespace SectionsAndComplements.Close.Two

theorem simple (V : Submodule ℂ (Fin 2 → ℂ)) {e a b : ℂ} (e0 : e ≠ 0) (a0 : a ≠ 0) (b0 : b ≠ 0) (h : ∀ x ∈ V, ![e * x 0, -(e * x 1)] ∈ V)
    (h' : ∀ x ∈ V, ![b * x 1, a * x 0] ∈ V) : V = ⊥ ∨ V = ⊤ := by
  have key (x) (m : x ∈ V) (n : x 0 ≠ 0) : V = ⊤ := by
    have p : (2 * e * x 0) • (![1, 0] : Fin 2 → ℂ) = e • x + ![e * x 0, -(e * x 1)] :=
      funext (Fin.forall_fin_two.2 ⟨show 2 * e * x 0 * 1 = e * x 0 + e * x 0 by ring, show 2 * e * x 0 * 0 = e * x 1 + -(e * x 1) by ring⟩)
    have one : (![1, 0] : Fin 2 → ℂ) ∈ V := (V.smul_mem_iff (mul_ne_zero (mul_ne_zero two_ne_zero e0) n)).1 (by
      rw [p]
      exact V.add_mem (V.smul_mem e m) (h x m))
    refine eq_top_iff.2 fun y _ => ?_
    have q : y = y 0 • (![1, 0] : Fin 2 → ℂ) + (y 1 / a) • ![b * 0, a * 1] :=
      funext (Fin.forall_fin_two.2 ⟨show y 0 = y 0 * 1 + y 1 / a * (b * 0) by ring, show y 1 = y 0 * 0 + y 1 / a * (a * 1) by
        rw [mul_zero, zero_add, mul_one, div_mul_cancel₀ _ a0]⟩)
    rw [q]
    exact V.add_mem (V.smul_mem _ one) (V.smul_mem _ (h' _ one))
  refine or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨x, m, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  by_cases z : x 0 = 0
  · exact key _ (h' x m) (mul_ne_zero b0 fun z' => x0 (funext (Fin.forall_fin_two.2 ⟨z, z'⟩)))
  · exact key x m z

theorem exists_sign {K : Type} [Field K] {x y : K} (h : x ^ 2 = y ^ 2) : ∃ e : ℤ, e * e = 1 ∧ x = e * y :=
  (sq_eq_sq_iff_eq_or_eq_neg.1 h).elim (fun z => ⟨1, rfl, by simpa using z⟩) fun z => ⟨-1, rfl, by simpa using z⟩

theorem near {R : Type} [CommRing R] {P : Ideal R} {p s : R} (m : p ∈ P ∧ p ∉ P ^ 2) (h : s - p ∈ P ^ 2) : s ∈ P ∧ s ∉ P ^ 2 :=
  ⟨by simpa using P.add_mem (Ideal.pow_le_self two_ne_zero h) m.1, fun n => m.2 (by simpa using (P ^ 2).sub_mem n h)⟩

variable {F : Type} [Field F] [NumberField F]

theorem exists_element {P Q : HeightOneSpectrum (𝓞 F)} (ne : P ≠ Q) : ∃ t : 𝓞 F, (t ∈ P.asIdeal ∧ t ∉ P.asIdeal ^ 2) ∧ (1 - t ∈ Q.asIdeal ∧ 1 - t ∉ Q.asIdeal ^ 2) := by
  obtain ⟨p, a, a'⟩ := P.asIdeal.exists_mem_pow_notMem_pow_succ P.ne_bot P.isPrime.ne_top 1
  obtain ⟨q, b, b'⟩ := Q.asIdeal.exists_mem_pow_notMem_pow_succ Q.ne_bot Q.isPrime.ne_top 1
  obtain ⟨i, hi, j, hj, e⟩ := Ideal.isCoprime_iff_exists.1 (P.isCoprime_pow_of_ne Q ne 2 2)
  rw [pow_one] at a b
  refine ⟨p + (1 - q - p) * i, near ⟨a, a'⟩ ?_, near ⟨b, b'⟩ ?_⟩
  · rw [add_sub_cancel_left]
    exact Ideal.mul_mem_left _ _ hi
  · rw [show 1 - (p + (1 - q - p) * i) - q = (1 - q - p) * j by linear_combination (p + q - 1) * e]
    exact Ideal.mul_mem_left _ _ hj

theorem exists_neg {P : HeightOneSpectrum (𝓞 F)} {s : 𝓞 F} (m : s ∈ P.asIdeal ∧ s ∉ P.asIdeal ^ 2) {x : AlgebraicClosure F} (e : x ^ 2 = algebraMap F _ (algebraMap _ F s)) :
    x ≠ 0 ∧ (∀ σ : Gal(AlgebraicClosure F/F), σ x = x ∨ σ x = -x) ∧ ∃ σ : Gal(AlgebraicClosure F/F), σ x = -x := by
  have out : x ∉ Set.range (algebraMap F (AlgebraicClosure F)) := by
    rintro ⟨y, rfl⟩
    have e : y ^ 2 = algebraMap _ F s := (algebraMap F (AlgebraicClosure F)).injective ((map_pow _ _ _).trans e)
    obtain ⟨z, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := 𝓞 F) (x := y) two_pos (by
      rw [e]
      exact isIntegral_algebraMap)
    obtain rfl : z ^ 2 = s := IsFractionRing.injective (𝓞 F) F ((map_pow _ _ _).trans e)
    exact m.2 (Ideal.pow_mem_pow (P.isPrime.mem_of_pow_mem 2 m.1) 2)
  have sign (σ : Gal(AlgebraicClosure F/F)) : σ x = x ∨ σ x = -x := sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, e, AlgEquiv.commutes])
  exact ⟨fun z => out ⟨0, by rw [z, map_zero]⟩, sign, by_contra fun h => out ((InfiniteGalois.mem_range_algebraMap_iff_fixed x).2 fun σ => (sign σ).resolve_right fun y => h ⟨σ, y⟩)⟩

theorem exists_irreducible {P Q : HeightOneSpectrum (𝓞 F)} (ne : P ≠ Q) : ∃ r : Gal(AlgebraicClosure F/F) →ₜ* GL (Fin 2) ℂ,
    ∀ V : Submodule ℂ (Fin 2 → ℂ), (∀ g, ∀ x ∈ V, (r g).1.mulVec x ∈ V) → V = ⊥ ∨ V = ⊤ := by
  obtain ⟨t, tP, tQ⟩ := exists_element ne
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) (algebraMap _ F t)) two_pos
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (1 + u) two_pos
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (1 - u) two_pos
  obtain ⟨u0, su, σ, hσ⟩ := exists_neg tP hu
  obtain ⟨d0, -, σ₁, h₁⟩ := exists_neg tQ (x := v * w) (by
    rw [map_sub, map_sub, map_one, map_one, ← hu, mul_pow, hv, hw]
    ring)
  obtain ⟨-, -, σ₂, h₂⟩ := exists_neg (near (s := t * (1 - t)) tP (by
      rw [show t * (1 - t) - t = -t ^ 2 by ring]
      exact neg_mem (Ideal.pow_mem_pow tP.1 2))) (x := u * (v * w)) (by
    rw [map_mul, map_mul, map_sub, map_sub, map_one, map_one, ← hu, mul_pow, mul_pow, hv, hw]
    ring)
  obtain ⟨τ, τu, τd⟩ : ∃ τ : Gal(AlgebraicClosure F/F), τ u = u ∧ τ (v * w) = -(v * w) := by
    rw [map_mul] at h₂
    rcases su σ₁ with a | a
    · exact ⟨σ₁, a, h₁⟩
    rcases su σ₂ with b | b
    · exact ⟨σ₂, b, mul_left_cancel₀ u0 (by rw [mul_neg, ← h₂, b])⟩
    have c : σ₂ (v * w) = v * w := mul_left_cancel₀ u0 (neg_injective (by rw [← h₂, b, neg_mul]))
    exact ⟨σ₁ * σ₂, by rw [AlgEquiv.mul_apply, b, map_neg, a, neg_neg], by rw [AlgEquiv.mul_apply, c, h₁]⟩
  have fixes (g : Gal(AlgebraicClosure F/F)) (h : g u = u) : g v ^ 2 = v ^ 2 ∧ g w ^ 2 = w ^ 2 :=
    ⟨by rw [← map_pow, hv, map_add, map_one, h], by rw [← map_pow, hw, map_sub, map_one, h]⟩
  have swaps (g : Gal(AlgebraicClosure F/F)) (h : g u = -u) : g v ^ 2 = w ^ 2 ∧ g w ^ 2 = v ^ 2 :=
    ⟨by rw [← map_pow, hv, hw, map_add, map_one, h, sub_eq_add_neg], by rw [← map_pow, hv, hw, map_sub, map_one, h, sub_neg_eq_add]⟩
  have v0 := left_ne_zero_of_mul d0
  have w0 := right_ne_zero_of_mul d0
  obtain ⟨e, ee, τv⟩ := exists_sign (fixes τ τu).1
  have ee' : (e : AlgebraicClosure F) * e = 1 := by exact_mod_cast ee
  have τw : τ w = -e * w := mul_left_cancel₀ v0 (by
    rw [map_mul, τv] at τd
    linear_combination (e : AlgebraicClosure F) * τd - v * τ w * ee')
  have ind (a b : ℤ) (h : a * v + b * w = 0) : a = 0 ∧ b = 0 := by
    have h' := congrArg τ h
    rw [map_add, map_mul, map_mul, map_intCast, map_intCast, τv, τw, map_zero] at h'
    have p : (a : AlgebraicClosure F) * v = 0 := by linear_combination h / 2 + (e : AlgebraicClosure F) / 2 * h' - (a * v - b * w) / 2 * ee'
    rw [p, zero_add] at h
    exact ⟨Int.cast_eq_zero.1 ((mul_eq_zero.1 p).resolve_right v0), Int.cast_eq_zero.1 ((mul_eq_zero.1 h).resolve_right w0)⟩
  have ex (g : Gal(AlgebraicClosure F/F)) : ∃ M : Matrix (Fin 2) (Fin 2) ℤ, g v = M 0 0 * v + M 1 0 * w ∧ g w = M 0 1 * v + M 1 1 * w := by
    rcases su g with h | h
    · obtain ⟨a, -, x⟩ := exists_sign (fixes g h).1
      obtain ⟨b, -, y⟩ := exists_sign (fixes g h).2
      exact ⟨!![a, 0; 0, b], x.trans (by simp), y.trans (by simp)⟩
    · obtain ⟨a, -, x⟩ := exists_sign (swaps g h).1
      obtain ⟨b, -, y⟩ := exists_sign (swaps g h).2
      exact ⟨!![0, b; a, 0], x.trans (by simp), y.trans (by simp)⟩
  choose M m m' using ex
  have uniq (g) (N : Matrix (Fin 2) (Fin 2) ℤ) (n : g v = N 0 0 * v + N 1 0 * w) (n' : g w = N 0 1 * v + N 1 1 * w) : M g = N := by
    obtain ⟨a, b⟩ := ind (M g 0 0 - N 0 0) (M g 1 0 - N 1 0) (by
      push_cast
      linear_combination n - m g)
    obtain ⟨c, d⟩ := ind (M g 0 1 - N 0 1) (M g 1 1 - N 1 1) (by
      push_cast
      linear_combination n' - m' g)
    exact Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨sub_eq_zero.1 a, sub_eq_zero.1 c⟩, Fin.forall_fin_two.2 ⟨sub_eq_zero.1 b, sub_eq_zero.1 d⟩⟩)
  have mul (g h) : M (g * h) = M g * M h := by
    refine uniq _ _ ?_ ?_ <;> rw [AlgEquiv.mul_apply] <;> simp only [m, m', map_add, map_mul, map_intCast, mul_apply, Fin.sum_univ_two] <;> push_cast <;> ring
  have one (g) (a : g v = v) (b : g w = w) : M g = 1 := uniq g 1 (a.trans (by simp)) (b.trans (by simp))
  let r := ((Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp ⟨⟨M, one 1 rfl rfl⟩, mul⟩).toHomUnits
  have fix (x) : ∀ᶠ g : Gal(AlgebraicClosure F/F) in nhds 1, g x = x := (stabilizer_isOpen_of_isIntegral (K := F) x).mem_nhds rfl
  refine ⟨⟨r, continuous_of_continuousAt_one r ((continuousAt_const (y := 1)).congr ?_)⟩, fun V h => ?_⟩
  · filter_upwards [fix v, fix w] with g a b
    refine Units.ext ?_
    show 1 = (Int.castRingHom ℂ).mapMatrix (M g)
    rw [one g a b, map_one]
  have H (g) (x) (j : x ∈ V) : ![M g 0 0 * x 0 + M g 0 1 * x 1, M g 1 0 * x 0 + M g 1 1 * x 1] ∈ V := by
    have : (r g).1.mulVec x = ![M g 0 0 * x 0 + M g 0 1 * x 1, M g 1 0 * x 0 + M g 1 1 * x 1] :=
      funext (Fin.forall_fin_two.2 ⟨Fin.sum_univ_two fun i => (M g 0 i : ℂ) * x i, Fin.sum_univ_two fun i => (M g 1 i : ℂ) * x i⟩)
    rw [← this]
    exact h g x j
  obtain ⟨a, aa, σv⟩ := exists_sign (swaps σ hσ).1
  obtain ⟨b, bb, σw⟩ := exists_sign (swaps σ hσ).2
  have n0 {c : ℤ} (y : c * c = 1) : (c : ℂ) ≠ 0 := Int.cast_ne_zero.2 (left_ne_zero_of_mul_eq_one y)
  refine simple V (n0 ee) (n0 aa) (n0 bb) (fun x j => ?_) fun x j => ?_
  · simpa [uniq τ !![e, 0; 0, -e] (τv.trans (by simp)) (τw.trans (by simp))] using H τ x j
  · simpa [uniq σ !![0, b; a, 0] (σv.trans (by simp)) (σw.trans (by simp))] using H σ x j

end SectionsAndComplements.Close.Two
