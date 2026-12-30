import Mathlib

namespace GaussianFoundations.SlidingFunctions.Relations
open Finset Polynomial Filter Topology IntermediateField
variable {𝕜 : Type} [NormedField 𝕜] [CharZero 𝕜]

variable (𝕜) in
def Normalised : Prop := ∀ n : ℤ, n ≠ 0 → 1 ≤ |(n : ℝ)| * ‖(n : 𝕜)‖

theorem normalised_complex : Normalised ℂ := fun n h => by
  rw [Complex.norm_intCast]; exact mod_cast one_le_mul_of_one_le_of_one_le (Int.one_le_abs h) (Int.one_le_abs h)

theorem normalised_padic {ℓ : ℕ} [p : Fact ℓ.Prime] : Normalised ℚ_[ℓ] := fun n h => by
  have := p.1.pos
  rw [Padic.norm_eq_zpow_neg_valuation (by simpa), Padic.valuation_intCast, zpow_neg, le_mul_inv_iff₀ (by positivity), one_mul]
  exact mod_cast Int.le_of_dvd (abs_pos.2 h) ((dvd_abs ..).2 (padicValInt_dvd (p := ℓ) n))

theorem Normalised.one_le (h : Normalised 𝕜) {K : IntermediateField ℚ 𝕜} [FiniteDimensional ℚ K] {y : K} {B : ℝ} (i : IsIntegral ℤ y) (n : y ≠ 0)
    (two : 2 ≤ B) (le : ∀ φ : K →+* ℂ, ‖φ y‖ ≤ B) : 1 ≤ B ^ (5 * Module.finrank ℚ K) * ‖y.1‖ := by
  have : NumberField K := {}
  have one : 1 ≤ B := by linarith
  obtain l | l := le_total 1 ‖y.1‖
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one) l
  set D := Module.finrank ℚ K
  set P := minpoly ℤ y
  have e : minpoly ℚ y = P.map _ := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i
  have small {a : ℕ} (l : a ≤ 2 ^ D) : a ≤ B ^ D := by grw [← two]; exact mod_cast l
  have b (j) : |(P.coeff j : ℝ)| ≤ B ^ D * B ^ D := by
    have := NumberField.Embeddings.coeff_bdd_of_norm_le le j
    rw [e, max_eq_left one] at this
    refine le_trans (by simp [Int.norm_eq_abs]) (this.trans (mul_le_mul_of_nonneg_left (small (Nat.choose_le_two_pow ..)) (by positivity)))
  have d : P.natDegree ≤ D := by rw [← (minpoly.monic i).natDegree_map (algebraMap ℤ ℚ), ← e]; exact minpoly.natDegree_le y
  have r : aeval y.1 P = 0 := by simpa [P] using aeval_algebraMap_apply 𝕜 y P
  rw [aeval_eq_sum_range, sum_range_succ', pow_zero, zsmul_one] at r
  have : ‖(P.coeff 0 : 𝕜)‖ ≤ B ^ D * (B ^ D * B ^ D * ‖y.1‖) := by
    rw [← neg_eq_of_add_eq_zero_right r, norm_neg]
    refine (norm_sum_le_of_le (n := fun _ => B ^ D * B ^ D * ‖y.1‖) _ fun j _ => ?_).trans ?_
    · grw [norm_zsmul_le, Int.norm_eq_abs, b, norm_pow, pow_le_of_le_one (norm_nonneg _) l (by simp)]
    · grw [sum_const, card_range, nsmul_eq_mul, small (d.trans D.lt_two_pow_self.le)]
  grw [h (P.coeff 0) (by simpa [e] using minpoly.coeff_zero_ne_zero (i.tower_top (A := ℚ)) n), this, b]
  exact le_of_eq (by ring)

theorem Normalised.liouville (h : Normalised 𝕜) {J : Type} [Fintype J] {w : J → 𝕜} (a : ∀ j, IsAlgebraic ℚ (w j)) :
    ∃ C : ℕ, ∀ᶠ H : ℝ in atTop, ∀ m : J → ℤ, (∀ j, |(m j : ℝ)| ≤ H) → H ^ C * ‖∑ j, m j * w j‖ < 1 → ∑ j, m j * w j = 0 := by
  classical
  let K := adjoin ℚ (.range w)
  have : FiniteDimensional ℚ K := finiteDimensional_adjoin (Set.forall_mem_range.2 fun j => (a j).isIntegral)
  let v (j) : K := ⟨w j, subset_adjoin _ _ ⟨j, rfl⟩⟩
  obtain ⟨d, d0, i⟩ := exists_integral_multiples ℤ ℚ (univ.image v)
  refine ⟨10 * Module.finrank ℚ K + 1, ?_⟩
  have : NumberField K := {}
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ‖(d : 𝕜)‖,
    eventually_all.2 fun φ : K →+* ℂ => eventually_ge_atTop (∑ j, ‖φ (d • v j)‖)] with H two big big' m le lt
  by_contra n
  have e : (∑ j, m j • d • v j).1 = d * ∑ j, m j * w j := by simp [v, mul_sum, mul_left_comm]
  have := h.one_le (y := ∑ j, m j • d • v j) (B := H * H) (.sum _ fun j _ => (i _ (by simp)).zsmul _)
    (fun z => by rw [z] at e; simp [d0, n] at e) (by nlinarith) fun φ => by
      grw [← mul_le_mul_of_nonneg_left (big' φ) (by linarith), mul_sum, map_sum]
      exact norm_sum_le_of_le _ fun j _ => by grw [map_zsmul, norm_zsmul_le, Int.norm_eq_abs, le]
  grw [e, norm_mul, big] at this
  exact lt.not_ge (this.trans_eq (by ring))

structure Low (s : ℕ) (B : ℝ) (P : ℤ[X]) : Prop where
  ne : P ≠ 0
  degree : P.natDegree ≤ s
  le (i) : |(P.coeff i : ℝ)| ≤ B

namespace Low
variable {s : ℕ} {B : ℝ} {P P' : ℤ[X]} {x y : ℂ} (h : Low s B P)
include h

theorem isAlgebraic (r : aeval x P = 0) : IsAlgebraic ℚ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨P, h.ne, r⟩

theorem one_le : 1 ≤ ‖(P.map (algebraMap ℤ ℂ)).leadingCoeff‖ := by
  rw [leadingCoeff_map_of_injective (RingHom.injective_int _), eq_intCast, Complex.norm_intCast]
  exact mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 h.ne)

theorem norm_root (r : aeval x P = 0) : ‖x‖ ≤ B + 1 := by
  lift B to NNReal using (abs_nonneg _).trans (h.le 0)
  refine (NNReal.coe_le_coe.2 (IsRoot.norm_lt_cauchyBound (p := P.map (algebraMap ℤ ℂ))
    ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 h.ne) ((eval_map_algebraMap ..).trans r)).le).trans ?_
  change cauchyBound _ ≤ B + 1
  refine add_le_add_left ((div_le_self (by simp) (by exact h.one_le)).trans (Finset.sup_le fun i _ => ?_)) _
  simpa [← NNReal.coe_le_coe, Int.norm_eq_abs] using h.le i

theorem exists_root {δ : ℝ} (one : 1 ≤ δ) (l : δ ^ s * ‖aeval x P‖ < 1) : ∃ y, aeval y P = 0 ∧ δ * dist x y < 1 := by
  by_contra! n
  set Q := P.map (algebraMap ℤ ℂ)
  rw [← eval_map_algebraMap, (IsAlgClosed.splits Q).eval_eq_prod_roots, norm_mul] at l
  have : 1 ≤ δ ^ Q.roots.card * ‖(Q.roots.map (x - ·)).prod‖ := by
    have := Multiset.one_le_prod (s := Q.roots.map fun y => δ * dist x y) (Multiset.forall_mem_map_iff.2 fun y m => n y (mem_aroots.1 m).2)
    rw [← normHom_apply, map_multiset_prod]
    simpa [dist_eq_norm] using this
  grw [← h.one_le, one_mul] at l
  exact l.not_ge (this.trans (by gcongr; exacts [(card_roots' Q).trans (natDegree_map_le.trans h.degree)]))

theorem finrank_le (r : aeval x P = 0) : Module.finrank ℚ ℚ⟮x⟯ ≤ s :=
  (adjoin.finrank (h.isAlgebraic r).isIntegral).trans_le <| (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ x
    ((Polynomial.map_ne_zero_iff (RingHom.injective_int _)).2 h.ne) ((aeval_map_algebraMap ℚ ..).trans r))).trans (natDegree_map_le.trans h.degree)

theorem separated (h' : Low s B P') (two : 2 ≤ B) (r : aeval x P = 0) (r' : aeval y P' = 0) (n : x ≠ y) : 1 ≤ B ^ (25 * s * s + 2) * dist x y := by
  have := adjoin.finiteDimensional (h.isAlgebraic r).isIntegral
  have := adjoin.finiteDimensional (h'.isAlgebraic r').isIntegral
  have d := (finrank_sup_le ℚ⟮x⟯ ℚ⟮y⟯).trans (Nat.mul_le_mul (h.finrank_le r) (h'.finrank_le r'))
  let K := ℚ⟮x⟯ ⊔ ℚ⟮y⟯
  let a : K := ⟨x, le_sup_left (b := ℚ⟮y⟯) (mem_adjoin_simple_self ℚ x)⟩
  let b : K := ⟨y, le_sup_right (a := ℚ⟮x⟯) (mem_adjoin_simple_self ℚ y)⟩
  have ra : aeval a P = 0 := Subtype.ext ((aeval_algebraMap_apply ℂ a P).symm.trans r)
  have rb : aeval b P' = 0 := Subtype.ext ((aeval_algebraMap_apply ℂ b P').symm.trans r')
  have l (z : ℂ) : ‖P.leadingCoeff • P'.leadingCoeff • z‖ ≤ B * (B * ‖z‖) := by
    grw [norm_zsmul_le, norm_zsmul_le]; gcongr; exacts [h.le _, h'.le _]
  refine (normalised_complex.one_le (y := P.leadingCoeff • P'.leadingCoeff • (a - b)) (B := B ^ 5) ?_
    (by simp [h.ne, h'.ne, sub_eq_zero, a, b, n]) (two.trans (le_self_pow₀ (by linarith) (by simp))) fun φ => ?_).trans ?_
  · rw [smul_sub, smul_sub, smul_comm]
    exact ((isIntegral_leadingCoeff_smul _ _ ra).zsmul _).sub ((isIntegral_leadingCoeff_smul _ _ rb).zsmul _)
  · have e {z : K} {P : ℤ[X]} (r : aeval z P = 0) : aeval (φ z) P = 0 := (aeval_algHom_apply φ.toIntAlgHom z P).trans (by simp [r])
    grw [map_zsmul, map_zsmul, l, map_sub, norm_sub_le, h.norm_root (e ra), h'.norm_root (e rb)]
    calc _ ≤ B * (B * (2 * 2 * B)) := by gcongr; linarith
      _ ≤ B * (B * (B * B * B)) := by gcongr
      _ = _ := by ring
  · refine (mul_le_mul (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (Nat.mul_le_mul_left 5 d)) (l (x - y)) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [dist_eq_norm]; ring

end Low

theorem gelfond {s : ℕ} {B : ℝ} {x : ℂ} (two : 2 ≤ B) (h : ∀ C : ℕ, ∀ᶠ N : ℕ in atTop, ∃ P, Low s (B ^ N) P ∧ (B ^ N) ^ C * ‖aeval x P‖ < 1) :
    IsAlgebraic ℚ x := by
  have one : 1 ≤ B := by linarith
  let C := 25 * s * s + 2
  obtain ⟨N₀, h⟩ := eventually_atTop.1 (h ((2 * C + 1) * s))
  have roots (N : ℕ) : ∃ P y, Low s (B ^ (N + N₀ + 1)) P ∧ aeval y P = 0 ∧ (B ^ (N + N₀ + 1)) ^ (2 * C + 1) * dist x y < 1 := by
    obtain ⟨P, l, e⟩ := h (N + N₀ + 1) (by omega)
    rw [pow_mul] at e
    obtain ⟨y, r⟩ := l.exists_root (one_le_pow₀ (one_le_pow₀ one)) e
    exact ⟨P, y, l, r⟩
  choose P y l r near using roots
  have near' {N j} (l : j ≤ (N + N₀ + 1) * (2 * C + 1)) : B ^ j * dist x (y N) < 1 := lt_of_le_of_lt (by rw [← pow_mul]; gcongr) (near N)
  have e (N) : y N = y 0 := by
    induction N with | zero => rfl | succ N ih
    refine ih ▸ by_contra fun n => ?_
    have s : (1 : ℝ) ≤ _ ^ C * _ := (l (N + 1)).separated ⟨(l N).1, (l N).2, fun i => ((l N).3 i).trans (pow_le_pow_right₀ one (by omega))⟩
      (two.trans (le_self_pow₀ one (by simp))) (r _) (r N) n
    have t {M} (l : N ≤ M) : (B ^ (N + 1 + N₀ + 1)) ^ C * 2 * dist x (y M) < 1 := by
      refine lt_of_le_of_lt ?_ (near' (N := M) (j := (N + 1 + N₀ + 1) * C + 1) (by nlinarith [C.zero_le]))
      rw [pow_succ _ (_ * C), pow_mul]; gcongr
    grw [dist_triangle_left _ _ x] at s
    linarith [t le_rfl, t (N.le_add_right 1)]
  suffices x = y 0 from this ▸ (l 0).isAlgebraic (r 0)
  by_contra n
  obtain ⟨N, big⟩ := (((tendsto_pow_atTop_atTop_of_one_lt (r := B) (by linarith)).atTop_mul_const (dist_pos.2 n)).eventually_ge_atTop 1).exists
  exact big.not_gt (e N ▸ near' (by nlinarith [C.zero_le]))

end GaussianFoundations.SlidingFunctions.Relations
