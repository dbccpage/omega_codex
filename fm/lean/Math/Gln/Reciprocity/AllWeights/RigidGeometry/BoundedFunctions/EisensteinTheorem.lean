import Gln.Reciprocity.AllWeights.RigidGeometry.BoundedFunctions.Basic

noncomputable section

open PowerSeries

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p


namespace Eisenstein

def lowIn {K : Type*} [CommRing K] (S : Subring K) (n : ℕ) : Subring K⟦X⟧ where
  carrier := {h | ∀ k < n, coeff k h ∈ S}
  mul_mem' := by
    intro u v hu hv k hk
    rw [coeff_mul]
    refine S.sum_mem fun ij hij => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    exact S.mul_mem (hu _ (by omega)) (hv _ (by omega))
  one_mem' := by
    intro k _
    rw [coeff_one]
    split_ifs
    exacts [S.one_mem, S.zero_mem]
  add_mem' := by
    intro u v hu hv k hk
    rw [map_add]
    exact S.add_mem (hu k hk) (hv k hk)
  zero_mem' := by
    intro k _
    rw [map_zero]
    exact S.zero_mem
  neg_mem' := by
    intro u hu k hk
    rw [map_neg]
    exact S.neg_mem (hu k hk)

theorem coeff_mul_mem {K : Type*} [CommRing K] {S : Subring K} {n : ℕ} {u v : K⟦X⟧}
    (hu : u ∈ lowIn S n) (hv : v ∈ lowIn S n) (u0 : coeff 0 u = 0) (v0 : coeff 0 v = 0) :
    coeff n (u * v) ∈ S := by
  rw [coeff_mul]
  refine S.sum_mem fun ij hij => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
  by_cases h1 : ij.1 = 0
  · rw [h1, u0, zero_mul]; exact S.zero_mem
  by_cases h2 : ij.2 = 0
  · rw [h2, v0, mul_zero]; exact S.zero_mem
  exact S.mul_mem (hu _ (by omega)) (hv _ (by omega))

theorem coeff_mem_of_root {K : Type*} [CommRing K] (S : Subring K) {g : K⟦X⟧} (a : ℕ → K⟦X⟧) (N : ℕ)
    (g0 : constantCoeff g = 0) (ha : ∀ i k, coeff k (a i) ∈ S) (a1 : constantCoeff (a 1) = 1)
    (root : ∑ i ∈ Finset.range (N + 2), a i * g ^ i = 0) (n : ℕ) : coeff n g ∈ S := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hg : g ∈ lowIn S n := ih
  have ha' : ∀ i, a i ∈ lowIn S n := fun i k _ => ha i k
  set u : K⟦X⟧ := ∑ i ∈ Finset.range (N + 1), a (i + 1) * g ^ i - 1 with hu
  have humem : u ∈ lowIn S n :=
    sub_mem (sum_mem fun i _ => mul_mem (ha' _) (pow_mem hg _)) (one_mem _)
  have u0 : coeff 0 u = 0 := by
    rw [hu, Finset.sum_range_succ']
    simp [g0, a1]
  have key : g = -(a 0) - u * g := by
    rw [Finset.sum_range_succ'] at root
    have : ∑ i ∈ Finset.range (N + 1), a (i + 1) * g ^ (i + 1)
        = (∑ i ∈ Finset.range (N + 1), a (i + 1) * g ^ i) * g := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this] at root
    rw [hu]
    linear_combination root
  have := coeff_mul_mem humem hg u0 (by simpa using g0)
  rw [key, map_sub, map_neg]
  exact S.sub_mem (S.neg_mem (ha 0 n)) this

variable (p) in
def ball : Subring 𝕂 where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := by
    intro x y hx hy
    change ‖x * y‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) hy
  one_mem' := by change ‖(1 : 𝕂)‖ ≤ 1; rw [norm_one]
  add_mem' := by
    intro x y hx hy
    exact (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  zero_mem' := by change ‖(0 : 𝕂)‖ ≤ 1; rw [norm_zero]; exact zero_le_one
  neg_mem' := by
    intro x hx
    change ‖-x‖ ≤ 1
    rwa [norm_neg]

theorem norm_p_lt_one : ‖(p : 𝕂)‖ < 1 := by
  have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [map_natCast] at h
  rw [h]
  exact Padic.norm_p_lt_one

theorem exists_field_bound (Q : Polynomial (Polynomial 𝕂)) (x : 𝕂) :
    ∃ (E : IntermediateField ℚ_[p] 𝕂) (B : ℝ), FiniteDimensional ℚ_[p] E ∧ x ∈ E ∧ 0 ≤ B ∧
      ∀ i k, (Q.coeff i).coeff k ∈ E ∧ ‖(Q.coeff i).coeff k‖ ≤ B := by
  classical
  let s : Finset 𝕂 := insert x (insert 0 (Q.support.biUnion fun i => (Q.coeff i).coeffs))
  have hs : ∀ i k, (Q.coeff i).coeff k ∈ s := by
    intro i k
    by_cases h : (Q.coeff i).coeff k = 0
    · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, ?_, ?_⟩))
    · rw [Polynomial.mem_support_iff]
      intro h0
      exact h (by rw [h0, Polynomial.coeff_zero])
    · exact Polynomial.coeff_mem_coeffs h
  refine ⟨IntermediateField.adjoin ℚ_[p] (s : Set 𝕂), ∑ y ∈ s, ‖y‖, ?_, ?_, ?_, fun i k => ⟨?_, ?_⟩⟩
  · exact IntermediateField.finiteDimensional_adjoin fun y _ =>
      (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  · exact IntermediateField.subset_adjoin _ _ (Finset.mem_insert_self _ _)
  · exact Finset.sum_nonneg fun y _ => norm_nonneg y
  · exact IntermediateField.subset_adjoin _ _ (hs i k)
  · exact Finset.single_le_sum (fun y _ => norm_nonneg y) (hs i k)

theorem of_constantCoeff_zero {h : 𝕂⟦X⟧} (h0 : constantCoeff h = 0) {Q : Polynomial (Polynomial 𝕂)}
    (root : Q.eval₂ Polynomial.coeToPowerSeries.ringHom h = 0) (simple : (Q.coeff 1).coeff 0 ≠ 0)
    (x : 𝕂) : ∃ m : ℕ, ∀ m' ≥ m, IsBounded (rescale ((p : 𝕂) ^ m') (h + C x)) := by
  obtain ⟨E, B, hE, hx, hB, hQ⟩ := exists_field_bound Q x
  set δ := (Q.coeff 1).coeff 0 with hδ
  have δpos : 0 < ‖δ‖ := norm_pos_iff.2 simple
  have hp0 : (p : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp1 : ‖(p : 𝕂)‖ < 1 := norm_p_lt_one
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ‖δ‖ / (B + 1) by positivity) hp1
  rw [lt_div_iff₀ (by positivity)] at hn
  refine ⟨2 * n, fun m hm => ?_⟩
  rw [Polynomial.eval₂_eq_sum_range' _ (show Q.natDegree < Q.natDegree + 2 by omega)] at root
  have q0 : (Q.coeff 0).coeff 0 = 0 := by
    have := congrArg constantCoeff root
    rw [Finset.sum_range_succ'] at this
    simpa [h0] using this
  set l : 𝕂 := (p : 𝕂) ^ n with hl
  set μ : 𝕂 := (p : 𝕂) ^ m with hμ
  have l0 : l ≠ 0 := pow_ne_zero _ hp0
  have lE : l ∈ E := pow_mem (natCast_mem E p) _
  have μE : μ ∈ E := pow_mem (natCast_mem E p) _
  have lpos : 0 < ‖l‖ := norm_pos_iff.2 l0
  have l1 : ‖l‖ ≤ 1 := by rw [hl, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hp1.le
  have lB : ‖l‖ * B ≤ ‖δ‖ := by
    rw [← norm_pow] at hn
    nlinarith
  have small : ∀ i k : ℕ, 2 ≤ i ∨ 1 ≤ k → ‖l ^ i * μ ^ k‖ ≤ ‖l‖ * ‖l‖ := by
    intro i k hik
    rw [← norm_mul, hl, hμ, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, norm_pow, norm_pow]
    refine pow_le_pow_of_le_one (norm_nonneg _) hp1.le ?_
    rcases hik with hi | hk
    · nlinarith [Nat.zero_le (m * k), Nat.mul_le_mul_left n hi]
    · nlinarith [Nat.zero_le (n * i), Nat.mul_le_mul_left m hk]
  let g : 𝕂⟦X⟧ := C l⁻¹ * rescale μ h
  let a : ℕ → 𝕂⟦X⟧ := fun i => C (l ^ i / (l * δ)) * rescale μ (Q.coeff i : 𝕂⟦X⟧)
  have hg : rescale μ h = C l * g := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ l0, map_one, one_mul]
  have hac : ∀ i k, coeff k (a i) = l ^ i * μ ^ k * (Q.coeff i).coeff k / (l * δ) := by
    intro i k
    simp only [a, coeff_C_mul, coeff_rescale, Polynomial.coeff_coe]
    ring
  have a1 : coeff 0 (a 1) = 1 := by
    rw [hac, ← hδ]
    field_simp
  have key : ∀ k, coeff k g ∈ E.toSubfield.toSubring ⊓ ball p := by
    refine coeff_mem_of_root _ a Q.natDegree ?_ (fun i k => ⟨?_, ?_⟩) (by simpa using a1) ?_
    · rw [← coeff_zero_eq_constantCoeff_apply] at h0 ⊢
      simp only [g, coeff_C_mul, coeff_rescale, h0, mul_zero]
    · change coeff k (a i) ∈ E
      rw [hac]
      exact div_mem (mul_mem (mul_mem (pow_mem lE _) (pow_mem μE _)) (hQ i k).1)
        (mul_mem lE (hQ 1 0).1)
    · change ‖coeff k (a i)‖ ≤ 1
      by_cases hik : 2 ≤ i ∨ 1 ≤ k
      · rw [hac, norm_div, norm_mul, norm_mul l δ, div_le_one (by positivity)]
        calc ‖l ^ i * μ ^ k‖ * ‖(Q.coeff i).coeff k‖ ≤ ‖l‖ * ‖l‖ * B :=
              mul_le_mul (small i k hik) (hQ i k).2 (norm_nonneg _) (by positivity)
          _ = ‖l‖ * (‖l‖ * B) := by ring
          _ ≤ ‖l‖ * ‖δ‖ := mul_le_mul_of_nonneg_left lB lpos.le
      · obtain rfl : k = 0 := by omega
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · rw [hac, q0]; simp
        · rw [a1, norm_one]
    · have := congrArg (fun u => C (l * δ)⁻¹ * rescale μ u) root
      simp only [map_sum, map_zero, mul_zero, Finset.mul_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul (rescale μ), map_pow, hg, Polynomial.coeToPowerSeries.ringHom_apply]
      simp only [a, div_eq_mul_inv]
      rw [map_mul C (l ^ i), map_pow]
      ring
  have hc : ∀ k, coeff k (rescale μ (h + C x)) = l * coeff k g + if k = 0 then x else 0 := by
    intro k
    rw [map_add, map_add, hg, coeff_C_mul, coeff_rescale, coeff_C]
    split_ifs with hk
    · rw [hk, pow_zero, one_mul]
    · rw [mul_zero]
  refine ⟨⟨E, hE, fun k => ?_⟩, 1 + ‖x‖, fun k => ?_⟩
  · rw [hc]
    refine add_mem (mul_mem lE (key k).1) ?_
    split_ifs
    exacts [hx, zero_mem _]
  · rw [hc]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_one₀ l1 (norm_nonneg _) (key k).2
    · split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _

end Eisenstein

theorem exists_isBounded_rescale {f : 𝕂⟦X⟧} {P : Polynomial (Polynomial 𝕂)}
    (root : P.eval₂ Polynomial.coeToPowerSeries.ringHom f = 0)
    (simple : (Polynomial.derivative P).eval₂ (Polynomial.evalRingHom 0) (constantCoeff f) ≠ 0) :
    ∃ m : ℕ, ∀ m' ≥ m, IsBounded (rescale ((p : 𝕂) ^ m') f) := by
  have hf : f = (f - C (constantCoeff f)) + C (constantCoeff f) := by ring
  rw [hf]
  refine Eisenstein.of_constantCoeff_zero (Q := Polynomial.taylor (Polynomial.C (constantCoeff f)) P)
    (by simp) ?_ ?_ _
  · rw [Polynomial.taylor_apply, Polynomial.eval₂_comp, Polynomial.eval₂_add, Polynomial.eval₂_X,
      Polynomial.eval₂_C, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, ← hf, root]
  · rw [Polynomial.taylor_coeff_one, Polynomial.coeff_zero_eq_eval_zero]
    have := Polynomial.hom_eval₂ (Polynomial.derivative P) (RingHom.id _) (Polynomial.evalRingHom (0 : 𝕂))
      (Polynomial.C (constantCoeff f))
    rw [Polynomial.eval₂_id, RingHom.comp_id, Polynomial.coe_evalRingHom, Polynomial.eval_C] at this
    rwa [this]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
