import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.IntegralMatrices
import Mathlib.LinearAlgebra.Lagrange

noncomputable section

namespace SteinbergForms.Local.Lengths

open SteinbergRankThree SteinbergRankThree.Half Polynomial Finset
open Lagrange (nodal)
open SteinbergRankThree.Datum (ℓ)
open scoped Nat

section
variable {A l m : Type} [CommRing A]

theorem pow_le_span {I : Ideal A} {c : A} {y : l → A} (h : ∀ k, I ≤ .span {y k} ⊔ .span {c}) (m : c ∈ I) (s : Finset l) (j : ℕ) :
    I ^ (#s + j) ≤ .span {∏ k ∈ s, y k} ⊔ .span {c} ^ j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s _ ih =>
    have key (n : ℕ) : I ^ (n + 1) ≤ .span {y k} * I ^ n ⊔ .span {c} ^ (n + 1) := by
      induction n with
      | zero => simpa using h k
      | succ n ih =>
        rw [pow_succ' I (n + 1)]
        refine (Ideal.mul_mono_left (h k)).trans ((Ideal.sup_mul ..).trans_le (sup_le le_sup_left ((Ideal.mul_mono_right ih).trans ?_)))
        rw [Ideal.mul_sup, ← pow_succ', mul_left_comm, pow_succ' I]
        gcongr; exact (Ideal.span_singleton_le_iff_mem _).2 m
    rw [card_cons, add_right_comm, prod_cons, ← Ideal.span_singleton_mul_span_singleton]
    refine (key _).trans (sup_le ((Ideal.mul_mono_right ih).trans ?_) (le_sup_of_le_right (Ideal.pow_le_pow_right (by omega))))
    rw [Ideal.mul_sup]; exact sup_le_sup_left (Ideal.mul_le_inf.trans inf_le_right) _

variable [Fintype l] [Fintype m]

theorem exists_nodal_eq {c : A} {u : l → A} {x : m → A} (h : ∀ k, c ∣ u k) (k : ∀ k, c ∣ x k) {L j : ℕ} (e : Fintype.card l = L * Fintype.card m + j) :
    ∃ F G, F * nodal univ x ^ L + G * C (c ^ j) = nodal univ u := by
  have a : nodal univ u ∈ Ideal.span {X, C c} ^ Fintype.card l := by
    rw [← card_univ, ← prod_const]
    exact Ideal.prod_mem_prod fun k _ => let ⟨d, e⟩ := h k; Ideal.mem_span_pair.2 ⟨1, -C d, by rw [e, C_mul]; ring⟩
  have b := pow_le_span (I := .span {X, C c}) (c := C c) (y := fun p : Fin L × m => X - C (x p.2)) (fun p => by
    obtain ⟨d, e⟩ := k p.2
    rw [← Ideal.span_insert, Ideal.span_le, Set.pair_subset_iff]
    exact ⟨Ideal.mem_span_pair.2 ⟨1, C d, by rw [e, C_mul]; ring⟩, Ideal.subset_span (by simp)⟩) (Ideal.subset_span (by simp)) univ j
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin, ← e, Fintype.prod_prod_type, prod_const, Ideal.span_singleton_pow, ← Ideal.span_insert] at b
  rw [C_pow]; exact Ideal.mem_span_pair.1 (b a)

theorem exists_piece {ψ Φ F G : A[X]} {c x : A} {q L : ℕ} (h : ψ.Monic) (k : Φ.Monic) (e : F * ψ ^ L + G * C c = Φ) (l : q < L) (z : ψ.eval x = 0) :
    ∃ (s : Finset ℕ) (w : ℕ → A), ∀ f : A[X], c ∣ f.eval x - ∑ d ∈ s, w d * (ψ ^ q * f %ₘ Φ).coeff d := by
  let μ : A[X] →ₗ[A] A := ⟨⟨fun f => (f /ₘ ψ ^ q).eval x, by simp [add_divByMonic]⟩, by simp [smul_divByMonic]⟩
  have m (f) : μ (ψ ^ q * f) = f.eval x := congr(eval x $(mul_divByMonic_cancel_left f (h.pow q)))
  refine ⟨range (Φ.natDegree + 1), fun d => μ (X ^ d), fun f => ⟨μ (G * (ψ ^ q * f /ₘ Φ)), ?_⟩⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt l
  have a := congr(μ $(as_sum_range_C_mul_X_pow' (ψ ^ q * f %ₘ Φ) (Nat.lt_succ_of_le (natDegree_modByMonic_le _ k))))
  simp only [map_sum, C_mul', map_smul, smul_eq_mul, mul_comm _ (μ _)] at a
  have b : ψ ^ q * f %ₘ Φ = ψ ^ q * (f - ψ ^ (j + 1) * F * (ψ ^ q * f /ₘ Φ)) - c • (G * (ψ ^ q * f /ₘ Φ)) := by
    rw [smul_eq_C_mul]; linear_combination modByMonic_add_div (ψ ^ q * f) Φ + (ψ ^ q * f /ₘ Φ) * e
  rw [← a, b, map_sub, m, map_smul]; simp [z]

end

variable [SteinbergRankThree.Datum] {𝕜 : Coef} {l : Type} [Fintype l] [DecidableEq l]

theorem le_norm_factorial (n : ℕ) : (ℓ : ℝ)⁻¹ ^ n ≤ ‖(n ! : Cl)‖ := by
  rw [← map_natCast (algebraMap ℚ_[ℓ] Cl), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (by simp [Nat.factorial_ne_zero]), Padic.valuation_natCast,
    zpow_neg, zpow_natCast, inv_pow]
  exact inv_pow_le_inv_pow_of_le ell_gt.le (padicValNat_factorial_le ..)

theorem le_norm_prod {n k : ℕ} (h : k < n) : (ℓ : ℝ)⁻¹ ^ n ≤ ∏ j ∈ (range n).erase k, ‖(k - j : Cl)‖ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  have : ∏ j ∈ (range (k + d + 1)).erase k, ‖(k - j : Cl)‖ = ‖(k ! : Cl)‖ * ‖(d ! : Cl)‖ := by
    induction d with
    | zero =>
      rw [range_add_one, erase_insert (by simp), ← Nat.descFactorial_self k, Nat.descFactorial_eq_prod_range]
      simpa using prod_congr rfl fun j m => by rw [Nat.cast_sub (mem_range.1 m).le]
    | succ d ih =>
      rw [range_add_one, erase_insert_of_ne (by omega), prod_insert (by simp), ← add_assoc, ih (by omega), norm_sub_rev, Nat.factorial_succ]
      simp [add_assoc, mul_left_comm]
  have := ell_pos
  grw [‹∏ j ∈ _, _ = _›, ← le_norm_factorial, ← le_norm_factorial, ← pow_add]
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ell_gt.le) (by omega)

theorem le_norm_nodal {n : ℕ} (e : l ≃ Fin n) (w η : 𝕜.int) (k : l) :
    (‖η.1‖ / ℓ) ^ n ≤ ‖((nodal (univ.erase k) fun j => w + η * (e j).1).eval (w + η * (e k).1)).1‖ := by
  have : ∏ j ∈ (range n).erase (e k), ‖((e k).1 - j : Cl)‖ = ∏ j ∈ univ.erase k, ‖((e k).1 - (e j).1 : Cl)‖ :=
    (prod_bij (fun j _ => (e j).1) (by simp [Fin.val_inj]) (by simp [Fin.val_inj])
      (fun j m => ⟨e.symm ⟨j, by grind⟩, by simp [e.symm_apply_eq, Fin.ext_iff, (mem_erase.1 m).1], by simp⟩) fun _ _ => rfl).symm
  simp only [Lagrange.eval_nodal, add_sub_add_left_eq_sub, ← mul_sub]
  push_cast
  simp only [norm_prod, norm_mul, prod_mul_distrib, prod_const, ← this, div_eq_mul_inv, mul_pow, norm_pow]
  exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) η.2.2 (by simp [Fintype.card_congr e])) (le_norm_prod (e k).2) (by positivity) (by positivity)

theorem exists_weights {u : l → 𝕜.int} {Δ : ℝ} (p : 0 < Δ) (h : ∀ k, Δ ≤ ‖((nodal (univ.erase k) u).eval (u k)).1‖) (d : ℕ) :
    ∃ w : l → Cl, (∀ k, ‖w k‖ ≤ Δ⁻¹) ∧ ∀ f : 𝕜.int[X], ((f %ₘ nodal univ u).coeff d).1 = ∑ k, w k * (f.eval (u k)).1 := by
  refine ⟨fun k => ((nodal (univ.erase k) u).eval (u k)).1⁻¹ * ((nodal (univ.erase k) u).coeff d).1, fun k => ?_, fun f => ?_⟩
  · rw [norm_mul, norm_inv]; exact (mul_le_of_le_one_right (by positivity) (Coef.mem_int'.1 (Subtype.prop _)).2).trans (inv_anti₀ p (h k))
  have i : Function.Injective fun k => (u k).1 := fun k j e => by_contra fun n => p.not_ge <| by
    simpa [Subtype.ext e, Lagrange.eval_nodal_at_node (show j ∈ univ.erase k by simp [Ne.symm n])] using h k
  have v (f : 𝕜.int[X]) (k) : (f.map 𝕜.int.subtype).eval (u k).1 = (f.eval (u k)).1 := eval_map_apply 𝕜.int.subtype _
  have := congr(coeff $(Lagrange.eq_interpolate (s := univ) (f := (f %ₘ nodal univ u).map 𝕜.int.subtype) i.injOn
    (degree_map_le.trans_lt ((degree_modByMonic_lt _ Lagrange.nodal_monic).trans_eq Lagrange.degree_nodal))) d)
  rw [coeff_map, Lagrange.interpolate_apply, finsetSum_coeff] at this
  refine this.trans (sum_congr rfl fun k m => ?_)
  have : Lagrange.basis univ (fun k => (u k).1) k = C ((nodal (univ.erase k) u).eval (u k)).1⁻¹ * (nodal (univ.erase k) u).map 𝕜.int.subtype := by
    simp [Lagrange.basis, Lagrange.basisDivisor, prod_mul_distrib, nodal, Polynomial.map_prod, eval_prod, ← prod_inv_distrib]
  rw [this, v, coeff_C_mul, coeff_C_mul, coeff_map, mul_comm, modByMonic_eq_sub_mul_div]
  simp [Lagrange.eval_nodal_at_node m]

end SteinbergForms.Local.Lengths
