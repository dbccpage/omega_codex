import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open Filter Matrix Polynomial Topology
open scoped Classical

namespace MPowers

theorem exists_charpoly (P : ℤ[X]) (hP : P.Monic) : ∃ (d : ℕ) (N : Matrix (Fin d) (Fin d) ℤ), N.charpoly = P := by
  rcases subsingleton_or_nontrivial (AdjoinRoot P) with h | h
  · refine ⟨0, 1, ?_⟩
    have h1 : P ∣ 1 := by
      rw [← AdjoinRoot.mk_eq_zero]; exact Subsingleton.elim _ _
    rw [hP.isUnit_iff.1 (isUnit_of_dvd_one h1)]
    simp [Matrix.charpoly]
  · let b := AdjoinRoot.powerBasis' hP
    refine ⟨b.dim, Algebra.leftMulMatrix b.basis b.gen, ?_⟩
    rw [charpoly_leftMulMatrix]
    have hd : P ∣ minpoly ℤ b.gen := by
      rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
      exact minpoly.aeval ℤ b.gen
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hP (minpoly.monic b.isIntegral_gen) hd (b.natDegree_minpoly).le

theorem trace_pow_map (h : MainClauses.IntegralRep.St_trace_pow) {R Ω : Type} [CommRing R] [Field Ω] [IsAlgClosed Ω] (f : R →+* Ω) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (j : ℕ) :
    f (M ^ j).trace = ((M.charpoly.map f).roots.map (· ^ j)).sum := by
  have := h Ω n (M.map f) j
  rw [Matrix.charpoly_map] at this
  rw [← this, AddMonoidHom.map_trace f, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_pow]

theorem isRoot_pow {k Ω : Type} [Field k] [Field Ω] (f : k →+* Ω) {n : ℕ} (M : Matrix (Fin n) (Fin n) k) (j : ℕ) (z : Ω)
    (hz : (M.charpoly.map f).IsRoot z) : ((M ^ j).charpoly.map f).IsRoot (z ^ j) := by
  rw [← Matrix.charpoly_map, ← Matrix.mem_spectrum_iff_isRoot_charpoly] at hz ⊢
  rw [← RingHom.mapMatrix_apply, map_pow]
  exact spectrum.pow_mem_pow _ j hz

theorem weighted (w : Multiset ℂ) (r c : ℝ) (h : ∀ j : ℕ, ‖(w.map (· ^ j)).sum‖ ≤ c * r ^ j) (g : ℂ[X]) :
    ∃ C : ℝ, ∀ j : ℕ, ‖(w.map fun y => g.eval y * y ^ j).sum‖ ≤ C * r ^ j := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C, hC⟩ := hp
    obtain ⟨D, hD⟩ := hq
    refine ⟨C + D, fun j => ?_⟩
    simp only [eval_add, add_mul, Multiset.sum_map_add]
    exact (norm_add_le _ _).trans (add_le_add (hC j) (hD j))
  | monomial i a =>
    refine ⟨‖a‖ * (c * r ^ i), fun j => ?_⟩
    simp only [eval_monomial, mul_assoc, ← pow_add, Multiset.sum_map_mul_left, norm_mul]
    exact mul_le_mul_of_nonneg_left (h (i + j)) (norm_nonneg _)

theorem norm_le (w : Multiset ℂ) (r c : ℝ) (hr : 0 < r) (h : ∀ j : ℕ, ‖(w.map (· ^ j)).sum‖ ≤ c * r ^ j) (z : ℂ) (hz : z ∈ w) : ‖z‖ ≤ r := by
  let g : ℂ[X] := ∏ y ∈ w.toFinset.erase z, (X - C y)
  have hg : g.eval z ≠ 0 := by
    simp only [g, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.2 fun y hy => sub_ne_zero.2 (Finset.ne_of_mem_erase hy).symm
  have hg' : ∀ y ∈ w.toFinset, y ≠ z → g.eval y = 0 := fun y hy hne => by
    simp only [g, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, hy⟩) (sub_self y)
  obtain ⟨C, hC⟩ := weighted w r c h g
  have hs : ∀ j : ℕ, (w.map fun y => g.eval y * y ^ j).sum = (w.count z * g.eval z) * z ^ j := fun j => by
    rw [Finset.sum_multiset_map_count, Finset.sum_eq_single z]
    · rw [nsmul_eq_mul, mul_assoc]
    · intro y hy hne
      rw [hg' y hy hne, zero_mul, smul_zero]
    · intro hn
      exact absurd (Multiset.mem_toFinset.2 hz) hn
  have ha : 0 < ‖(w.count z : ℂ) * g.eval z‖ :=
    norm_pos_iff.2 (mul_ne_zero (Nat.cast_ne_zero.2 (Multiset.count_ne_zero.2 hz)) hg)
  by_contra hlt
  have h1 : 1 < ‖z‖ / r := (one_lt_div hr).2 (not_le.1 hlt)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (C / ‖(w.count z : ℂ) * g.eval z‖) h1
  have h2 := hC j
  rw [hs, norm_mul, norm_pow] at h2
  rw [div_pow, div_lt_div_iff₀ ha (pow_pos hr j)] at hj
  linarith

theorem norm_prod_le (w : Multiset ℂ) (r : ℝ) (hr : 0 < r) (h : ∀ z ∈ w, ‖z‖ ≤ r) : ‖w.prod‖ ≤ r ^ w.card := by
  induction w using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
    exact mul_le_mul (h a (Multiset.mem_cons_self _ _)) (ih fun z hz => h z (Multiset.mem_cons_of_mem hz)) (norm_nonneg _) hr.le

theorem eq_one (p : ℕ) (hp : p.Prime) (q : ℚ) (h₁ : 1 / 2 < q) (h₂ : q < 2) (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → padicNorm ℓ q = 1) : q = 1 := by
  have hq : 0 < q := by linarith
  have hn : 0 < q.num := Rat.num_pos.2 hq
  have ha : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hn.ne'
  have hv : ∀ ℓ : ℕ, ℓ.Prime → (ℓ ∣ q.num.natAbs ∨ ℓ ∣ q.den) → ℓ = p := fun ℓ hℓ hd => by
    by_contra hne
    have := Fact.mk hℓ
    have e := h ℓ hℓ hne
    rw [padicNorm.eq_zpow_of_nonzero hq.ne', zpow_eq_one_iff_right₀ (by positivity) (by exact_mod_cast hℓ.one_lt.ne'), neg_eq_zero, padicValRat_def, sub_eq_zero, padicValInt,
      Nat.cast_inj] at e
    have hi : ℓ ∣ q.num.natAbs ↔ ℓ ∣ q.den := by
      rw [dvd_iff_padicValNat_ne_zero ha, dvd_iff_padicValNat_ne_zero q.den_nz, e]
    have hb : ℓ ∣ q.num.natAbs ∧ ℓ ∣ q.den := by tauto
    exact hℓ.one_lt.ne' (Nat.eq_one_of_dvd_coprimes q.reduced hb.1 hb.2)
  have e₁ := Nat.eq_prime_pow_of_unique_prime_dvd ha fun hℓ hd => hv _ hℓ (.inl hd)
  have e₂ := Nat.eq_prime_pow_of_unique_prime_dvd q.den_nz fun hℓ hd => hv _ hℓ (.inr hd)
  generalize q.num.natAbs.primeFactorsList.length = i at e₁
  generalize q.den.primeFactorsList.length = k at e₂
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have e : q = (p : ℚ) ^ ((i : ℤ) - k) := by
    rw [zpow_sub₀ (by linarith), zpow_natCast, zpow_natCast, ← Nat.cast_pow, ← Nat.cast_pow, ← e₁, ← e₂, Nat.cast_natAbs, abs_of_pos hn, Rat.num_div_den]
  rcases lt_trichotomy ((i : ℤ) - k) 0 with hl | hl | hl
  · have : (p : ℚ) ^ ((i : ℤ) - k) ≤ (p : ℚ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by linarith) (by omega)
    rw [← e, _root_.zpow_neg_one] at this
    have h3 : (p : ℚ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hp2
    linarith
  · rw [e, hl, zpow_zero]
  · have : (p : ℚ) ^ (1 : ℤ) ≤ (p : ℚ) ^ ((i : ℤ) - k) := zpow_le_zpow_right₀ (by linarith) (by omega)
    rw [← e, zpow_one] at this
    linarith

theorem ratio (V U : ℚ[X]) (hV : V.Monic) (hU : U.Monic) (h : V.natDegree = U.natDegree) :
    Tendsto (fun n : ℕ => V.eval (n : ℚ) / U.eval (n : ℚ)) atTop (𝓝 1) := by
  have := Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq V U (by rw [degree_eq_natDegree hV.ne_zero, degree_eq_natDegree hU.ne_zero, h])
  rw [hV.leadingCoeff, hU.leadingCoeff, div_one] at this
  exact this.comp tendsto_natCast_atTop_atTop

theorem nextCoeff_nonneg (U : ℚ[X]) (hU : U.Monic) (hd : U.natDegree ≠ 1) (h : ∀ᶠ n : ℕ in atTop, (n : ℚ) ^ U.natDegree ≤ U.eval (n : ℚ)) : 0 ≤ U.nextCoeff := by
  rcases Nat.eq_zero_or_pos U.natDegree with h0 | h0
  · simp [nextCoeff, h0]
  by_contra hneg
  rw [nextCoeff_of_natDegree_pos h0, not_le] at hneg
  obtain ⟨m, hm⟩ : ∃ m, U.natDegree = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
  rw [hm, Nat.add_sub_cancel] at hneg
  let W : ℚ[X] := X ^ (m + 1) - U
  have hc : W.coeff m = -U.coeff m := by simp [W, coeff_X_pow]
  have hle : W.natDegree ≤ m := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rcases (Nat.succ_le_of_lt hN).eq_or_lt with e | e
    · have := hU.coeff_natDegree
      rw [hm] at this
      simp [W, ← e, this]
    · simp [W, coeff_X_pow, e.ne', coeff_eq_zero_of_natDegree_lt (hm ▸ e : U.natDegree < N)]
  have hW : W.natDegree = m := natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; linarith)
  have ht := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg W (natDegree_pos_iff_degree_pos.1 (by omega))
    (by rw [leadingCoeff, hW, hc]; linarith)).comp (tendsto_natCast_atTop_atTop (R := ℚ))
  obtain ⟨n, h1, h2⟩ := (h.and (ht.eventually_gt_atTop 0)).exists
  simp only [W, Function.comp, eval_sub, eval_pow, eval_X] at h2
  rw [hm] at h1
  linarith

end MPowers
open MPowers

theorem power_roots (h₁ : MainClauses.IntegralRep.St_trace_pow) : St_power_roots := by
  intro k _ _ n j M P hP
  have hm : P.Monic := (Function.Injective.monic_map_iff (Int.castRingHom k).injective_int).2 (hP ▸ M.charpoly_monic)
  let f := algebraMap k (AlgebraicClosure k)
  have hf : ∀ Q : ℤ[X], (Q.map (Int.castRingHom k)).map f = Q.map (Int.castRingHom _) := fun Q => by
    rw [Polynomial.map_map, RingHom.ext_int (f.comp _) (Int.castRingHom _)]
  refine ⟨?_, fun P' hP' z hz => ?_⟩
  · obtain ⟨d, N, hN⟩ := exists_charpoly P hm
    refine ⟨(N ^ j).trace, f.injective ?_, ?_⟩
    · rw [trace_pow_map h₁ f M j, hP, hf, ← hN, ← trace_pow_map h₁ (Int.castRingHom (AlgebraicClosure k)) N j, map_intCast, eq_intCast]
    · rw [aroots_def, algebraMap_int_eq, ← hN, ← trace_pow_map h₁ (Int.castRingHom ℂ) N j, eq_intCast]
  · have hi : IsAlgebraic ℚ z := (IsIntegral.tower_top (A := ℚ) (⟨P, hm, hz⟩ : IsIntegral ℤ z)).isAlgebraic
    let E := algebraicClosure ℚ ℂ
    let y : E := ⟨z, mem_algebraicClosure_iff.2 hi⟩
    let φ : E →ₐ[ℚ] AlgebraicClosure k := IsAlgClosed.lift
    have key : ∀ (Q : ℤ[X]) (x : E), aeval (x : ℂ) Q = 0 ↔ (Q.map (Int.castRingHom _)).IsRoot (φ x) := fun Q x => by
      have e₁ : aeval (x : ℂ) Q = E.val (aeval x Q) := aeval_algHom_apply (E.val.toRingHom.toIntAlgHom) x Q
      have e₂ : φ (aeval x Q) = (Q.map (Int.castRingHom _)).eval (φ x) := by
        rw [eval_map, aeval_def, ← RingHom.ext_int ((φ : E →+* AlgebraicClosure k).comp (algebraMap ℤ E)) (Int.castRingHom _)]
        exact hom_eval₂ Q (algebraMap ℤ E) (φ : E →+* AlgebraicClosure k) x
      rw [IsRoot.def, e₁, ← e₂, map_eq_zero E.val, map_eq_zero φ]
    have := isRoot_pow f M j (φ y) (by rw [hP, hf]; exact (key P y).1 hz)
    rw [hP', hf, ← map_pow] at this
    exact (key P' (y ^ j)).2 this

theorem power_bound : St_power_bound := by
  intro w r c hr h hp z hz
  have hle := norm_le w r c hr h
  refine le_antisymm (hle z hz) (not_lt.1 fun hlt => ?_)
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hz
  have := norm_prod_le s r hr fun y hy => hle y (Multiset.mem_cons_of_mem hy)
  rw [Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ'] at hp
  exact (mul_lt_mul' this hlt (norm_nonneg _) (pow_pos hr _)).ne (by rw [mul_comm, hp, mul_comm])

theorem inequality : St_inequality := by
  intro p g c h₁ h U hp hh hU hd H
  refine nextCoeff_nonneg U hU (by omega) ?_
  have a := (ratio (X ^ (2 * g)) U (monic_X_pow _) hU (by simp [hd])).eventually (lt_mem_nhds (show (1 / 2 : ℚ) < 1 by norm_num))
  have b := (ratio ((X + C (c : ℚ)) ^ (2 * g)) U ((monic_X_add_C _).pow _) hU (by rw [(monic_X_add_C _).natDegree_pow, natDegree_X_add_C, mul_one, hd])).eventually
    (gt_mem_nhds (show (1 : ℚ) < 2 by norm_num))
  filter_upwards [a, b, eventually_gt_atTop 0] with n ha hb hn
  obtain ⟨l, u, hv⟩ := H n hn
  simp only [eval_pow, eval_add, eval_X, eval_C] at ha hb
  rw [hd]
  have hn' : (0 : ℚ) < (n : ℚ) ^ (2 * g) := by positivity
  have hu : 0 < U.eval (n : ℚ) := (div_pos_iff_of_pos_left hn').1 (by linarith)
  have hh' : (0 : ℚ) < (h₁ : ℚ) ^ 2 := by positivity
  have l' : (n : ℚ) ^ (2 * g) * (h₁ : ℚ) ^ 2 ≤ (h n : ℚ) ^ 2 := by
    rw [pow_mul', ← mul_pow]
    exact_mod_cast Nat.pow_le_pow_left l 2
  have u' : (h n : ℚ) ^ 2 ≤ ((n : ℚ) + c) ^ (2 * g) * (h₁ : ℚ) ^ 2 := by
    rw [pow_mul', ← mul_pow]
    exact_mod_cast Nat.pow_le_pow_left u 2
  have hb0 := mul_pos hh' hu
  rw [lt_div_iff₀ hu] at ha
  rw [div_lt_iff₀ hu] at hb
  have e := eq_one p hp ((h n : ℚ) ^ 2 / ((h₁ : ℚ) ^ 2 * U.eval (n : ℚ))) (by rw [lt_div_iff₀ hb0]; nlinarith) (by rw [div_lt_iff₀ hb0]; nlinarith) fun ℓ hℓ hne => by
    have := Fact.mk hℓ
    rw [padicNorm.div, hv ℓ hℓ hne, div_self (padicNorm.nonzero hb0.ne')]
  rw [div_eq_one_iff_eq hb0.ne'] at e
  rw [e, mul_comm] at l'
  exact le_of_mul_le_mul_left l' hh'

end MainClauses.AbelianCuspForms
