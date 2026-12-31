import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Prime
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.ClassicalStatements

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference.Types
open Polynomial

variable {q : ℕ} {P : ℤ[X]} {a : Qbar}

theorem mem_roots (h : P.Monic) : a ∈ P.aroots Qbar ↔ aeval a P = 0 := by
  rw [mem_aroots', and_iff_right (h.map _).ne_zero]

theorem aroots_eq {K : Type} [Field K] (e : Qbar →+* K) (P : ℤ[X]) :
    (P.map (Int.castRingHom K)).roots = (P.aroots Qbar).map e := by
  rw [aroots, ← (IsAlgClosed.splits _).roots_map, Polynomial.map_map]
  congr 2
  exact Subsingleton.elim _ _

theorem roots_gal (σ : GalQ) (P : ℤ[X]) : (P.aroots Qbar).map σ = P.aroots Qbar := by
  refine (aroots_eq (σ : Qbar →+* Qbar) P).symm.trans ?_
  rw [aroots, Subsingleton.elim (algebraMap ℤ Qbar) (Int.castRingHom _)]

theorem aeval_hom {A B : Type} [Ring A] [Ring B] [Algebra ℤ A] [Algebra ℤ B] (e : A →+* B) (x : A) (f : ℤ[X]) :
    aeval (e x) f = e (aeval x f) := by
  simpa using (map_aeval_eq_aeval_map (φ := RingHom.id ℤ) (ψ := e) (Subsingleton.elim _ _) f x).symm

theorem int_of_rat {r : ℚ} (h : IsIntegral ℤ (r : Qbar)) : ∃ n : ℤ, (r : Qbar) = n :=
  (IsIntegral.exists_int_iff_exists_rat h).1 ⟨r, rfl⟩

theorem int_of_fixed (h : IsIntegral ℤ a) (fix : ∀ σ : GalQ, σ a = a) : ∃ n : ℤ, a = n := by
  obtain ⟨r, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed a).2 fix
  rw [eq_ratCast] at e
  subst e
  exact int_of_rat h

theorem power_sum (h : P.Monic) (i : ℕ) : ∃ n : ℤ, ((P.aroots Qbar).map (· ^ i)).sum = n := by
  refine int_of_fixed (.multiset_sum (Multiset.forall_mem_map_iff.2 fun a ha => .pow ⟨P, h, (mem_roots h).1 ha⟩ i))
    fun σ => ?_
  conv_rhs => rw [← roots_gal σ]
  simp [map_multiset_sum]

def toC : Qbar →+* ℂ := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ)

theorem aeval_toC_eq_zero (ha : aeval a P = 0) : aeval (toC a) P = 0 := by rw [aeval_hom, ha, map_zero]

variable (h : Abelian.Ordinary q P)
include h

theorem dvd_of_roots {K : Type} [Field K] [CharZero K] (e : Qbar →+* K) {f : K[X]}
    (hf : ∀ a, aeval a P = 0 → f.eval (e a) = 0) : P.map (Int.castRingHom K) ∣ f := by
  rcases eq_or_ne f 0 with rfl | ne
  · exact dvd_zero _
  have := h.separable.map (f := Rat.castHom K)
  rw [Polynomial.map_map, Subsingleton.elim (RingHom.comp _ _) (Int.castRingHom K)] at this
  refine Splits.dvd_of_roots_le_roots ?_ (h.monic.map _).ne_zero ((Multiset.le_iff_subset (nodup_roots this)).2 ?_)
  · have := (IsAlgClosed.splits (P.map (Int.castRingHom Qbar))).map e
    rwa [Polynomial.map_map, Subsingleton.elim (RingHom.comp _ _) (Int.castRingHom K)] at this
  · rw [aroots_eq e]
    exact Multiset.forall_mem_map_iff.2 fun a ha => (Polynomial.mem_roots ne).2 (hf a ((mem_roots h.monic).1 ha))

variable (hq : q.Prime)
include hq

theorem root_ne_zero (ha : aeval a P = 0) : a ≠ 0 := by
  rintro rfl
  simpa [hq.ne_zero] using (h.weil _ (aeval_toC_eq_zero ha)).symm

theorem root_div (ha : aeval a P = 0) : aeval (q / a) P = 0 := by
  have : toC (q / a) = starRingEnd ℂ (toC a) := by
    rw [map_div₀, div_eq_iff (by simpa using root_ne_zero h hq ha), Complex.conj_mul', map_natCast]
    exact_mod_cast (h.weil _ (aeval_toC_eq_zero ha)).symm
  rw [← map_eq_zero_iff toC toC.injective, ← aeval_hom, this, aeval_hom, aeval_toC_eq_zero ha, map_zero]

theorem root_cases {v : AlgebraicPrime} (hv : v.p = q) (ha : aeval a P = 0) :
    v.abs a = 1 ∧ v.abs (q / a) < 1 ∨ v.abs a < 1 ∧ v.abs (q / a) = 1 := by
  subst hv
  have : (v.p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  rcases h.slopes a (v.isPrimeOver hq) ha with e | e <;> simp [e, AlgebraicPrime.abs_p hq, this, hq.ne_zero]

theorem exists_real {k : ℕ} (deg : P.natDegree ≤ k) : ∃ f : ℤ[X], f.Monic ∧ f.natDegree ≤ k ∧
    (∀ i, |f.coeff i| ≤ q ^ (3 * k)) ∧ ¬ (q : ℤ) ∣ f.coeff 0 ∧ ∀ a : Qbar, aeval a P = 0 → aeval (a + q / a) f = 0 := by
  let S := (P.aroots Qbar).map fun a : Qbar => a + q / a
  have all {Q : Qbar → Prop} (k : ∀ a : Qbar, aeval a P = 0 → Q (a + q / a)) : ∀ b ∈ S, Q b :=
    Multiset.forall_mem_map_iff.2 fun a ha => k a ((mem_roots h.monic).1 ha)
  let G := (S.map fun b => X - C b).prod
  have monic : G.Monic := monic_multisetProd_X_sub_C S
  have roots : G.roots = S := roots_multiset_prod_X_sub_C S
  have : G ∈ lifts (algebraMap ℤ Qbar) := (lifts_iff_coeff_lifts _).2 fun i => by
    have int : IsIntegral ℤ (G.coeff i) := isIntegral_coeff_of_factors G (monic ▸ isIntegral_one) (IsAlgClosed.splits _)
      (fun b hb => all (fun a ha => IsIntegral.add ⟨P, h.monic, ha⟩ ⟨P, h.monic, root_div h hq ha⟩) b
        (roots ▸ (Polynomial.mem_roots monic.ne_zero).2 hb)) i
    obtain ⟨n, e⟩ := int_of_fixed int fun σ => by
      have : G.map (σ : Qbar →+* Qbar) = G := by
        simp only [G, S]
        conv_rhs => rw [← roots_gal σ]
        simp [Polynomial.map_multiset_prod]
      simpa using congrArg (coeff · i) this
    exact ⟨n, by simp [e]⟩
  obtain ⟨f, e, d, m⟩ := lifts_and_natDegree_eq_and_monic this monic
  replace roots : f.aroots Qbar = S := by rw [aroots, e, roots]
  replace d : f.natDegree ≤ k := by
    rw [d, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]
    exact (card_roots' _).trans (natDegree_map_le.trans deg)
  refine ⟨f, m, d, fun i => ?_, fun dvd => ?_, fun a ha => (mem_roots m).1 <|
    roots ▸ Multiset.mem_map_of_mem _ ((mem_roots h.monic).2 ha)⟩
  · have two : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    have le {a : Qbar} (ha : aeval a P = 0) : ‖toC a‖ ≤ q := by nlinarith [h.weil _ (aeval_toC_eq_zero ha)]
    have := coeff_le_of_roots_le (f := Int.castRingHom ℂ) (B := q ^ 2) i m (IsAlgClosed.splits _) <| by
      rw [aroots_eq toC, roots]
      refine Multiset.forall_mem_map_iff.2 (all fun a ha => ?_)
      rw [map_add]
      exact (norm_add_le_of_le (le ha) (le (root_div h hq ha))).trans (by nlinarith)
    rw [coeff_map, eq_intCast, Complex.norm_intCast] at this
    have b : (q ^ 2) ^ (f.natDegree - i) * f.natDegree.choose i ≤ q ^ (3 * k) := calc
      _ ≤ (q ^ 2) ^ k * q ^ k := Nat.mul_le_mul (Nat.pow_le_pow_right (pow_pos hq.pos 2) (by omega))
        ((Nat.choose_le_two_pow _ _).trans (pow_le_pow hq.two_le hq.pos d))
      _ = _ := by ring
    exact_mod_cast this.trans (b := _) (c := (q : ℝ) ^ (3 * k)) (by exact_mod_cast b)
  · obtain ⟨v, rfl⟩ : ∃ v : AlgebraicPrime, v.p = q := ⟨_, AlgebraicPrime.base_p (.inr hq)⟩
    refine ((AlgebraicPrime.abs_intCast_lt_iff hq _).2 dvd).ne ?_
    have : (f.coeff 0 : Qbar) = G.eval 0 := by rw [← coeff_zero_eq_eval_zero, ← e]; simp
    rw [this, eval_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
    refine Multiset.prod_eq_one (Multiset.forall_mem_map_iff.2 (all fun a ha => ?_))
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C, zero_sub, map_neg_eq_map]
    have u := AlgebraicPrime.isNonarchimedean hq
    rcases root_cases h hq rfl ha with ⟨x, y⟩ | ⟨x, y⟩
    · rw [u.add_eq_left_of_lt v.abs.map_neg (y.trans_eq x.symm), x]
    · rw [u.add_eq_right_of_lt v.abs.map_neg (x.trans_eq y.symm), y]

end ShtukaTheory.Abelian.Reference.Types
