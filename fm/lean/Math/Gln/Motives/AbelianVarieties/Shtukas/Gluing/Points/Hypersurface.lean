import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Points.Local

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Gluing.Points
open Real Finset Polynomial

theorem coeff_prod_le {v : AlgebraicPrime} {ι : Type} (r μ : ι → ℕ) {c : ι → Qbar} {M : ℝ} (hM : 1 ≤ M) (hc : ∀ k, v.abs (c k) ≤ M)
    (s : Finset ι) : ∀ j, v.abs ((∏ k ∈ s, (X ^ r k + C (c k)) ^ μ k).coeff j) ≤ (exp (kap v 2) * M) ^ ∑ k ∈ s, μ k := by
  induction s using Finset.cons_induction with
  | empty => intro j; simp only [prod_empty, coeff_one]; split_ifs <;> simp
  | cons k s _ ih =>
    rw [prod_cons, sum_cons]
    induction μ k with
    | zero => simpa using ih
    | succ n ih =>
      intro j
      rw [add_right_comm, pow_succ', pow_succ', mul_assoc, mul_assoc, add_mul, coeff_add, coeff_C_mul, coeff_X_pow_mul']
      refine abs_add_le_two ?_ (by rw [map_mul]; exact mul_le_mul (hc k) (ih j) (v.abs.nonneg _) (by positivity))
      split_ifs
      · exact (ih _).trans (le_mul_of_one_le_left (by positivity) hM)
      · rw [map_zero]; positivity

theorem cover_hypersurface {e n B : ℕ} {f : MvPolynomial (Fin (e + 1)) ℤ} (hf : f ≠ 0) (hn : f.totalDegree ≤ n)
    (hB : l1 f ≤ B) (B0 : B ≠ 0) : let N := (n + 1) ^ (e + 1)
    ∃ (ξ : Fin e → _) (b : ℕ), b ≤ 2 * (B * N * (B * 2 ^ N)) ^ N ∧ Cover {f} ξ (N * N) b := by
  classical
  intro N
  have N0 : 0 < N := by positivity
  let r (k : Fin (e + 1)) := (n + 1) ^ k.1
  let w (μ : Fin (e + 1) →₀ ℕ) := ∑ k, μ k * r k
  let digits (μ) (h : μ ∈ f.support) (k : Fin (e + 1)) : Fin (n + 1) :=
    ⟨μ k, Nat.lt_succ_of_le (((single_le_sum (f := μ) (by simp) (mem_univ k)).trans (sum_le_totalDegree h)).trans hn)⟩
  have inj (μ h μ' h') (eq : w μ = w μ') : digits μ h = digits μ' h' := finFunctionFinEquiv.injective (Fin.ext eq)
  obtain ⟨μ, hμ, top⟩ := exists_max_image f.support w (by simpa)
  let s (k : Fin (e + 1)) : (MvPolynomial (Fin e) ℤ)[X] := X ^ r k + C (Matrix.vecCons 0 MvPolynomial.X k)
  have ms (k) : (s k).Monic := monic_X_pow_add_C _ (by positivity)
  have dg (μ : Fin (e + 1) →₀ ℕ) : (∏ k, s k ^ μ k).natDegree = w μ := by
    rw [natDegree_prod_of_monic _ _ fun k _ => (ms k).pow _]; simp [s, w]
  let P := MvPolynomial.aeval s f
  have co : P.coeff (w μ) = (f.coeff μ : ℤ) := by
    simp only [P]
    rw [aeval_eq_sum, finsetSum_coeff, sum_eq_single_of_mem μ hμ]
    · rw [coeff_intCast_mul, ← dg, (monic_prod_of_monic _ _ fun k _ => (ms k).pow _).coeff_natDegree, mul_one]
    · intro μ' h ne
      rw [coeff_intCast_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
      exact (dg μ').trans_lt ((top μ' h).lt_of_ne fun eq => ne (Finsupp.ext fun k => congrArg (·.1) (congrFun (inj _ h _ hμ eq) k)))
  have c0 := MvPolynomial.mem_support_iff.1 hμ
  have dP : P.natDegree = w μ := natDegree_eq_of_le_of_coeff_ne_zero (by
    simp only [P]; rw [aeval_eq_sum]
    exact natDegree_sum_le_of_forall_le _ _ fun μ' h => natDegree_mul_le.trans (by simpa [dg] using top μ' h))
    (by rw [co]; simpa)
  have sp (z) : spec z P = ∑ μ ∈ f.support, ((f.coeff μ : ℤ) : Qbar[X]) * ∏ k, (X ^ r k + C (Matrix.vecCons 0 z k)) ^ μ k := by
    have (k : Fin (e + 1)) : spec z (s k) = X ^ r k + C (Matrix.vecCons 0 z k) := by induction k using Fin.cases <;> simp [s, spec]
    simp only [P, aeval_eq_sum, map_sum, map_mul, map_intCast, map_prod, map_pow, this]
  have cz (v : AlgebraicPrime) (z : Fin e → Qbar) (k) : v.abs (Matrix.vecCons 0 z k) ≤ exp (lam v z) := by
    induction k using Fin.cases <;> simp [exp_nonneg, le_exp_lam]
  have nN : n ≤ N := n.le_succ.trans (Nat.le_self_pow (by omega) _)
  have E := eqn_of (n := N) (B := B * 2 ^ N) (P := P) c0 N0.ne' (by positivity) (by rw [leadingCoeff, dP, co])
    (dP.trans_le (finFunctionFinEquiv (digits μ hμ)).2.le) fun v z j => by
      rw [sp, finsetSum_coeff, kap_mul B0 (by positivity), kap_pow, add_assoc, ← mul_add, exp_add, exp_nat_mul, exp_add]
      simp only [coeff_intCast_mul]
      have l := one_le_exp (lam_nonneg v z)
      exact abs_comb_le (by positivity) hB fun μ h => (coeff_prod_le r μ l (cz v z) _ j).trans <|
        pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (one_le_exp (kap_nonneg ..)) l)
          ((sum_le_totalDegree h).trans (hn.trans nN))
  let up (z : Fin e → Qbar) (t : Qbar) (k) := t ^ r k + Matrix.vecCons 0 z k
  let ξ (k : Fin e) : MvPolynomial (Fin (e + 1)) ℤ := .X k.succ - .X 0 ^ r k.succ
  have ev (z t) : (spec z P).eval t = MvPolynomial.aeval (up z t) f := by
    simp [sp, aeval_eq_sum, eval_finsetSum, eval_prod, up]
  have up_proj (x) : up (proj ξ x) (x 0) = x := by ext k; induction k using Fin.cases <;> simp [up, proj, ξ, r]
  have rt (x) (hx : x ∈ zs {f}) : (spec (proj ξ x) P).eval (x 0) = 0 := by rw [ev, up_proj, hx f rfl]
  set b := (f.coeff μ).natAbs * N * (B * 2 ^ N)
  have b0 : b ≠ 0 := by positivity
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast N0
  refine ⟨ξ, 2 * b ^ N, ?_, by positivity, by positivity, fun z => ?_, fun v x k hx => ?_,
    fun {v Δ x z} hv nd hΔ hx sm cl => ?_⟩
  · have : (f.coeff μ).natAbs ≤ B := (single_le_sum (f := fun μ => (f.coeff μ).natAbs) (by simp) hμ).trans hB
    simp only [b]; gcongr
  · obtain ⟨t, card, mem⟩ := E.existsFinsetRootsCardLe z
    refine ⟨t.image (up z), card_image_le.trans (card.trans (Nat.le_mul_self N)), ?_⟩
    rintro x hx rfl
    exact mem_image.2 ⟨_, mem _ (rt x hx), up_proj x⟩
  · rw [← congrFun (up_proj x) k, kap_mul two_ne_zero (by positivity), kap_pow, add_assoc, exp_add, Nat.cast_mul,
      mul_assoc, ← mul_add]
    have := kap_nonneg v b
    have := lam_nonneg v (proj ξ x)
    refine abs_add_le_two ?_ ((cz v _ k).trans (exp_le_exp.2 ?_))
    · rw [map_pow, exp_nat_mul]
      exact (pow_le_pow_left₀ (v.abs.nonneg _) (E.size v (rt x hx)) _).trans
        (pow_le_pow_right₀ (one_le_exp (by positivity)) (Nat.pow_le_pow_right (by omega) k.2.le))
    · exact le_trans (by nlinarith) (le_mul_of_one_le_left (by positivity) N1)
  · obtain ⟨t, ht, le⟩ := E.near hv (fun d => nd ((dvd_pow d N0.ne').mul_left 2)) hΔ cl (hx 0)
      (by rw [ev, up_proj]; exact sm f rfl)
    refine ⟨up z t, by simpa [zs, ev] using ht, by ext k; simp [up, proj, ξ, r], ?_⟩
    refine close_mono (Δ := Δ / N) (close_of hv (by positivity) hx fun k => ?_) (by gcongr; exact Nat.le_mul_self N)
    rw [← congrFun (up_proj x) k, add_sub_add_comm]
    refine abs_add_le hv ?_ ?_
    · simpa using abs_aeval_sub_le hv (close_of (e := 1) hv (by positivity) (fun _ => hx 0) fun _ => le) (.X 0 ^ r k)
    · induction k using Fin.cases with
      | zero => simp [exp_nonneg]
      | succ k => simpa using (close_mono cl (div_le_self hΔ.le N1) k).2.2

end ShtukaTheory.Gluing.Points
