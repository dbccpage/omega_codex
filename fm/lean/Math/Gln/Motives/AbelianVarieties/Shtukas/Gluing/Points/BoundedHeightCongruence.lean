import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Points.Variety
import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Points.Heights

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Gluing.Points
open Real Finset Polynomial

variable {m : ℕ} {v : AlgebraicPrime}

theorem exists_components (J : Ideal (MvPolynomial (Fin m) ℚ)) : ∃ (ι : Type) (_ : Fintype ι) (R : ι → Set _),
    (∀ j, zs (R j) ⊆ zeros J) ∧ (∀ j, ∃ (e : ℕ) (ξ : Fin e → _) (n b : ℕ), Cover (R j) ξ n b) ∧ ∀ x ∈ zeros J, ∃ j, x ∈ zs (R j) := by
  refine ⟨J.minimalPrimes, (J.finite_minimalPrimes_of_isNoetherianRing _).fintype, fun j => {f | rat f ∈ j.1},
    fun j x hx f hf => ?_, fun j => @exists_cover _ j.1 j.2.1.1, fun x hx => ?_⟩
  · obtain ⟨c, hc, g, h⟩ := clear f
    have := hx g (show rat g ∈ j.1 from h ▸ Ideal.mul_mem_left _ _ (j.2.1.2 hf))
    rw [← aeval_rat, h] at this
    simpa [hc] using this
  · have := RingHom.ker_isPrime (MvPolynomial.aeval (R := ℚ) x)
    obtain ⟨j, h, le⟩ := Ideal.exists_minimalPrimes_le (I := J) (J := RingHom.ker (MvPolynomial.aeval (R := ℚ) x)) hx
    exact ⟨⟨j, h⟩, fun f hf => (aeval_rat x f).symm.trans (le hf)⟩

theorem eventually_integral (a : Qbar) : ∃ p₀, ∀ v : AlgebraicPrime, v.p.Prime → p₀ < v.p → v.abs a ≤ 1 := by
  obtain ⟨c, hc, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic a)).exists_integral_multiple
  refine ⟨c.natAbs, fun v hv lt => ?_⟩
  simpa [AlgebraicPrime.abs_intCast_eq_one hv fun d => hc (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d lt)] using AlgebraicPrime.abs_le_one hv h

theorem abs_aeval_eq (hv : v.p.Prime) {f : ℤ[X]} {r t : Qbar} (hr : v.abs r ≤ 1) (root : aeval r f = 0)
    (der : 1 ≤ v.abs (aeval r (derivative f))) (ht : v.abs (t - r) < 1) : v.abs (t - r) ≤ v.abs (aeval t f) := by
  obtain ⟨k, hk⟩ := (f.map (Int.castRingHom (v.valuationRingAtPrime hv))).binomExpansion ⟨r, hr⟩ ⟨t - r, ht.le⟩
  have e (g : ℤ[X]) (x : v.valuationRingAtPrime hv) : (((g.map (Int.castRingHom _)).eval x : v.valuationRingAtPrime hv) : Qbar) = aeval (x : Qbar) g := by
    induction g using Polynomial.induction_on' <;> simp [*]
  have h : aeval t f = (aeval r (derivative f) + k * (t - r)) * (t - r) := by
    have := congrArg Subtype.val hk
    push_cast [derivative_map, e] at this
    rw [add_sub_cancel, root] at this
    rw [this]; ring
  rw [h, map_mul]
  refine le_mul_of_one_le_left (v.abs.nonneg _) (not_lt.1 fun lt => der.not_gt ?_)
  simpa using (AlgebraicPrime.abs_sub_le_max hv _ _).trans_lt (max_lt lt ((abs_mul_le (s := k) k.2 le_rfl).trans_lt ht))

theorem exists_teichmuller (a : Qbar) : ∃ p₀, ∀ v : AlgebraicPrime, v.p.Prime → p₀ < v.p →
    ∃ ζ, (∀ w : AlgebraicPrime, w.abs ζ ≤ 1) ∧ v.abs (a - ζ) ≤ (v.p : ℝ)⁻¹ := by
  obtain ⟨f, root, der⟩ : ∃ f : ℤ[X], aeval a f = 0 ∧ aeval a (derivative f) ≠ 0 := by
    obtain ⟨f, f0, h⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic a)
    induction f using degree_lt_wf.induction with | _ f ih => ?_
    by_cases d : aeval a (derivative f) = 0
    · exact ih _ (degree_derivative_lt f0) (fun z => f0 (by rw [eq_C_of_derivative_eq_zero z] at h ⊢; simpa using h)) d
    · exact ⟨f, h, d⟩
  obtain ⟨p₁, h₁⟩ := eventually_integral a
  obtain ⟨p₂, h₂⟩ := eventually_integral (aeval a (derivative f))⁻¹
  refine ⟨p₁ + p₂, fun v hv lt => ?_⟩
  have ha := h₁ v hv (by omega)
  have := Fact.mk hv
  have F := AlgebraicPrime.isFrob_frob hv
  have pw (n : ℕ) : v.abs (a ^ n) ≤ 1 := (v.valuationRingAtPrime hv).pow_mem ha n
  have fr (n : ℕ) : v.abs ((v.frob ^ n) a - a ^ v.p ^ n) < 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← F.abs_apply, map_sub] at ih
      rw [pow_succ', pow_succ, pow_mul]
      exact AlgebraicPrime.abs_sub_lt_trans hv ih (F.abs_lt (pw _))
  obtain ⟨n, n0, -, fix⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (finiteIndex_of_isOpen (stabilizer_isOpen_of_isIntegral (K := ℚ) a)).index_ne_zero v.frob
  have sm : v.abs (a ^ v.p ^ n - a) < 1 := by rw [v.abs.map_sub]; convert fr n; exact fix.symm
  have q1 : 1 < v.p ^ n := Nat.one_lt_pow n0.ne' hv.one_lt
  have key : v.abs (a ^ v.p ^ n - a) ≤ (v.p : ℝ)⁻¹ := by
    refine (abs_aeval_eq hv ha root ((inv_le_one₀ (v.abs.pos der)).1 (by simpa using h₂ v hv (by omega))) sm).trans ?_
    obtain ⟨g, hg⟩ : C (v.p : ℤ) ∣ expand ℤ (v.p ^ n) f - f ^ v.p ^ n := by
      have e (g : (ZMod v.p)[X]) (n) : expand _ (v.p ^ n) g = g ^ v.p ^ n := by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', expand_mul, ih, ZMod.expand_card, pow_mul']
      refine (C_dvd_iff_dvd_coeff _ _).2 fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_
      rw [← eq_intCast (Int.castRingHom _), ← coeff_map, Polynomial.map_sub, map_expand, e]; simp
    have : aeval (a ^ v.p ^ n) f = aeval a g * v.p := by simpa [root, hv.ne_zero, mul_comm] using congrArg (aeval a) hg
    rw [this]
    exact abs_mul_le (by simpa using abs_aeval_le_one (e := 1) hv (fun _ => ha) (g.toMvPolynomial 0)) (AlgebraicPrime.abs_p hv).le
  obtain ⟨ζ, hζ, cl⟩ : ∃ ζ : Qbar, ζ ^ v.p ^ n = ζ ∧ v.abs (a - ζ) < 1 := by
    by_contra! far
    have := (IsAlgClosed.splits (X ^ v.p ^ n - X : Qbar[X])).eval_eq_prod_roots_of_monic
      (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast q1)) a
    rw [eval_sub, eval_pow, eval_X] at this
    rw [this, map_multiset_prod, Multiset.map_map] at sm
    exact sm.not_ge (Multiset.prod_induction (1 ≤ ·) _ (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
      (Multiset.forall_mem_map_iff.2 fun ζ h => far ζ (by simpa [sub_eq_zero] using isRoot_of_mem_roots h)))
  have int (w : AlgebraicPrime) : w.abs ζ ≤ 1 := not_lt.1 fun h => (lt_self_pow₀ h q1).ne (by rw [← map_pow, hζ])
  refine ⟨ζ, int, (abs_aeval_eq hv (f := X ^ v.p ^ n - X) (int v) (by simp [hζ]) (not_lt.1 fun h => ?_) cl).trans (by simpa using key)⟩
  have := (AlgebraicPrime.abs_sub_le_max hv _ _).trans_lt (max_lt h ((abs_mul_le ((v.valuationRingAtPrime hv).pow_mem (int v) (v.p ^ n - 1)) le_rfl).trans_lt
    ((AlgebraicPrime.abs_intCast_lt_iff hv _).2 (dvd_pow_self _ n0.ne'))))
  simp [derivative_X_pow, mul_comm] at this

theorem _root_.ShtukaTheory.Gluing.exists_near (J : Ideal (MvPolynomial (Fin m) ℚ)) : ∃ C ≥ (1 : ℝ), ∀ x ∈ zeros J, ∃ p₀ : ℕ,
    ∀ v : AlgebraicPrime, p₀ < v.p → ∃ x' ∈ zeros J, height x' ≤ C ∧
      ∀ k, v.abs (x k) ≤ 1 ∧ v.abs (x' k) ≤ 1 ∧ v.abs (x k - x' k) ≤ (v.p : ℝ) ^ (-C⁻¹) := by
  obtain ⟨ι, _, R, sub, cov, all⟩ := exists_components J
  choose e ξ n b cov using cov
  obtain ⟨C, hC⟩ := Finite.exists_le fun j => max (n j : ℝ) (1 + m * (log (b j) + log (b j)))
  refine ⟨max C 1, le_max_right .., fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := all x hx
  obtain ⟨c₁, c₂⟩ := max_le_iff.1 ((hC j).trans (le_max_left C 1))
  choose p₁ h₁ using fun k => eventually_integral (x k)
  choose p₂ h₂ using fun k => exists_teichmuller (proj (ξ j) x k)
  refine ⟨univ.sup p₁ + univ.sup p₂ + b j, fun v lt => ?_⟩
  have hv : v.p.Prime := v.zero_or_prime.resolve_left (by omega)
  have int (k) := h₁ k v hv ((le_sup (mem_univ k)).trans_lt (by omega))
  choose ζ one cl using fun k => h₂ k v hv ((le_sup (mem_univ k)).trans_lt (by omega))
  have p0 : (0 : ℝ) < v.p := by exact_mod_cast hv.pos
  have n0 := (cov j).n_ne
  obtain ⟨x', on, rfl, c⟩ := (cov j).near (z := ζ) hv (Nat.not_dvd_of_pos_of_lt (cov j).b_ne.bot_lt (by omega)) hv.log_pos int
    (fun f hf => by simp [hj f hf, exp_nonneg])
    (close_of hv hv.log_pos.le (fun k => abs_aeval_le_one hv int _) (by rwa [exp_neg, exp_log p0]))
  have bd (w : AlgebraicPrime) (k) : w.abs (x' k) ≤ exp (kap w (b j)) := by
    grw [(cov j).size w k on, lam_le le_rfl (by simpa using (one · w))]; simp
  refine ⟨x', sub j on, le_trans ?_ c₂, fun k => ⟨int k, (c k).2.1, (c k).2.2.trans ?_⟩⟩
  · have (k : Fin m) : NumberField.absLogHeight₁ (x' k) ≤ log (b j) + log (b j) := by
      grw [absLogHeight_le (cov j).b_ne (isIntegral_of_abs_le fun w hw => abs_den_le hw (cov j).b_ne (bd w k))]
      gcongr
      exact (MeasureTheory.integral_mono_of_nonneg (.of_forall fun _ => posLog_nonneg) (MeasureTheory.integrable_const (log (b j)))
        (.of_forall fun g => ((posLog_le_iff (by positivity) (kap_nonneg ..)).2 (bd _ k)).trans_eq
          (kap_infinite (v := g • AlgebraicPrime.base 0) base_zero _))).trans (by simp)
    grw [height, sum_le_sum fun k _ => this k]; simp [mul_add]
  · rw [rpow_def_of_pos p0, mul_neg, ← div_eq_mul_inv]; gcongr

end ShtukaTheory.Gluing.Points
