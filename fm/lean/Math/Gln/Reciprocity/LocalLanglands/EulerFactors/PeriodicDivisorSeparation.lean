import Gln.Reciprocity.LocalLanglands.Compatibility.GroupPropositions

open Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace LocalLanglandsTheory

theorem EulerFactorSegments.log_pos {p : ℕ} (hp : p.Prime) : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

theorem EulerFactorSegments.cpow_step {p : ℕ} (hp : p.Prime) (r : ℂ) :
    (p : ℂ) ^ (2 * Real.pi * I / Real.log p * r) = exp (r * (2 * Real.pi * I)) := by
  have h0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hl : ((Real.log p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (EulerFactorSegments.log_pos hp).ne'
  rw [cpow_def_of_ne_zero h0, ← Complex.natCast_log]
  congr 1
  field_simp

theorem EulerFactorSegments.finite_shift {p : ℕ} (hp : p.Prime) {d : ℂ → ℤ} (hd : Per p d) (s : ℂ) (r : ℕ → ℝ)
    (hr : ∀ (n n' : ℕ) (k : ℤ), r n = r n' + k → n = n') :
    {n : ℕ | d (s + 2 * Real.pi * I / Real.log p * r n) ≠ 0}.Finite := by
  obtain ⟨X, hX⟩ := hd.2
  have h0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine Set.Finite.of_finite_image (f := fun n : ℕ => (p : ℂ) ^ (s + 2 * Real.pi * I / Real.log p * r n))
    (X.finite_toSet.subset ?_) ?_
  · rintro _ ⟨n, hn, rfl⟩
    exact hX _ hn
  · intro n _ n' _ h
    simp only [cpow_add _ _ h0, EulerFactorSegments.cpow_step hp] at h
    have hs : (p : ℂ) ^ s ≠ 0 := by simp [hp.ne_zero]
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hs h)
    rw [← add_mul] at hk
    exact hr n n' k (by exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero hk)

theorem EulerFactorSegments.log_indep {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (hne : p ≠ p') (a k : ℤ)
    (h : (a : ℝ) * Real.log p = k * Real.log p') : a = 0 := by
  have h1 : ((a.natAbs : ℕ) : ℝ) * Real.log p = ((k.natAbs : ℕ) : ℝ) * Real.log p' := by
    have := congrArg abs h
    rw [abs_mul, abs_mul, abs_of_pos (EulerFactorSegments.log_pos hp), abs_of_pos (EulerFactorSegments.log_pos hp')] at this
    simpa using this
  rw [← Real.log_pow, ← Real.log_pow] at h1
  have h2 := Real.log_injOn_pos (Set.mem_Ioi.2 (by have := hp.pos; positivity)) (Set.mem_Ioi.2 (by have := hp'.pos; positivity)) h1
  have h3 : p ^ a.natAbs = p' ^ k.natAbs := by exact_mod_cast h2
  by_contra ha
  have : p ∣ p' ^ k.natAbs := h3 ▸ dvd_pow_self p (by simpa using ha)
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hp').1 (hp.dvd_of_dvd_pow this))

theorem s_sep : St_sep := by
  refine ⟨fun S d h B hS hB hsum => ?_, fun p ι S d hp hS hsum u hu => ?_, fun d B hd hB => ?_⟩
  · have key : ∀ p ∈ S, d p = 0 := by
      intro p hpS
      funext s
      obtain ⟨hp, hper⟩ := hS p hpS
      have hl := EulerFactorSegments.log_pos hp
      have hl' : ((Real.log p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
      set c : ℂ := 2 * Real.pi * I / Real.log p with hc
      have hn : ∀ n : ℕ, d p (s + c * n) = d p s := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [← ih, ← hper.1 (s + c * n), ← hc]; congr 1; push_cast; ring
      have f1 : ∀ p' ∈ S.erase p, {n : ℕ | d p' (s + c * n) ≠ 0}.Finite := by
        intro p' hp'
        obtain ⟨hne, hp'S⟩ := Finset.mem_erase.1 hp'
        obtain ⟨hq, hper'⟩ := hS p' hp'S
        have hq' : ((Real.log p' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (EulerFactorSegments.log_pos hq).ne'
        have := EulerFactorSegments.finite_shift hq hper' s (fun n => n * Real.log p' / Real.log p) (fun n n' k hk => by
          have h4 := EulerFactorSegments.log_indep hq hp hne ((n : ℤ) - n') k (by
            push_cast
            field_simp at hk
            linarith)
          omega)
        have e : ∀ n : ℕ, 2 * Real.pi * I / Real.log p' * ((n * Real.log p' / Real.log p : ℝ) : ℂ) = c * n := by
          intro n
          rw [hc, ofReal_div, ofReal_mul, ofReal_natCast]
          field_simp
        simpa only [e] using this
      have f2 : {n : ℕ | h (s + c * n) ≠ 0}.Finite := by
        have hpos : 0 < 2 * Real.pi / Real.log p := by have := Real.pi_pos; positivity
        refine (Set.finite_le_nat ⌈(B - s.im) / (2 * Real.pi / Real.log p)⌉₊).subset fun n hn => ?_
        have h5 := (abs_le.1 (hB _ hn)).2
        have h6 : s + c * n = s + ((2 * Real.pi / Real.log p * n : ℝ) : ℂ) * I := by
          rw [hc, ofReal_mul, ofReal_div, ofReal_mul, ofReal_natCast]; simp only [ofReal_ofNat]; ring
        rw [h6, add_im, mul_I_im, ofReal_re] at h5
        have h7 : (n : ℝ) ≤ (B - s.im) / (2 * Real.pi / Real.log p) := by
          rw [le_div_iff₀ hpos]; linarith
        have h8 : (n : ℝ) ≤ (⌈(B - s.im) / (2 * Real.pi / Real.log p)⌉₊ : ℕ) := h7.trans (Nat.le_ceil _)
        exact_mod_cast h8
      obtain ⟨n, hn'⟩ := ((((S.erase p).finite_toSet).biUnion f1).union f2).exists_notMem
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_not, Finset.mem_coe] at hn'
      have := hsum (s + c * n)
      rw [← Finset.add_sum_erase S _ hpS, Finset.sum_eq_zero hn'.1, hn'.2, hn] at this
      simpa using this
    refine ⟨key, funext fun s => ?_⟩
    have := hsum s
    rw [Finset.sum_eq_zero fun p hp => by rw [key p hp]; rfl] at this
    simpa using this
  · funext s
    have ex : ∀ v ∈ S, ∃ r : ℚ, d v (s + 2 * Real.pi * I / Real.log p * r) = 0 := by
      intro v hv
      obtain ⟨n, hn⟩ := (EulerFactorSegments.finite_shift hp (hS v hv) s (fun n => 1 / ((n : ℝ) + 1)) (fun n n' k hk => by
        have a1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
        have a2 : 0 < 1 / ((n' : ℝ) + 1) := by positivity
        have a3 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; simp
        have a4 : 1 / ((n' : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; simp
        have a5 : (k : ℝ) < 1 := by linarith
        have a6 : (-1 : ℝ) < k := by linarith
        have a7 : k < 1 := by exact_mod_cast a5
        have a8 : -1 < k := by exact_mod_cast a6
        obtain rfl : k = 0 := by omega
        simpa using hk)).exists_notMem
      refine ⟨1 / ((n : ℚ) + 1), ?_⟩
      simp only [Set.mem_ofPred_eq, not_not] at hn
      convert hn using 4
      push_cast
      rfl
    choose! r hr using ex
    have := hsum (fun v => if v = u then 0 else r v) s
    rw [← Finset.add_sum_erase S _ hu, Finset.sum_eq_zero fun v hv => by
      rw [if_neg (Finset.mem_erase.1 hv).1]; exact hr v (Finset.mem_erase.1 hv).2] at this
    simpa using this
  · funext s
    have hn : ∀ n : ℕ, d (s - n) = d s := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [← ih, ← hd (s - n)]; congr 1; push_cast; ring
    by_contra hs
    obtain ⟨n, hn'⟩ := exists_nat_gt (B + s.re)
    have := (abs_le.1 (hB (s - n) (by rw [hn]; exact hs))).1
    simp at this
    linarith

end LocalLanglandsTheory
