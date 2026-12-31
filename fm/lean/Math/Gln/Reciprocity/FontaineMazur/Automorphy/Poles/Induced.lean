import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Euler

noncomputable section

open Filter Topology Real Finset
open Polynomial (nthRoots)

namespace FontaineMazurTheory.Automorphy.Poles

private theorem roots_eq {f : ℕ} (hf : 0 < f) : ∃ ζ : ℂ, IsPrimitiveRoot ζ f ∧
    ∀ y : ℂ, nthRoots f (y ^ f) = (range f).val.map (ζ ^ · * y) :=
  have h := Complex.isPrimitiveRoot_exp f hf.ne'
  ⟨_, h, fun _ => h.nthRoots_eq rfl⟩

theorem nthRoots_mul {f : ℕ} (hf : 0 < f) (x c : ℂ) : nthRoots f (x ^ f * c) = (nthRoots f c).map (x * ·) := by
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hf
  obtain ⟨ζ, -, h⟩ := roots_eq hf
  simp [← mul_pow, h, mul_left_comm x]

theorem prod_nthRoots {f : ℕ} (hf : 0 < f) (x c : ℂ) : ((nthRoots f c).map (1 - · * x)).prod = 1 - c * x ^ f := by
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hf
  obtain ⟨ζ, hζ, h⟩ := roots_eq hf
  rw [h, Multiset.map_map, prod_map_val]
  simpa [Polynomial.eval_prod, mul_assoc] using congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod hζ hf (mul_pow y x f)).symm

theorem sum_nthRoots {f : ℕ} (hf : 0 < f) (e : ℕ) (c : ℂ) :
    ((nthRoots f c).map (· ^ e)).sum = if f ∣ e then f * c ^ (e / f) else 0 := by
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hf
  obtain ⟨ζ, hζ, h⟩ := roots_eq hf
  rw [h, Multiset.map_map, sum_map_val]
  simp only [Function.comp_apply, mul_pow, ← sum_mul, pow_right_comm ζ _ e]
  split_ifs with k
  · simp [(hζ.pow_eq_one_iff_dvd e).2 k, ← pow_mul, Nat.mul_div_cancel' k]
  · rw [geom_sum_eq (mt (hζ.pow_eq_one_iff_dvd e).1 k), pow_right_comm ζ e, hζ.pow_eq_one]; simp

theorem multiset_eq_of_sums {A B : Multiset ℂ} (h : ∀ e : ℕ, (A.map (· ^ e)).sum = (B.map (· ^ e)).sum) : A = B := by
  have poly (P : Polynomial ℂ) : (A.map P.eval).sum = (B.map P.eval).sum := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simp [hP, hQ]
    | monomial e c => simp [Multiset.sum_map_mul_left, h]
  ext x
  have := poly (∏ y ∈ (A + B).toFinset.erase x, (.X - .C y))
  rw [Multiset.sum_map_eq_nsmul_single x, Multiset.sum_map_eq_nsmul_single (m := B) x] at this
  · simpa [Polynomial.eval_prod, prod_eq_zero_iff, sub_eq_zero] using this
  all_goals intro y ne mem; simp [Polynomial.eval_prod, prod_eq_zero_iff, sub_eq_zero, ne, mem]

theorem order_prod (Γ : Multiset ℂ) {L : ℂ} (hL : L ≠ 0) (w z : ℂ) :
    letI F (s : ℂ) := (Γ.map (1 - · * Complex.exp (-(s + w) * L))).prod
    AnalyticAt ℂ F z ∧ analyticOrderAt F z = Γ.count (Complex.exp ((z + w) * L)) := by
  induction Γ using Multiset.induction with
  | empty => simp [analyticAt_const, analyticOrderAt_eq_zero]
  | cons γ Γ ih =>
    have an : AnalyticAt ℂ (fun s => 1 - γ * Complex.exp (-(s + w) * L)) z := by fun_prop
    have zero : 1 - γ * Complex.exp (-(z + w) * L) = 0 ↔ Complex.exp ((z + w) * L) = γ := by
      rw [sub_eq_zero, neg_mul, Complex.exp_neg, eq_mul_inv_iff_mul_eq₀ (Complex.exp_ne_zero _), one_mul]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine ⟨an.mul ih.1, (analyticOrderAt_mul an ih.1).trans ?_⟩
    rw [ih.2, Multiset.count_cons, Nat.cast_add, add_comm]
    congr 1
    split_ifs with k
    · refine an.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (zero.2 k) ?_
      rw [(((((hasDerivAt_id' z).add_const w).fun_neg.mul_const L).cexp.const_mul γ).const_sub 1).deriv]
      simp [← k, hL]
    · exact an.analyticOrderAt_eq_zero.2 (mt zero.1 k)

variable {K : Type} [Field K] [NumberField K] {N p : ℕ} {ι : Type} [Fintype ι] {c : Place K → ι → ℂ} {γ : ℂ}

def induced (p : ℕ) (c : Place K → ι → ℂ) : Multiset ℂ :=
  (above K p).val.bind fun v => univ.val.bind fun i => nthRoots (inertia v) (c v i)

theorem mem_induced : γ ∈ induced p c ↔ ∃ v ∈ above K p, ∃ i, γ ^ inertia v = c v i := by
  simp [induced, Polynomial.mem_nthRoots (inertia_pos _)]

theorem exists_mem_induced {v : Place K} (hv : v ∈ above K p) (c : Place K → ι → ℂ) (i : ι) :
    ∃ γ ∈ induced p c, γ ^ inertia v = c v i :=
  (IsAlgClosed.exists_pow_nat_eq (c v i) (inertia_pos v)).imp fun _ h => ⟨mem_induced.2 ⟨v, hv, i, h⟩, h⟩

theorem power_eq (hp : p.Prime) {v : Place K} (hv : v ∈ above K p) (s : ℂ) :
    power v s = Complex.exp (-s * (log p : ℝ)) ^ inertia v := by
  rw [power, log_q_eq hp hv, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_left_comm]

theorem induced_twist (hp : p.Prime) (w : ℂ) :
    induced p (twist w c) = (induced p c).map (Complex.exp (-w * (log p : ℝ)) * ·) := by
  simp only [induced, Multiset.map_bind]
  exact Multiset.bind_congr fun v hv => by simp only [twist, power_eq hp hv, nthRoots_mul (inertia_pos v)]

theorem order_factor (hp : p.Prime) (hN : ¬p ∣ N) (w z : ℂ) :
    analyticOrderAt (fun s => factor p (off N c) (s + w)) z = (induced p c).count (Complex.exp ((z + w) * (log p : ℝ))) := by
  rw [← (order_prod _ (Complex.ofReal_ne_zero.2 (log_pos (Nat.one_lt_cast.2 hp.one_lt)).ne') w z).2]
  congr 1; ext s
  simp only [induced, Multiset.map_bind, Multiset.prod_bind, prod_nthRoots (inertia_pos _), prod_map_val]
  exact prod_congr rfl fun v hv => by simp only [off, not_divides hp hN hv, if_false, power_eq hp hv]

theorem sum_induced (e : ℕ) : ((induced p c).map (· ^ e)).sum =
    ∑ v ∈ above K p with inertia v ∣ e, inertia v * ∑ i, c v i ^ (e / inertia v) := by
  simp only [induced, Multiset.map_bind, Multiset.sum_bind, sum_nthRoots (inertia_pos _), sum_map_val]
  simp [sum_filter, mul_sum]

theorem card_induced : (induced p c).card = (∑ v ∈ above K p, inertia v) * Fintype.card ι :=
  Nat.cast_injective (R := ℂ) (by simpa [sum_mul] using sum_induced (p := p) (c := c) 0)

theorem exists_exponent (hp : p.Prime) (hc : ∀ v ∈ above K p, ∀ i, c v i ≠ 0 ∧ |log ‖c v i‖| ≤ log (RamanujanSelberg.q v))
    (h : γ ∈ induced p c) : ∃ z : ℂ, ‖z‖ ≤ 10 ∧ Complex.exp ((z + 1) * (log p : ℝ)) = γ := by
  obtain ⟨v, hv, i, eq⟩ := mem_induced.1 h
  obtain ⟨ne, le⟩ := hc v hv i
  have half : 1 / 2 ≤ log p := half_le_log (mod_cast hp.two_le)
  rw [← eq, norm_pow, log_pow, log_q_eq hp hv, abs_mul, Nat.abs_cast] at le
  have le := le_of_mul_le_mul_left le (Nat.cast_pos.2 (inertia_pos v))
  refine ⟨Complex.log γ / (log p : ℝ) - 1, (norm_sub_le _ _).trans ?_, ?_⟩
  · rw [norm_one, ← le_sub_iff_add_le, norm_div, Complex.norm_of_nonneg (by linarith), div_le_iff₀ (by linarith)]
    grw [Complex.norm_le_abs_re_add_abs_im, Complex.log_re, Complex.log_im, Complex.abs_arg_le_pi, pi_le_four]
    linarith
  · rw [sub_add_cancel, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (by linarith)),
      Complex.exp_log (ne_zero_pow (inertia_pos v).ne' (eq ▸ ne))]

theorem exists_avoid (hp : p.Prime) (hN : ¬p ∣ N) (c : Place K → ι → ℂ) (Z : Finset ℂ) (s : ℂ)
    (large : 2 * (#Z + #(above K N) * Fintype.card ι : ℝ) ≤ log p) :
    ∃ y : ℂ, ‖y‖ ≤ 4 ∧ Complex.exp (y * (log p : ℝ)) = 1 ∧ s + y ∉ Z ∧ factor N c (s + y) ≠ 0 := by
  classical
  have pos : 0 < log p := log_pos (mod_cast hp.one_lt)
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℂ, ∀ j, y j = (2 * π * j / log p : ℝ) * Complex.I := ⟨_, fun _ => rfl⟩
  have im (j) : (y j).im * log p = 2 * π * j := by rw [hy, Complex.mul_I_im, Complex.ofReal_re, div_mul_cancel₀ _ pos.ne']
  by_contra! bad
  have := card_le_card_of_forall_subsingleton (s := range (#Z + #(above K N) * Fintype.card ι + 1))
    (t := Z.disjSum (above K N ×ˢ (univ : Finset ι)))
    (fun j => Sum.elim (s + y j = ·) fun x => 1 = c x.1 x.2 * power x.1 (s + y j)) (fun j hj => ?_) ?_
  · simp at this
  · by_cases k : s + y j ∈ Z
    · exact ⟨.inl _, inl_mem_disjSum.2 k, rfl⟩
    have hj : (j : ℝ) ≤ #Z + #(above K N) * Fintype.card ι := mod_cast mem_range_succ_iff.1 hj
    have := bad (y j) (by
      rw [hy, norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg (by positivity), div_le_iff₀ pos]
      grw [pi_le_four]; linarith) (Complex.exp_eq_one_iff.2 ⟨j, by
      rw [hy, mul_right_comm, ← Complex.ofReal_mul, div_mul_cancel₀ _ pos.ne']; push_cast; ring⟩) k
    simp only [factor, prod_eq_zero_iff, sub_eq_zero] at this
    obtain ⟨v, hv, i, -, eq⟩ := this
    exact ⟨.inr (v, i), by simpa, eq⟩
  rintro (z | ⟨v, i⟩) mem j ⟨-, hj⟩ j' ⟨-, hj'⟩
  · have := im j
    rw [add_left_cancel (Eq.trans hj (Eq.symm hj')), im] at this
    simpa using this.symm
  have ne : under v ≠ p := fun k => hN (k ▸ divides_iff.1
    ((mem_above (Nat.pos_of_ne_zero fun k : N = 0 => hN (k ▸ dvd_zero p))).1 (by simpa using mem)))
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (Eq.symm hj)) (Eq.trans (Eq.symm hj) hj'))
  have hm := congrArg Complex.im hm
  simp at hm
  have eq : ((j' - j : ℤ) : ℝ) * log (RamanujanSelberg.q v) = m * log p := mul_left_cancel₀ two_pi_pos.ne' (by
    push_cast; linear_combination log p * hm + log (RamanujanSelberg.q v) * (im j - im j'))
  have eq := congrArg (|·|) eq
  simp only [abs_mul, abs_of_pos pos, abs_of_pos (log_q_pos v), ← Int.cast_abs, ← Nat.cast_natAbs, ← log_pow] at eq
  have eq := log_injOn_pos (pow_pos (q_pos v) _) (pow_pos (Nat.cast_pos (α := ℝ).2 hp.pos) _) eq
  rw [q_eq] at eq
  have eq : (under v ^ inertia v) ^ (j' - j : ℤ).natAbs = p ^ m.natAbs := by exact_mod_cast eq
  by_contra k
  exact ne (Nat.prime_eq_prime_of_dvd_pow (under_prime v) hp (eq ▸ dvd_pow (dvd_pow_self _ (inertia_pos v).ne') (by omega)))

end FontaineMazurTheory.Automorphy.Poles
