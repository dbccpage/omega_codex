import Mathlib

noncomputable section

open Filter

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace HyperplaneVariance

open Finset

theorem sum_mul_shift {K : Type} [Field K] [Fintype K] {N : ℕ} (c v : Fin N → K) (hv : v ⬝ᵥ c = 1)
    (F : (Fin N → K) → ℝ) (hF : ∀ a (t : K), F (a + t • v) = F a) (G : K → ℝ) :
    (Fintype.card K : ℝ) * ∑ a, F a * G (a ⬝ᵥ c) = (∑ a, F a) * ∑ t, G t := by
  have one (t : K) : ∑ a, F a * G (a ⬝ᵥ c) = ∑ a, F a * G (a ⬝ᵥ c + t) := by
    rw [← Equiv.sum_comp (Equiv.addRight (t • v))]
    refine sum_congr rfl fun a _ => ?_
    rw [Equiv.coe_addRight]
    simp only [hF, add_dotProduct, smul_dotProduct, hv, smul_eq_mul, mul_one]
  calc _ = ∑ _t : K, ∑ a, F a * G (a ⬝ᵥ c) := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ t : K, ∑ a, F a * G (a ⬝ᵥ c + t) := sum_congr rfl fun t _ => one t
    _ = ∑ a, F a * ∑ t, G t := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [← mul_sum, ← Equiv.sum_comp (Equiv.addLeft (a ⬝ᵥ c)) G]
      rfl
    _ = _ := by rw [sum_mul]

theorem exists_dual_one {K : Type} [Field K] {N : ℕ} {c : Fin N → K} (hc : c ≠ 0) : ∃ v, v ⬝ᵥ c = 1 := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hc
  exact ⟨Pi.single l (c l)⁻¹, by rw [single_dotProduct]; exact inv_mul_cancel₀ hl⟩

theorem exists_dual_two {K : Type} [Field K] {N : ℕ} {b c : Fin N → K} (hb : b ≠ 0) (h : LinearIndependent K ![b, c]) :
    ∃ v, v ⬝ᵥ b = 0 ∧ v ⬝ᵥ c = 1 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hb
  have hk' : b k ≠ 0 := hk
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ((LinearIndependent.pair_iff' hb).1 h (c k / b k))
  have hD : b k * c l - b l * c k ≠ 0 := by
    intro e
    apply hl
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -e
  refine ⟨(b k * c l - b l * c k)⁻¹ • (Pi.single l (b k) - Pi.single k (b l)), ?_, ?_⟩
  · rw [smul_dotProduct, sub_dotProduct, single_dotProduct, single_dotProduct, mul_comm (b k) (b l), sub_self, smul_zero]
  · rw [smul_dotProduct, sub_dotProduct, single_dotProduct, single_dotProduct, smul_eq_mul]
    exact inv_mul_cancel₀ hD

theorem sum_sq {K S : Type} [Field K] [Fintype K] [Fintype S] {N : ℕ} (co : S → Fin N → K) (ne : ∀ x, co x ≠ 0)
    (independent : ∀ x y, x ≠ y → LinearIndependent K ![co x, co y]) (w : K → ℝ) (hw : ∑ t, w t = 0) :
    (Fintype.card K : ℝ) * ∑ a : Fin N → K, (∑ x, w (a ⬝ᵥ co x)) ^ 2 =
      Fintype.card S * (Fintype.card K ^ N * ∑ t, w t ^ 2) := by
  classical
  have diag (x : S) : (Fintype.card K : ℝ) * ∑ a : Fin N → K, w (a ⬝ᵥ co x) * w (a ⬝ᵥ co x) =
      Fintype.card K ^ N * ∑ t, w t ^ 2 := by
    obtain ⟨v, hv⟩ := exists_dual_one (ne x)
    have := sum_mul_shift (co x) v hv (fun _ => 1) (fun _ _ => rfl) fun t => w t ^ 2
    simpa [sq] using this
  have off (x y : S) (h : x ≠ y) : (Fintype.card K : ℝ) * ∑ a : Fin N → K, w (a ⬝ᵥ co x) * w (a ⬝ᵥ co y) = 0 := by
    obtain ⟨v, hv, hv'⟩ := exists_dual_two (ne x) (independent x y h)
    rw [sum_mul_shift (co y) v hv' (fun a => w (a ⬝ᵥ co x)) ?_ w, hw, mul_zero]
    intro a t
    simp only [add_dotProduct, smul_dotProduct, hv, smul_zero, add_zero]
  calc _ = ∑ x, ∑ y, (Fintype.card K : ℝ) * ∑ a : Fin N → K, w (a ⬝ᵥ co x) * w (a ⬝ᵥ co y) := by
        simp only [sq, sum_mul_sum]
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm, mul_sum]
    _ = ∑ _x : S, (Fintype.card K : ℝ) ^ N * ∑ t, w t ^ 2 := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_eq_single x (fun y _ h => off x y h.symm) (fun h => (h (mem_univ x)).elim), diag]
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

theorem card_ne_zero {K : Type} [Field K] [Fintype K] [DecidableEq K] {N : ℕ} {Δ : MvPolynomial (Fin N) K} (hΔ : Δ ≠ 0)
    (degree : 2 * Δ.totalDegree ≤ Fintype.card K) :
    Fintype.card K ^ N ≤ 2 * #{a : Fin N → K | MvPolynomial.eval a Δ ≠ 0} := by
  have h := MvPolynomial.schwartz_zippel_totalDegree hΔ univ
  rw [Fintype.piFinset_univ, card_univ] at h
  have q : 0 < Fintype.card K := Fintype.card_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  have h' : #{a : Fin N → K | MvPolynomial.eval a Δ = 0} * Fintype.card K ≤ Δ.totalDegree * Fintype.card K ^ N := by
    exact_mod_cast h
  have s := card_filter_add_card_filter_not (s := (univ : Finset (Fin N → K))) fun a => MvPolynomial.eval a Δ = 0
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at s
  have h2 : 2 * #{a : Fin N → K | MvPolynomial.eval a Δ = 0} ≤ Fintype.card K ^ N := by
    refine Nat.le_of_mul_le_mul_right ?_ q
    have := Nat.mul_le_mul_right (Fintype.card K ^ N) degree
    nlinarith
  simp only [ne_eq]
  omega

theorem coeff_eq_zero {T : Finset ℂ} {c : ℂ → ℂ} (h : ∀ᶠ n : ℕ in atTop, ∑ z ∈ T, c z * z ^ n = 0) {z : ℂ} (mem : z ∈ T)
    (hz : z ≠ 0) : c z = 0 := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 h
  have li := (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp (powersHom ℂ) (powersHom ℂ).injective
  have := linearIndependent_iff'.1 li T (fun z => c z * z ^ k) ?_ z mem
  · exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero k hz)
  · funext n
    rw [Finset.sum_apply, Pi.zero_apply, ← hk (k + n.toAdd) (Nat.le_add_right _ _)]
    refine sum_congr rfl fun z _ => ?_
    simp [pow_add, mul_assoc]

open scoped Classical in
theorem sum_pow_eq {T : Finset ℂ} {s : Multiset ℂ} (h : ∀ z ∈ s, z ∈ T) (n : ℕ) :
    (s.map (· ^ n)).sum = ∑ z ∈ T, (s.count z : ℂ) * z ^ n := by
  rw [sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  refine sum_subset (fun z hz => h z (Multiset.mem_toFinset.1 hz)) fun z _ hz => ?_
  rw [Multiset.count_eq_zero_of_notMem (fun h => hz (Multiset.mem_toFinset.2 h)), Nat.cast_zero, zero_mul]

end HyperplaneVariance

theorem exists_small_deviation {K S : Type} [Field K] [Finite K] {N : ℕ} (co : S → Fin N → K) (ne : ∀ x, co x ≠ 0)
    (independent : ∀ x y, x ≠ y → LinearIndependent K ![co x, co y]) {Δ : MvPolynomial (Fin N) K} (hΔ : Δ ≠ 0)
    (degree : 2 * Δ.totalDegree ≤ Nat.card K) : ∃ a : Fin N → K, MvPolynomial.eval a Δ ≠ 0 ∧
      ((Nat.card S : ℝ) - Nat.card K * Nat.card {x // ∑ l, a l * co x l = 0}) ^ 2 ≤ 2 * Nat.card S * Nat.card K := by
  classical
  have : Finite S := by
    refine Finite.of_injective co fun x y h => ?_
    by_contra xy
    exact (LinearIndependent.pair_iff' (ne x)).1 (independent x y xy) 1 (by rw [one_smul, h])
  cases nonempty_fintype S
  cases nonempty_fintype K
  simp only [Nat.card_eq_fintype_card] at degree ⊢
  have q : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have m : (0 : ℝ) ≤ Fintype.card S := Nat.cast_nonneg _
  set w : K → ℝ := fun t => 1 - if t = 0 then (Fintype.card K : ℝ) else 0 with hw
  have w1 : ∑ t, w t = 0 := by simp [hw]
  have w2 : ∑ t, w t ^ 2 = (Fintype.card K : ℝ) ^ 2 - Fintype.card K := by
    have (t : K) : w t ^ 2 = 1 + if t = 0 then ((Fintype.card K : ℝ) ^ 2 - 2 * Fintype.card K) else 0 := by
      simp only [hw]
      split_ifs <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  have dev (a : Fin N → K) : (Fintype.card S : ℝ) - Fintype.card K * Fintype.card {x // ∑ l, a l * co x l = 0} =
      ∑ x, w (a ⬝ᵥ co x) := by
    simp only [hw, dotProduct]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_subtype,
      nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm]
  have total := HyperplaneVariance.sum_sq co ne independent w w1
  rw [w2] at total
  have total' : ∑ a : Fin N → K, (∑ x, w (a ⬝ᵥ co x)) ^ 2 =
      Fintype.card S * (Fintype.card K ^ N * (Fintype.card K - 1)) := mul_left_cancel₀ q.ne' (by rw [total]; ring)
  have big := HyperplaneVariance.card_ne_zero hΔ degree
  set B := Finset.univ.filter fun a : Fin N → K => MvPolynomial.eval a Δ ≠ 0 with hB
  have big' : (Fintype.card K : ℝ) ^ N ≤ 2 * B.card := by exact_mod_cast big
  have Q : (0 : ℝ) < Fintype.card K ^ N := pow_pos q N
  have nonempty : B.Nonempty := Finset.card_pos.1 (Nat.cast_pos (α := ℝ).1 (by linarith))
  obtain ⟨a, ha, le⟩ := Finset.exists_le_of_sum_le (f := fun a => (∑ x, w (a ⬝ᵥ co x)) ^ 2)
    (g := fun _ => 2 * (Fintype.card S : ℝ) * Fintype.card K) nonempty (by
      refine (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans ?_
      rw [total', Finset.sum_const, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left big' (mul_nonneg m q.le), mul_nonneg m Q.le])
  exact ⟨a, (Finset.mem_filter.1 ha).2, by rw [dev]; exact le⟩

theorem frequently_re_pow (s : Finset ℂ) {m : ℕ} (pos : 0 < m) : ∃ᶠ n in atTop, m ∣ n ∧ ∀ α ∈ s, ‖α ^ n‖ ≤ 2 * (α ^ n).re := by
  let x : s → Circle := fun α => Circle.exp (Complex.arg α)
  have near : ∀ᶠ y : s → Circle in nhds 1, ∀ α, (1 / 2 : ℝ) < (y α : ℂ).re := by
    refine eventually_all.2 fun α => ?_
    have : Continuous fun y : s → Circle => (y α : ℂ).re := by fun_prop
    exact this.continuousAt.eventually (lt_mem_nhds (by simp; norm_num))
  have freq := (mapClusterPt_one_atTop_pow (x ^ m)).frequently near
  have lim : Tendsto (fun k : ℕ => m * k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k pos) tendsto_id
  refine lim.frequently (freq.mono fun k hk => ⟨dvd_mul_right _ _, fun α hα => ?_⟩)
  have h := hk ⟨α, hα⟩
  rw [← pow_mul, Pi.pow_apply, Circle.coe_pow] at h
  have e : α ^ (m * k) = ((‖α‖ ^ (m * k) : ℝ) : ℂ) * (x ⟨α, hα⟩ : ℂ) ^ (m * k) := by
    rw [Complex.ofReal_pow, ← mul_pow]
    congr 1
    exact (Complex.norm_mul_exp_arg_mul_I α).symm
  rw [norm_pow, e, Complex.re_ofReal_mul]
  nlinarith [pow_nonneg (norm_nonneg α) (m * k)]

theorem eq_of_eventually_sum_pow {s t : Multiset ℂ} (hs : 0 ∉ s) (ht : 0 ∉ t)
    (eq : ∀ᶠ n in atTop, (s.map (· ^ n)).sum = (t.map (· ^ n)).sum) : s = t := by
  classical
  refine Multiset.ext.2 fun z => ?_
  by_cases hz : z = 0
  · rw [hz, Multiset.count_eq_zero_of_notMem hs, Multiset.count_eq_zero_of_notMem ht]
  have := HyperplaneVariance.coeff_eq_zero (T := insert z (s + t).toFinset) (c := fun z => (s.count z : ℂ) - t.count z)
    (eq.mono fun n hn => ?_) (Finset.mem_insert_self _ _) hz
  · exact_mod_cast sub_eq_zero.1 this
  · rw [HyperplaneVariance.sum_pow_eq (T := insert z (s + t).toFinset) (fun y hy => by simp [hy]),
      HyperplaneVariance.sum_pow_eq (T := insert z (s + t).toFinset) (fun y hy => by simp [hy])] at hn
    simp only [sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (by convert hn)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
