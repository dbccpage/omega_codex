import Gln.GaussianModel.RankTwo.Automorphic.CharacterFamilies.WiltonBound
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Counting

noncomputable section
namespace Automorphic.Family
open NumberField Finset Module Filter ComplexConjugate
open Real (exp log)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {a b : Ideal (𝓞 F) → ℂ} {𝔞 𝔫 𝔯 : Ideal (𝓞 F)} {φ : (InfinitePlace F → ℂ) → ℂ} {B δ : ℝ}
  {𝔮 : Place F} {S : Finset (Ideal (𝓞 F))} {U : Finset (𝓞 F)} {ν : 𝓞 F}

theorem sum_entry (n : 𝔞 ≠ ⊥) (s : ∀ 𝔪, a 𝔪 ≠ 0 → 𝔪 ∈ S) (u : ∀ μ, entry φ 𝔞 a ν μ ≠ 0 → μ ∈ U) (p : 𝓞 F → Prop) [DecidablePred p] :
    ∑ μ ∈ U, (if p μ then 1 else 0) * entry φ 𝔞 a ν μ = ∑ 𝔪 ∈ S, conj (a 𝔪) * ∑' μ, if 𝔞 * 𝔪 = .span {μ} ∧ p μ then φ (emb μ / emb ν) else 0 := by
  trans ∑ 𝔪 ∈ S, ∑ μ ∈ U, conj (a 𝔪) * if 𝔞 * 𝔪 = .span {μ} ∧ p μ then φ (emb μ / emb ν) else 0
  · rw [sum_comm]
    refine sum_congr rfl fun μ _ => ?_
    obtain d | ⟨𝔪, d⟩ := em' (𝔞 ∣ .span {μ})
    · simp [entry, dilate_of_not_dvd d, show ∀ 𝔪, 𝔞 * 𝔪 ≠ .span {μ} from fun _ e => d ⟨_, e.symm⟩]
    rw [sum_eq_single 𝔪 (fun _ _ k => by simp [d, n, k]) fun k => by simp [not_imp_comm.1 (s 𝔪) k]]
    simp [entry, d, dilate_mul n]
  refine sum_congr rfl fun 𝔪 _ => .trans (tsum_eq_sum fun μ k => ?_).symm tsum_mul_left
  split_ifs with e
  exacts [by simpa only [entry, ← e.1, dilate_mul n] using not_imp_comm.1 (u μ) k, mul_zero _]

def excess (X : Family 𝔮 B) (S : Finset (Ideal (𝓞 F))) (a : Ideal (𝓞 F) → ℂ) (𝔯 𝔫 : Ideal (𝓞 F)) : ℂ :=
  ∑ 𝔪 ∈ S, conj (a 𝔪) * (X.mean 𝔫 (𝔯 * 𝔪) - if 𝔯 * 𝔪 = 𝔫 then 1 else 0)

theorem HasKernel.excess {X : Family 𝔮 B} (h : X.HasKernel φ δ) (one : φ 1 = 1) (n : ¬𝔮.asIdeal ∣ 𝔞) (r : 𝔯 ≠ ⊥) (z : ν ≠ 0) (e : 𝔞 * 𝔫 = .span {ν})
    (s : ∀ 𝔪, a 𝔪 ≠ 0 → 𝔪 ∈ S) (u : ∀ μ, entry φ (𝔞 * 𝔯) a ν μ ≠ 0 → μ ∈ U) : ‖X.excess S a 𝔯 𝔫 -
      ∑ μ ∈ U, ((if ν ∉ 𝔮.asIdeal ∧ μ - ν ∈ 𝔮.asIdeal then 1 else 0) - if μ = ν then 1 else 0) * entry φ (𝔞 * 𝔯) a ν μ‖ ≤ (∑ 𝔪 ∈ S, ‖a 𝔪‖) * δ := by
  have k := ne_bot_of_not_dvd n
  simp only [sub_mul, sum_sub_distrib, sum_entry (mul_ne_zero k r) s u]
  simp only [Family.excess, ← sum_sub_distrib, ← mul_sub, sum_mul, mul_assoc]
  refine norm_sum_le_of_le _ fun 𝔪 _ => norm_mul_le_of_le (Complex.norm_conj _).le ?_
  have self : emb ν / emb ν = 1 := funext fun w => div_self (norm_ne_zero_iff.1 (by simpa [norm_emb_eq]))
  have : (∑' μ, if 𝔞 * (𝔯 * 𝔪) = .span {μ} ∧ μ = ν then φ (emb μ / emb ν) else 0) = if 𝔯 * 𝔪 = 𝔫 then 1 else 0 := by
    rw [tsum_eq_single ν (by simp +contextual)]; simp [← e, k, self, one]
  rw [this, sub_sub_sub_cancel_right]
  by_cases m : ν ∈ 𝔮.asIdeal
  · have d := (𝔮.prime.dvd_or_dvd (e ▸ Ideal.dvd_span_singleton.2 m)).resolve_left n
    have (i : X.ι) : (X.ψ i).χ 𝔫 = 0 := (X.ψ i).eq_zero _ fun c => isCoprime_place.1 ((X.admissible i).modulus ▸ c.symm) d
    simpa [mean, this, m] using (norm_nonneg _).trans (h ⊤ ⊤ ⊤ 1 𝔮.asIdeal.one_notMem (by simp))
  · simpa [m] using h 𝔞 𝔫 (𝔯 * 𝔪) ν m e

structure Setting (φ : (InfinitePlace F → ℂ) → ℂ) (b : Ideal (𝓞 F) → ℂ) (T x Q : ℝ) (X : ∀ 𝔮 : Place F, Family 𝔮 B) : Prop where
  one : 1 ≤ B
  height : B ≤ T
  long : Q ≤ exp x
  short : exp x ≤ Q ^ 2
  kernel : ∃ δ, (∑ 𝔪 ∈ ideals F (exp (x + 1)), ‖term b B T x 𝔪‖) * δ ≤ Q⁻¹ ∧ ∀ 𝔮 ∈ moduli F Q, (X 𝔮).HasKernel φ δ

theorem IsKernel.one_class (h : IsKernel φ) (wil : WiltonBound b) : ∃ N : ℕ, ∀ 𝔯 ≠ ⊥, ∀ 𝔞 : Ideal (𝓞 F), 𝔞 ≠ ⊥ → ∃ M, ∀ {B T x Q} {X : ∀ 𝔮, Family 𝔮 B},
    Setting φ b T x Q X → 𝔞.absNorm < Q → ∀ (s : Finset (Ideal (𝓞 F))) (f : _ → ℂ), (∀ 𝔫 ∈ s, ‖f 𝔫‖ ≤ 1) →
      (∀ 𝔫 ∈ s, (𝔞 * 𝔫).IsPrincipal ∧ 𝔫 ≠ ⊥ ∧ |x + log (Ideal.absNorm 𝔯) - log 𝔫.absNorm| ≤ 1) →
        ∑ 𝔮 ∈ moduli F Q, ‖∑ 𝔫 ∈ s, f 𝔫 * (X 𝔮).excess (ideals F (exp (x + 1))) (term b B T x) 𝔯 𝔫‖ ≤ M * (T ^ N * exp x) := by
  obtain ⟨N, bil⟩ := h.bilinear wil
  refine ⟨N, fun 𝔯 r 𝔞 n => ?_⟩
  obtain ⟨C, gen⟩ := exists_generator F (|log 𝔞.absNorm + log 𝔯.absNorm| + 1)
  obtain ⟨D, le, M, p, bil⟩ := bil _ (mul_ne_zero n r) C
  obtain ⟨d, two⟩ := pow_unbounded_of_one_lt ((2 * exp D) ^ finrank ℚ F) one_lt_two
  obtain ⟨L, _, mod⟩ := card_moduli_le F
  let K := (6 * exp |D|) ^ finrank ℚ F
  refine ⟨M * (K * (1 + (d + 2) ^ 2 + 2 * (d + 2)) + L) + L * K, fun {B T x Q X} ⟨one, lt, long, short, δ, small, ker⟩ big s f unit mem => ?_⟩
  have Q₁ := (one_le_absNorm n).trans big.le
  have deg : (0 : ℝ) < finrank ℚ F := mod_cast finrank_pos
  obtain ⟨t, z, rfl⟩ : ∃ t ≥ 0, finrank ℚ F * t = x := ⟨_, div_nonneg (Real.one_le_exp_iff.1 (Q₁.trans long)) deg.le, mul_div_cancel₀ _ deg.ne'⟩
  have (𝔫) (m : 𝔫 ∈ s) : ∃ ν ∈ box F C t, 𝔞 * 𝔫 = .span {ν} := by
    obtain ⟨⟨μ, e : _ = Ideal.span _⟩, k, l⟩ := mem 𝔫 m
    refine e ▸ gen t μ (mt Ideal.span_singleton_eq_bot.2 (e ▸ mul_ne_zero n k)) ?_
    grw [← e, log_absNorm_mul n k, ← l, ← abs_sub]; exact (congrArg _ (by ring)).le
  choose! ν m e using this
  obtain ⟨supp, bil⟩ := bil t z B one T lt
  have inj : Set.InjOn ν s := fun i p j q k => mul_left_cancel₀ n (by rw [e i p, e j q, k])
  have sub (i k) : ν i ∈ ball F (2 * exp (D + t)) ∧ ν i ≠ 0 := ⟨mem_ball.2 fun w =>
    (mem_ball.1 (mem_filter.1 (box_mono le (m i k))).1 w).trans (by linarith [Real.exp_pos (D + t)]), (Family.mem_box.1 (m i k)).1⟩
  have main := (bil s ν inj m).sum_moduli (by have := one.trans lt; positivity) (fun μ a k => card_factors (Q := Q) (m := d) (by positivity) k a (by
    grw [← two, ← short, Real.exp_nat_mul, ← mul_pow, Real.exp_add, mul_assoc])) sub unit
  have cH : #(ball F (2 * exp (D + t))) ≤ K * exp (finrank ℚ F * t) := by
    refine .trans (mod_cast card_le_card fun μ k => mem_ball.2 fun w => (mem_ball.1 k w).trans (by grw [← le_abs_self D]))
      ((card_ball (F := F) (R := 2 * exp (|D| + t)) (by linarith [Real.one_le_exp (x := |D| + t) (by positivity)])).trans_eq ?_)
    rw [Real.exp_nat_mul, ← mul_pow, Real.exp_add]; congr 1; ring
  have cs : #s ≤ K * exp (finrank ℚ F * t) := .trans (mod_cast card_le_card_of_injOn ν (fun i k => (sub i k).1) inj) cH
  have cQ := mod Q (by positivity)
  have T₁ := one_le_pow₀ (n := N) (one.trans lt)
  refine (sum_le_sum fun 𝔮 q => ?_).trans (sum_add_distrib.trans_le ((add_le_add main (sum_const (#s * Q⁻¹)).le).trans ?_))
  · refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl ?_)
    rw [← sum_sub_distrib, ← nsmul_eq_mul #s, ← sum_const]
    refine norm_sum_le_of_le _ fun 𝔫 k => ?_
    grw [← mul_sub, norm_mul, unit 𝔫 k, one_mul, ← small]
    refine (ker 𝔮 q).excess h.one (fun d => big.not_ge ((mem_moduli.1 q).2.1.trans (absNorm_le_of_dvd n d))) r (sub 𝔫 k).2 (e 𝔫 k)
      (fun 𝔪 o => mem_ideals.2 ((of_term_ne_zero one o).imp_right fun l => Real.le_exp_of_log_le ?_)) (supp _ (m 𝔫 k))
    linarith [neg_le_of_abs_le l]
  rw [add_mul _ (L * K)]
  refine add_le_add ?_ ?_
  · grw [cs, cH, cQ, long]; push_cast; exact le_of_eq (by ring)
  · grw [nsmul_eq_mul, cs, cQ, ← T₁]; exact le_of_eq (by field_simp)

theorem IsKernel.all_classes (h : IsKernel φ) (wil : WiltonBound b) : ∃ N : ℕ, ∀ 𝔯 ≠ ⊥, ∀ᶠ B in atTop, ∀ {T x Q} {X : ∀ 𝔮, Family 𝔮 B},
    Setting φ b T x Q X → B ≤ Q → ∀ (s : Finset (Ideal (𝓞 F))) (f : _ → ℂ), ∀ L ≥ 0, (∀ 𝔫 ∈ s, ‖f 𝔫‖ ≤ L) →
      (∀ 𝔫, f 𝔫 ≠ 0 → 𝔫 ≠ ⊥ ∧ |x + log (Ideal.absNorm 𝔯) - log 𝔫.absNorm| ≤ 1) →
        ∑ 𝔮 ∈ moduli F Q, ‖∑ 𝔫 ∈ s, f 𝔫 * (X 𝔮).excess (ideals F (exp (x + 1))) (term b B T x) 𝔯 𝔫‖ ≤ L * (B * (T ^ N * exp x)) := by
  obtain ⟨N, h⟩ := h.one_class wil
  refine ⟨N, fun 𝔯 r => ?_⟩
  choose 𝔞 e using ClassGroup.mk0_surjective (R := 𝓞 F)
  choose M h using fun c => h 𝔯 r (𝔞 c) (nonZeroDivisors.coe_ne_zero _)
  have (𝔫 : Ideal (𝓞 F)) (n : 𝔫 ≠ ⊥) : ∃ c, ((𝔞 c).1 * 𝔫).IsPrincipal :=
    let 𝔪 : nonZeroDivisors _ := ⟨𝔫, mem_nonZeroDivisors_of_ne_zero n⟩
    ⟨(ClassGroup.mk0 𝔪)⁻¹, (ClassGroup.mk0_eq_one_iff (𝔞 _ * 𝔪).2).1 ((map_mul _ _ 𝔪).trans (by simp [e]))⟩
  choose! cl e using this
  filter_upwards [eventually_ge_atTop (∑ c, M c), eventually_all.2 fun c => eventually_gt_atTop ((𝔞 c).1.absNorm : ℝ)]
    with B le big T x Q X S q s f L p unit supp
  rcases p.le.eq_or_lt with rfl | p
  · simp_all only [norm_le_zero_iff, zero_mul, sum_const_zero, norm_zero, le_rfl]
  have := S.one.trans S.height
  have k (c) := h c S ((big c).trans_le q) {𝔫 ∈ {𝔫 ∈ s | f 𝔫 ≠ 0} | cl 𝔫 = c} (f · / L)
    (fun 𝔫 m => by rw [norm_div, Complex.norm_of_nonneg p.le, div_le_one p]; exact unit 𝔫 (by grind)) fun 𝔫 m => by
      obtain ⟨k, rfl⟩ := mem_filter.1 m
      have := supp 𝔫 (mem_filter.1 k).2
      exact ⟨e 𝔫 this.1, this⟩
  refine .trans ?_ (mul_le_mul_of_nonneg_left ((sum_le_sum (s := univ) fun c _ => k c).trans (by grw [← sum_mul, le])) p.le)
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun 𝔮 _ => ?_
  grw [← norm_sum_le, sum_fiberwise _ cl, sum_filter_of_ne (by simp +contextual)]
  simp only [div_mul_eq_mul_div, ← sum_div, norm_div, Complex.norm_of_nonneg p.le, mul_div_cancel₀ _ p.ne', le_rfl]

end Automorphic.Family
