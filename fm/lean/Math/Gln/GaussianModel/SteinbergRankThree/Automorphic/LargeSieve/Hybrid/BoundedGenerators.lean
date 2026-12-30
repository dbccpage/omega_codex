import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Hybrid.GeneralBoxes
import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Hybrid.GallagherLemma

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve.Hybrid

open NumberField Finset Filter Automorphic.Fourth.Large
open GaussianFoundations.Statement.Hecke (arch norm_arch)
open Units.dirichletUnitTheorem (w₀)
open Real (exp log)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {𝔞 : Ideal (𝓞 F)}

def row (ψ : Hecke F) (τ : ℝ) (𝔫 : Ideal (𝓞 F)) : ℂ := twistedChar ψ τ 𝔫 * √(ψ.𝔪.absNorm / totient ψ.𝔪)

structure Chart (K Z : ℝ) (e : InfinitePlace F → ℤ) (t : Finset (Ideal (𝓞 F))) where
  x : Ideal (𝓞 F) → InfinitePlace F → ℝ
  M : Label F → Ideal (𝓞 F) → ℂ
  small : ∀ 𝔫 ∈ t, ∀ w ≠ w₀, |x 𝔫 w| ≤ K
  first : ∀ 𝔫 ∈ t, |x 𝔫 w₀| ≤ K * Z
  eq (ψ : Hecke F) (τ : ℝ) : ψ.n = e → ∃ z, ‖z‖ ≤ 1 ∧ ∀ 𝔫 ∈ t, row ψ τ 𝔫 = M (label ψ) 𝔫 * cis (∑ w, (ψ.t w - τ) * x 𝔫 w) * z
  whole : ∀ Q ≥ 1, Bessel (labels F Q) t M (K * (Z + Q ^ 2))
  cell : ∀ Q ≥ 1, ∀ T : InfinitePlace F → ℝ, (∀ w, 1 ≤ T w) → ∀ u ⊆ t, ∀ 𝔪 ∈ u, (∀ 𝔫 ∈ u, ∀ w, T w * |x 𝔫 w - x 𝔪 w| ≤ 1) →
    Bessel (labels F Q) u M (K * (Z / ∏ w, T w + Q ^ 2))

theorem arch_split (t e) {a : F} (h : a ≠ 0) : arch t e a = arch 0 e a * cis (∑ w, t w * log (w a)) := by
  simp only [GaussianFoundations.Statement.Hecke.arch_apply, cis, Complex.ofReal_sum, sum_mul, Complex.exp_sum, ← prod_mul_distrib]
  congr! 1 with w
  simp [GaussianFoundations.Statement.Hecke.unitaryComplexCharacter_eq ((map_ne_zero w.embedding).2 h), w.norm_embedding_eq, mul_comm]

variable [IsTotallyReal F]

theorem place_sub_le {a b : F} (w : InfinitePlace F) (ha : a ≠ 0) (hb : b ≠ 0)
    (s : 0 < w.embedding_of_isReal (IsTotallyReal.isReal w) a ↔ 0 < w.embedding_of_isReal (IsTotallyReal.isReal w) b) {δ : ℝ}
    (h : |log (w a) - log (w b)| ≤ δ) (l : δ ≤ 1) : w (a - b) ≤ 2 * δ * w b := by
  simp only [← w.norm_embedding_of_isReal (IsTotallyReal.isReal w), Real.norm_eq_abs, map_sub, Real.log_abs] at h ⊢
  rw [← map_ne_zero (w.embedding_of_isReal (IsTotallyReal.isReal w))] at ha hb
  generalize w.embedding_of_isReal _ a = a, w.embedding_of_isReal _ b = b at *
  grw [← h, ← Real.abs_exp_sub_one_le (h.trans l), ← abs_mul, ← Real.log_div ha hb, Real.exp_log (div_pos_iff.2 (by grind)), sub_one_mul, div_mul_cancel₀ _ hb]

theorem exists_chart (n : 𝔞 ≠ ⊥) {C : ℝ} (c : 0 ≤ C) : ∀ᶠ K in atTop, ∀ Z > 0, ∀ e, ∀ t ⊆ ideals F Z, ∀ σ : InfinitePlace F → Prop,
    (∀ 𝔫 ∈ t, ∃ ν : 𝔞, 𝔞 * 𝔫 = .span {ν.1} ∧ (∀ w : InfinitePlace F, w ≠ w₀ → |log (w ν.1)| ≤ C) ∧
      ∀ w : InfinitePlace F, 0 < w.embedding_of_isReal (IsTotallyReal.isReal w) ν.1 ↔ σ w) → Nonempty (Chart K Z e t) := by
  choose! f onto chart using fun 𝔠 => Automorphic.Fourth.Large.exists_chart (𝔠 := 𝔠) n
  obtain ⟨B, b, h⟩ := skew_residues (J := Ideal (𝓞 F)) n onto
  have one := Automorphic.one_le_absNorm n
  let d := Fintype.card (InfinitePlace F)
  let E := exp C ^ #(univ.erase (w₀ : InfinitePlace F))
  have big : 1 ≤ E := one_le_pow₀ (Real.one_le_exp c)
  filter_upwards [eventually_ge_atTop C, eventually_ge_atTop B, eventually_ge_atTop (B * (2 ^ d * 𝔞.absNorm)), eventually_ge_atTop (B * (E ^ 2 * 𝔞.absNorm)),
    eventually_ge_atTop (𝔞.absNorm + ∑ _ ∈ univ.erase (w₀ : InfinitePlace F), C)] with K k₁ k₂ k₃ k₄ k₅ Z z e t sub σ gen
  choose! ν span small sign using gen
  have bot (𝔫) (m : 𝔫 ∈ t) := (mem_ideals.1 (sub m)).1
  have nz (𝔫) (m : 𝔫 ∈ t) : ((ν 𝔫).1 : F) ≠ 0 := by simpa [span 𝔫 m] using mul_ne_zero n (bot 𝔫 m)
  have pos (𝔫) (m : 𝔫 ∈ t) (w : InfinitePlace F) := w.pos_iff.2 (nz 𝔫 m)
  have prod (𝔫) (m : 𝔫 ∈ t) : ∏ w : InfinitePlace F, w (ν 𝔫).1 = 𝔞.absNorm * 𝔫.absNorm := by
    simpa [← span 𝔫 m] using Automorphic.Family.prod_place (ν 𝔫).1
  have sum (𝔫) (m : 𝔫 ∈ t) : ∑ w : InfinitePlace F, log (w (ν 𝔫).1) = log (𝔞.absNorm * 𝔫.absNorm) := by
    rw [← prod 𝔫 m, Real.log_prod fun w _ => (pos 𝔫 m w).ne']
  have inj : Set.InjOn ν t := fun 𝔪 a 𝔫 b h => mul_left_cancel₀ n (by rw [span 𝔪 a, span 𝔫 b, h])
  have k : 0 ≤ K := c.trans k₁
  refine ⟨fun 𝔫 w => log (w (ν 𝔫).1), fun i 𝔫 => arch 0 e ((ν 𝔫).1 : F) * (i.2 (f i.1 (ν 𝔫)) * √(i.1.absNorm / totient i.1)),
    fun 𝔫 m w h => (small 𝔫 m w h).trans k₁, fun 𝔫 m => ?_, ?_, fun Q q => ?_, fun Q q T o u s 𝔪 m near => ?_⟩
  · have le := (mem_ideals.1 (sub m)).2
    have o := Automorphic.one_le_absNorm (bot 𝔫 m)
    grw [eq_sub_of_add_eq ((add_sum_erase _ _ (mem_univ w₀)).trans (sum 𝔫 m)), abs_sub, abs_sum_le_sum_abs, ← k₅, add_mul,
      sum_le_sum fun w k => small 𝔫 m w (ne_of_mem_erase k), abs_of_nonneg (Real.log_nonneg (by nlinarith)), Real.log_le_self (by positivity), le]
    exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (o.trans le))
  · rintro ψ τ rfl
    obtain ⟨z, le, eq⟩ := chart _ ψ.ne_bot ψ rfl
    refine ⟨z * cis (τ * log 𝔞.absNorm), by simpa, fun 𝔫 m => ?_⟩
    have := sum 𝔫 m
    rw [Real.log_mul (absNorm_pos n).ne' (absNorm_pos (bot 𝔫 m)).ne'] at this
    have : cis (∑ w, ψ.t w * log (w (ν 𝔫).1)) * cis (-(τ * log 𝔫.absNorm)) = cis (∑ w, (ψ.t w - τ) * log (w (ν 𝔫).1)) * cis (τ * log 𝔞.absNorm) := by
      simp only [← cis_add, sub_mul, sum_sub_distrib, ← mul_sum, this]; ring_nf
    rw [row, twistedChar_eq, eq _ 𝔫 (by simpa using nz 𝔫 m) (span 𝔫 m), arch_split _ _ (nz 𝔫 m), ← cis]
    simp only [label]
    linear_combination ψ.fin (f ψ.𝔪 (ν 𝔫)) * arch 0 ψ.n ((ν 𝔫).1 : F) * z * √(ψ.𝔪.absNorm / totient ψ.𝔪) * this
  · refine columns ((h Q q t ν 0 (Function.update (fun _ => exp C) w₀ (𝔞.absNorm * Z * E)) inj (fun w => ?_) fun 𝔫 m w => ?_).mono ?_)
      (by positivity) _ fun 𝔫 m => (norm_arch (nz 𝔫 m)).le
    · rw [Function.update_apply]; positivity
    · rcases ne_or_eq w w₀ with k | rfl
      · simpa [k] using Real.le_exp_of_log_le (abs_le.1 (small 𝔫 m w k)).2
      grw [Function.update_self, sub_zero, ← (mem_ideals.1 (sub m)).2, ← prod 𝔫 m, ← mul_prod_erase _ _ (mem_univ w₀), mul_assoc]
      refine le_mul_of_one_le_right (apply_nonneg ..) ?_
      rw [prod_mul_pow_card]
      refine one_le_prod₀ fun w k => ?_
      rw [← Real.exp_log (pos 𝔫 m w), ← Real.exp_add]
      exact Real.one_le_exp (by linarith [(abs_le.1 (small 𝔫 m w (ne_of_mem_erase k))).1])
    · rw [prod_update_of_mem (mem_univ _), prod_const, sdiff_singleton_eq_erase]
      change B * (_ * E + _) ≤ _
      linarith [mul_le_mul_of_nonneg_right k₄ z.le, mul_le_mul_of_nonneg_right k₂ (sq_nonneg Q)]
  · have p (w) : 0 < T w := one_pos.trans_le (o w)
    have := prod_pos (s := univ) fun w _ => p w
    refine columns ((h Q q u ν (ν 𝔪) (fun w => 2 * (1 / T w) * w (ν 𝔪).1) (inj.mono s) (fun w => by have := p w; have := pos 𝔪 (s m) w; positivity)
      fun 𝔫 k w => ?_).mono ?_) (by positivity) _ fun 𝔫 m => (norm_arch (nz 𝔫 (s m))).le
    · exact place_sub_le w (nz 𝔫 (s k)) (nz 𝔪 (s m)) ((sign 𝔫 (s k) w).trans (sign 𝔪 (s m) w).symm) ((le_div_iff₀' (p w)).2 (near 𝔫 k w))
        ((div_le_one (p w)).2 (o w))
    · simp only [prod_mul_distrib, prod 𝔪 (s m), prod_const, card_univ, one_div, prod_inv_distrib]
      grw [(mem_ideals.1 (sub (s m))).2, div_eq_mul_inv]
      linarith [mul_le_mul_of_nonneg_right k₃ (by positivity : 0 ≤ Z * (∏ w, T w)⁻¹), mul_le_mul_of_nonneg_right k₂ (sq_nonneg Q)]

variable (F) in
theorem exists_charts : ∃ K ≥ 1, ∃ N : ℕ, ∀ Z > 0, ∀ {ι : Type} (s : Finset ι) (ψ : ι → Hecke F) {M C}, (∀ i ∈ s, Normal (ψ i)) →
    (∀ e t, Chart K Z e t → ∀ u ⊆ s, (∀ i ∈ u, (ψ i).n = e) → Bessel u t M C) → Bessel s (ideals F Z) M (N * C) := by
  obtain ⟨D, partner⟩ := Automorphic.Family.exists_small_partner F
  obtain ⟨C, c, unit⟩ := exists_unit F
  have : ∀ 𝔫 ≠ ⊥, ∃ 𝔞 ∈ ideals F D, ∃ ν, 𝔞 * 𝔫 = .span {ν} ∧ ∀ w : InfinitePlace F, w ≠ w₀ → |log (w ν)| ≤ C := fun 𝔫 n => by
    obtain ⟨𝔞, le, μ, z, e⟩ := partner 𝔫 n
    obtain ⟨u, h⟩ := unit fun w => -log (w μ)
    refine ⟨𝔞, mem_ideals.2 ⟨(GaussianFoundations.Statement.Hecke.ne_bot_of_mul e z).1, mod_cast le⟩, _, e.trans (Ideal.span_singleton_mul_right_unit u.isUnit μ).symm,
      fun w k => le_trans (le_of_eq ?_) (h w k)⟩
    rw [← neg_add', abs_neg, ← Real.log_mul (by simpa) (by simp)]; simp
  choose! 𝔞 mem ν span small using this
  obtain ⟨K, k, chart⟩ := ((eventually_ge_atTop 1).and ((ideals F D).eventually_all.2 fun 𝔞 m => exists_chart (mem_ideals.1 m).1 c)).exists
  let S := ideals F D ×ˢ (univ : Finset (InfinitePlace F → Prop))
  let E := Fintype.piFinset fun _ : InfinitePlace F => ({0, 1} : Finset ℤ)
  refine ⟨K, k, #E * #S, fun Z z ι s ψ M B normal h b => ?_⟩
  rw [← sum_fiberwise_of_maps_to (t := E) (g := fun i => (ψ i).n) fun i m => by simpa [E] using (normal i m).parity]
  refine (sum_le_card_nsmul _ _ _ fun e _ => Bessel.of_fibres (S := S) (C := B)
    (f := fun 𝔫 => (𝔞 𝔫, fun w => 0 < w.embedding_of_isReal (IsTotallyReal.isReal w) (ν 𝔫)))
    (fun 𝔫 m => mem_product.2 ⟨mem 𝔫 (mem_ideals.1 m).1, mem_univ _⟩) (fun a m => ?_) b).trans (by simp [mul_assoc])
  refine h e _ (chart a.1 (mem_product.1 m).1 Z z e _ (filter_subset ..) a.2 fun 𝔫 k => ?_).some _ (filter_subset ..) fun _ m => (mem_filter.1 m).2
  obtain ⟨l, rfl⟩ := mem_filter.1 k
  have n := (mem_ideals.1 l).1
  exact ⟨⟨ν 𝔫, Ideal.dvd_span_singleton.1 ⟨_, (span 𝔫 n).symm⟩⟩, span 𝔫 n, small 𝔫 n, fun _ => .rfl⟩

end SteinbergRankThree.Analysis.Sieve.Hybrid
