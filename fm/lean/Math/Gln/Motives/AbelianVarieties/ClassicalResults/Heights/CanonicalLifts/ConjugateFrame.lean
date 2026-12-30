import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.ConjugateThetaPointDefs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian Matrix
open ComplexMultiplication (Mx)
open SiegelFamily (sym siegel pos classicalThetaSeries IsClassicalThetaFunction Pt)
open scoped Real

namespace Carry
variable {g d : ℕ}

theorem ex_ne (z : ℂ) : ex z ≠ 0 := Complex.exp_ne_zero _

theorem ex_add_int (z : ℂ) (k : ℤ) : ex (z + k) = ex z := by
  rw [ex, ex, mul_add, Complex.exp_add, mul_comm _ (k : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem prod_ex (z : Fin d → ℂ) : ∏ i, ex (z i) = ex (∑ i, z i) := by
  simp only [ex, Finset.mul_sum, Complex.exp_sum]

theorem den {ι : Type} [Fintype ι] (a : ι → ℚ) : Lev fun N => ∃ y : ι → ℤ, ∀ i, a i = y i / N := by
  refine ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos, fun N hN h => ?_⟩
  choose k hk using fun i => (Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)).trans h
  refine ⟨fun i => (a i).num * k i, fun i => ?_⟩
  rw [eq_div_iff (Nat.cast_ne_zero.2 hN.ne'), hk i]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

def ph (b : HomologyBasisIndex g → ℚ) (n : HomologyBasisIndex g → ℤ) : ℂ :=
  (∑ i, ((b (.inl i) : ℂ) * n (.inr i) - n (.inl i) * b (.inr i) - n (.inl i) * n (.inr i))) / 2

theorem sum_phase_of_sum_eq_zero {N : ℕ} (hN : 0 < N) (a : HomologyBasisIndex g → ℚ) (m : HomologyBasisIndex g → ℤ) (p q : Fin d → HomologyBasisIndex g → ℤ) (hp : ∑ i, p i = 0) (hq : ∑ i, q i = 0) :
    ∃ k : ℤ, ∑ i, ph (a + frac N (p i)) (m + (2 * N) • q i) = d * ph a m + k := by
  have hp' (j) : ∑ i, (p i j : ℂ) = 0 := by exact_mod_cast (Finset.sum_apply j _ p).symm.trans (congrFun hp j)
  have hq' (j) : ∑ i, (q i j : ℂ) = 0 := by exact_mod_cast (Finset.sum_apply j _ q).symm.trans (congrFun hq j)
  have h0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  refine ⟨∑ i, ∑ j, (p i (.inl j) * q i (.inr j) - q i (.inl j) * p i (.inr j) - 2 * N ^ 2 * q i (.inl j) * q i (.inr j)), ?_⟩
  have key (i) : ph (a + frac N (p i)) (m + (2 * N) • q i) = ph a m +
      (∑ j, (p i (.inl j) * q i (.inr j) - q i (.inl j) * p i (.inr j) - 2 * N ^ 2 * q i (.inl j) * q i (.inr j)) : ℤ) +
      ∑ j, ((m (.inr j) / (2 * N) : ℂ) * p i (.inl j) - m (.inl j) / (2 * N) * p i (.inr j) +
        N * (a (.inl j) - m (.inl j)) * q i (.inr j) - N * (a (.inr j) + m (.inr j)) * q i (.inl j)) := by
    simp only [ph, Finset.sum_div, Int.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, frac]
    simp only [nsmul_eq_mul]
    push_cast
    field_simp
    ring
  simp only [key]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, Int.cast_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp', hq']
  simp

theorem sum_frac (N : ℕ) {p : Fin d → HomologyBasisIndex g → ℤ} (hp : ∑ i, p i = 0) : ∑ i, frac N (p i) = 0 := by
  funext j
  have : ∑ i, (p i j : ℚ) = 0 := by exact_mod_cast (Finset.sum_apply j _ p).symm.trans (congrFun hp j)
  simp only [Finset.sum_apply, frac, ← Finset.sum_div, this, zero_div, Pi.zero_apply]

theorem sum_mulVec (A : Mx g ℤ) {p : Fin d → HomologyBasisIndex g → ℤ} (hp : ∑ i, p i = 0) : ∑ i, A *ᵥ p i = 0 := by
  rw [← Matrix.mulVec_sum, hp, mulVec_zero]

theorem conj_prod (hQ : LQuasi) {σ : ℂ ≃+* ℂ} {τ τ' : sym g} {u : ℕ → Mx g ℤ} (mk : ConjugatesThetaConstants σ τ τ' u) (d M N : ℕ) (y : HomologyBasisIndex g → ℤ) :
    ∃ c : ℂ, 0 < M → 0 < N → ∀ t : Fin d → HomologyBasisIndex g → ℤ, ∑ i, t i = 0 →
      σ (prodTh τ (fun i => frac M (t i)) (pos τ (toR (frac N y)))) =
        c * prodTh τ' (fun i => frac M (u (2 * M ^ 2) *ᵥ t i)) (pos τ' (toR (frac N (u N *ᵥ y)))) := by
  rcases M.eq_zero_or_pos with rfl | hM
  · exact ⟨0, fun h => absurd h (lt_irrefl 0)⟩
  rcases N.eq_zero_or_pos with rfl | hN
  · exact ⟨0, fun _ h => absurd h (lt_irrefl 0)⟩
  obtain ⟨κ, -, hκ⟩ := mk.val
  have hK : 0 < 2 * (N * M) ^ 2 := by positivity
  obtain ⟨w, hw⟩ := mk.coh N _ hK ⟨2 * N * M ^ 2, by ring⟩
  obtain ⟨v, hv⟩ := mk.coh (2 * M ^ 2) _ hK ⟨N ^ 2, by ring⟩
  refine ⟨(σ (ex (d * qd τ (frac N y) / 2)))⁻¹ * (κ ^ d * ex (d * ph (frac N (u N *ᵥ y)) ((-w) *ᵥ y)) *
    ex (d * qd τ' (frac N (u N *ᵥ y)) / 2)), fun _ _ t ht => ?_⟩
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h1 (i) : frac N y + frac M (t i) = frac (N * M) (M • y + N • t i) := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, frac]
    simp only [nsmul_eq_mul]
    push_cast
    field_simp
  have h2 (i) : frac (N * M) (u (2 * (N * M) ^ 2) *ᵥ (M • y + N • t i)) = frac N (u N *ᵥ y) + frac M (u (2 * M ^ 2) *ᵥ t i) +
      fun j => ((((-w) *ᵥ y + (2 * M) • ((-v) *ᵥ t i) : HomologyBasisIndex g → ℤ) j : ℤ) : ℚ) := by
    funext j
    rw [sub_eq_iff_eq_add.1 hw, sub_eq_iff_eq_add.1 hv]
    simp only [mulVec_add, mulVec_smul, add_mulVec, smul_mulVec, neg_mulVec, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, frac]
    simp only [nsmul_eq_mul]
    push_cast
    field_simp
    ring
  obtain ⟨k, hk⟩ := sum_phase_of_sum_eq_zero hM (frac N (u N *ᵥ y)) ((-w) *ᵥ y) _ _ (sum_mulVec (u (2 * M ^ 2)) ht) (sum_mulVec (-v) ht)
  have h3 := congrArg σ (((hQ g τ mk.src).2.2 d _ (sum_frac M ht)).2 (frac N y))
  have h4 := ((hQ g τ' mk.tgt).2.2 d _ (sum_frac M (sum_mulVec (u (2 * M ^ 2)) ht))).2 (frac N (u N *ᵥ y))
  have h5 (i) : σ (SiegelHeight τ (frac N y + frac M (t i))) = κ * (ex (ph (frac N (u N *ᵥ y) + frac M (u (2 * M ^ 2) *ᵥ t i))
      ((-w) *ᵥ y + (2 * M) • ((-v) *ᵥ t i))) * SiegelHeight τ' (frac N (u N *ᵥ y) + frac M (u (2 * M ^ 2) *ᵥ t i))) := by
    rw [h1, hκ _ _ hK dvd_rfl, h2, (hQ g τ' mk.tgt).2.1, ph]
  rw [map_prod, map_mul, Finset.prod_congr rfl fun i _ => h5 i, Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_ex, hk,
    ex_add_int, h4, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h3
  rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (ex_ne _)), ← h3]
  ring

theorem conj_span (hQ : LQuasi) (hB : SiegelFamily.StBasis) {σ : ℂ ≃+* ℂ} {τ τ' : sym g} {u : ℕ → Mx g ℤ} (mk : ConjugatesThetaConstants σ τ τ' u) (hd : 0 < d) :
    ∃ c : ℕ → ℕ → (HomologyBasisIndex g → ℤ) → ℂ, ∀ f ∈ Submodule.span ℂ {f | ∃ s : Fin d → HomologyBasisIndex g → ℚ, ∑ i, s i = 0 ∧ f = prodTh τ s},
      Lev fun M => ∃ k : (Fin g → Fin d) → ℂ, ∀ N y, 0 < N → σ (f (pos τ (toR (frac N y)))) =
        c M N y * ∑ b, k b * classicalThetaSeries d b τ' (pos τ' (toR (frac N (u N *ᵥ y))) + 0) := by
  choose c hc using conj_prod hQ mk d
  refine ⟨c, fun f hf => ?_⟩
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s, hs, rfl⟩ := hf
    obtain ⟨M₀, h0, h⟩ := den fun p : Fin d × HomologyBasisIndex g => s p.1 p.2
    refine ⟨M₀, h0, fun M hM hdvd => ?_⟩
    obtain ⟨t, ht⟩ := h M hM hdvd
    obtain rfl : s = fun i => frac M fun j => t (i, j) := funext fun i => funext fun j => ht (i, j)
    have h1 : ∑ i, (fun j => t (i, j)) = 0 := by
      funext j
      have := congrFun hs j
      simp only [Finset.sum_apply, frac, ← Finset.sum_div, Pi.zero_apply, div_eq_zero_iff, Nat.cast_eq_zero, hM.ne', or_false] at this ⊢
      exact_mod_cast this
    obtain ⟨k, hk⟩ := (hB g d τ' 0 hd mk.tgt).2 _ ((hQ g τ' mk.tgt).2.2 d _ (sum_frac M (sum_mulVec (u (2 * M ^ 2)) h1))).1
    exact ⟨k, fun N y hN => by rw [hc M N y hM hN _ h1, hk]⟩
  | zero => exact ⟨1, one_pos, fun M _ _ => ⟨0, fun N y _ => by simp⟩⟩
  | add f f' _ _ h h' =>
    obtain ⟨M₀, h0, h⟩ := h
    obtain ⟨M₁, h1, h'⟩ := h'
    refine ⟨M₀ * M₁, mul_pos h0 h1, fun M hM hdvd => ?_⟩
    obtain ⟨k, hk⟩ := h M hM ((dvd_mul_right _ _).trans hdvd)
    obtain ⟨k', hk'⟩ := h' M hM ((dvd_mul_left _ _).trans hdvd)
    refine ⟨k + k', fun N y hN => ?_⟩
    simp only [Pi.add_apply, map_add, hk N y hN, hk' N y hN, add_mul, Finset.sum_add_distrib, mul_add]
  | smul a f _ h =>
    obtain ⟨M₀, h0, h⟩ := h
    refine ⟨M₀, h0, fun M hM hdvd => ?_⟩
    obtain ⟨k, hk⟩ := h M hM hdvd
    refine ⟨σ a • k, fun N y hN => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, hk N y hN, mul_assoc, ← Finset.mul_sum]
    ring

theorem eq_zero {τ : sym g} (hτ : Function.Surjective (pos τ)) {f : (Fin g → ℂ) → ℂ} (hf : Continuous f)
    (h : ∀ (N : ℕ) y, 0 < N → f (pos τ (toR (frac N y))) = 0) : f = 0 := by
  have hc : Continuous (pos τ) := continuous_pi fun i => by
    simp only [pos]
    fun_prop
  have hd : DenseRange fun a => pos τ (toR a) :=
    hτ.denseRange.comp (DenseRange.piMap fun _ : HomologyBasisIndex g => Rat.denseRange_cast (𝕜 := ℝ)) hc
  refine hd.equalizer hf continuous_zero (funext fun a => ?_)
  obtain ⟨N, hN, h1⟩ := den a
  obtain ⟨y, hy⟩ := h1 N hN dvd_rfl
  obtain rfl : a = frac N y := funext hy
  exact h N y hN

end Carry

open Carry in
theorem lCarry (hQ : LQuasi) (hS : ThetaTranslateProductsSpan) (hSe : SiegelFamily.StSeries) (hB : SiegelFamily.StBasis) (hN : SiegelFamily.StNoBase) : LCarry := by
  intro g n d σ τ τ' u γ h2 hn mk hγ
  have hd : 0 < d := by omega
  obtain ⟨c, hc⟩ := conj_span hQ hB mk hd
  choose M₀ h0 h using fun r => hc (∑ b, γ r b • classicalThetaSeries d b τ)
    (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (hS g d τ mk.src b hd))
  choose γ' hγ' using fun r => h r (∏ r, M₀ r) (Finset.prod_pos fun r _ => h0 r) (Finset.dvd_prod_of_mem _ (Finset.mem_univ r))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hγ'
  refine ⟨γ', Fintype.linearIndependent_iff.2 fun l hl r => ?_, fun N y hN0 => ⟨fun h1 => ?_, c (∏ r, M₀ r) N y, funext fun r => ?_⟩⟩
  · have se (b) := ((hSe g).2.2 d b hd).2 τ mk.src
    have h1 : (fun z => ∑ b, (∑ r, σ.symm (l r) * γ r b) * classicalThetaSeries d b τ (z + 0)) = 0 := by
      refine eq_zero (se fun _ => ⟨0, hd⟩).1.2
        (continuous_finsetSum _ fun b _ => continuous_const.mul ((se b).2 0).diff.continuous) fun N y hN0 => ?_
      have hl' (b) : ∑ r, l r * γ' r b = 0 := by simpa using congrFun hl b
      refine σ.injective ?_
      simp only [Finset.sum_mul, add_zero, mul_assoc]
      rw [Finset.sum_comm, map_sum, map_zero]
      simp only [← Finset.mul_sum, map_mul, hγ' _ N y hN0, RingEquiv.apply_symm_apply, mul_left_comm (l _)]
      simp only [Finset.mul_sum _ _ (l _), ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hl', zero_mul, Finset.sum_const_zero, mul_zero]
    have h3 := Fintype.linearIndependent_iff.1 (hB g d τ 0 hd mk.src).1 (fun b => ∑ r, σ.symm (l r) * γ r b)
      (funext fun z => by simpa using congrFun h1 z)
    have h4 := Fintype.linearIndependent_iff.1 hγ (fun r => σ.symm (l r)) (funext fun b => by simpa using h3 b) r
    exact (map_eq_zero σ.symm).1 h4
  · exact hN g n d (τ, 0, γ) h2 hn ⟨mk.src, hγ⟩ _ (funext fun r => (map_eq_zero σ).1 (congrFun h1 r))
  · simpa only [Function.comp_apply, Pt, SiegelFamily.ProjectiveMapComplex, Pi.smul_apply, smul_eq_mul, add_zero] using hγ' r N y hN0

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
