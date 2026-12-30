import Gln.Reciprocity.FontaineMazur.Primes.Tauberian
import Gln.Reciprocity.FontaineMazur.Primes.Continuation
import Gln.Reciprocity.FontaineMazur.Primes.CastelnuovoSeveri
import Gln.Reciprocity.FontaineMazur.Primes.Frobenius
import Gln.GaussianModel.AbcAndZeta.Zeta.RiemannHypothesis.Main

open Real NumberField
open scoped BigOperators

namespace FontaineMazurTheory.Primes

theorem hasDensity_law_of_isSquare (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fact (IsSquare (-1 : L))] (g : Gal(L/ℚ)) :
    HasDensity (law L · g) (Fintype.card Gal(L/ℚ))⁻¹ (1 / 20) := by
  classical
  have hb : coefficients (law L · g) =O[⊤] ⇑ArithmeticFunction.vonMangoldt := by
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    unfold coefficients
    split_ifs with hp
    · grw [Complex.norm_real, norm_mul, norm_of_nonneg (law_nonneg ..), law_le_one, mul_one,
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp
  have width (q₀ : ℕ) : ∃ q > q₀, q.Prime ∧
      BoundedForWidth (coefficients (law L · g)) ((Fintype.card Gal(L/ℚ))⁻¹ : ℝ) q := by
    obtain ⟨q, lt, prime, Q, hQ, inequality⟩ := exists_prime_castelnuovoSeveri L q₀
    have hq : (1 : ℝ) < q := mod_cast prime.one_lt
    have bound : HasOneSidedPrimeBound L Q q :=
      inequality.exists_primeError_le_linear hq (frobeniusVonMangoldt_nonneg L) hQ
    refine ⟨q, lt, prime, boundedForWidth_of_tempered hq hQ hb (isBigO_frobeniusVonMangoldt L g⁻¹)
      (fun p hp => ?_) ?_⟩
    · rw [coefficients, if_pos hp, frobeniusVonMangoldt_prime hp, inv_inv, ← IsGalois.card_aut_eq_finrank,
        Nat.card_eq_fintype_card, ← Complex.ofReal_mul, inv_mul_cancel_left₀ (by positivity)]
    · convert bound.hasTemperedLaplace_artinPrimeError hq hQ fun σ => if σ = g⁻¹ then 1 else 0 using 2
      rw [artinPrimeError, Fintype.expect_eq_sum_div_card]
      simp [inv_mul_eq_div]
  obtain ⟨p, -, hp, h⟩ := width 0
  obtain ⟨p', lt, hp', h'⟩ := width p
  exact (h.continues h' hp hp' lt.ne (LSeriesSummable_of_isBigO_vonMangoldt hb (by norm_num))).hasDensity
    (by positivity) (law_nonneg L · g) (law_le_one L · g)

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ℕ → ι → ℝ} {θ : ℝ}

theorem abs_sum_mul_sub_le (h : ∀ i, HasDensity (a · i) (Fintype.card ι)⁻¹ θ) :
    ∃ C > 0, ∀ (f : ι → ℝ) (B X Y : ℝ), (∀ i, |f i| ≤ B) → 0 < X → X ≤ Y →
      |∑ p ∈ between X Y, log p / p * ∑ i, a p i * f i - (𝔼 i, f i) * log (Y / X)| ≤
        C * B * X ^ (-θ) := by
  choose C hC bound using fun i => (h i).bound
  refine ⟨∑ i, C i, Finset.sum_pos (fun i _ => hC i) Finset.univ_nonempty, fun f B X Y hf hX le => ?_⟩
  simp only [Finset.mul_sum, Fintype.expect_eq_sum_div_card, Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  have := hC i
  grw [mul_right_comm (C i), ← hf i, ← bound i X Y hX le, ← abs_mul, sub_mul, Finset.sum_mul]
  simp only [mul_assoc]
  exact le_of_eq (by congr 2; ring)

theorem hasDensity_sum_mul (h : ∀ i, HasDensity (a · i) (Fintype.card ι)⁻¹ θ)
    (le_one : ∀ p, ∑ i, a p i ≤ 1) {f : ι → ℝ} (hf : ∀ i, f i ∈ Set.Icc 0 1) (pos : 0 < 𝔼 i, f i) :
    HasDensity (fun p => ∑ i, a p i * f i) (𝔼 i, f i) θ := by
  obtain ⟨C, hC, bound⟩ := abs_sum_mul_sub_le h
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact ⟨pos, (h j).saving_pos, (h j).saving_le,
    fun p => Finset.sum_nonneg fun i _ => mul_nonneg ((h i).nonneg p) (hf i).1,
    fun p => (Finset.sum_le_sum fun i _ => mul_le_of_le_one_right ((h i).nonneg p) (hf i).2).trans (le_one p),
    C * 1, by positivity, fun X Y => bound f 1 X Y fun i => (abs_of_nonneg (hf i).1).trans_le (hf i).2⟩

theorem expect_comp_of_surjective {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H] (r : G →* H)
    (onto : Function.Surjective r) (f : H → ℝ) : 𝔼 σ, f (r σ) = 𝔼 g, f g := by
  have left (g : H) : 𝔼 σ, f (g * r σ) = 𝔼 σ, f (r σ) := by
    obtain ⟨τ, rfl⟩ := onto g
    exact Fintype.expect_equiv (.mulLeft τ) _ _ (by simp)
  have right (σ : G) : 𝔼 g, f (g * r σ) = 𝔼 g, f g := Fintype.expect_equiv (.mulRight (r σ)) _ _ (by simp)
  simpa [left, right] using Finset.expect_comm .univ .univ fun g σ => f (g * r σ)

end FontaineMazurTheory.Primes
