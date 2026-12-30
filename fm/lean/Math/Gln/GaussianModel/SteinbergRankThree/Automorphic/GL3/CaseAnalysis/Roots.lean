import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.DirichletDensity
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Statement
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.FrobeniusChoice
import Gln.GaussianModel.Foundations.Theta.Rational
import Gln.GaussianModel.Foundations.Hecke.Characters

namespace SteinbergRankThree.Full.Cases

open ComplexConjugate Filter Maass.Legs Automorphic.Tower SteinbergRankThree.Full.Statement
open Analysis (Place pnorm Hecke IsUnitary)

variable {K : Type} [Field K] [NumberField K]

theorem large_eq : large = map (pnorm : Place ℚ → ℕ) cofinite := by
  have e := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).bijective
  rw [large, ← e.1.tendsto_cofinite.antisymm e.2.le_map_cofinite, map_map, funext GaussianFoundations.Theta.pnorm_rat]; rfl

theorem large_place {P : ℕ → Prop} : (∀ᶠ p in large, P p) ↔ ∀ᶠ v : Place ℚ in cofinite, P (pnorm v) := large_eq ▸ .rfl

theorem isCharacter_iff {χ : Place K → ℂ} : IsCharacter χ ↔ ∃ ψ : Hecke K, ∀ᶠ v in cofinite, χ v = ψ.χ v.asIdeal := by
  have good (ψ : Hecke K) : ∀ᶠ v : Place K in cofinite, IsCoprime v.asIdeal ψ.𝔪 :=
    (Ideal.finite_factors ψ.ne_bot).eventually_cofinite_notMem.mono fun _ => GaussianFoundations.HeckeCharacters₂.coprime_iff.2
  obtain ⟨a, b, -⟩ := GaussianFoundations.HeckeCharacters₂.sameCharacters K
  refine ⟨fun ⟨ξ, h⟩ => (a ξ).imp fun ψ e => ?_, fun ⟨ψ, h⟩ => (b ψ).imp fun ξ e => ?_⟩ <;> filter_upwards [h, good ψ] with v h c
  · exact (GaussianFoundations.HeckeCharacters₂.exists_uniformizer v).elim fun ϖ u => (h ϖ u).trans (e.1 v ϖ c u)
  · exact fun ϖ u => h.trans (e.1 v ϖ c u).symm

theorem isBaseChange_congr {α α' : ℕ → Multiset ℂ} {β : Place K → Fin 3 → ℂ} (h : IsBaseChange α β)
    (e : ∀ᶠ p in large, α p = α' p) : IsBaseChange α' β := by
  refine eventually_primesAbove.1 ?_
  filter_upwards [eventually_map.1 e, eventually_primesAbove.2 h] with q e h v m p n prime pow
  have k := pnorm_eq_pow m
  obtain rfl : q.1 = p := (Nat.prime_dvd_prime_iff_eq q.2 prime).1 <| q.2.dvd_of_dvd_pow <|
    (dvd_pow_self q.1 (degree_pos v).ne').trans (k.symm.trans pow).dvd
  exact e ▸ h v m _ n prime pow

variable {t : Multiset ℂ} {β : Fin 3 → ℂ} {x z : ℂ} {n : ℕ}

theorem exists_triple (e : t.map (· ^ n) = {β 0, β 1, β 2}) (u : IsUnitary β) (m : x ∈ t) : ∃ y w, t = {x, y, w} ∧
    ‖x ^ n * y ^ n * w ^ n‖ = 1 ∧ conj (x ^ n + y ^ n + w ^ n) = (x ^ n)⁻¹ + (y ^ n)⁻¹ + (w ^ n)⁻¹ := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem m
  obtain ⟨y, w, rfl⟩ := t.card_eq_two.1 (by simpa using congr(($e).card))
  have a := congr(($e).prod)
  have b := congr(($e).sum)
  have c := congr((($e).map (·⁻¹)).sum)
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, ← mul_assoc, ← add_assoc] at a b c
  exact ⟨y, w, rfl, by simpa only [IsUnitary, Fin.sum_univ_three, Fin.prod_univ_three, a, b, c] using u⟩

theorem norm_le_one {y w : ℂ} (u : ‖x * y * w‖ = 1) (e : conj (x + y + w) = x⁻¹ + y⁻¹ + w⁻¹) (l : 1 < ‖x‖) : ‖y‖ ≤ 1 ∧ ‖w‖ ≤ 1 := by
  have k : x * y * w * conj (x * y * w) = 1 := by rw [Complex.mul_conj', u]; simp
  obtain ⟨⟨a, b⟩, c⟩ : (x ≠ 0 ∧ y ≠ 0) ∧ w ≠ 0 := by simpa using left_ne_zero_of_mul_eq_one k
  replace e : conj (x + y + w) * (x * y * w) = x * y + y * w + w * x := by rw [e]; field_simp; ring
  have f := congr(conj $e)
  simp only [map_mul, map_add, Complex.conj_conj] at k e f
  have : (1 - x * conj x) * (1 - x * conj y) * (1 - x * conj w) * (y * w) = 0 := by
    linear_combination -e - x ^ 2 * y * w * f + x * (y + w) * k
  simp only [mul_eq_zero, b, c, or_false, sub_eq_zero, norm_mul] at this u
  obtain (h | h) | h := this <;> apply congrArg norm at h <;> simp only [norm_one, norm_mul, Complex.norm_conj] at h <;> constructor <;>
    nlinarith [norm_nonneg y, norm_nonneg w]

theorem tame_of_baseChange {α} {β : Place K → Fin 3 → ℂ} (h : IsBaseChange α β) (u : ∀ᶠ v in cofinite, IsUnitary (β v))
    (some : ∀ᶠ p in cofinite, (primesAbove K p).Nonempty) (b : ∀ᶠ p in large, ∀ z ∈ α p, ‖z‖ ≤ (p : ℝ) ^ (2 / 5 : ℝ)) : Tame α := by
  refine eventually_map.2 ?_
  filter_upwards [eventually_map.1 b, eventually_primesAbove.2 (u.and h), some] with p b h ⟨v, above⟩ x m
  refine le_min (b x m) ?_
  obtain ⟨y, w, t, u, e⟩ := exists_triple ((h v above).2 _ _ p.2 (pnorm_eq_pow above)) (h v above).1 m
  obtain l | l := le_or_gt ‖x‖ 1
  · linarith [norm_nonneg (α p).sum]
  have ne := (degree_pos v).ne'
  have := norm_le_one u e (norm_pow x _ ▸ one_lt_pow₀ l ne)
  simp only [norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) ne] at this
  rw [show x = (α p).sum - (y + w) by simp [t]]
  grw [norm_sub_le, norm_add_le]; linarith

theorem norm_hecke_le (e : t = {β 0, β 1, β 2}) (u : IsUnitary β) (m : x ∈ t) (one : ‖z‖ = 1) (l : ‖z - x‖ ≤ 1 / 2) :
    ‖z ^ 3 - t.sum * z ^ 2 + conj t.sum * t.prod * z - t.prod‖ ≤ ‖z - x‖ * (5 + ‖t.sum‖) := by
  obtain ⟨y, w, e, u, c⟩ := exists_triple (n := 1) (by simpa using e) u m
  simp only [pow_one] at u c
  rw [show t.sum = x + y + w by simp [e, add_assoc], show t.prod = x * y * w by simp [e, mul_assoc]]
  obtain ⟨⟨_, _⟩, _⟩ : (x ≠ 0 ∧ y ≠ 0) ∧ w ≠ 0 := by simpa using u.trans_ne one_ne_zero
  refine le_of_eq_of_le (b := ‖(z - x) * (z ^ 2 - (x + y + w) * z + x * z + y * w)‖) (by rw [c]; congr 1; field_simp; ring) (norm_mul_le_of_le le_rfl ?_)
  have ⟨a, b⟩ := abs_le.1 ((abs_norm_sub_norm_le z x).trans l)
  grw [norm_add_le, norm_add_le, norm_sub_le]
  simp only [norm_mul, norm_pow, one] at u a b ⊢
  nlinarith [mul_nonneg (norm_nonneg y) (norm_nonneg w)]

end SteinbergRankThree.Full.Cases
