import Gln.GaussianModel.MaassForms.Line.Sites.Poles

noncomputable section
namespace Maass.Line
open Polynomial Finset Matrix
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] [CharZero E] (F : Quadratic ℓ E)

omit [CharZero E] in
theorem pow_dvd_iff_taylor {z : E} {d : ℕ} {h : E[X]} : (X - C z) ^ d ∣ h ↔ ∀ s < d, (taylor z h).coeff s = 0 := by
  rw [← X_pow_dvd_iff, ← map_dvd_iff (taylorEquiv z)]; change taylor z _ ∣ taylor z _ ↔ _; simp

namespace Quadratic
variable (n : (Fin 2 → ℚ) →₀ ℕ) {I : Type} [Fintype I] (c : I ↪ (Fin 2 → ℚ) × ℕ)

def series (b : Fin 2 → ℚ) (p : (Fin 2 → ℚ) × ℕ) : PowerSeries E := .mk fun s =>
  if s < n b then if p.1 = b ∧ p.2 + s + 1 = n b then 1 else 0
  else (-1) ^ (s - n b) * (p.2 + (s - n b)).choose (s - n b) * (F.pos b - F.pos p.1)⁻¹ ^ (p.2 + (s - n b) + 1)

def expand (b : Fin 2 → ℚ) : (I → E) →ₗ[E] PowerSeries E := Fintype.linearCombination E fun u => F.series n b (c u)

def numer : (I → E) →ₗ[E] E[X] := Fintype.linearCombination E fun u => F.zeros (n - .single (c u).1 ((c u).2 + 1))

variable {n c} {a b : Fin 2 → ℚ} {j : ℕ}

theorem series_mul_pow (l : j < n a) : F.series n b (a, j) * (.X + .C (F.pos b - F.pos a)) ^ (j + 1) = .X ^ n b := by
  obtain rfl | d := eq_or_ne a b
  · have : F.series n a (a, j) = .X ^ (n a - (j + 1)) := by
      ext s; simp only [series, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow, true_and]
      split_ifs <;> first | omega | simp
    simp [this, ← pow_add, Nat.sub_add_cancel l]
  have z : F.pos b - F.pos a ≠ 0 := sub_ne_zero.2 (F.pos_injective.ne d.symm)
  have e : F.series n b (a, j) = .X ^ n b * (.C ((F.pos b - F.pos a)⁻¹ ^ (j + 1)) *
      PowerSeries.rescale (-(F.pos b - F.pos a)⁻¹) (.mk fun s => ((j + s).choose j : E))) := by
    ext s
    simp only [series, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul', d, false_and, ite_false, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
    split_ifs <;> first | omega | rfl | (rw [Nat.choose_symm_add, neg_pow (_⁻¹)]; ring)
  rw [e]; generalize F.pos b - F.pos a = δ at z
  have := congrArg (PowerSeries.rescale (-δ⁻¹)) (PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one E j)
  have f : PowerSeries.rescale (-δ⁻¹) (1 - .X) = .C δ⁻¹ * (.X + .C δ) := by simp [mul_add, ← map_mul, z, add_comm]
  rw [map_mul, map_pow, f, map_one, mul_pow] at this
  rw [map_pow]; linear_combination .X ^ n b * this

theorem zeros_sub_mul (l : j ≤ n a) : F.zeros (n - .single a j) * (X - C (F.pos a)) ^ j = F.zeros n := by
  rw [← zeros_single, ← zeros_add, tsub_add_cancel_of_le (by simpa)]

theorem zeros_erase_mul (n b) : F.zeros (n.erase b) * (X - C (F.pos b)) ^ n b = F.zeros n := by
  rw [← zeros_single, ← zeros_add, Finsupp.erase_add_single]

theorem eval_zeros_ne_zero (h : n b = 0) : (F.zeros n).eval (F.pos b) ≠ 0 := fun e => by
  simpa [h] using (rootMultiplicity_pos (F.zeros_ne_zero n)).2 e

theorem series_mul (l : j < n a) :
    F.series n b (a, j) * (taylor (F.pos b) (F.zeros (n.erase b)) : E[X]) = (taylor (F.pos b) (F.zeros (n - .single a (j + 1))) : E[X]) := by
  have := congrArg (fun h => ((taylor (F.pos b) h : E[X]) : PowerSeries E)) ((F.zeros_erase_mul n b).trans (F.zeros_sub_mul (j := j + 1) l).symm)
  refine mul_right_cancel₀ (b := (.X + .C (F.pos b - F.pos a)) ^ (j + 1)) (pow_ne_zero _ fun e => by simpa using congrArg (PowerSeries.coeff 1) e) ?_
  rw [mul_right_comm, F.series_mul_pow l, mul_comm]
  simpa [taylor_mul, add_sub_assoc] using this

variable (hc : ∀ {a j}, (a, j) ∈ Set.range c ↔ j < n a)
include hc

theorem expand_mul (b x) : F.expand n c b x * (taylor (F.pos b) (F.zeros (n.erase b)) : E[X]) = (taylor (F.pos b) (F.numer n c x) : E[X]) := by
  simp only [expand, numer, Fintype.linearCombination_apply, sum_mul, map_sum]
  rw [← coeToPowerSeries.ringHom_apply (φ := ∑ _, _), map_sum]
  exact sum_congr rfl fun u _ => by rw [smul_mul_assoc, F.series_mul (a := (c u).1) (j := (c u).2) (hc.1 ⟨u, rfl⟩)]; simp

theorem coeff_expand (x u) : (F.expand n c (c u).1 x).coeff (n (c u).1 - ((c u).2 + 1)) = x u := by
  have l : (c u).2 < n (c u).1 := hc.1 ⟨u, rfl⟩
  simp only [expand, Fintype.linearCombination_apply, map_sum, map_smul, series, PowerSeries.coeff_mk,
    ite_eq_left (show n (c u).1 - ((c u).2 + 1) < n (c u).1 by omega)]
  rw [Fintype.sum_eq_single u fun v d => ?_, ite_eq_left ⟨rfl, by omega⟩, smul_eq_mul, mul_one]
  rw [ite_eq_right fun e => d (c.injective (Prod.ext e.1 (by omega))), smul_zero]

theorem numer_injective : Function.Injective (F.numer n c) := (injective_iff_map_eq_zero _).2 fun x e => funext fun u => by
  have : F.expand n c (c u).1 x = 0 := by simpa [e] using F.expand_mul hc (c u).1 x
  rw [← F.coeff_expand hc x u, this]; rfl

theorem range_numer : LinearMap.range (F.numer n c) = degreeLT E n.degree := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [numer, Fintype.range_linearCombination, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    have := congrArg Finsupp.degree (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (show (c u).2 + 1 ≤ n (c u).1 from hc.1 ⟨u, rfl⟩)))
    rw [map_add, Finsupp.degree_single] at this
    rw [SetLike.mem_coe, mem_degreeLT, degree_zeros, Nat.cast_lt]; omega
  · rw [LinearMap.finrank_range_of_inj (F.numer_injective hc), (degreeLTEquiv E _).finrank_eq]
    simpa using Fintype.card_congr ((Equiv.ofInjective c c.injective).trans (Equiv.subtypeEquivRight fun _ => hc) : I ≃ Slots n)

theorem pow_dvd_numer {x} {d : ℕ} : (X - C (F.pos b)) ^ d ∣ F.numer n c x ↔ ∀ s < d, (F.expand n c b x).coeff s = 0 := by
  simp only [pow_dvd_iff_taylor, ← coeff_coe, ← F.expand_mul hc, ← PowerSeries.X_pow_dvd_iff]
  exact IsUnit.dvd_mul_right (PowerSeries.isUnit_iff_constantCoeff.2 (by simpa using F.eval_zeros_ne_zero (n := n.erase b) (by simp)))

end Quadratic

namespace Poles
variable {σ : Scale} {r : σ → ℤ} {w : ℝ} {ι : σ → Type} [∀ i, Fintype (ι i)] (P : Poles ℓ r w ι)

theorem numerator_eq (i) : P.numerator F i = F.numer (P.order i) (P.coord i) := rfl

theorem numerator_injective (i) : Function.Injective (P.numerator F i) := F.numer_injective P.mem_range

theorem range_numerator (i) : LinearMap.range (P.numerator F i) = degreeLT E (P.order i).degree := F.range_numer P.mem_range

theorem degree_numerator (i x) : (P.numerator F i x).degree < ((P.order i).degree : ℕ) := mem_degreeLT.1 ((P.range_numerator F i).le ⟨x, rfl⟩)

theorem laurent_mulVec (i x p) : (P.laurent F i *ᵥ x) p = (F.expand (P.order i) (P.coord i) p.1 x).coeff p.2 := by
  simp only [Quadratic.expand, Fintype.linearCombination_apply, map_sum, map_smul, Quadratic.series, PowerSeries.coeff_mk]
  exact dotProduct_comm _ _

theorem jets_mulVec (D i x p) : (P.jets F D i *ᵥ x) p = (F.expand (P.order i) (P.coord i) p.1.1 x).coeff p.1.2 := P.laurent_mulVec F i x p

theorem jets_eq_zero {D i x} : P.jets F D i *ᵥ x = 0 ↔ F.zeros (orders (r i) (σ.N i) D) ∣ P.numerator F i x := by
  simp [funext_iff, jets_mulVec, F.zeros_dvd_iff, numerator_eq, F.pow_dvd_numer P.mem_range]

end Poles
end Maass.Line
