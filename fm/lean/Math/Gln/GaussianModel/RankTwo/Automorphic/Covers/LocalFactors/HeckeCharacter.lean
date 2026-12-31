import Gln.GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.Rigidity
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Basic

noncomputable section
namespace Automorphic
open GaussianFoundations HeckeCharacters₂ Filter Finset MeasureTheory ComplexConjugate Zeros LFun NumberField Local
open ArithmeticFunction (vonMangoldt)
open Complex (exp)
variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] [MeasurableSpace G] {W : Weil F G} {d n : ℕ} {f χ χ' : G → ℂ} {ψ φ : Hecke F}

namespace Local

def powerSum (g : Power F → ℂ) (n : ℕ) : ℂ := ∑ x ∈ powers F n, Real.log (pnorm x.1) * g x

def values (ψ : Hecke F) (x : Power F) : ℂ := ψ.χ x.1.asIdeal ^ (x.2 : ℕ)

theorem localSum_eq (g : Place F → ℕ → ℂ) (n) : localSum g n = powerSum (fun x => g x.1 x.2) n := by
  rw [localSum, sum_sigma']
  refine (sum_bij (fun x _ => ⟨x.1, x.2⟩) ?_ (by simp +contextual) (fun ⟨v, k⟩ m => ?_) fun _ _ => rfl).symm
  · simp only [mem_powers, mem_sigma, mem_primes, mem_filter, mem_Icc, Nat.cast_le]
    rintro x rfl; exact ⟨Nat.le_self_pow x.2.ne_zero _, ⟨x.2.2, (Nat.lt_pow_self (one_lt_pnorm x.1)).le⟩, rfl⟩
  · simp only [mem_sigma, mem_filter, mem_Icc] at m; exact ⟨(v, ⟨k, m.2.1.1⟩), mem_powers.2 m.2.2, rfl⟩

theorem powerSum_eq (g : Power F → ℂ) (n : ℕ) : powerSum g n = Real.log n * ∑ x ∈ powers F n, g x / (x.2 : ℕ) := by
  rw [mul_sum]; refine sum_congr rfl fun x m => ?_
  have : ((x.2 : ℕ) : ℂ) ≠ 0 := by simp
  rw [← mem_powers.1 m, size, Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]; field_simp

theorem mangoldt_eq (ψ : Hecke F) (n) : ψ.mangoldt n = powerSum (values ψ) n := by rw [powerSum_eq, Complex.natCast_log]; rfl

theorem large (h : IsChar d f) {g : Power F → ℂ} (e : ∀ᶠ v in cofinite, ∀ k : ℕ+, f (W.Fr v ^ (k : ℕ)) = g (v, k)) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, vonMangoldt (p ^ j) * W.terms f (Real.log (p ^ j : ℕ)) = powerSum g (p ^ j) := by
  filter_upwards [W.large h, (eventually_all_finite e).2 fun v _ => eventually_gt_atTop (pnorm v)] with p k lt hp j pos
  rw [ArithmeticFunction.vonMangoldt_apply_pow pos.ne', ArithmeticFunction.vonMangoldt_apply_prime hp, LGroup.terms, k hp j pos, localSum_eq]
  exact sum_congr rfl fun x m => congrArg _ (not_not.1 (fun b => (lt x.1 b).not_ge (Nat.le_of_dvd (one_lt_pnorm x.1).le
    (hp.dvd_of_dvd_pow ((dvd_pow_self p pos.ne').trans (mem_powers.1 m).symm.dvd)))) x.2)

theorem eventually_size {P : ℕ → Prop} (h : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, P (p ^ j)) : ∀ᶠ v : Place F in cofinite, ∀ k, P (size (v, k)) := by
  obtain ⟨N, h⟩ := eventually_atTop.1 h
  filter_upwards [eventually_not_dvd (𝔫 := .span {(N.factorial : 𝓞 F)}) (by simp [N.factorial_ne_zero])] with v nd k
  obtain ⟨p, j, hp, pos, e⟩ := (isPrimePow_nat_iff _).1 (isPrimePow_absNorm v)
  have m := minFac_mem v
  rw [← e, hp.pow_minFac pos.ne'] at m
  rw [size, ← e, ← pow_mul]
  exact h p (le_of_not_ge fun l => nd (Ideal.dvd_span_singleton.2 (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (hp.dvd_factorial.2 l)) m))) hp _ (mul_pos pos k.2)

end Local

theorem LGroup.norm_terms_le (W : LGroup G n) {c : ℝ} (h : ∀ g, ‖f g‖ ≤ c) (ξ) : ‖W.terms f ξ‖ ≤ c * n :=
  have : IsFiniteMeasure (W.μ ξ) := ⟨(W.mass ξ).trans_lt (by simp)⟩
  (norm_integral_le_of_norm_le_const (.of_forall h)).trans
    (mul_le_mul_of_nonneg_left (by simpa using! ENNReal.toReal_mono (by simp) (W.mass ξ)) ((norm_nonneg _).trans (h 1)))

namespace Local

theorem matches_values (h : W.Matches χ ψ) : ∀ᶠ v in cofinite, ∀ k : ℕ+, χ (W.Fr v ^ (k : ℕ)) = values ψ (v, k) :=
  h.2.mono fun v e k => by rw [h.1.map_pow, e, values]

theorem matches_mul (h : W.Matches χ ψ) (k : W.Matches χ' φ) : W.Matches (χ * χ') (ψ * φ) := ⟨h.1.mul k.1, EventuallyEq.mul h.2 k.2⟩

theorem classical_terms (h : W.Matches χ ψ) (prim : ψ.Primitive) : (∀ n : ℕ, vonMangoldt n * W.terms χ (Real.log n) = powerSum (values ψ) n) ∧
    (∀ᵐ ξ : ℝ ∂volume.restrict (Set.Ioi 0), W.terms χ ξ = (ψ.shifts.map fun κ => exp (-κ * ξ)).sum) ∧
      ∀ s, 0 < s.re → W.conductor χ s = Real.log ψ.level / 2 + (logDeriv ψ.gamma s).re := by
  obtain ⟨a, B, k, terms, inf, cond⟩ := exists_hasScale prim
  obtain ⟨Λ, c⟩ := W.completed h.1
  have : HasScale (W.terms χ) (W.scale χ) := ⟨c.measurable, ⟨_, W.norm_terms_le h.1.norm_le⟩, Λ, ⟨c.entire,
    c.eq 2 (by simp) ▸ mul_ne_zero (poles_mem _).2.1 (Complex.exp_ne_zero _), c.symm.imp fun _ => And.right⟩, _, poles_mem _, 0, by simpa only [add_zero] using! c.eq⟩
  simp only [mangoldt_eq] at terms
  obtain ⟨atoms, ae, re⟩ := this.rigid k ((large h.1 (matches_values h)).mono fun p e hp j pos => mul_left_cancel₀
    (Complex.ofReal_ne_zero.2 (ArithmeticFunction.vonMangoldt_ne_zero_iff.2 (hp.isPrimePow.pow pos.ne'))) ((e hp j pos).trans (terms _).symm))
  refine ⟨fun n => ?_, EventuallyEq.trans ae inf, fun s p => .trans ?_ (congrArg Complex.re (cond s p))⟩
  · by_cases q : IsPrimePow n <;> simp [← terms, atoms, ArithmeticFunction.vonMangoldt_eq_zero_iff, q]
  · exact congrArg₂ (· + Complex.re ·) re (integral_congr_ae (ae.mono fun ξ e => by simp only [e]))

end Local
end Automorphic
