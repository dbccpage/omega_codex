import Gln.Reciprocity.FontaineMazur.Local.Parameters.TraceHypotheses
import Gln.ForMathlib.NumberTheory.NumberField.RationalPrimes

open Filter Topology Polynomial NumberField IsDedekindDomain FontaineMazurTheory.Character AlgebraicNumberTheory
open Rat.HeightOneSpectrum (primesEquiv)

namespace FontaineMazurTheory.Local.Parameters

variable {Ω : Type} [Field Ω] [CharZero Ω] {ℓ r w : ℕ} [Fact ℓ.Prime] {ρ : Gal(Ω/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)} {p : Nat.Primes}

noncomputable abbrev place (p : Nat.Primes) : HeightOneSpectrum (𝓞 ℚ) := primesEquiv.symm p

theorem liesOver_place {𝔓 : Ideal (𝓞 Ω)} (max : 𝔓.IsMaximal) : 𝔓.LiesOver (place p).asIdeal ↔ ((p : ℕ) : 𝓞 Ω) ∈ 𝔓 := by
  refine ⟨fun h => by simpa using (Ideal.mem_of_liesOver 𝔓 (place p).asIdeal _).1 (natCast_mem_primesEquiv_symm p), fun m => ⟨?_⟩⟩
  refine (place p).isMaximal.eq_of_le (Ideal.comap_ne_top _ max.ne_top) ?_
  rw [asIdeal_primesEquiv_symm, Ideal.span_singleton_le_iff_mem]; simpa using m

theorem rpow_half (p w : ℕ) : (p : ℝ) ^ ((w : ℝ) / 2) = √p ^ w := by
  rw [Real.rpow_div_two_eq_sqrt _ p.cast_nonneg, Real.rpow_natCast]

variable [IsGalois ℚ Ω]

theorem IsIrreducibleArithmetic.exists_polynomials (h : IsIrreducibleArithmetic ρ w) (𝔔 : ∀ p, PrimeAbove Ω p) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (j : E →+* PadicAlgCl ℓ) (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
      (P : HeightOneSpectrum (𝓞 ℚ) → E[X]),
      (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal → (∀ g ∈ 𝔓.inertia Gal(Ω/ℚ), ρ g = 1) ∧
        ∀ g : Gal(Ω/ℚ), (∀ x : 𝓞 Ω, g • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) → (ρ g⁻¹).val.charpoly = (P 𝔭).map j) ∧
      (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) ∧
      (∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots, ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)) ∧
      ∀ᶠ p in cofinite, ∀ (σ : PadicAlgCl ℓ →+* ℂ) i (φ : (𝔔 p).group), HasDegree i φ →
        ((((P (place p)).map (σ.comp j)).roots.map fun α : ℂ => α / ((Ideal.absNorm (place p).asIdeal : ℝ) ^ ((w : ℝ) / 2) : ℝ)).map (· ^ i)).sum =
          σ (ρ φ).val.trace / (√(p : ℕ) : ℝ) ^ (i * w) := by
  obtain ⟨bad, ar⟩ := h.isArithmetic
  obtain ⟨E, _, _, j, poly⟩ := h.polynomials
  obtain ⟨S, fin, good⟩ := hasBasis_cofinite.eventually_iff.1 ((eventually_good bad).and poly)
  choose φ deg using fun p => (𝔔 p).exists_degree 1
  choose! f eq int norm using fun p (m : p ∈ Sᶜ) => ((good m).2 (𝔔 p) (φ p)).2 (deg p)
  refine ⟨E, _, ‹_›, j, (fin.preimage (primesEquiv (R := 𝓞 ℚ)).injective.injOn).toFinset, fun 𝔭 => f (primesEquiv 𝔭), ?_⟩
  simp only [(primesEquiv (R := 𝓞 ℚ)).forall_congr_left, Set.Finite.mem_toFinset, Set.mem_preimage, place, Equiv.apply_symm_apply,
    absNorm_primesEquiv_symm, rpow_half]
  refine ⟨fun p m 𝔓 max lies => ?_, int, norm, fin.eventually_cofinite_notMem.mono fun p m σ i ψ k => ?_⟩
  · let 𝔓' : PrimeAbove Ω p := ⟨𝔓, max, (liesOver_place max).1 lies⟩
    refine ⟨fun g k => ((good m).2 𝔓' ⟨g, 𝔓'.mem_group (isFrobeniusPow_zero.2 k)⟩).1 (isFrobeniusPow_zero.2 k), fun g k => ?_⟩
    obtain ⟨γ, s, hs, e⟩ := ((deg p).isGoodFrobenius (good m).1).exists_eq
      (show IsGoodFrobenius bad p g⁻¹ from ⟨p.2, (good m).1, 𝔓, max, 𝔓'.mem, by simpa using k⟩)
    have same (i : ℕ) : (ρ (g⁻¹ ^ i)).val.trace = (ρ ((φ p).val ^ i)).val.trace := by
      have a := ar.unramified (((γ⁻¹ * φ p * γ) ^ i)⁻¹ * g⁻¹ ^ i)
        (by rw [← QuotientGroup.eq, QuotientGroup.mk_pow, QuotientGroup.mk_pow, e, QuotientGroup.mk_mul_of_mem _ hs]) ((γ⁻¹ * φ p * γ) ^ i)
      have b := conj_pow (i := i) (a := γ⁻¹) (b := (φ p).val)
      rw [inv_inv] at b
      rw [mul_inv_cancel_left, b] at a
      exact a.trans (ar.isTrace.conj γ trivial _)
    simp only [map_pow, Units.val_pow_eq_pow_val, Linear.trace_pow] at same
    rw [← eq p m, (IsAlgClosed.splits _).eq_prod_roots_of_monic (ρ g⁻¹).val.charpoly_monic, Linear.eq_of_powerSums same,
      ← (IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic _)]
  have e : ρ (φ p) ^ i = ρ ψ := by
    simpa [inv_mul_eq_one] using ((good m).2 _ _).1 (((deg p).pow i).inv_mul (ψ := ψ) (by simpa using k))
  rw [← e, Units.val_pow_eq_pow_val, Linear.trace_pow, ← Polynomial.map_map, ← eq p m, (IsAlgClosed.splits _).roots_map]
  simp [map_multiset_sum, div_pow, Multiset.sum_map_div, pow_mul']

end FontaineMazurTheory.Local.Parameters
