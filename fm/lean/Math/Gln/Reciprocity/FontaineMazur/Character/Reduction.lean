import Gln.Reciprocity.FontaineMazur.Character.Pole.TateMultiplicity
import Gln.Reciprocity.FontaineMazur.Character.Reduction.Trace
import Gln.Reciprocity.FontaineMazur.OrderOfPoleStatement

noncomputable section

open NumberField IsDedekindDomain Polynomial FontaineMazurTheory.Traces.Galois

namespace FontaineMazurTheory.Character

namespace Euler

variable {F Ω Ω' : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω']
  {ℓ r : ℕ} [Fact ℓ.Prime] {S : Finset (HeightOneSpectrum (𝓞 F))} {Q : HeightOneSpectrum (𝓞 F) → (PadicAlgCl ℓ)[X]}

theorem continuous_autCongr [CharZero Ω] [Algebra.IsIntegral F Ω] (e : Ω ≃ₐ[F] Ω') : Continuous e.autCongr := by
  refine continuous_of_continuousAt_one _ fun s hs => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨E, finite, sub⟩ := hs
  have : NumberField E := .of_module_finite F E
  exact (eventually_fixes F (e.symm.toRingHom.comp (algebraMap E Ω'))).mono fun σ hσ =>
    sub fun x => e.eq_symm_apply.1 (hσ x)

theorem HasPolynomials.comp {ρ : Gal(Ω'/F) →* GL (Fin r) (PadicAlgCl ℓ)} (h : HasPolynomials S ρ Q)
    (e : Ω ≃ₐ[F] Ω') : HasPolynomials S (ρ.comp e.autCongr.toMonoidHom) Q := by
  intro 𝔭 notMem 𝔓 max lies
  let f : 𝓞 Ω' ≃ₐ[𝓞 F] 𝓞 Ω := RingOfIntegers.mapAlgEquiv e.symm
  have smul (σ : Gal(Ω/F)) (x : 𝓞 Ω') : f (e.autCongr σ • x) = σ • f x :=
    RingOfIntegers.ext (e.symm_apply_apply (σ (e.symm x)))
  obtain ⟨inertia, frobenius⟩ := h 𝔭 notMem (𝔓.comap f) inferInstance inferInstance
  refine ⟨fun σ hσ => inertia (e.autCongr σ) fun x => Ideal.mem_comap.2 ?_, fun σ hσ => ?_⟩
  · rw [map_sub, smul]
    exact hσ (f x)
  · refine frobenius (e.autCongr σ) fun x => Ideal.mem_comap.2 ?_
    rw [map_sub, map_pow, smul]
    exact hσ (f x)

theorem absNorm_rpow (𝔭 : HeightOneSpectrum (𝓞 F)) (w : ℕ) :
    (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2) = √𝔭.residueChar ^ (residueDegree 𝔭 * w) := by
  rw [← pow_residueDegree, Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _), ← mul_div_assoc,
    Real.rpow_div_two_eq_sqrt _ (Nat.cast_nonneg _), ← Nat.cast_mul, Real.rpow_natCast]

theorem absNorm_cpow (𝔭 : HeightOneSpectrum (𝓞 F)) (w : ℕ) (s : ℂ) :
    (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-((w : ℂ) / 2) - s) =
      (((√𝔭.residueChar : ℝ) : ℂ) ^ (residueDegree 𝔭 * w))⁻¹ * (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (-s) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (Nat.cast_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 𝔭.ne_bot)),
    Complex.cpow_neg, ← Complex.ofReal_pow, ← absNorm_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  simp

theorem powerSum_map_div {k : Type} [Field k] (σ : k →+* ℂ) {f : ℕ} (hf : 0 < f) (Z : Multiset k) (t : ℂ) (w j : ℕ) :
    powerSum f ((Z.map σ).map (· / t ^ (f * w))) j = σ (powerSum f Z j) / t ^ (j * w) := by
  by_cases dvd : f ∣ j
  · obtain ⟨n, rfl⟩ := dvd
    simp [powerSum_mul hf, div_pow, Multiset.sum_map_div, map_multiset_sum, ← pow_mul, mul_right_comm]
  · simp [powerSum, dvd]

end Euler

open Euler in
theorem riemannHypothesis_of_continues (Ω : Type) [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω]
    (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ →+* ℂ) bad (H : Subgroup Gal(Ω/ℚ)) w τ b,
      IsArithmetic bad H w τ → IsPowerSums σ bad H w τ b →
        ∃ m, Continues b m ∧ IsTateMultiplicity H w τ m) :
    RiemannHypothesisWithOrderOfPole := by
  classical
  intro F E _ _ _ _ ℓ _ j ι w r ρ S P hρ polynomials integral pure
  simp only [absNorm_rpow] at pure
  obtain ⟨_⟩ : Nonempty (Algebra F Ω) := ⟨(IsAlgClosed.lift : F →ₐ[ℚ] Ω).toRingHom.toAlgebra⟩
  have : IsAlgClosure F Ω := ⟨‹_›, .tower_top (K := ℚ) F⟩
  have e := IsAlgClosure.equiv F Ω (AlgebraicClosure F)
  replace polynomials := HasPolynomials.comp polynomials e
  have arithmetic := polynomials.isArithmetic (hρ.comp (Euler.continuous_autCongr e)) integral pure
  obtain ⟨σ, rfl⟩ := exists_complexEmbedding j ι
  obtain ⟨R, hR⟩ := polynomials.exists_natDegree_le
  let Z (𝔭 : HeightOneSpectrum (𝓞 F)) : Multiset ℂ := if 𝔭 ∈ S then 0 else
    ((P 𝔭).map (σ.comp j)).roots.map (· / ((√𝔭.residueChar : ℝ) : ℂ) ^ (residueDegree 𝔭 * w))
  have card (𝔭) : (Z 𝔭).card ≤ R := by
    by_cases mem : 𝔭 ∈ S
    · simp [Z, mem]
    · simp only [Z, if_neg mem, Multiset.card_map]
      exact (card_roots' _).trans (by simpa using hR 𝔭)
  have norm (𝔭) : ∀ z ∈ Z 𝔭, ‖z‖ ≤ 1 := by
    by_cases mem : 𝔭 ∈ S
    · simp [Z, mem]
    · simp only [Z, if_neg mem, Multiset.forall_mem_map_iff]
      intro α hα
      rw [norm_div, pure 𝔭 mem _ α hα, norm_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact div_self_le_one _
  obtain ⟨m, ⟨Λ, diff, zeros, prod⟩, pole⟩ := h ℓ σ _ _ _ _ (fieldSums Z) arithmetic
    ⟨⟨_, fun p hp j _ => norm_fieldSums_le card norm hp j⟩, fun {p φ} hφ i _ => by
      rw [ind_pow_eq_sum arithmetic.isTrace.conj hφ.prime (Euler.not_dvd_discr hφ.good) hφ.isFrobenius
        fun 𝔭 ψ char above => polynomials.extendedTrace_pow (char ▸ hφ.good) above i, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun 𝔭 mem => ?_
      obtain rfl := mem_primesAbove_singleton.1 mem
      simp only [Z, if_neg (notMem_of_good hφ.good)]
      rw [← Polynomial.map_map, (IsAlgClosed.splits _).roots_map, powerSum_map_div σ (residueDegree_pos 𝔭),
        map_mul, map_natCast, mul_div_assoc]⟩
  refine ⟨m, Λ, diff, fun s hs => ?_, zeros, pole.odd, fun k n W even bot top step => ?_⟩
  · rw [prod s hs, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.2 fun eq => by simp [eq] at hs))]
    refine (((Subtype.val_injective (p := (· ∉ S))).hasProd_iff fun 𝔭 mem => ?_).2
      (hasProd_fieldSums card norm hs)).congr_fun fun 𝔭 => ?_
    · simp [Z, show 𝔭 ∈ S by simpa using mem]
    · simp only [absNorm_cpow]
      simp only [Z, Function.comp_apply, if_neg 𝔭.2, Multiset.map_map, div_eq_mul_inv, mul_assoc]
  · have := arithmetic.finiteIndex
    have count := hasAverage_of_series (ρ := Linear.onColumns ((Units.coeHom _).comp (ρ.comp e.autCongr.toMonoidHom)))
      ((inverseCyclotomic Ω ℓ ^ k).comp (inclusion Ω F)) bot top (by simp only [e.autCongr.surjective.forall] at step; exact step)
    have tate (g : Gal(Ω/F)) := inverseCyclotomic_pow_eq (ℓ := ℓ) e.toRingHom (g := inclusion Ω F g)
      (g' := (e.autCongr g).toRingEquiv) (fun x => congrArg (e <| g ·) (e.symm_apply_apply x)) k
    simp only [e.autCongr.surjective.forall, ← tate]
    refine Nat.cast_injective ((pole.even k even).unique (arithmetic.isTrace.hasAverage_ind_mul _ ?_))
    simp only [extendedTrace_inclusion, Linear.character_onColumns] at count ⊢
    exact count

end FontaineMazurTheory.Character
