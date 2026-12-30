import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.Hypotheses
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.TateTwistLemmas
import Gln.Reciprocity.AllWeights.AutomorphicForms.Descent.Main
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips

open Filter Matrix
open NumberField hiding Place

namespace ReciprocityAllWeights.GaloisAwayFromEll

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.Checks.DeRhamExamples FontaineMazurTheory.Traces.Galois
open scoped FontaineMazurTheory.Checks.TateTwistExamples

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r w : ℕ} [Fact ℓ.Prime] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) {σ : PadicAlgCl ℓ ≃+* ℂ}
  {ρ ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)}

theorem Twist.sph (z : ℂ) {v} (h : (P.loc v).Sph) : ((P.twAbs z).loc v).Sph := by
  obtain ⟨e, he⟩ := (LocalCoefficients.locF_holds F r (P.twAbs z) v).2.2.1 _ ((LocalCoefficients.locF_holds F r P v).2.2.2.2.1 z)
  obtain ⟨y, a, b⟩ := h
  refine ⟨e y, fun z => a (e.injective (z.trans e.map_zero.symm)), fun κ hκ => (he κ y).symm.trans (congrArg e ?_)⟩
  show ((‖κ.val.det‖ : ℂ) ^ z • (P.loc v).π κ) y = y
  rw [SymplecticTransfer.norm_det_integralGLSubgroup hκ]; simpa using b κ hκ

theorem Twist.exists_over {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [Algebra K Ω] {bad : Finset ℕ}
    {H : Subgroup Gal(Ω/ℚ)} {τ : Gal(Ω/ℚ) → PadicAlgCl ℓ} (h : IsPureTrace bad H w τ) {v : Automorphy.Place K} (good : v.residueChar ∉ bad)
    {𝔔 : Ideal (𝓞 Ω)} (max : 𝔔.IsMaximal) (lies : 𝔔.LiesOver v.asIdeal) {s : Gal(Ω/K)}
    (acts : ∀ x : 𝓞 Ω, s • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔔) :
    ∃ φ, IsFrobeniusOver v φ ∧ ∀ k : ℕ, τ (φ ^ (Euler.residueDegree v * k)) = τ (inclusion Ω K (s⁻¹ ^ k)) := by
  obtain ⟨φ, hφ⟩ := Primes.exists_inv_smul_sub_pow_mem v.residueChar_prime 𝔔 (residueChar_mem lies)
  refine ⟨φ, ⟨𝔔, max, lies, hφ⟩, fun k => h.apply_eq_of_coe_eq ?_⟩
  have mem := inertia_le_inertiaOutside good v.residueChar_prime max (residueChar_mem lies)
    (Twist.mem_inertia (b := inclusion Ω K s) (fun x => pow_residueDegree v ▸ inv_pow_smul_sub_mem hφ (Euler.residueDegree v) x) acts)
  rw [pow_mul, map_pow (inclusion Ω K), map_inv (inclusion Ω K)]
  exact congrArg (fun y : Gal(Ω/ℚ) ⧸ inertiaOutside Ω bad => y ^ k) (QuotientGroup.eq.2 mem)

theorem matches_of_isAttached {ρ' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} (m : ℤ) (u : 0 < r ∧ P.Unitary)
    (twisted : ∀ g, (ρ' (i.autCongr.symm g)).val = (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter _ ℓ g.toRingEquiv))⁻¹ ^ m • (ρ g).val)
    (h : IsAttached σ.toRingHom w (extendedTrace ρ') (⟨⟨r, P⟩, u⟩ : AutomorphicRepresentationsGL.UC F)) : Matches σ ρ (P.twAbs ((m : ℂ) - w / 2)) := by
  obtain ⟨Z, ⟨⟨bad, ar⟩, eq⟩, sat⟩ := h
  refine ((eq.and sat).and (Completion.tendsto_residueChar.eventually bad.eventually_cofinite_notMem)).mono ?_
  rintro v ⟨⟨eq, t, ht, hZ⟩, good⟩
  replace ht : AutomorphicRepresentationsGL.HeckeM (P.loc v) t := ht
  obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex (RankinSelbergTheory.GammaVerticalStrips.good _ v) (Twist.sph ((m : ℂ) - w / 2) ht.1)
  refine ⟨α, hα, fun 𝔓 max lies g acts => Poles.multiset_eq_of_sums fun k => ?_⟩
  obtain ⟨𝔔, max', lies', acts'⟩ := Twist.exists_frobenius (𝔭 := v.asIdeal) i acts
  obtain ⟨φ, hφ, trace⟩ := Twist.exists_over ar.1 good max' lies' acts'
  have away : (ℓ : 𝓞 F) ∉ v.asIdeal := fun mem => good (by
    rw [(Nat.prime_dvd_prime_iff_eq v.residueChar_prime Fact.out).1 (v.natCast_mem_iff.1 mem)]; exact ar.ell_mem)
  have value := Twist.inv_value (Checks.TateTwistExamples.chi_frob away ((Checks.TateTwistExamples.frob_iff v 𝔓 g).1 acts))
  rw [← map_inv (Checks.TateTwistExamples.chi F ℓ)] at value
  have matrix : (ρ' (i.autCongr.symm g)⁻¹).val = (Ideal.absNorm v.asIdeal : PadicAlgCl ℓ) ^ m • (ρ g⁻¹).val := by
    rw [← map_inv i.autCongr.symm, twisted, ← value]; rfl
  have key := eq φ hφ (Euler.residueDegree v * k)
  rw [trace, extendedTrace_inclusion, map_pow ρ', Units.val_pow_eq_pow_val, matrix, _root_.smul_pow, Matrix.trace_smul, smul_eq_mul, map_mul σ.toRingHom,
    map_pow σ.toRingHom, map_zpow₀ σ.toRingHom, map_natCast σ.toRingHom, powerSum_mul (Euler.residueDegree_pos v), ← hZ] at key
  rw [Twist.sum_roots_map, ← Character.Linear.trace_pow]
  exact Twist.sum_pow_eq v.residueChar_prime.pos (pow_residueDegree v) (key.trans (congrArg _ (congrArg _ (RankinSelbergTheory.GammaVerticalStrips.satake_multiset_twAbs ht hα))))

theorem IsIrreducibleGeometric.exists_twist (h : IsIrreducibleGeometric ρ₁) (m : ℤ) : ∃ ρ, IsIrreducibleGeometric ρ ∧
    ∀ g, (ρ₁ g).val = (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter _ ℓ g.toRingEquiv))⁻¹ ^ m • (ρ g).val := by
  obtain ⟨cont, ramified, deRham⟩ := (geometric_iff _).1 (((geometric_iff ρ₁).2 ⟨h.1, h.3, h.4⟩).twist m)
  have eq (g) := Twist.smul_eq (Checks.TateTwistExamples.chi F ℓ g) m (ρ₁ g).val
  refine ⟨Checks.DeRhamExamples.twist ρ₁ m, ⟨cont, fun W stable => h.2 W fun g v mem => ?_, ramified, deRham⟩, eq⟩
  rw [eq g, smul_mulVec]
  exact W.smul_mem _ (stable g v mem)

end ReciprocityAllWeights.GaloisAwayFromEll
