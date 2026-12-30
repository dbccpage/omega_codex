import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Steps
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.BrauerNesbitt
import Gln.Reciprocity.FontaineMazur.Automorphy.Weights.SignedWeights

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix Filter

namespace MainClauses.ArithmeticGeometry.PureGeometricRepresentations

section

variable {k Ω Ω' H : Type} [Field k] [Field Ω] [Algebra k Ω] [Field Ω'] [Algebra k Ω'] [Group H]

theorem ramified_autCongr (ρ : Gal(Ω/k) →* H) (i : Ω ≃ₐ[k] Ω') {𝔭 : Ideal (𝓞 k)}
    (h : ∃ 𝔓 : Ideal (𝓞 Ω'), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧ ∃ g ∈ 𝔓.inertia Gal(Ω'/k), ρ.comp i.autCongr.symm.toMonoidHom g ≠ 1) :
    ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧ ∃ g ∈ 𝔓.inertia Gal(Ω/k), ρ g ≠ 1 := by
  obtain ⟨𝔓, max, lies, g, hg, ne⟩ := h
  let f : 𝓞 Ω ≃ₐ[𝓞 k] 𝓞 Ω' := RingOfIntegers.mapAlgEquiv i
  have smul (x : 𝓞 Ω) : f (i.autCongr.symm g • x) = g • f x := RingOfIntegers.ext (i.apply_symm_apply (g (i x)))
  refine ⟨𝔓.comap f, inferInstance, inferInstance, i.autCongr.symm g, fun x => Ideal.mem_comap.2 ?_, ne⟩
  rw [map_sub, smul]
  exact hg (f x)

theorem comp_autCongr (ρ : Gal(Ω/k) →* H) (i : Ω ≃ₐ[k] Ω') :
    (ρ.comp i.autCongr.symm.toMonoidHom).comp i.symm.autCongr.symm.toMonoidHom = ρ :=
  MonoidHom.ext fun g => congrArg ρ (i.autCongr.symm_apply_apply g)

theorem infinite_primes (k : Type) [Field k] [NumberField k] : Infinite (HeightOneSpectrum (𝓞 k)) := by
  have ex (p : Nat.Primes) : ∃ v : HeightOneSpectrum (𝓞 k), ((p : ℕ) : 𝓞 k) ∈ v.asIdeal := by
    have : (Ideal.span {((p : ℕ) : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 p.2).irreducible
    obtain ⟨Q, max, below⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 k) (Ideal.span {((p : ℕ) : ℤ)})
      (((RingHom.injective_iff_ker_eq_bot _).1 (RingHom.injective_int _)).trans_le bot_le)
    refine ⟨⟨Q, max.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField max (RingOfIntegers.not_isField k)⟩, ?_⟩
    have := Ideal.mem_comap.1 (below.ge (Ideal.mem_span_singleton_self _))
    rwa [map_natCast] at this
  choose f hf using ex
  refine .of_injective f fun p q e => Subtype.ext (by_contra fun ne => ?_)
  obtain ⟨a, b, one⟩ : IsCoprime ((p : ℕ) : 𝓞 k) ((q : ℕ) : 𝓞 k) := Nat.Coprime.cast ((Nat.coprime_primes p.2 q.2).2 ne)
  exact (f q).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (one ▸ add_mem (Ideal.mul_mem_left _ a (e ▸ hf p)) (Ideal.mul_mem_left _ b (hf q))))

end

theorem st_geo : St_geo := fun F _ i ℓ _ r R => by
  have iff : Geo i R ↔ Continuous R ∧ {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ g ∈ 𝔓.inertia Gal(CharactersWithLocalConditions.Qb/F), R g ≠ 1}.Finite ∧ FontaineMazurTheory.IsDeRham (R.comp i.autCongr.symm.toMonoidHom) := by
    refine ⟨fun h => ⟨?_, h.ramified.subset fun 𝔭 k => ramified_autCongr _ i.symm ?_, h.deRham⟩, fun h =>
      ⟨h.1.comp (ReciprocityAllWeights.EtaleCohomologyOfVarieties.continuous_autCongr_symm i), h.2.1.subset fun 𝔭 k => ramified_autCongr R i k, h.2.2⟩⟩
    · rw [← comp_autCongr R i]
      exact h.continuous.comp (ReciprocityAllWeights.EtaleCohomologyOfVarieties.continuous_autCongr_symm i.symm)
    · rw [comp_autCongr R i]
      exact k
  refine ⟨iff, fun h e => ?_, fun w h => ⟨fun σ => ?_, fun cont deRham => iff.2 ⟨cont, ?_, deRham⟩⟩⟩
  · obtain ⟨_, -, x, a, rfl, near⟩ := FontaineMazurTheory.Weights.exists_signedWeights h.deRham i e
    refine ⟨_, x, a, rfl, near.mono fun g ⟨s, hs, acts⟩ => ⟨i.autCongr.symm s, fun y => (hs (i y)).trans ?_, acts⟩⟩
    exact congrArg (fun z => g (e z)) (i.symm_apply_apply y)
  · have := infinite_primes F
    refine Eventually.frequently (Eventually.mono h fun 𝔭 ⟨P, roots, hP⟩ 𝔓 max lies g frob α root => ?_)
    have eq : (R g⁻¹).val.charpoly.map σ.toRingHom = P.map (algebraMap ℤ ℂ) := by
      rw [(hP 𝔓 max lies).2 g frob, Polynomial.map_map]
      exact congrArg P.map (Subsingleton.elim _ _)
    have mem : σ α ∈ P.aroots ℂ := by
      rw [Polynomial.aroots_def, ← eq]
      exact (Polynomial.mem_roots ((Matrix.charpoly_monic _).map _).ne_zero).2 (root.map (f := σ.toRingHom))
    rw [roots _ mem, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show (w : ℝ) / 2 * (2 : ℕ) = w by push_cast; ring,
      Real.rpow_natCast, zpow_natCast]
  · refine ((eventually_cofinite.1 h).image HeightOneSpectrum.asIdeal).subset fun 𝔭 ⟨𝔓, max, lies, g, hg, ne⟩ => ?_
    have : 𝔭.IsMaximal := lies.over ▸ Ideal.isMaximal_under_of_isIntegral_of_isMaximal 𝔓
    exact ⟨⟨𝔭, this.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField this (RingOfIntegers.not_isField F)⟩,
      fun ⟨_, _, hP⟩ => ne ((hP 𝔓 max lies).1 g hg), rfl⟩

end MainClauses.ArithmeticGeometry.PureGeometricRepresentations
