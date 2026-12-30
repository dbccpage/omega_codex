import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.WeilDeligneTraces
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.FontaineTateTwist
import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.UnipotentAwayFromEll

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix Filter FontaineMazurTheory.Automorphy.CMFields

namespace MainClauses.ArithmeticGeometry.PureGeometricRepresentations

theorem eventually_away (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [h : Fact ℓ.Prime] :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, (ℓ : 𝓞 F) ∉ v.asIdeal := by
  have ne : Ideal.span {(ℓ : 𝓞 F)} ≠ 0 := by simpa using h.out.ne_zero
  refine eventually_cofinite.2 ((Ideal.finite_factors ne).subset fun v hv => ?_)
  exact Ideal.dvd_span_singleton.2 (not_not.1 hv)

theorem st_monodromy : St_monodromy := by
  intro geo twist wm F _ i ℓ _ σ r R w pos hR pure
  obtain ⟨cont, ramified, deRham⟩ := (geo F i ℓ r R).1.1 hR
  obtain ⟨m, u, R', tw, all⟩ := wm F i ℓ r R cont pos ramified deRham (.inr ⟨σ.toRingHom, Frequently.mono pure fun v h 𝔓 max lies g frob α β hα hβ =>
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ((h 𝔓 max lies g frob α hα).trans (h 𝔓 max lies g frob β hβ).symm)⟩)
  replace tw : ReciprocityAllWeights.LocalGlobalCompatibility.IsTwist m R R' := fun g => by
    rw [zpow_natCast]
    exact tw g
  have sum : (u : ℤ) = w + 2 * m := by
    obtain ⟨v, h, away⟩ := (Frequently.and_eventually (((twist F i ℓ r R m).2 R' tw).2 σ w pure) (eventually_away F ℓ)).exists
    obtain ⟨⟨V, hV⟩, each⟩ := (all v).1 away
    obtain ⟨-, -, one, size⟩ := WeilDeligneTheory.weil.phi (WeilDeligneTheory.ptV F v)
    have max := (WeilDeligneTheory.ptV F v).max
    have lies : (WeilDeligneTheory.ptV F v).P.LiesOver v.asIdeal := ⟨(WeilDeligneTheory.ptV F v).ov.symm⟩
    obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F (WeilDeligneTheory.ptV F v).P
    obtain ⟨g, rfl⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_restrict hφ.1
    have frob (x : 𝓞 CharactersWithLocalConditions.Qb) : g • x - x ^ Ideal.absNorm v.asIdeal ∈ (WeilDeligneTheory.ptV F v).P := by
      have := hφ.2 x
      rw [← show _ = Ideal.absNorm v.asIdeal from size]
      exact this
    obtain ⟨Φ, deg, roots⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_charpoly_eq' (σ := σ) hV max lies frob
    have : Nonempty (Fin r) := ⟨⟨0, pos⟩⟩
    refine (weight_eq (each V hV Φ deg) (size ▸ one) σ.toRingHom fun β hβ => h _ max lies g frob β ?_).symm
    have mem := (Polynomial.mem_roots ((charpoly_monic (V.ρ Φ)).map σ.toRingHom).ne_zero).2 (hβ.map (f := σ.toRingHom))
    exact (Polynomial.isRoot_of_mem_roots (Multiset.mem_of_le roots.ge mem)).of_map σ.injective
  refine fun v => ⟨?_, fun V hV => ?_⟩
  · by_cases k : (ℓ : 𝓞 F) ∈ v.asIdeal
    · obtain ⟨V', hV'⟩ := ((all v).2 k).1
      exact (ReciprocityAllWeights.LocalGlobalCompatibility.exists_isTateTwistWeilDeligne₂ (-m) V').imp fun _ t => .inr ⟨k, tw.symm.isFontaine t hV'⟩
    · obtain ⟨V', hV'⟩ := ((all v).1 k).1
      exact (ReciprocityAllWeights.LocalGlobalCompatibility.exists_isTateTwistWeilDeligne₂ (-m) V').imp fun _ t => .inl ⟨k, tw.symm.isWeilDeligne_tateTwist t k hV'⟩
  · obtain ⟨V', t⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_isTateTwistWeilDeligne₂ (v := v) m V
    exact ⟨m, u, V', sum, t, hV.elim (fun k => ((all v).1 k.1).2 V' (tw.isWeilDeligne_tateTwist t k.1 k.2)) fun k => ((all v).2 k.1).2 V' (tw.isFontaine t k.2)⟩

end MainClauses.ArithmeticGeometry.PureGeometricRepresentations
