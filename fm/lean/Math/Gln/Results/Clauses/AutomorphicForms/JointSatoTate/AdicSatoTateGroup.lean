import Gln.Results.Clauses.EllipticCurves.SatoTate.IndependenceOfEll

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Filter FontaineMazurTheory.SatoTate

namespace MainClauses.ArithmeticGeometry.Joint
open Law Law.Indep

theorem same_law {k : CharactersWithLocalConditions.Fld} [NumberField k] {A : AutomorphicTensorProduct.Isob k} {r ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {R : Gal(AlgebraicClosure k/k) →* GL (Fin r) (PadicAlgCl ℓ)}
    (law : Law σ.toRingHom R) (geo : IsGeometric R) (mat : Matches σ R A) {Γ : Subgroup (Matrix.unitaryGroup (Fin r) ℂ)} (compact : CompactSpace Γ)
    {x : HeightOneSpectrum (𝓞 k) → Γ} (equi : IsEquidistributed x) (roots : ∀ᶠ v in cofinite, (x v).val.val.charpoly.roots = (AutomorphicTensorProduct.satI A v).map fun α : ℂ => α / ‖α‖)
    (G) (hG : IsMaximalCompact (algebraicGroup σ.toRingHom R) G) : (Set.range fun x : G => x.val.val.charpoly) = (Set.range fun x : Γ => x.val.val.charpoly) ∧
      ∀ [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
        [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
        ν.map (fun x => coefficients x.val.val) = μ.map fun x => coefficients x.val.val := by
  let m : Γ →* Matrix (Fin r) (Fin r) ℂ := (Submonoid.subtype _).comp Γ.subtype
  have hm : Continuous m := continuous_subtype_val.comp continuous_subtype_val
  obtain ⟨y, classes, hy⟩ := law.equidistributed G hG
  have : CompactSpace G := isCompact_iff_compactSpace.1 hG.prop.2
  let n : G →* Matrix (Fin r) (Fin r) ℂ := (Units.coeHom _).comp G.subtype
  have hn : Continuous n := Units.continuous_val.comp continuous_subtype_val
  have eq : ∀ᶠ v in cofinite, (n (y v)).charpoly = (m (x v)).charpoly := by
    filter_upwards [roots, frobenius mat, SatoTateMaximalCompact.GeometricRepresentations₃.eventually_isUnramified geo.2, eventually_natCast_notMem k ℓ] with v e ⟨φ, fr, s⟩ unr away
    obtain ⟨g, -, h⟩ := (classes v away unr φ fr (y v)).2 (IsConj.refl _)
    have c := SatoTateMaximalCompact.Unitary.roots_part SatoTateMaximalCompact.st_part ((SatoTateMaximalCompact.isUnitaryPart_iff _ _).1 h)
    rw [SatoTateMaximalCompact.Unitary.charpoly_conj, s, ← e] at c
    exact charpoly_eq c
  exact ⟨(range_subset hy equi n hn m hm eq).antisymm (range_subset equi hy m hm n hn (eq.mono fun _ => Eq.symm)),
    fun ν _ _ _ _ μ _ _ => law_eq hy equi n hn m hm eq ν μ⟩

end MainClauses.ArithmeticGeometry.Joint
