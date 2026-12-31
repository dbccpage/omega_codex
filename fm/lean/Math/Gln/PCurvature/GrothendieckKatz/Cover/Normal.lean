import Gln.PCurvature.GrothendieckKatz.Basic.Defs

namespace GrothendieckKatz

namespace Normal

variable (R S : Type) [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]

theorem isAlgebraic_of_formallyUnramified [IsDomain R] [FaithfulSMul R S]
    [Algebra.FormallyUnramified R S] [Algebra.EssFiniteType R S] : Algebra.IsAlgebraic R S := by
  let _ := FractionRing.liftAlgebra R (FractionRing S)
  have := Algebra.FormallyUnramified.of_restrictScalars R (FractionRing R) (FractionRing S)
  have := Algebra.EssFiniteType.of_comp R (FractionRing R) (FractionRing S)
  have := Algebra.FormallyUnramified.isSeparable (FractionRing R) (FractionRing S)
  have : Algebra.IsAlgebraic R (FractionRing S) :=
    (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing R)).2 inferInstance
  exact .of_injective (IsScalarTower.toAlgHom R S (FractionRing S))
    (IsFractionRing.injective S (FractionRing S))

theorem isIntegrallyClosed_of_etale [IsDomain R] [IsIntegrallyClosed R] [Algebra.Etale R S] :
    IsIntegrallyClosed S := by
  have := isAlgebraic_of_formallyUnramified R S
  let _ := FractionRing.liftAlgebra R (FractionRing S)
  let e := Algebra.IsPushout.equiv R S (FractionRing R) (FractionRing S)
  have hsurj : Function.Surjective (algebraMap R (integralClosure R (FractionRing R))) :=
    fun x => (IsIntegrallyClosed.isIntegral_iff.1 x.2).imp fun _ => Subtype.ext
  refine (isIntegrallyClosed_iff (FractionRing S)).2 fun {x} hx => ?_
  obtain ⟨t, ht⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := R) (S := S)
    (B := FractionRing R)).2 ⟨e.symm x, hx.map e.symm⟩
  obtain ⟨s, rfl⟩ : ∃ s, algebraMap S _ s = t :=
    Algebra.TensorProduct.includeLeft_surjective S S hsurj t
  rw [AlgHom.commutes] at ht
  exact ⟨s, e.symm.injective ((e.symm.commutes s).trans (congrArg Subtype.val ht))⟩

variable {S} in
theorem isIntegrallyClosed_atPrime_of_away {p : Ideal S} [p.IsPrime] {f : S} (hf : f ∉ p)
    [IsIntegrallyClosed (Localization.Away f)] : IsIntegrallyClosed (Localization.AtPrime p) := by
  have hle : Submonoid.powers f ≤ p.primeCompl := Submonoid.powers_le.2 hf
  have := IsLocalization.isDomain_localization (hle.trans p.primeCompl_le_nonZeroDivisors)
  let _ := IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.Away f)
    (Localization.AtPrime p) _ _ hle
  have := IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.Away f)
    (Localization.AtPrime p) _ _ hle
  have := IsLocalization.isLocalization_of_submonoid_le (Localization.Away f)
    (Localization.AtPrime p) _ _ hle
  exact isIntegrallyClosed_of_isLocalization _
    (p.primeCompl.map (algebraMap S (Localization.Away f)))
    ((Submonoid.monotone_map p.primeCompl_le_nonZeroDivisors).trans
      (IsLocalization.map_nonZeroDivisors_le (Submonoid.powers f) (Localization.Away f)))

end Normal

theorem isIntegrallyClosed_of_smooth (k S : Type) [Field k] [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra.Smooth k S] : IsIntegrallyClosed S := by
  refine .of_localization_maximal fun p _ _ => ?_
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k) (p := p)
  have := Localization.Away.isDomain (ne_of_mem_of_not_mem p.zero_mem hf).symm
  have := Normal.isIntegrallyClosed_of_etale (MvPolynomial (Fin n) k) (Localization.Away f)
  exact Normal.isIntegrallyClosed_atPrime_of_away hf

end GrothendieckKatz
