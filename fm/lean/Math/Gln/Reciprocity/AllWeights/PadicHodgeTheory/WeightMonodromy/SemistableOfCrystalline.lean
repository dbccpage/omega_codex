import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.Defs
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.ExtendedMatrices
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.CrystallineFrame
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.TransportToPlaces

noncomputable section

open NumberField IsDedekindDomain FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Join

theorem isPotentiallySemistable_of_crys {k : CharactersWithLocalConditions.Fld} [NumberField k] {ℓ r : ℕ} [Fact ℓ.Prime] {β} (hβ : ReciprocityAllWeights.LocalGlobalCompatibility.IsFromFontaine (ℓ := ℓ) β)
    {ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl ℓ)} {v : HeightOneSpectrum (𝓞 k)} (above : (ℓ : 𝓞 k) ∈ v.asIdeal)
    (crys : ∀ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, PadicHodge.Ind e (WeilDeligneTheory.ptV k v).P →
      ∃ (H : Subgroup (PadicHodge.Γ ℓ)) (R : PadicHodge.LRep ℓ r) (Q : GL (Fin r) (PadicAlgCl ℓ)), PadicHodge.Crys H R ∧
        ∀ g ∈ H, ∃ σ : Gal(CharactersWithLocalConditions.Qb/k), (∀ z, e (σ z) = g (e z)) ∧ ρ σ = Q * R g * Q⁻¹) : IsPotentiallySemistable ρ v := by
  have mem : (ℓ : CharactersWithLocalConditions.Zb) ∈ (WeilDeligneTheory.ptV k v).P := map_natCast (algebraMap (𝓞 k) CharactersWithLocalConditions.Zb) ℓ ▸ (WeilDeligneTheory.ptV k v).ov.ge above
  obtain ⟨E⟩ := nonempty_embedding (ℓ := ℓ) (Ω := CharactersWithLocalConditions.Qb) (p := ⟨ℓ, Fact.out⟩) ⟨_, (WeilDeligneTheory.ptV k v).max, mem⟩ rfl
  obtain ⟨H, R, Q, crys, same⟩ := crys E.e E.mem_iff
  refine ⟨E.e, E.mem_iff, nonempty_frame_of_crys hβ crys Q fun g m => ?_⟩
  obtain ⟨σ, along, eq⟩ := same g m
  have lifts : Periods.restrict E.e g = FontaineMazurTheory.Traces.Galois.inclusion CharactersWithLocalConditions.Qb k σ :=
    AlgEquiv.ext fun z => E.e.injective ((Periods.restrict_apply E.e g z).trans (along z).symm)
  exact (congrArg _ lifts).trans ((matrixOf_apply ρ σ).trans (congrArg Units.val eq))

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Join
