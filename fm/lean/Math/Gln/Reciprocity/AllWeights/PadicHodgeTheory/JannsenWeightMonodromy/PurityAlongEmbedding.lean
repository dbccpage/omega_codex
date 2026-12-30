import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.WeilDeligne
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.PurityInvariance
import Gln.Reciprocity.AllWeights.EtaleCohomology.WeightMonodromy.PlacesDefs
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.DeRhamStatement
import Gln.Reciprocity.FontaineMazur.Character.Reduction

set_option maxHeartbeats 200000

noncomputable section

open NumberField IsDedekindDomain

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {p r : ℕ} [Fact p.Prime] {ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl p)}

namespace Place

omit [NumberField k] in
theorem exists_lift {g : CharactersWithLocalConditions.G} (mem : g ∈ CharactersWithLocalConditions.Gal k) : ∃ s : Gal(CharactersWithLocalConditions.Qb/k), s.restrictScalars ℚ = g :=
  ⟨{ g.toRingEquiv with commutes' := mem }, rfl⟩

omit [NumberField k] in
theorem localRep_eq {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl p} {g : PadicHodge.Γ p} {s : Gal(CharactersWithLocalConditions.Qb/k)} (h : s.restrictScalars ℚ = PadicHodge.res e g) :
    LocalGlobalCompatibility.localRep ρ e g = ρ s := by
  rw [LocalGlobalCompatibility.localRep, ← h, (AlgEquiv.restrictScalars_injective ℚ).extend_apply]

theorem res_comp (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl p) (σ : CharactersWithLocalConditions.G) (g : PadicHodge.Γ p) :
    PadicHodge.res (e.comp (σ : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb)) g = σ⁻¹ * PadicHodge.res e g * σ :=
  AlgEquiv.ext fun x => (e.comp (σ : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb)).injective
    ((PadicHodge.res_spec _ g x).trans ((PadicHodge.res_spec e g (σ x)).symm.trans (congrArg e (σ.apply_symm_apply _).symm)))

theorem deR (agree : LocalGlobalCompatibility.DeRhamDefinitionsAgree) (cont : Continuous ρ) (ι : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k)
    (dR : FontaineMazurTheory.IsDeRham (ρ.comp ι.autCongr.symm.toMonoidHom)) (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl p) :
    PadicHodge.DeR ((CharactersWithLocalConditions.Gal k).comap (PadicHodge.res e)) (LocalGlobalCompatibility.localRep ρ e) := by
  refine (agree k p r _ (cont.comp (FontaineMazurTheory.Character.Euler.continuous_autCongr ι.symm))).2.1 dR
    (e.comp (ι.symm : AlgebraicClosure k →+* CharactersWithLocalConditions.Qb)) _ _ ⟨fun g => forall_congr' fun x : k => ?_, fun g s hs => ?_⟩
  · show PadicHodge.res e g x = x ↔ g (e (ι.symm (algebraMap k _ x))) = e (ι.symm (algebraMap k _ x))
    rw [ι.symm.commutes, ← PadicHodge.res_spec, e.injective.eq_iff]
    rfl
  · refine localRep_eq (s := ι.autCongr.symm s) (AlgEquiv.ext fun x => e.injective ?_)
    exact (hs (ι x)).trans ((congrArg (fun y => g (e y)) (ι.symm_apply_apply x)).trans (PadicHodge.res_spec e g x).symm)

open scoped Pointwise in
variable (k) in
theorem exists_ind (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl p) : ∃ v : HeightOneSpectrum (𝓞 k), ∃ σ ∈ CharactersWithLocalConditions.Gal k, (p : 𝓞 k) ∈ v.asIdeal ∧
    PadicHodge.Ind (e.comp (σ : CharactersWithLocalConditions.Qb →+* CharactersWithLocalConditions.Qb)) (WeilDeligneTheory.ptV k v).P := by
  obtain ⟨P, max, mem, ind⟩ := (PadicHodge.trans p).ind e
  obtain ⟨v, hv⟩ : ∃ v : HeightOneSpectrum (𝓞 k), P.under (𝓞 k) = v.asIdeal := ⟨(WeilDeligneTheory.ptP k inferInstance P max).v, rfl⟩
  obtain ⟨σ, hσ, rfl⟩ : ∃ σ ∈ CharactersWithLocalConditions.Gal k, P = σ • (WeilDeligneTheory.ptV k v).P :=
    ⟨_, WeilDeligneTheory.weil.mv (WeilDeligneTheory.ptV k v) (WeilDeligneTheory.ptP k inferInstance P max) le_rfl hv⟩
  have ind' := LarsenPink.Ind.comp ind σ
  rw [inv_smul_smul] at ind'
  exact ⟨v, σ, hσ, by rwa [← hv, Ideal.mem_comap, map_natCast], ind'⟩

end Place

theorem exists_along (ρ : Gal(CharactersWithLocalConditions.Qb/k) →* GL (Fin r) (PadicAlgCl p)) (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl p) :
    ∃ (v : HeightOneSpectrum (𝓞 k)) (e' : CharactersWithLocalConditions.Qb →+* PadicAlgCl p) (X : GL (Fin r) (PadicAlgCl p)), (p : 𝓞 k) ∈ v.asIdeal ∧
      PadicHodge.Ind e' (WeilDeligneTheory.ptV k v).P ∧ (CharactersWithLocalConditions.Gal k).comap (PadicHodge.res e') = (CharactersWithLocalConditions.Gal k).comap (PadicHodge.res e) ∧
      ∀ g ∈ (CharactersWithLocalConditions.Gal k).comap (PadicHodge.res e), LocalGlobalCompatibility.localRep ρ e g = X * LocalGlobalCompatibility.localRep ρ e' g * X⁻¹ := by
  obtain ⟨v, σ, hσ, hv, ind⟩ := Place.exists_ind k e
  obtain ⟨s, hs⟩ := Place.exists_lift hσ
  refine ⟨v, _, ρ s, hv, ind, Subgroup.ext fun g => ?_, fun g hg => ?_⟩
  · rw [Subgroup.mem_comap, Subgroup.mem_comap, Place.res_comp, mul_mem_cancel_right hσ, mul_mem_cancel_left (inv_mem hσ)]
  · obtain ⟨t, ht⟩ := Place.exists_lift (Subgroup.mem_comap.1 hg)
    rw [Place.localRep_eq ht, Place.localRep_eq (s := s⁻¹ * t * s) (by rw [Place.res_comp, ← ht, ← hs]; rfl), ← map_inv, ← map_mul, ← map_mul]
    congr 1
    group

theorem isPureAtP_of (tie : LocalGlobalCompatibility.WeilDeligneDefinitionsAgree) (agree : LocalGlobalCompatibility.DeRhamDefinitionsAgree) (cont : Continuous ρ) (ι : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k)
    (dR : FontaineMazurTheory.IsDeRham (ρ.comp ι.autCongr.symm.toMonoidHom)) {w : ℕ} (pure : IsPureAbove ρ w) (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl p) :
    IsPureAtP ((CharactersWithLocalConditions.Gal k).comap (PadicHodge.res e)) (LocalGlobalCompatibility.localRep ρ e) w := by
  obtain ⟨v, e', X, hv, ind, same, conj⟩ := exists_along ρ e
  refine IsPureAtP.conj (L' := LocalGlobalCompatibility.localRep ρ e') ?_ X conj
  rw [← same]
  have back : (ρ.comp ι.autCongr.symm.toMonoidHom).comp ι.autCongr.toMonoidHom = ρ :=
    MonoidHom.ext fun g => congrArg ρ (ι.autCongr.symm_apply_apply g)
  have iff := tie k ι p r _ (cont.comp (FontaineMazurTheory.Character.Euler.continuous_autCongr ι.symm)) dR v e' ind
  rw [back] at iff
  obtain ⟨⟨V, hV⟩, all⟩ := pure v hv
  exact ⟨Place.deR agree cont ι dR e', ⟨_, _, (iff V).1 hV⟩, fun D N h Φ mem j pos deg =>
    isPure_of_wd (x := WeilDeligneTheory.ptV k v) ind (fun V hV => all V ((iff V).2 hV)) h mem pos deg⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
