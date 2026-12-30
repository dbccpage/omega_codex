import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.NonpolarisedIwahoriLifting
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.IntegralPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.SmoothPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.Algebra.Ultrapatching.Ultralimits
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.SupportAndPoints
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.UniqueMinimalPrime
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.FiniteOrbits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.LiftingStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.DualBlock
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.PeriodMatrixInvariants
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.Twist
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Points
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.DeformedFamily
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Freeness
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.AgreementOnSubgroups
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.TraceForm
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.SwissCheeseFunctions
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.CongruentPoints
section

open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink TensorProductLifting PadicHodge

noncomputable section
namespace EichlerShimuraIwahori
namespace SemistableBoxTransport
variable {p : ℕ} [Fact p.Prime] {P : Ideal Zb} {n : ℕ} {k k' : Fld}

theorem semistable_restrict_of_iso (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (fd : FiniteDimensional ℚ k') (le : loc k' P ≤ loc k P)
    {σ σ' : Rep n (Ol p)} (e : Iso (loc k' P) (gen σ) (gen σ')) (c : PadicHodge.sst n p k P σ) :
    PadicHodge.sst n p k' P σ' := by
  have r := fun j (hj : Ind j P) => local_properties_restrict_iso hL (isOpen_localGaloisSubgroup hj k') (H := PadicHodge.localGaloisComap j k P)
    (ρ := PadicHodge.localPullbackRep j σ) (ρ' := PadicHodge.localPullbackRep j σ') (fun _ a => le a) fun _ a => e.choose_spec _ a
  exact ⟨PadicHodge.loc_of ⟨fd, c.1.2.1, c.1.2.2.1⟩ fun j hj => ((r j hj).2.1 (c.2 j hj)).1,
    fun j hj => (r j hj).2.1 (c.2 j hj)⟩

theorem semistable_conj (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {s : G} (a : LocalLiftingRing.At p k' (s • P))
    (le : ∀ g ∈ loc k' (s • P), s⁻¹ * g * s ∈ loc k P) (σ : Rep n (Ol p)) (c : PadicHodge.sst n p k P σ) :
    PadicHodge.sst n p k' (s • P) fun g => σ (s⁻¹ * g * s) := by
  have := a.1
  have r := fun j (hj : Ind j (s • P)) => local_properties_restrict_iso hL (isOpen_localGaloisSubgroup hj k')
    (H := localGaloisComap (j.comp (s : Qb →+* Qb)) k P) (ρ := localPullbackRep (j.comp (s : Qb →+* Qb)) σ)
    (ρ' := localPullbackRep j fun g => σ (s⁻¹ * g * s)) (X := 1)
    (fun g a => by have := le _ a; rwa [← res_comp] at this)
    fun g _ => by simp [localPullbackRep, gen, res_comp]
  exact ⟨loc_of a fun j hj => ((r j hj).2.1 (c.2 _ hj.smul)).1, fun j hj => (r j hj).2.1 (c.2 _ hj.smul)⟩

theorem invBox (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) : (SemistableCompatibility.semistableBox l m lo hi).Inv := by
  intro k P σ σ' e hb
  obtain ⟨hc, M, hd, hw⟩ := hb
  exact ⟨semistable_restrict_of_iso (PadicHodge.local_admissibility_laws l) hc.1.1 le_rfl e hc, M, PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) hc.1.1 le_rfl e hd, hw⟩

theorem at_smul {l : ℕ} [Fact l.Prime] {k k' : Fld} {P : Ideal Zb} (γ : G) (a : LocalLiftingRing.At l k P)
    (fk : FiniteDimensional ℚ k') : LocalLiftingRing.At l k' (γ • P) := by
  refine ⟨fk, ?_, ?_⟩
  · have := a.2.1
    exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb γ)
  · have := Ideal.smul_mem_pointwise_smul γ _ _ a.2.2
    rwa [show γ • (l : Zb) = l from map_natCast (MulSemiringAction.toRingHom G Zb γ) l] at this

theorem trBox (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ) : (SemistableCompatibility.semistableBox l m lo hi).Tr := by
  intro γ k k' P σ σ' _ fk' hg hσ hb
  obtain ⟨hc, M, hd, hw⟩ := hb
  have le : ∀ g ∈ loc k' (γ • P), γ⁻¹ * g * γ ∈ loc k P := fun g hg' =>
    ⟨mem_Dec_smul.1 hg'.1, (hg _).2 (by simpa [mul_assoc] using hg'.2)⟩
  have a : LocalLiftingRing.At l k' (γ • P) := at_smul γ ⟨hc.1.1, hc.1.2.1, hc.1.2.2.1⟩ fk'
  have e : Iso (loc k' (γ • P)) (gen fun g => σ (γ⁻¹ * g * γ)) (gen σ') := ⟨1, fun g hg' => by
    have h2 : σ' g = σ (γ⁻¹ * g * γ) := by
      rw [← hσ _ (le g hg')]; simp [mul_assoc]
    simp [gen, h2]⟩
  exact ⟨semistable_restrict_of_iso (PadicHodge.local_admissibility_laws l) fk' le_rfl e (semistable_conj (PadicHodge.local_admissibility_laws l) a le σ hc), _,
    PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) fk' le_rfl e ((PadicHodge.move (PadicHodge.local_admissibility_laws l) a le σ).2 M hd),
    fun j hj x hx => hw _ (PadicHodge.Ind.smul hj) x hx⟩

end SemistableBoxTransport
end EichlerShimuraIwahori
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace EichlerShimuraIwahori
namespace SemistableBoxTangent

theorem cutBox (hCl : SemistableCompatibility.T.ClJ) (hReg : SemistableCompatibility.T.BoxReg) (l : ℕ) [Fact l.Prime] (m : ℕ) (lo hi : ℤ)
    (hlh : lo ≤ hi) : (SemistableCompatibility.semistableBox l m lo hi).Cut := by
  intro k P E R ρ S
  obtain ⟨J, hJ⟩ := hReg m
  have q := (hCl m l k P E (fun _ => 1) R ρ J lo hi hlh S).1
  exact ⟨_, fun x σ hσ => (q.pts x σ hσ).trans (hJ l lo hi k P σ).symm⟩

theorem tanBox (hCl : SemistableCompatibility.T.ClJ) (hReg : SemistableCompatibility.T.BoxReg) (hTan : SemistableCompatibility.T.SemistableGenericTangentBound) (l : ℕ) [Fact l.Prime] (m : ℕ)
    (lo hi : ℤ) (hlh : lo ≤ hi) (k : Fld) (P : Ideal Zb) (σ : Rep m (Ol l)) (h : LocalLiftingRing.HodgeTateWeightFamily l)
    (hB : SemistableCompatibility.IsSemistableWeightsInRange m lo hi k P σ) (hd : PadicHodge.D.dR m l k P σ h) (hG : SemistableCompatibility.GenAt k P σ) :
    m ^ 2 ≤ PerfectRingCohomology.dm m k P h ∧ (SemistableCompatibility.semistableBox l m lo hi).TanAt k P σ (PerfectRingCohomology.dm m k P h - m ^ 2) := by
  have h2 : m ^ 2 ≤ PerfectRingCohomology.dm m k P h := Nat.le_add_right _ _
  refine ⟨h2, fun E R ρ I y S hI hy => ?_⟩
  obtain ⟨J, hJ⟩ := hReg m
  have q := (hCl m l k P E (fun _ => 1) R ρ J lo hi hlh S).1
  have q' : LocalLiftingRing.IsQuot (loc k P) R ρ (SemistableCompatibility.IsSemistableWeightsInRange m lo hi k P)
      (SemistableCompatibility.idS R ρ (loc k P) (SemistableCompatibility.IsSemistableInRangeMonodromyLe J lo hi k P)) :=
    ⟨q.red, q.tf, fun x σ' hσ' => (q.pts x σ' hσ').trans (hJ l lo hi k P σ').symm⟩
  have hyI : y ∈ PolarisedDeformation.V R (SemistableCompatibility.idS R ρ (loc k P) (SemistableCompatibility.IsSemistableInRangeMonodromyLe J lo hi k P)) := (q'.pts y σ hy).2 hB
  have sub : SemistableCompatibility.idS R ρ (loc k P) (SemistableCompatibility.IsSemistableInRangeMonodromyLe J lo hi k P) ≤ PolarisedDeformation.van R (PolarisedDeformation.V R I) := by
    intro a ha
    simp only [PolarisedDeformation.van, Submodule.mem_iInf]
    intro x hx
    obtain ⟨σ', hσ'⟩ := ((LocalLiftingRing.ptInt l E R x S.fd).2.2 m _ _ ρ S.univ.1).1
    exact (q'.pts x σ' hσ').2 ((hI x σ' hσ').1 hx) ha
  have le : PolarisedDeformation.Tan R (PolarisedDeformation.van R (PolarisedDeformation.V R I)) y ≤
      PolarisedDeformation.Tan R (SemistableCompatibility.idS R ρ (loc k P) (SemistableCompatibility.IsSemistableInRangeMonodromyLe J lo hi k P)) y := fun D hD =>
    ⟨hD.1, fun a ha => hD.2 a (sub ha)⟩
  have := PolarisedDeformation.ca2.tan_fin hyI
  have h1 := Submodule.finrank_mono le
  have h3 := hTan m l k P E (fun _ => 1) R ρ lo hi _ hlh S q' y hyI σ hy hG h hd
  omega

end SemistableBoxTangent
end EichlerShimuraIwahori
end
end
section

namespace EichlerShimuraIwahori

theorem boxSLaw (hCl : SemistableCompatibility.T.ClJ) (hReg : SemistableCompatibility.T.BoxReg) (hTan : SemistableCompatibility.T.SemistableGenericTangentBound) : SemistableCompatibility.T.BoxSLaw :=
  fun l _ m lo hi hlh => ⟨SemistableBoxTransport.invBox l m lo hi, SemistableBoxTransport.trBox l m lo hi,
    SemistableBoxTangent.cutBox hCl hReg l m lo hi hlh,
    fun k P σ h hB hd hG => SemistableBoxTangent.tanBox hCl hReg hTan l m lo hi hlh k P σ h hB hd hG⟩

end EichlerShimuraIwahori

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing LocalLiftingRing LocalLiftingRing.A MvPowerSeries

namespace SemistableCompatibility.PowerSeriesPointExtension
variable {p : ℕ} [Fact p.Prime] {E : LocalLiftingRing.Cf p} {σ : Type} [Finite σ]

abbrev IntegralPowerSeries₃ (E : LocalLiftingRing.Cf p) (σ : Type) : Type := MvPowerSeries σ (OE E)

theorem alg_C (o : OE E) : algebraMap (OE E) (IntegralPowerSeries₃ E σ) o = C o := by
  simp [MvPowerSeries.algebraMap_apply]

theorem X_max (j : σ) : (X j : IntegralPowerSeries₃ E σ) ∈ maximalIdeal (IntegralPowerSeries₃ E σ) := mem_max.2 (by simp)

theorem variableIdeal_le_maximalIdeal_powerSeries : Ultrapatching.VariablesIdeal₅ σ (OE E) ≤ maximalIdeal (IntegralPowerSeries₃ E σ) := by
  rw [Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  exact X_max j

theorem exists_maximalIdeal_pow_eq_bot_of_artinian {B : Type} [CommRing B] [Algebra E B] (hB : LiftingRingComputation.IsArtinLocalAlgebra E B) :
    ∃ N, @maximalIdeal B _ hB.2.1 ^ N = ⊥ := by
  have := hB.2.1
  have := hB.1
  have : IsArtinianRing B := IsArtinianRing.of_finite E B
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := B)
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hN
  exact ⟨N, hN⟩

theorem isAdicComplete_maximalIdeal_of_artinian {B : Type} [CommRing B] [Algebra E B] (hB : LiftingRingComputation.IsArtinLocalAlgebra E B) :
    @IsAdicComplete B _ (@maximalIdeal B _ hB.2.1) B _ _ := by
  have := hB.2.1
  obtain ⟨N, hN⟩ := exists_maximalIdeal_pow_eq_bot_of_artinian hB
  have : IsHausdorff (maximalIdeal B) B := haus_of fun x hx => by simpa [hN] using hx N
  have : IsPrecomplete (maximalIdeal B) B := prec_of fun f hf => ⟨f N, fun M => ⟨max M N,
    le_max_left _ _, by
      have := hf N _ (le_max_right M N)
      rw [hN, Ideal.mem_bot, sub_eq_zero] at this
      simp [this]⟩⟩
  exact ⟨⟩

theorem ker_eq_maximalIdeal_of_artinian {B : Type} [CommRing B] [Algebra E B] (hB : LiftingRingComputation.IsArtinLocalAlgebra E B) (π : B →ₐ[E] E) :
    RingHom.ker π = @maximalIdeal B _ hB.2.1 := by
  have := hB.2.1
  exact IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _
    fun e => ⟨algebraMap E B e, π.commutes e⟩)

theorem shift_ex (fd : FiniteDimensional ℚ_[p] E) (e : σ → OE E)
    (he : ∀ j, e j ∈ maximalIdeal (OE E)) : ∃ S : IntegralPowerSeries₃ E σ →+* IntegralPowerSeries₃ E σ,
    (∀ a, S (C a) = C a) ∧ ∀ j, S (X j) = X j + C (e j) := by
  have : IsAdicComplete (maximalIdeal (IntegralPowerSeries₃ E σ)) (IntegralPowerSeries₃ E σ) := (mvPowerSeriesCompleteLocal fd σ).complete
  exact Ultrapatching.exists_lift (maximalIdeal (IntegralPowerSeries₃ E σ)) C (fun j => X j + C (e j))
    fun j => add_mem (X_max j) (mem_max.2 (by simpa using he j))

theorem shift_inv (fd : FiniteDimensional ℚ_[p] E) (e : σ → OE E) {S S' : IntegralPowerSeries₃ E σ →+* IntegralPowerSeries₃ E σ}
    (h1 : ∀ a, S (C a) = C a) (h2 : ∀ j, S (X j) = X j + C (e j))
    (h1' : ∀ a, S' (C a) = C a) (h2' : ∀ j, S' (X j) = X j + C (-e j)) :
    S.comp S' = RingHom.id _ := by
  have : IsAdicComplete (maximalIdeal (IntegralPowerSeries₃ E σ)) (IntegralPowerSeries₃ E σ) := (mvPowerSeriesCompleteLocal fd σ).complete
  refine Ultrapatching.ringHom_ext_of_hausdorff (maximalIdeal (IntegralPowerSeries₃ E σ)) (fun a => by simp [h1, h1'])
    (fun j => by simp [h1, h2, h2']) fun j => ?_
  simpa [h1, h2, h2'] using X_max j

theorem ringHom_ext_powerSeries_artinian (fd : FiniteDimensional ℚ_[p] E) {B : Type} [CommRing B] [Algebra E B]
    (hB : LiftingRingComputation.IsArtinLocalAlgebra E B) {h h' : IntegralPowerSeries₃ E σ →+* B} (hc : ∀ o, h (C o) = algebraMap E B (oe E o))
    (hc' : ∀ o, h' (C o) = algebraMap E B (oe E o)) (hX : ∀ j, h (X j) = h' (X j)) : h = h' := by
  have := hB.2.1
  obtain ⟨π⟩ := hB.2.2
  let ρ : IntegralPowerSeries₃ E σ →ₐ[OE E] Ql p :=
    { toRingHom := (E.val : E →+* Ql p).comp ((π : B →+* E).comp h)
      commutes' := fun o => by
        change ((π (h (algebraMap (OE E) (IntegralPowerSeries₃ E σ) o)) : E) : Ql p) = _
        rw [alg_C, hc, π.commutes]
        rfl }
  have hρ : ∀ j, ‖ρ (X j)‖ < 1 := fun j => pt_lt ρ (X_max j)
  let e : σ → OE E := fun j => ⟨ρ (X j), mem_coefficientRing_iff.2 ⟨(π (h (X j))).2, (hρ j).le⟩⟩
  have he : ∀ j, e j ∈ maximalIdeal (OE E) := fun j => mem_lam.2 (hρ j)
  obtain ⟨S, S1, S2⟩ := shift_ex fd (fun j => -e j) fun j => neg_mem (he j)
  obtain ⟨S', S1', S2'⟩ := shift_ex fd e he
  have hSS : S.comp S' = RingHom.id _ := shift_inv fd (fun j => -e j) S1 S2 S1' fun j => by
    rw [S2', neg_neg]
  have : IsHausdorff (maximalIdeal B) B := (isAdicComplete_maximalIdeal_of_artinian hB).toIsHausdorff
  have key : h.comp S = h'.comp S := Ultrapatching.ringHom_ext_of_hausdorff (maximalIdeal B)
    (fun a => by simp [S1, hc, hc']) (fun j => by simp [S2, hX, hc, hc']) fun j => by
      rw [← ker_eq_maximalIdeal_of_artinian hB π, RingHom.mem_ker, RingHom.comp_apply, S2, map_add, hc, map_add,
        π.commutes]
      apply Subtype.ext
      change ((π (h (X j)) : E) : Ql p) + (((oe E (-e j)) : E) : Ql p) = 0
      change ρ (X j) + -ρ (X j) = 0
      exact add_neg_cancel _
  calc h = (h.comp S).comp S' := by rw [RingHom.comp_assoc, hSS, RingHom.comp_id]
    _ = (h'.comp S).comp S' := by rw [key]
    _ = h' := by rw [RingHom.comp_assoc, hSS, RingHom.comp_id]

theorem exists_powerSeries_lift_artinian (fd : FiniteDimensional ℚ_[p] E) {B : Type} [CommRing B] [Algebra E B]
    (hB : LiftingRingComputation.IsArtinLocalAlgebra E B) (b : σ → B) (e : σ → OE E) (he : ∀ j, e j ∈ maximalIdeal (OE E))
    (hb : ∀ j, b j - algebraMap E B (oe E (e j)) ∈ @maximalIdeal B _ hB.2.1) :
    ∃ G : IntegralPowerSeries₃ E σ →+* B, (∀ o, G (C o) = algebraMap E B (oe E o)) ∧ ∀ j, G (X j) = b j := by
  have := hB.2.1
  have := isAdicComplete_maximalIdeal_of_artinian hB
  obtain ⟨G0, g1, g2⟩ := Ultrapatching.exists_lift (σ := σ) (maximalIdeal B) ((algebraMap E B).comp (oe E))
    (fun j => b j - algebraMap E B (oe E (e j))) hb
  obtain ⟨S', S1', S2'⟩ := shift_ex fd e he
  refine ⟨G0.comp S', fun o => by simp [S1', g1], fun j => by simp [S2', g1, g2]⟩

theorem pt_ext (fd : FiniteDimensional ℚ_[p] E) {V V' : IntegralPowerSeries₃ E σ →ₐ[OE E] Ql p}
    (h : ∀ j, V (X j) = V' (X j)) : V = V' := by
  obtain ⟨c, c1, c0, hc⟩ := pt_pow (mvPowerSeriesCompleteLocal fd σ) V
  obtain ⟨c', c1', c0', hc'⟩ := pt_pow (mvPowerSeriesCompleteLocal fd σ) V'
  have hp : ∀ q : MvPolynomial σ (OE E), V q = V' q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.coe_C, ← alg_C, V.commutes, V'.commutes]
    | add q r hq hr => rw [MvPolynomial.coe_add, map_add, map_add, hq, hr]
    | mul_X q j hq => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, map_mul, hq, h]
  ext t
  by_contra hne
  have ha : 0 < ‖V t - V' t‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one ha (max_lt c1 c1')
  have hg : t - (truncTotal N t : MvPolynomial σ (OE E)) ∈ maximalIdeal (mvPowerSeriesCompleteLocal fd σ).R ^ N :=
    Ideal.pow_right_mono variableIdeal_le_maximalIdeal_powerSeries N (Ultrapatching.sub_trunc_mem N t)
  have e1 := hc N _ hg
  have e2 := hc' N _ hg
  have : V t - V' t = V (t - (truncTotal N t : MvPolynomial σ (OE E))) -
      V' (t - (truncTotal N t : MvPolynomial σ (OE E))) := by
    rw [map_sub, map_sub, hp]; ring
  rw [this] at ha hN
  have hu : ∀ a b : Ql p, ‖a - b‖ ≤ max ‖a‖ ‖b‖ := fun a b => by
    rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _
  have := (hu _ _).trans (max_le
    (e1.trans (pow_le_pow_left₀ c0 (le_max_left c c') N))
    (e2.trans (pow_le_pow_left₀ c0' (le_max_right c c') N)))
  exact absurd hN (not_lt.2 this)

theorem pt_ex {E' : LocalLiftingRing.Cf p} (hE : E ≤ E') (fd' : FiniteDimensional ℚ_[p] E') (v : σ → Ql p)
    (hv : ∀ j, v j ∈ E') (hn : ∀ j, ‖v j‖ < 1) :
    ∃ V : IntegralPowerSeries₃ E σ →ₐ[OE E] Ql p, (∀ j, V (X j) = v j) ∧ ∀ t, V t ∈ OE E' := by
  have hle : OE E ≤ OE E' := inf_le_inf_right _ fun x hx => hE hx
  have := complO' fd'
  let v' : σ → OE E' := fun j => ⟨v j, mem_coefficientRing_iff.2 ⟨hv j, (hn j).le⟩⟩
  obtain ⟨G, g1, g2⟩ := Ultrapatching.exists_lift (σ := σ) (maximalIdeal (OE E')) (Subring.inclusion hle) v'
    fun j => mem_lam.2 (hn j)
  refine ⟨{ toRingHom := (OE E').subtype.comp G
            commutes' := fun o => by
              change ((G (algebraMap (OE E) (IntegralPowerSeries₃ E σ) o) : OE E') : Ql p) = _
              rw [alg_C, g1]
              rfl }, fun j => ?_, fun t => (G t).2⟩
  change ((G (X j) : OE E') : Ql p) = _
  rw [g2]

end SemistableCompatibility.PowerSeriesPointExtension
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing LocalLiftingRing LocalLiftingRing.A MvPowerSeries SemistableCompatibility.PowerSeriesPointExtension

namespace SemistableCompatibility.PowerSeriesIdealGenerators
variable {p : ℕ} [Fact p.Prime] {E : LocalLiftingRing.Cf p}

noncomputable def gens (R : CompleteNoetherianLocalAlgebra E) (z : R.R →ₐ[OE E] OE E) : Finset R.R :=
  Classical.choose (RingHom.ker z).fg_of_isNoetherianRing
theorem span_gens_eq_ker (R : CompleteNoetherianLocalAlgebra E) (z : R.R →ₐ[OE E] OE E) :
    Ideal.span (gens R z : Set R.R) = RingHom.ker z :=
  Classical.choose_spec (RingHom.ker z).fg_of_isNoetherianRing
abbrev GeneratorVariables (R : CompleteNoetherianLocalAlgebra E) (z : R.R →ₐ[OE E] OE E) : Type := ↥(gens R z)

theorem ker_max (R : CompleteNoetherianLocalAlgebra E) (z : R.R →ₐ[OE E] OE E) : RingHom.ker z ≤ maximalIdeal R.R :=
  fun r hr => by
    by_contra h
    have := (IsLocalRing.notMem_maximalIdeal.1 h).map z
    rw [RingHom.mem_ker.1 hr] at this
    exact not_isUnit_zero this

theorem apply_generator_eq_zero (R : CompleteNoetherianLocalAlgebra E) (z : R.R →ₐ[OE E] OE E) (j : GeneratorVariables R z) : z j.1 = 0 :=
  RingHom.mem_ker.1 (span_gens_eq_ker R z ▸ Ideal.subset_span j.2)

theorem exists_algHom_X_eq_var (R : CompleteNoetherianLocalAlgebra E) (z : R.R →ₐ[OE E] OE E) :
    ∃ f : IntegralPowerSeries₃ E (GeneratorVariables R z) →ₐ[OE E] R.R, ∀ j, f (X j) = j.1 :=
  PolarisedDeformation.ca1.ps_ex R (fun j => j.1) fun j => ker_max R z (RingHom.mem_ker.2 (apply_generator_eq_zero R z j))
noncomputable def powerSeriesPresentation₂ (R : CompleteNoetherianLocalAlgebra E) (z : R.R →ₐ[OE E] OE E) : IntegralPowerSeries₃ E (GeneratorVariables R z) →ₐ[OE E] R.R :=
  Classical.choose (exists_algHom_X_eq_var R z)
theorem presR_X (R : CompleteNoetherianLocalAlgebra E) (z : R.R →ₐ[OE E] OE E) (j : GeneratorVariables R z) : powerSeriesPresentation₂ R z (X j) = j.1 :=
  Classical.choose_spec (exists_algHom_X_eq_var R z) j

theorem map_XI_presR_eq_ker (R : CompleteNoetherianLocalAlgebra E) (z : R.R →ₐ[OE E] OE E) :
    (Ultrapatching.VariablesIdeal₅ (GeneratorVariables R z) (OE E)).map (powerSeriesPresentation₂ R z) = RingHom.ker z := by
  rw [Ideal.map_span, ← span_gens_eq_ker]
  congr 1
  ext r
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [presR_X]; exact j.2
  · intro hr
    exact ⟨X ⟨r, hr⟩, ⟨_, rfl⟩, presR_X R z ⟨r, hr⟩⟩

theorem presR_surjective (fd : FiniteDimensional ℚ_[p] E) (R : CompleteNoetherianLocalAlgebra E) (z : R.R →ₐ[OE E] OE E) :
    Function.Surjective (powerSeriesPresentation₂ R z) := by
  refine PolarisedDeformation.ca1.surj_hom (A := mvPowerSeriesCompleteLocal fd (GeneratorVariables R z)) (B := R) (powerSeriesPresentation₂ R z) fun r hr => ?_
  have h1 : r - algebraMap _ R.R (z r) ∈ RingHom.ker z := by
    rw [RingHom.mem_ker, map_sub, z.commutes]; exact sub_self _
  rw [← map_XI_presR_eq_ker] at h1
  have h2 : z r ∈ maximalIdeal (OE E) := map_max (A := integersCompleteLocal E fd) z hr
  have h3 : algebraMap (OE E) (IntegralPowerSeries₃ E (GeneratorVariables R z)) (z r) ∈ maximalIdeal (mvPowerSeriesCompleteLocal fd (GeneratorVariables R z)).R :=
    (mvPowerSeriesCompleteLocal fd (GeneratorVariables R z)).lam _ (mem_lam.1 h2)
  have := add_mem (Ideal.map_mono (f := powerSeriesPresentation₂ R z) variableIdeal_le_maximalIdeal_powerSeries h1) (Ideal.mem_map_of_mem (powerSeriesPresentation₂ R z) h3)
  rwa [AlgHom.commutes, sub_add_cancel] at this

theorem comap_ker_presentation_le_variableIdeal (R : CompleteNoetherianLocalAlgebra E) (z : R.R →ₐ[OE E] OE E) :
    (RingHom.ker z).comap (powerSeriesPresentation₂ R z) ≤ Ultrapatching.VariablesIdeal₅ (GeneratorVariables R z) (OE E) := fun t ht => by
  have h1 : t - C (constantCoeff t) ∈ Ultrapatching.VariablesIdeal₅ (GeneratorVariables R z) (OE E) := by
    rw [← Ultrapatching.ker_constantCoeff, RingHom.mem_ker, map_sub, constantCoeff_C, sub_self]
  have h2 := Ideal.mem_map_of_mem (powerSeriesPresentation₂ R z) h1
  rw [map_XI_presR_eq_ker, RingHom.mem_ker, map_sub, ← alg_C, AlgHom.commutes, map_sub, AlgHom.commutes] at h2
  rw [Ideal.mem_comap, RingHom.mem_ker] at ht
  rw [ht, zero_sub, neg_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at h2
  have : C (constantCoeff t) = (0 : IntegralPowerSeries₃ E (GeneratorVariables R z)) := by rw [h2]; simp
  simpa [this] using h1

theorem ps_map (fd : FiniteDimensional ℚ_[p] E) {σ τ : Type} [Finite σ] [Finite τ] (b : σ → IntegralPowerSeries₃ E τ)
    (hb : ∀ j, b j ∈ maximalIdeal (IntegralPowerSeries₃ E τ)) : ∃ f : IntegralPowerSeries₃ E σ →ₐ[OE E] IntegralPowerSeries₃ E τ, ∀ j, f (X j) = b j :=
  PolarisedDeformation.ca1.ps_ex (mvPowerSeriesCompleteLocal fd τ) b hb

section
variable {ι : Type} [Fintype ι] (R : ι → CompleteNoetherianLocalAlgebra E) (z : ∀ i, (R i).R →ₐ[OE E] OE E)
abbrev SigmaGeneratorVariables : Type := Σ i, GeneratorVariables (R i) (z i)

theorem prime_pow_mul_X_mem_maximalIdeal (c : ℕ) (i : ι) (j : GeneratorVariables (R i) (z i)) :
    (p : IntegralPowerSeries₃ E (SigmaGeneratorVariables R z)) ^ c * X ⟨i, j⟩ ∈ maximalIdeal (IntegralPowerSeries₃ E (SigmaGeneratorVariables R z)) :=
  Ideal.mul_mem_left _ _ (X_max _)

theorem emb_ex (fd : FiniteDimensional ℚ_[p] E) (c : ℕ) (i : ι) :
    ∃ f : IntegralPowerSeries₃ E (GeneratorVariables (R i) (z i)) →ₐ[OE E] IntegralPowerSeries₃ E (SigmaGeneratorVariables R z),
      ∀ j, f (X j) = (p : IntegralPowerSeries₃ E (SigmaGeneratorVariables R z)) ^ c * X ⟨i, j⟩ :=
  ps_map fd (fun j => (p : IntegralPowerSeries₃ E (SigmaGeneratorVariables R z)) ^ c * X ⟨i, j⟩) fun j => prime_pow_mul_X_mem_maximalIdeal R z c i j
noncomputable def dilationEmbedding (fd : FiniteDimensional ℚ_[p] E) (c : ℕ) (i : ι) :
    IntegralPowerSeries₃ E (GeneratorVariables (R i) (z i)) →ₐ[OE E] IntegralPowerSeries₃ E (SigmaGeneratorVariables R z) := Classical.choose (emb_ex R z fd c i)
theorem emb_X (fd : FiniteDimensional ℚ_[p] E) (c : ℕ) (i : ι) (j : GeneratorVariables (R i) (z i)) :
    dilationEmbedding R z fd c i (X j) = (p : IntegralPowerSeries₃ E (SigmaGeneratorVariables R z)) ^ c * X ⟨i, j⟩ :=
  Classical.choose_spec (emb_ex R z fd c i) j

theorem map_dilationEmbedding_le_maximalIdeal (fd : FiniteDimensional ℚ_[p] E) (c : ℕ) (i : ι) :
    (Ultrapatching.VariablesIdeal₅ (GeneratorVariables (R i) (z i)) (OE E)).map (dilationEmbedding R z fd c i) ≤ maximalIdeal (IntegralPowerSeries₃ E (SigmaGeneratorVariables R z)) := by
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  rw [emb_X]
  exact Ideal.mul_mem_left _ _ (X_max _)

variable (I : ∀ i, Ideal (R i).R)
noncomputable def JIdeal (fd : FiniteDimensional ℚ_[p] E) (c : ℕ) : Ideal (IntegralPowerSeries₃ E (SigmaGeneratorVariables R z)) :=
  ⨆ i, ((I i).comap (powerSeriesPresentation₂ (R i) (z i))).map (dilationEmbedding R z fd c i)

theorem JIdeal_le_maximalIdeal (fd : FiniteDimensional ℚ_[p] E) (c : ℕ) (hI : ∀ i, I i ≤ RingHom.ker (z i)) :
    JIdeal R z I fd c ≤ maximalIdeal (mvPowerSeriesCompleteLocal fd (SigmaGeneratorVariables R z)).R :=
  iSup_le fun i => (Ideal.map_mono ((Ideal.comap_mono (hI i)).trans (comap_ker_presentation_le_variableIdeal _ _))).trans
    (map_dilationEmbedding_le_maximalIdeal R z fd c i)

noncomputable def DilationRing (fd : FiniteDimensional ℚ_[p] E) (c : ℕ) (hI : ∀ i, I i ≤ RingHom.ker (z i)) :
    CompleteNoetherianLocalAlgebra E := quotientCompleteLocal (mvPowerSeriesCompleteLocal fd (SigmaGeneratorVariables R z)) (JIdeal R z I fd c) (JIdeal_le_maximalIdeal R z I fd c hI)

noncomputable def quo (fd : FiniteDimensional ℚ_[p] E) (c : ℕ) (hI : ∀ i, I i ≤ RingHom.ker (z i)) :
    IntegralPowerSeries₃ E (SigmaGeneratorVariables R z) →ₐ[OE E] (DilationRing R z I fd c hI).R := Ideal.Quotient.mkₐ (OE E) (JIdeal R z I fd c)

theorem dilation_quotient_surjective (fd : FiniteDimensional ℚ_[p] E) (c : ℕ) (hI : ∀ i, I i ≤ RingHom.ker (z i)) :
    Function.Surjective (quo R z I fd c hI) := Ideal.Quotient.mk_surjective

theorem ker_dilation_quotient_eq_JIdeal (fd : FiniteDimensional ℚ_[p] E) (c : ℕ) (hI : ∀ i, I i ≤ RingHom.ker (z i)) :
    RingHom.ker (quo R z I fd c hI) = JIdeal R z I fd c := Ideal.mk_ker

theorem kill (fd : FiniteDimensional ℚ_[p] E) (c : ℕ) (hI : ∀ i, I i ≤ RingHom.ker (z i)) (i : ι)
    (t : IntegralPowerSeries₃ E (GeneratorVariables (R i) (z i))) (ht : powerSeriesPresentation₂ (R i) (z i) t ∈ I i) : quo R z I fd c hI (dilationEmbedding R z fd c i t) = 0 := by
  rw [← RingHom.mem_ker, ker_dilation_quotient_eq_JIdeal]
  exact Ideal.mem_iSup_of_mem i (Ideal.mem_map_of_mem _ ht)

noncomputable def toDilationRing (fd : FiniteDimensional ℚ_[p] E) (c : ℕ) (hI : ∀ i, I i ≤ RingHom.ker (z i)) (i : ι) :
    (R i).R →ₐ[OE E] (DilationRing R z I fd c hI).R :=
  (Ideal.Quotient.liftₐ (RingHom.ker (powerSeriesPresentation₂ (R i) (z i))) ((quo R z I fd c hI).comp (dilationEmbedding R z fd c i))
    fun t ht => kill R z I fd c hI i t (by rw [RingHom.mem_ker.1 ht]; exact zero_mem _)).comp
    (Ideal.quotientKerAlgEquivOfSurjective (presR_surjective fd (R i) (z i))).symm.toAlgHom

theorem psiD_presR_eq_quo_embT (fd : FiniteDimensional ℚ_[p] E) (c : ℕ) (hI : ∀ i, I i ≤ RingHom.ker (z i)) (i : ι)
    (t : IntegralPowerSeries₃ E (GeneratorVariables (R i) (z i))) :
    toDilationRing R z I fd c hI i (powerSeriesPresentation₂ (R i) (z i) t) = quo R z I fd c hI (dilationEmbedding R z fd c i t) := by
  have : (Ideal.quotientKerAlgEquivOfSurjective (presR_surjective fd (R i) (z i))).symm (powerSeriesPresentation₂ (R i) (z i) t) =
      Ideal.Quotient.mk _ t := by
    rw [AlgEquiv.symm_apply_eq]; rfl
  simp only [toDilationRing, AlgHom.comp_apply]
  erw [this]
  rfl

end
end SemistableCompatibility.PowerSeriesIdealGenerators
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing LocalLiftingRing LocalLiftingRing.A MvPowerSeries SemistableCompatibility.PowerSeriesPointExtension SemistableCompatibility.PowerSeriesIdealGenerators

namespace SemistableCompatibility.PresentationIntegralPoints
variable {p : ℕ} [Fact p.Prime] {E : LocalLiftingRing.Cf p} {ι : Type} [Fintype ι] (R : ι → CompleteNoetherianLocalAlgebra E)
  (z : ∀ i, (R i).R →ₐ[OE E] OE E) (I : ∀ i, Ideal (R i).R) (fd : FiniteDimensional ℚ_[p] E) (c : ℕ)
  (hI : ∀ i, I i ≤ RingHom.ker (z i))

theorem psi_I (i : ι) (r : (R i).R) (hr : r ∈ I i) : toDilationRing R z I fd c hI i r = 0 := by
  obtain ⟨t, rfl⟩ := presR_surjective fd (R i) (z i) r
  rw [psiD_presR_eq_quo_embT]
  exact kill R z I fd c hI i t hr

theorem psi_gen (i : ι) (j : GeneratorVariables (R i) (z i)) :
    toDilationRing R z I fd c hI i j.1 = (p : (DilationRing R z I fd c hI).R) ^ c * quo R z I fd c hI (X ⟨i, j⟩) := by
  rw [← presR_X (R i) (z i) j, psiD_presR_eq_quo_embT, emb_X, map_mul, map_pow, map_natCast]

theorem psi_ker (i : ι) (r : (R i).R) (hr : z i r = 0) :
    toDilationRing R z I fd c hI i r ∈ Ideal.span {(p : (DilationRing R z I fd c hI).R) ^ c} := by
  have : RingHom.ker (z i) ≤ (Ideal.span {(p : (DilationRing R z I fd c hI).R) ^ c}).comap (toDilationRing R z I fd c hI i) := by
    rw [← span_gens_eq_ker, Ideal.span_le]
    intro g hg
    rw [SetLike.mem_coe, Ideal.mem_comap]
    have := psi_gen R z I fd c hI i ⟨g, hg⟩
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  exact this (RingHom.mem_ker.2 hr)

theorem pt_q (w : (DilationRing R z I fd c hI).R →ₐ[OE E] Ql p) (i : ι) (j : GeneratorVariables (R i) (z i)) :
    (p : Ql p) ^ c * w (quo R z I fd c hI (X ⟨i, j⟩)) = w (toDilationRing R z I fd c hI i j.1) := by
  rw [psi_gen, map_mul, map_pow, map_natCast]

theorem pt_ext' {w w' : (DilationRing R z I fd c hI).R →ₐ[OE E] Ql p}
    (h : ∀ i, w.comp (toDilationRing R z I fd c hI i) = w'.comp (toDilationRing R z I fd c hI i)) : w = w' := by
  have h1 : w.comp (quo R z I fd c hI) = w'.comp (quo R z I fd c hI) := pt_ext fd fun ⟨i, j⟩ => by
    have e := pt_q R z I fd c hI w i j
    have e' := pt_q R z I fd c hI w' i j
    have e2 := AlgHom.congr_fun (h i) j.1
    exact mul_left_cancel₀ (pow_ne_zero _ l_ne) (e.trans (e2.trans e'.symm))
  exact AlgHom.ext fun d => by
    obtain ⟨t, rfl⟩ := dilation_quotient_surjective R z I fd c hI d
    exact AlgHom.congr_fun h1 t

theorem pt_mk (V : IntegralPowerSeries₃ E (SigmaGeneratorVariables R z) →ₐ[OE E] Ql p)
    (hV : ∀ i, ∀ t, powerSeriesPresentation₂ (R i) (z i) t ∈ I i → V (dilationEmbedding R z fd c i t) = 0) :
    ∃ w : (DilationRing R z I fd c hI).R →ₐ[OE E] Ql p, w.comp (quo R z I fd c hI) = V := by
  have hJ : ∀ a ∈ JIdeal R z I fd c, V a = 0 := fun a ha => by
    have : JIdeal R z I fd c ≤ RingHom.ker V := iSup_le fun i => Ideal.map_le_iff_le_comap.2
      fun t ht => RingHom.mem_ker.2 (hV i t ht)
    exact this ha
  exact ⟨Ideal.Quotient.liftₐ (JIdeal R z I fd c) V hJ, AlgHom.ext fun t => rfl⟩

theorem pts (y : ∀ i, (R i).R →ₐ[OE E] Ql p) (hy : ∀ i, I i ≤ RingHom.ker (y i))
    (hb : ∀ i r, z i r = 0 → ‖y i r‖ ≤ ‖(p : Ql p)‖ ^ (c + 1)) :
    ∃! w : (DilationRing R z I fd c hI).R →ₐ[OE E] Ql p, ∀ i, w.comp (toDilationRing R z I fd c hI i) = y i := by
  let v : SigmaGeneratorVariables R z → Ql p := fun k => y k.1 k.2.1 / (p : Ql p) ^ c
  have hp0 : (p : Ql p) ^ c ≠ 0 := pow_ne_zero _ l_ne
  have hn : ∀ k, ‖v k‖ < 1 := fun ⟨i, j⟩ => by
    have h1 := hb i j.1 (apply_generator_eq_zero (R i) (z i) j)
    have h2 : 0 < ‖(p : Ql p)‖ ^ c := pow_pos (norm_pos_iff.2 l_ne) c
    change ‖y i j.1 / (p : Ql p) ^ c‖ < 1
    rw [norm_div, norm_pow, div_lt_one h2]
    calc ‖y i j.1‖ ≤ ‖(p : Ql p)‖ ^ (c + 1) := h1
      _ = ‖(p : Ql p)‖ ^ c * ‖(p : Ql p)‖ := pow_succ _ _
      _ < ‖(p : Ql p)‖ ^ c * 1 := mul_lt_mul_of_pos_left norm_l h2
      _ = _ := mul_one _
  let E' : LocalLiftingRing.Cf p := E ⊔ IntermediateField.adjoin ℚ_[p] (Set.range v)
  have fd' : FiniteDimensional ℚ_[p] E' := by
    have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (Set.range v)) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    exact IntermediateField.finiteDimensional_sup _ _
  obtain ⟨V, hV1, -⟩ := pt_ex (E' := E') le_sup_left fd' v
    (fun k => (le_sup_right (a := E) (b := IntermediateField.adjoin ℚ_[p] (Set.range v)))
      (IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩)) hn
  have hV : ∀ i, V.comp (dilationEmbedding R z fd c i) = (y i).comp (powerSeriesPresentation₂ (R i) (z i)) := fun i =>
    pt_ext fd fun j => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, emb_X, presR_X, map_mul, map_pow, map_natCast, hV1]
      exact mul_div_cancel₀ _ hp0
  obtain ⟨w, hw⟩ := pt_mk R z I fd c hI V fun i t ht => by
    rw [← AlgHom.comp_apply, hV i, AlgHom.comp_apply]
    exact hy i ht
  have hwy : ∀ i, w.comp (toDilationRing R z I fd c hI i) = y i := fun i => AlgHom.ext fun r => by
    obtain ⟨t, rfl⟩ := presR_surjective fd (R i) (z i) r
    rw [AlgHom.comp_apply, psiD_presR_eq_quo_embT, ← AlgHom.comp_apply w, hw, ← AlgHom.comp_apply, hV i,
      AlgHom.comp_apply]
  exact ⟨w, hwy, fun w' hw' => pt_ext' R z I fd c hI fun i => (hw' i).trans (hwy i).symm⟩

theorem pts_int (y : ∀ i, (R i).R →ₐ[OE E] OE E) (w : (DilationRing R z I fd c hI).R →ₐ[OE E] Ql p)
    (hw : ∀ i, w.comp (toDilationRing R z I fd c hI i) = (Algebra.ofId (OE E) (Ql p)).comp (y i)) :
    ∃ w' : (DilationRing R z I fd c hI).R →ₐ[OE E] OE E, w = (Algebra.ofId (OE E) (Ql p)).comp w' := by
  let v : SigmaGeneratorVariables R z → Ql p := fun k => w (quo R z I fd c hI (X k))
  have hp0 : (p : Ql p) ^ c ≠ 0 := pow_ne_zero _ l_ne
  have hvE : ∀ k, v k ∈ E := fun ⟨i, j⟩ => by
    have e := pt_q R z I fd c hI w i j
    have e2 : w (toDilationRing R z I fd c hI i j.1) = ((y i j.1 : OE E) : Ql p) := AlgHom.congr_fun (hw i) j.1
    rw [e2] at e
    have : v ⟨i, j⟩ = ((y i j.1 : OE E) : Ql p) / (p : Ql p) ^ c := by
      rw [eq_div_iff hp0, mul_comm]; exact e
    rw [this]
    exact div_mem (y i j.1).2.1 (pow_mem (natCast_mem E p) c)
  have hn : ∀ k, ‖v k‖ < 1 := fun k =>
    pt_lt w (map_max (R := mvPowerSeriesCompleteLocal fd (SigmaGeneratorVariables R z)) (A := DilationRing R z I fd c hI) (quo R z I fd c hI) (X_max k))
  obtain ⟨V, hV1, hV2⟩ := pt_ex (E' := E) le_rfl fd v hvE hn
  have hV : V = w.comp (quo R z I fd c hI) := pt_ext fd fun k => hV1 k
  have hmem : ∀ d, w d ∈ OE E := fun d => by
    obtain ⟨t, rfl⟩ := dilation_quotient_surjective R z I fd c hI d
    have := hV2 t
    rwa [hV] at this
  refine ⟨{ toFun := fun d => ⟨w d, hmem d⟩
            map_one' := Subtype.ext (map_one w)
            map_mul' := fun a b => Subtype.ext (map_mul w a b)
            map_zero' := Subtype.ext (map_zero w)
            map_add' := fun a b => Subtype.ext (map_add w a b)
            commutes' := fun o => Subtype.ext (w.commutes o) }, AlgHom.ext fun d => rfl⟩

end SemistableCompatibility.PresentationIntegralPoints
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing LocalLiftingRing LocalLiftingRing.A MvPowerSeries SemistableCompatibility.PowerSeriesPointExtension SemistableCompatibility.PowerSeriesIdealGenerators SemistableCompatibility.PresentationIntegralPoints

namespace SemistableCompatibility.UltrametricFunctionBounds
variable {p : ℕ} [Fact p.Prime] {E : LocalLiftingRing.Cf p} {ι : Type} [Fintype ι] (R : ι → CompleteNoetherianLocalAlgebra E)
  (z : ∀ i, (R i).R →ₐ[OE E] OE E) (I : ∀ i, Ideal (R i).R) (fd : FiniteDimensional ℚ_[p] E) (c : ℕ)
  (hI : ∀ i, I i ≤ RingHom.ker (z i))

theorem ultra {a b : Ql p} {d : ℝ} (ha : ‖a‖ ≤ d) (hb : ‖b‖ ≤ d) : ‖a + b‖ ≤ d :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem bd_X (w : (DilationRing R z I fd c hI).R →ₐ[OE E] Ql p)
    (hb : ∀ i r, z i r = 0 → ‖w (toDilationRing R z I fd c hI i r)‖ ≤ ‖(p : Ql p)‖ ^ (c + 1)) (k : SigmaGeneratorVariables R z) :
    ‖w (quo R z I fd c hI (X k))‖ ≤ ‖(p : Ql p)‖ := by
  obtain ⟨i, j⟩ := k
  have e := pt_q R z I fd c hI w i j
  have h1 := hb i j.1 (apply_generator_eq_zero (R i) (z i) j)
  rw [← e, norm_mul, norm_pow, pow_succ] at h1
  exact le_of_mul_le_mul_left h1 (pow_pos (norm_pos_iff.2 l_ne) c)

theorem bd_pow (w : (DilationRing R z I fd c hI).R →ₐ[OE E] Ql p)
    (hb : ∀ i r, z i r = 0 → ‖w (toDilationRing R z I fd c hI i r)‖ ≤ ‖(p : Ql p)‖ ^ (c + 1)) (N : ℕ) :
    ∀ g ∈ Ultrapatching.VariablesIdeal₅ (SigmaGeneratorVariables R z) (OE E) ^ N, ‖w (quo R z I fd c hI g)‖ ≤ ‖(p : Ql p)‖ ^ N := by
  have h1 : ∀ g ∈ Ultrapatching.VariablesIdeal₅ (SigmaGeneratorVariables R z) (OE E), ‖w (quo R z I fd c hI g)‖ ≤ ‖(p : Ql p)‖ := fun g hg => by
    induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      exact bd_X R z I fd c hI w hb k
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add]; exact ultra ha hb
    | smul a b _ hb =>
      rw [smul_eq_mul, map_mul, map_mul, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pt_le (DilationRing R z I fd c hI) w _)).trans hb
  induction N with
  | zero => exact fun g _ => by simpa using pt_le (DilationRing R z I fd c hI) w _
  | succ N ih =>
    intro g hg
    rw [pow_succ] at hg ⊢
    refine Submodule.mul_induction_on hg (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [map_mul, map_mul, norm_mul]
      exact mul_le_mul (ih a ha) (h1 b hb) (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
    · rw [map_add, map_add]; exact ultra ha hb

theorem funs (Y : Type) (𝒜 : Subalgebra (Ql p) (Y → ℂ_[p]))
    (w : Y → (DilationRing R z I fd c hI).R →ₐ[OE E] Ql p) (hC : LocalLiftingRing.Closed 𝒜)
    (hb : ∀ x i r, z i r = 0 → ‖w x (toDilationRing R z I fd c hI i r)‖ ≤ ‖(p : Ql p)‖ ^ (c + 1))
    (hA : ∀ i r, (fun x => ((w x (toDilationRing R z I fd c hI i r) : Ql p) : ℂ_[p])) ∈ 𝒜)
    (d : (DilationRing R z I fd c hI).R) : (fun x => ((w x d : Ql p) : ℂ_[p])) ∈ 𝒜 := by
  let cf := algebraMap (Ql p) ℂ_[p]
  have hp0 : (p : Ql p) ^ c ≠ 0 := pow_ne_zero _ l_ne
  have hv : ∀ k, (fun x => cf (w x (quo R z I fd c hI (X k)))) ∈ 𝒜 := fun ⟨i, j⟩ => by
    have : (fun x => cf (w x (quo R z I fd c hI (X ⟨i, j⟩)))) =
        algebraMap (Ql p) (Y → ℂ_[p]) ((p : Ql p) ^ c)⁻¹ *
          fun x => ((w x (toDilationRing R z I fd c hI i j.1) : Ql p) : ℂ_[p]) := by
      funext x
      rw [Pi.mul_apply, Pi.algebraMap_apply, PadicComplex.coe_eq, ← map_mul, ← pt_q,
        inv_mul_cancel_left₀ hp0]
    rw [this]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) (hA i j.1)
  have hq : ∀ q : MvPolynomial (SigmaGeneratorVariables R z) (OE E),
      (fun x => cf (w x (quo R z I fd c hI (q : IntegralPowerSeries₃ E (SigmaGeneratorVariables R z))))) ∈ 𝒜 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
      have : (fun x => cf (w x (quo R z I fd c hI ((MvPolynomial.C a : MvPolynomial (SigmaGeneratorVariables R z) (OE E)) :
          IntegralPowerSeries₃ E (SigmaGeneratorVariables R z))))) = algebraMap (Ql p) (Y → ℂ_[p]) (algebraMap (OE E) (Ql p) a) := by
        funext x
        rw [Pi.algebraMap_apply, MvPolynomial.coe_C, ← alg_C, AlgHom.commutes, AlgHom.commutes]
      rw [this]
      exact Subalgebra.algebraMap_mem _ _
    | add q r hq hr =>
      have : (fun x => cf (w x (quo R z I fd c hI ((q + r : MvPolynomial (SigmaGeneratorVariables R z) (OE E)) :
          IntegralPowerSeries₃ E (SigmaGeneratorVariables R z))))) = (fun x => cf (w x (quo R z I fd c hI (q : IntegralPowerSeries₃ E (SigmaGeneratorVariables R z))))) +
          fun x => cf (w x (quo R z I fd c hI (r : IntegralPowerSeries₃ E (SigmaGeneratorVariables R z)))) := by
        funext x
        rw [Pi.add_apply, MvPolynomial.coe_add, map_add, map_add, map_add]
      rw [this]
      exact add_mem hq hr
    | mul_X q k hq =>
      have : (fun x => cf (w x (quo R z I fd c hI ((q * MvPolynomial.X k : MvPolynomial (SigmaGeneratorVariables R z) (OE E)) :
          IntegralPowerSeries₃ E (SigmaGeneratorVariables R z))))) = (fun x => cf (w x (quo R z I fd c hI (q : IntegralPowerSeries₃ E (SigmaGeneratorVariables R z))))) *
          fun x => cf (w x (quo R z I fd c hI (X k))) := by
        funext x
        rw [Pi.mul_apply, MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, map_mul, map_mul]
      rw [this]
      exact mul_mem hq (hv k)
  obtain ⟨t, rfl⟩ := dilation_quotient_surjective R z I fd c hI d
  refine hC _ fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (norm_l (l := p))
  refine ⟨_, hq (truncTotal N t), fun x => ?_⟩
  change ‖cf (w x (quo R z I fd c hI t)) - cf (w x (quo R z I fd c hI (truncTotal N t : IntegralPowerSeries₃ E (SigmaGeneratorVariables R z))))‖ ≤ ε
  rw [← map_sub, ← map_sub, ← map_sub, ← PadicComplex.coe_eq (p := p), PadicComplex.norm_extends (p := p)]
  exact (bd_pow R z I fd c hI (w x) (hb x) N _ (Ultrapatching.sub_trunc_mem N t)).trans hN.le

end SemistableCompatibility.UltrametricFunctionBounds
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing LocalLiftingRing LocalLiftingRing.A MvPowerSeries SemistableCompatibility.PowerSeriesPointExtension SemistableCompatibility.PowerSeriesIdealGenerators SemistableCompatibility.PresentationIntegralPoints

namespace SemistableCompatibility.PresentationSmoothness
variable {p : ℕ} [Fact p.Prime] {E : LocalLiftingRing.Cf p} {ι : Type} [Fintype ι] (R : ι → CompleteNoetherianLocalAlgebra E)
  (z : ∀ i, (R i).R →ₐ[OE E] OE E) (I : ∀ i, Ideal (R i).R) (fd : FiniteDimensional ℚ_[p] E) (c : ℕ)
  (hI : ∀ i, I i ≤ RingHom.ker (z i))

theorem prime_pow_cast_ne_zero : ((p : E) ^ c) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem prime_pow_mul_algebraMap_inv (T : Type) [CommRing T] [Algebra E T] :
    (p : T) ^ c * algebraMap E T ((p : E) ^ c)⁻¹ = 1 := by
  rw [← map_natCast (algebraMap E T) p, ← map_pow, ← map_mul, mul_inv_cancel₀ (prime_pow_cast_ne_zero c), map_one]

theorem smooth (w : (DilationRing R z I fd c hI).R →ₐ[OE E] OE E)
    (hs : ∀ i, FormallySmoothAtQuotient (R i).R (I i) (w.comp (toDilationRing R z I fd c hI i))) :
    FormallySmoothAtQuotient (DilationRing R z I fd c hI).R ⊥ w := by
  intro B Cr _ _ _ _ hB hC φ hφ f _ hf hres
  have key : ∀ i, ∃ f' : (R i).R →+* B, I i ≤ RingHom.ker f' ∧
      (∀ o : OE E, f' (algebraMap _ _ o) = algebraMap E B ⟨o, o.2.1⟩) ∧
      (φ : B →+* Cr).comp f' = f.comp (toDilationRing R z I fd c hI i).toRingHom := fun i =>
    hs i B Cr hB hC φ hφ (f.comp (toDilationRing R z I fd c hI i).toRingHom)
      (fun r hr => by
        rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          psi_I R z I fd c hI i r hr, map_zero])
      (fun o => by
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
        exact hf o)
      fun π a => hres π (toDilationRing R z I fd c hI i a)
  choose f' k1 k2 k3 using key
  have := hB.2.1
  have := hC.2.1
  obtain ⟨πC⟩ := hC.2.2
  let πB : B →ₐ[E] E := πC.comp φ
  let pc : E := (p : E) ^ c
  let b : SigmaGeneratorVariables R z → B := fun k => f' k.1 k.2.1 * algebraMap E B pc⁻¹
  let e : SigmaGeneratorVariables R z → OE E := fun k => w (quo R z I fd c hI (X k))
  have he : ∀ k, e k ∈ maximalIdeal (OE E) := fun k =>
    map_max (R := DilationRing R z I fd c hI) (A := integersCompleteLocal E fd) w
      (map_max (R := mvPowerSeriesCompleteLocal fd (SigmaGeneratorVariables R z)) (A := DilationRing R z I fd c hI) (quo R z I fd c hI) (X_max k))
  have hres' : ∀ d, πC (f d) = oe E (w d) := fun d => Subtype.ext (hres πC d)
  have hfψ : ∀ i j, f (toDilationRing R z I fd c hI i j.1) * algebraMap E Cr pc⁻¹ =
      f (quo R z I fd c hI (X ⟨i, j⟩)) := fun i j => by
    rw [psi_gen, map_mul, map_pow, map_natCast, mul_comm, ← mul_assoc, mul_comm _ ((p : Cr) ^ c),
      prime_pow_mul_algebraMap_inv c Cr, one_mul]
  have hb : ∀ k, b k - algebraMap E B (oe E (e k)) ∈ maximalIdeal B := fun ⟨i, j⟩ => by
    rw [← ker_eq_maximalIdeal_of_artinian hB πB, RingHom.mem_ker, map_sub, AlgHom.commutes, sub_eq_zero]
    have h1 : φ (f' i j.1) = f (toDilationRing R z I fd c hI i j.1) := RingHom.congr_fun (k3 i) j.1
    change πC (φ (f' i j.1 * algebraMap E B pc⁻¹)) = _
    rw [map_mul, h1, φ.commutes, hfψ, hres']
    rfl
  obtain ⟨G, g1, g2⟩ := exists_powerSeries_lift_artinian fd hB b e he hb
  have hGθ : ∀ i t, G (dilationEmbedding R z fd c i t) = f' i (powerSeriesPresentation₂ (R i) (z i) t) := fun i => by
    have := ringHom_ext_powerSeries_artinian fd hB (h := G.comp (dilationEmbedding R z fd c i).toRingHom)
      (h' := (f' i).comp (powerSeriesPresentation₂ (R i) (z i)).toRingHom)
      (fun o => by
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← alg_C, AlgHom.commutes,
          alg_C, g1])
      (fun o => by
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← alg_C, AlgHom.commutes]
        exact k2 i o)
      fun j => by
        rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, emb_X, presR_X, map_mul, map_pow, map_natCast, g2]
        change (p : B) ^ c * (f' i j.1 * algebraMap E B pc⁻¹) = _
        rw [mul_left_comm, prime_pow_mul_algebraMap_inv c B, mul_one]
    exact fun t => RingHom.congr_fun this t
  have hJ : ∀ t ∈ JIdeal R z I fd c, G t = 0 := by
    have : JIdeal R z I fd c ≤ RingHom.ker G := iSup_le fun i => Ideal.map_le_iff_le_comap.2
      fun t ht => by
        rw [Ideal.mem_comap, RingHom.mem_ker, hGθ]
        exact k1 i ht
    exact fun t ht => this ht
  let F : (DilationRing R z I fd c hI).R →+* B := Ideal.Quotient.lift (JIdeal R z I fd c) G hJ
  have hF : ∀ t, F (quo R z I fd c hI t) = G t := fun t => Ideal.Quotient.lift_mk _ _ _
  have hq : ∀ o : OE E, quo R z I fd c hI (C o) = algebraMap (OE E) _ o := fun o => by
    rw [← alg_C, AlgHom.commutes]
  have hφ' : (φ : B →+* Cr).comp G = f.comp (quo R z I fd c hI).toRingHom := ringHom_ext_powerSeries_artinian fd hC
    (fun o => by rw [RingHom.comp_apply, g1]; exact φ.commutes _)
    (fun o => by
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hq]
      exact hf o)
    fun ⟨i, j⟩ => by
      rw [RingHom.comp_apply, g2]
      change φ (b ⟨i, j⟩) = f (quo R z I fd c hI (X ⟨i, j⟩))
      rw [← hfψ]
      change φ (f' i j.1 * algebraMap E B pc⁻¹) = _
      rw [map_mul, AlgHom.commutes]
      exact congrArg (· * algebraMap E Cr pc⁻¹) (RingHom.congr_fun (k3 i) j.1)
  refine ⟨F, fun _ h => by rw [Ideal.mem_bot.1 h]; exact zero_mem _, fun o => ?_, ?_⟩
  · rw [← hq, hF, g1]
    rfl
  · refine RingHom.ext fun d => ?_
    obtain ⟨t, rfl⟩ := dilation_quotient_surjective R z I fd c hI d
    rw [RingHom.comp_apply, hF]
    exact RingHom.congr_fun hφ' t

end SemistableCompatibility.PresentationSmoothness
end
section

open IsLocalRing

namespace SemistableCompatibility

theorem uMin : T.UniqueMinimalPrimeOfFormallySmooth := fun p _ E A I x _ hI hs => by
  have key := SemistableCompatibility.FormallySmoothUniqueMinimalPrime.dom_quot A I x hI hs
  let J : Ideal A.R :=
    { carrier := {a | ∃ c, x c ≠ 0 ∧ c * a ∈ I}
      zero_mem' := ⟨1, by simp, by simp⟩
      add_mem' := fun {a b} ⟨c, hc, ha⟩ ⟨d, hd, hb⟩ => ⟨c * d, by rw [map_mul]; exact mul_ne_zero hc hd,
        by
          have := I.add_mem (I.mul_mem_left d ha) (I.mul_mem_left c hb)
          convert this using 1; ring⟩
      smul_mem' := fun r a ⟨c, hc, ha⟩ => ⟨c, hc, by
        have := I.mul_mem_left r ha
        convert this using 1; simp only [smul_eq_mul]; ring⟩ }
  have hJ : ∀ a, a ∈ J ↔ ∃ c, x c ≠ 0 ∧ c * a ∈ I := fun a => Iff.rfl
  have hIJ : I ≤ J := fun a ha => (hJ a).2 ⟨1, by simp, by simpa using ha⟩
  have hP : J.IsPrime := ⟨fun h => by
      obtain ⟨c, hc, h1⟩ := (hJ 1).1 (h ▸ Submodule.mem_top)
      exact hc (hI (by simpa using h1)),
    fun {a b} hab => by
      obtain ⟨c, hc, h1⟩ := (hJ _).1 hab
      obtain ⟨d, hd, h2⟩ := key (c * a) b (by simpa [mul_assoc] using h1)
      rcases h2 with h2 | h2
      · exact .inl ((hJ a).2 ⟨d * c, by rw [map_mul]; exact mul_ne_zero hd hc, by
          simpa [mul_assoc] using h2⟩)
      · exact .inr ((hJ b).2 ⟨d, hd, h2⟩)⟩
  have low : ∀ q : Ideal A.R, q.IsPrime → I ≤ q → q ≤ RingHom.ker x → J ≤ q := fun q hq hIq hqx a ha => by
    obtain ⟨c, hc, h1⟩ := (hJ a).1 ha
    exact (hq.mem_or_mem (hIq h1)).resolve_left fun h => hc (hqx h)
  have hJx : J ≤ RingHom.ker x := fun a ha => by
    obtain ⟨c, hc, h1⟩ := (hJ a).1 ha
    have := hI h1
    rw [RingHom.mem_ker, map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hc
  have hmin : J ∈ I.minimalPrimes := ⟨⟨hP, hIJ⟩, fun q ⟨hq, hIq⟩ hqJ => low q hq hIq (hqJ.trans hJx)⟩
  refine ⟨J, hmin, hJx, fun q hq hqx => le_antisymm (hq.2 ⟨hP, hIJ⟩ (low q hq.1.1 hq.1.2 hqx)) (low q hq.1.1 hq.1.2 hqx)⟩

theorem dilation_property : T.JointDilation := fun p _ E ι _ R I z c fd hI =>
  ⟨PowerSeriesIdealGenerators.DilationRing R z I fd c hI, PowerSeriesIdealGenerators.toDilationRing R z I fd c hI, PresentationIntegralPoints.psi_I R z I fd c hI,
    PresentationIntegralPoints.psi_ker R z I fd c hI, PresentationIntegralPoints.pts R z I fd c hI, PresentationIntegralPoints.pts_int R z I fd c hI,
    UltrametricFunctionBounds.funs R z I fd c hI, PresentationSmoothness.smooth R z I fd c hI⟩

end SemistableCompatibility
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace SemistableCompatibility.UniformGenericity
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem mem_dec_inv (s g : G) (P : Ideal Zb) : g ∈ Dec (s⁻¹ • P) ↔ s * g * s⁻¹ ∈ Dec P := by
  simp only [Dec, MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    rw [mul_smul, mul_smul, h, smul_inv_smul]
  · intro h
    calc g • s⁻¹ • P = s⁻¹ • (s * g * s⁻¹) • P := by
          rw [smul_smul, smul_smul]; congr 1; group
      _ = s⁻¹ • P := by rw [h]

theorem mem_loc_conj {M : Fld} {s : G} (hs : ∀ g, g ∈ Gal M ↔ s⁻¹ * g * s ∈ Gal M) (P : Ideal Zb) (x : G) :
    s⁻¹ * x * s ∈ AutomorphyLiftingStatement.loc M (s⁻¹ • P) ↔ x ∈ AutomorphyLiftingStatement.loc M P := by
  show s⁻¹ * x * s ∈ Dec (s⁻¹ • P) ⊓ Gal M ↔ x ∈ Dec P ⊓ Gal M
  simp only [Subgroup.mem_inf, mem_dec_inv]
  rw [show s * (s⁻¹ * x * s) * s⁻¹ = x by group, ← hs]

theorem localSubgroup_comp_conj {M : Fld} {s : G} (hs : ∀ g, g ∈ Gal M ↔ s⁻¹ * g * s ∈ Gal M)
    (j : Qb →+* Ql l) (P : Ideal Zb) : PadicHodge.localGaloisComap (j.comp (s : Qb →+* Qb)) M (s⁻¹ • P) = PadicHodge.localGaloisComap j M P := by
  ext γ
  simp only [PadicHodge.localGaloisComap, Subgroup.mem_comap, PadicHodge.res_comp]
  exact mem_loc_conj hs P _

theorem galCl_fin {n : ℕ} (K : Fin n → Fld) (hK : ∀ i, FiniteDimensional ℚ (K i)) (L : Fld)
    (hL : FiniteDimensional ℚ L) : ∃ N : Fld, FiniteDimensional ℚ N ∧ Gal N ≤ Gal L ∧
      (∀ i, Gal N ≤ Gal (K i)) ∧ ∀ γ g, g ∈ Gal N → γ * g * γ⁻¹ ∈ Gal N := by
  have := hK
  have : FiniteDimensional ℚ (⨆ i, K i : Fld) := IntermediateField.finiteDimensional_iSup_of_finite
  obtain ⟨N, fN, hN, hn⟩ := FramedDeformation.GaloisClosureConjugation.galCl_holds L (⨆ i, K i) hL inferInstance
  exact ⟨N, fN, hN.trans inf_le_left, fun i => hN.trans (inf_le_right.trans (Gal_anti (le_iSup K i))), hn⟩

theorem gen_conj {L : Fld} {σ : Rep m (Ol l)} (hσ : IsRep (Gal L) σ) {t x : G} (ht : t ∈ Gal L)
    (hx : x ∈ Gal L) : gen σ (t⁻¹ * x * t) = (gen σ t)⁻¹ * gen σ x * gen σ t := by
  have h1 : σ 1 = 1 := by
    have := hσ.1 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    exact mul_left_cancel (a := σ 1) (by rw [mul_one]; exact this.symm)
  have h2 : σ t⁻¹ = (σ t)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← hσ.1 _ (inv_mem ht) _ ht, inv_mul_cancel, h1])
  simp only [gen]
  rw [hσ.1 _ (mul_mem (inv_mem ht) hx) _ ht, hσ.1 _ (inv_mem ht) _ hx, h2]
  simp [map_mul, map_inv]

def PureAll (ι : Ql l ≃+* ℂ) (σ : Rep m (Ol l)) : Prop :=
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ j, PadicHodge.Ind j P →
    ∃ (H : Subgroup (PadicHodge.Γ l)) (w : ℤ), IsOpen (H : Set (PadicHodge.Γ l)) ∧ IsWeilDelignePure ι w H (PadicHodge.localPullbackRep j σ)

theorem fld_one {ι : Ql l ≃+* ℂ} {σ : Rep m (Ol l)} (hpure : PureAll ι σ) {L : Fld}
    (hL : FiniteDimensional ℚ L) (J : Qb →+* Ql l) :
    ∃ K : Fld, FiniteDimensional ℚ K ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.Ind J P →
      ∃ (H : Subgroup (PadicHodge.Γ l)) (w : ℤ), IsWeilDelignePure ι w H (PadicHodge.localPullbackRep J σ) ∧
        ∀ k : Fld, AutomorphyLiftingStatement.loc k P ≤ Gal K → PadicHodge.localGaloisComap J k P ≤ H := by
  by_cases h : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P ∧ PadicHodge.Ind J P
  · obtain ⟨P₀, hP, hl, hj⟩ := h
    obtain ⟨H, w, hH, hw⟩ := hpure P₀ hP hl J hj
    obtain ⟨K, fK, hK⟩ := FramedDeformation.ChainAtPlaceAssembly.fld_of hj hL hH
    refine ⟨K, fK, fun P _ _ hj' => ?_⟩
    have e : P = P₀ := Ideal.ext fun x => (hj' x).trans (hj x).symm
    subst e
    exact ⟨H, w, hw, hK⟩
  · exact ⟨L, hL, fun P hP hl hj => absurd ⟨P, hP, hl, hj⟩ h⟩

theorem gen_unif (hPu : T.PurityLaws l) {ι : Ql l ≃+* ℂ} {L : Fld} (hL : FiniteDimensional ℚ L)
    {σ : Rep m (Ol l)} (hσ : IsRep (Gal L) σ) (hpure : PureAll ι σ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ (L' : Fld) (P : Ideal Zb), FiniteDimensional ℚ L' →
      P.IsMaximal → (l : Zb) ∈ P → AutomorphyLiftingStatement.loc L' P ≤ Gal N → GenAt L' P σ := by
  by_cases h0 : Nonempty (Qb →+* Ql l)
  swap
  · exact ⟨L, hL, fun L' P _ _ _ _ j _ => absurd ⟨j⟩ h0⟩
  obtain ⟨j₀⟩ := h0
  obtain ⟨n, δ, hδ⟩ := FramedDeformation.CosetFinitenessProof.cosFin_holds L hL
  have key := fun k : Fin n => fld_one hpure hL (j₀.comp (((δ k)⁻¹ : G) : Qb →+* Qb))
  choose K fK hK using key
  obtain ⟨N, fN, hNL, hNK, hn⟩ := galCl_fin K fK L hL
  have := fN
  refine ⟨N, fN, fun L' P fL' hP hl hle j hj => ?_⟩
  have := fL'
  obtain ⟨γ, rfl⟩ := PadicHodge.exists_comp j₀ j
  obtain ⟨k, h, hh, e⟩ := hδ γ⁻¹
  have htL : h⁻¹ ∈ Gal L := inv_mem hh
  have eγ : γ = (δ k)⁻¹ * h⁻¹ := by rw [← mul_inv_rev, ← e, inv_inv]
  have ej : j₀.comp (γ : Qb →+* Qb) =
      (j₀.comp (((δ k)⁻¹ : G) : Qb →+* Qb)).comp ((h⁻¹ : G) : Qb →+* Qb) := by
    rw [eγ]; rfl
  have hK := hK k
  generalize j₀.comp (((δ k)⁻¹ : G) : Qb →+* Qb) = J at ej hK
  rw [ej] at hj ⊢
  generalize h⁻¹ = t at htL hj ⊢
  have hjk : PadicHodge.Ind J (t • P) := by
    intro x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, hj]
    show ‖J (t (t⁻¹ (x : Qb)))‖ < 1 ↔ _
    rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  have hlk : (l : Zb) ∈ t • P := Ideal.mem_pointwise_smul_iff_inv_smul_mem.2 (by
    have e : t⁻¹ • (l : Zb) = l := map_natCast (MulSemiringAction.toRingHom G Zb t⁻¹) l
    rw [e]; exact hl)
  obtain ⟨H, w, hw, hHle⟩ := hK (t • P) (PadicHodge.Ind.max hjk) hlk hjk
  have hs : ∀ g, g ∈ Gal N ↔ t⁻¹ * g * t ∈ Gal N := fun g =>
    ⟨fun hg => by have := hn t⁻¹ g hg; rwa [inv_inv] at this,
     fun hg => by have := hn t _ hg; rwa [show t * (t⁻¹ * g * t) * t⁻¹ = g by group] at this⟩
  have eq := localSubgroup_comp_conj hs J (t • P)
  rw [inv_smul_smul] at eq
  have hH' : PadicHodge.localGaloisComap (J.comp (t : Qb →+* Qb)) N P ≤ H :=
    eq ▸ hHle N (inf_le_right.trans (hNK k))
  have hres := (hPu.res ι w m H (PadicHodge.localGaloisComap (J.comp (t : Qb →+* Qb)) N P) (PadicHodge.localPullbackRep J σ)
    (PadicHodge.localPullbackRep (J.comp (t : Qb →+* Qb)) σ) (gen σ t)⁻¹ 1 (LarsenPink.isOpen_localGaloisSubgroup hj N)
    (fun g hg => by simpa using hH' hg) (fun g hg => ?_)).1 hw
  · exact hPu.gen ι w m _ _ _ hres (FramedDeformation.ChainAtPlaceAssembly.loc_le hle) (LarsenPink.isOpen_localGaloisSubgroup hj L')
  · have hg' : g ∈ PadicHodge.localGaloisComap J N (t • P) := eq ▸ hg
    have hx : PadicHodge.res J g ∈ Gal L := hNL (Subgroup.mem_comap.1 hg').2
    simp only [inv_one, one_mul, mul_one, inv_inv, PadicHodge.localPullbackRep, PadicHodge.res_comp]
    exact gen_conj hσ htL hx

end SemistableCompatibility.UniformGenericity
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

noncomputable section
namespace SemistableCompatibility.SemistableRestriction
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem semistable_restrict_of_loc_le {L L' : Fld} {P : Ideal Zb} {σ : Rep m (Ol l)} (hL' : FiniteDimensional ℚ L')
    (hle : AutomorphyLiftingStatement.loc L' P ≤ AutomorphyLiftingStatement.loc L P) (hσ : IsRep (AutomorphyLiftingStatement.loc L' P) σ)
    (h : PadicHodge.sst m l L P σ) : PadicHodge.sst m l L' P σ := by
  refine ⟨⟨hL', h.1.2.1, h.1.2.2.1, hσ⟩, fun j hj => ?_⟩
  exact ((PadicHodge.local_admissibility_laws l).res m _ _ (PadicHodge.localPullbackRep j σ) (PadicHodge.localPullbackRep j σ) 1 1 (LarsenPink.isOpen_localGaloisSubgroup hj L')
    (fun g hg => by rw [inv_one, one_mul, mul_one]; exact Subgroup.comap_mono hle hg) (fun g _ => by simp)).2.1 (h.2 j hj)

theorem sRes {lo hi : ℤ} {L L' : Fld} {P : Ideal Zb} {σ : Rep m (Ol l)}
    (hL : Fd L) (hT : FieldTower₃ L L') (hL' : Fd L') (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
    (hσ : IsRep (Gal L) σ) (hB : IsSemistableWeightsInRange m lo hi L P σ) :
    IsSemistableWeightsInRange m lo hi L' P σ ∧ PadicHodge.D.dR m l L' P σ (FramedDeformation.AcSt.hty m L' P σ) ∧
      ∀ j, Induces j P → (FramedDeformation.AcSt.hty m L' P σ j).card = m := by
  have le : L ≤ L' := PolarisedDeformation.hu.le_of_fieldTower₂ hT
  have aL : LocalLiftingRing.At l L P := ⟨hL.1.fd, hP, hl⟩
  have aL' : LocalLiftingRing.At l L' P := ⟨hL'.1.fd, hP, hl⟩
  have hle : AutomorphyLiftingStatement.loc L' P ≤ AutomorphyLiftingStatement.loc L P := inf_le_inf_left _ (CharactersWithLocalConditions.Gal_anti le)
  have r := PadicHodge.laws'.res m l L L' P σ σ aL aL' hle (hσ.mono inf_le_right)
    (hσ.mono (hle.trans inf_le_right)) (Iso.refl _ _)
  obtain ⟨hc, M, hM, hb⟩ := hB
  have hM' := r.2 M hM
  have hd : PadicHodge.D.dR m l L' P σ (FramedDeformation.AcSt.hty m L' P σ) := Classical.epsilon_spec ⟨M, hM'⟩
  refine ⟨⟨semistable_restrict_of_loc_le hL'.1.fd hle (hσ.mono (hle.trans inf_le_right)) hc, M, hM', hb⟩, hd, fun j hj => ?_⟩
  have hd' : PadicHodge.deRhamWithHodgeTateWeights m l L' P σ (FramedDeformation.AcSt.hty m L' P σ) := hd
  have x := hd'.2 j hj
  exact x.2.card (PadicHodge.W.isHodgeTateLocal_of_deRham x.1)

end SemistableCompatibility.SemistableRestriction
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter
open FramedDeformation.AcSt FramedDeformation.AcAs

noncomputable section
namespace SemistableCompatibility.LocalTermBound
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

lemma loc_facts (hT : TermBd) {lo hi : ℤ} {L L' : Fld} {P : Ideal Zb} {σ : Rep m (Ol l)}
    (hL : Fd L) (tw : FieldTower₃ L L') (hL' : Fd L') (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
    (hσ : IsRep (Gal L) σ) (hb : IsSemistableWeightsInRange m lo hi L P σ) :
    tt m L' P σ ≤ PerfectRingCohomology.deg l L' P * (m * (m - 1) / 2) ∧
    (PerfectRingCohomology.deg l L' P * (m * (m - 1) / 2) ≤ tt m L' P σ → Regular m P (hty m L' P σ)) := by
  obtain ⟨-, hd, hc⟩ := SemistableRestriction.sRes hL tw hL' hP hl hσ hb
  exact hT l m L' P σ _ ⟨hL'.1.fd, hP, hl⟩
    (hσ.mono (inf_le_right.trans (CharactersWithLocalConditions.Gal_anti (PolarisedDeformation.hu.le_of_fieldTower₂ tw)))) hd hc

lemma term (hT : TermBd) {pol : Prop} {lo hi : ℤ} {L L' : Fld} {P : Ideal Zb}
    {R' S' : Rep m (Ol l)} (hL : Fd L) (tw : FieldTower₃ L L') (hL' : Fd L') (hP : P.IsMaximal)
    (hl : (l : Zb) ∈ P) (hR' : IsRep (Gal L) R') (hS' : IsRep (Gal L) S') (hb : IsSemistableWeightsInRange m lo hi L P R')
    (hb' : ¬ pol → IsSemistableWeightsInRange m lo hi L P S') :
    (tt m L' P R' + if pol then 0 else tt m L' P S') ≤
      PerfectRingCohomology.deg l L' P * (if pol then m * (m - 1) / 2 else m * (m - 1)) ∧
    (PerfectRingCohomology.deg l L' P * (if pol then m * (m - 1) / 2 else m * (m - 1)) ≤
      (tt m L' P R' + if pol then 0 else tt m L' P S') →
      Regular m P (hty m L' P R') ∧ (¬ pol → Regular m P (hty m L' P S'))) := by
  obtain ⟨a1, b1⟩ := loc_facts hT hL tw hL' hP hl hR' hb
  by_cases hp : pol
  · simp only [if_pos hp, add_zero]
    exact ⟨a1, fun h => ⟨b1 h, fun h' => absurd hp h'⟩⟩
  · obtain ⟨a2, b2⟩ := loc_facts hT hL tw hL' hP hl hS' (hb' hp)
    simp only [if_neg hp]
    have e : PerfectRingCohomology.deg l L' P * (m * (m - 1)) =
        PerfectRingCohomology.deg l L' P * (m * (m - 1) / 2) + PerfectRingCohomology.deg l L' P * (m * (m - 1) / 2) := by
      conv_lhs => rw [← two_half m]
      ring
    rw [e]
    exact ⟨by omega, fun h => ⟨b1 (by omega), fun _ => b2 (by omega)⟩⟩

lemma bound (hT : TermBd) (hD : DegSum) {pol : Prop} {lo hi : ℤ} {L L' : Fld}
    {R' S' : Rep m (Ol l)} (hL : Fd L) (tw : FieldTower₃ L L') (hL' : Fd L') (hR' : IsRep (Gal L) R')
    (hS' : IsRep (Gal L) S') (hb : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      IsSemistableWeightsInRange m lo hi L P R' ∧ (¬ pol → IsSemistableWeightsInRange m lo hi L P S'))
    {ι : Type} [Fintype ι] {P : ι → Ideal Zb} (hA : Adm l L' P) :
    sm m pol L' R' S' P ≤ Module.finrank ℚ (kp L') * (if pol then m * (m - 1) / 2 else m * (m - 1)) ∧
    (Module.finrank ℚ (kp L') * (if pol then m * (m - 1) / 2 else m * (m - 1)) ≤ sm m pol L' R' S' P →
      ∀ i, Regular m (P i) (hty m L' (P i) R') ∧ (¬ pol → Regular m (P i) (hty m L' (P i) S'))) := by
  unfold sm
  have ht := fun i => term (pol := pol) hT hL tw hL' (hA.1 i).1 (hA.1 i).2.1 hR' hS'
    (hb _ (hA.1 i).1 (hA.1 i).2.1).1 (hb _ (hA.1 i).1 (hA.1 i).2.1).2
  have h1 : (∑ i, (tt m L' (P i) R' + if pol then 0 else tt m L' (P i) S')) ≤
      ∑ i, PerfectRingCohomology.deg l L' (P i) * (if pol then m * (m - 1) / 2 else m * (m - 1)) :=
    Finset.sum_le_sum fun i _ => (ht i).1
  have h2 : (∑ i, PerfectRingCohomology.deg l L' (P i) * (if pol then m * (m - 1) / 2 else m * (m - 1))) ≤
      Module.finrank ℚ (kp L') * (if pol then m * (m - 1) / 2 else m * (m - 1)) := by
    rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (hD l L' ι P hL' hA)
  refine ⟨h1.trans h2, fun h i => (ht i).2 (le_of_eq ?_)⟩
  exact ((Finset.sum_eq_sum_iff_of_le fun i (_ : i ∈ Finset.univ) => (ht i).1).1
    (le_antisymm h1 (h2.trans h)) i (Finset.mem_univ i)).symm

end SemistableCompatibility.LocalTermBound
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter
open FramedDeformation.AcSt FramedDeformation.AcAs

noncomputable section
namespace SemistableCompatibility

theorem semistableLinksAtPRefined_of_laws (hBS : T.BoxSLaw) (hFS : T.FamSt) (hPu : ∀ (p : ℕ) [Fact p.Prime], T.PurityLaws p) :
    T.SemistableLinksAtPRefined := by
  intro l _ m pol L a ι r r' R R' S S' lo hi hL hm hlh hspl hg hg' he he' hblk hRr hRr' hSr hSr' hred hpc hbox
  have hG := FramedDeformation.atPGen_holds
  have hT := FramedDeformation.AcSt.termBd_holds
  have hD := FramedDeformation.AcSt.degSum_holds
  have hI := FramedDeformation.AcSt.trIn_holds
  have hO := FramedDeformation.AcSt.trOut_holds
  have hPo := FramedDeformation.AcSt.trPol_holds
  have relN : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ σ τ : Rep m (Ol l),
      RelAtS ι P σ τ → RelAtN P τ σ := fun P hP hl σ τ h => by
    obtain ⟨j, hj⟩ := LarsenPink.exists_ind hP hl
    obtain ⟨J, -, -, -, -, -, hr⟩ := h j hj
    exact ⟨j, J, hj, hr⟩
  obtain ⟨hInv, hTr, hCut, hTan⟩ := hBS l m lo hi hlh
  have hb : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      IsSemistableWeightsInRange m lo hi L P R' ∧ (¬ pol → IsSemistableWeightsInRange m lo hi L P S') :=
    fun P hP hl => ⟨(hbox P hP hl).2.1, fun np => ((hbox P hP hl).2.2 np).2⟩
  have bdd : ∀ L', FieldTower₃ L L' → Fd L' → BddAbove (sums l m pol L' R' S') := fun L' tw hL' =>
    ⟨_, fun n ⟨ι, _i, P, hA, e⟩ => e ▸ (LocalTermBound.bound hT hD hL tw hL' hRr' hSr' hb hA).1⟩
  refine ⟨fun L' => sSup (sums l m pol L' R' S'), ?_, fun L' tw hL' => ⟨?_, fun hB => ?_⟩⟩
  · refine hG l m pol L a r r' R R' S S' (semistableBox l m lo hi) (fun L' P => tt m L' P R')
      (fun L' P => tt m L' P S') _ hL hm hg hg' he he' hblk hRr hRr' hSr hSr' hred hInv hTr hCut ?_ ?_ ?_
    · intro W _ P β hw
      refine hFS l m lo hi W L P _ _ hlh fun w => ?_
      obtain ⟨hP, hl, hβ⟩ := hw w
      have hat : LocalLiftingRing.At l L (P w) := ⟨hL.1.fd, hP, hl⟩
      have hloc : loc L (P w) ≤ Gal L := inf_le_right
      by_cases h : β w = true
      · simp only [if_pos h]
        exact ⟨hRr.mono hloc, (hbox _ hP hl).2.1, hat, hRr'.mono hloc, relN _ hP hl _ _ (hbox _ hP hl).1⟩
      · have np : ¬ pol := fun p => h (hβ p)
        simp only [if_neg h]
        exact ⟨hSr.mono hloc, ((hbox _ hP hl).2.2 np).2, hat, hSr'.mono hloc,
          relN _ hP hl _ _ ((hbox _ hP hl).2.2 np).1⟩
    · obtain ⟨N₁, f1, g1⟩ := UniformGenericity.gen_unif (hPu l) hL.1.fd hRr' (fun P hP hl j hj =>
        let ⟨_, H, w, hs, _, hp, _⟩ := (hbox P hP hl).1 j hj; ⟨H, w, hs.1.1, hp⟩)
      obtain ⟨N₂, f2, g2⟩ : ∃ N₂ : Fld, FiniteDimensional ℚ N₂ ∧ (¬ pol → ∀ (L' : Fld) (P : Ideal Zb),
          FiniteDimensional ℚ L' → P.IsMaximal → (l : Zb) ∈ P → AutomorphyLiftingStatement.loc L' P ≤ Gal N₂ → GenAt L' P S') := by
        by_cases np : pol
        · exact ⟨L, hL.1.fd, fun h => absurd np h⟩
        · obtain ⟨N₂, f2, g2⟩ := UniformGenericity.gen_unif (hPu l) hL.1.fd hSr' (fun P hP hl j hj =>
            let ⟨_, H, w, hs, _, hp, _⟩ := ((hbox P hP hl).2.2 np).1 j hj; ⟨H, w, hs.1.1, hp⟩)
          exact ⟨N₂, f2, fun _ => g2⟩
      obtain ⟨N, fN, hN, -⟩ := FramedDeformation.GaloisClosureConjugation.galCl_holds N₁ N₂ f1 f2
      refine ⟨N, fN, fun L' P tw hL' hP hl hloc => ?_⟩
      have key : ∀ σ : Rep m (Ol l), IsRep (Gal L) σ → IsSemistableWeightsInRange m lo hi L P σ → GenAt L' P σ →
          (semistableBox l m lo hi).TanAt L' P σ (tt m L' P σ) := fun σ hσ hbσ hgen => by
        obtain ⟨hb', hd, -⟩ := SemistableRestriction.sRes hL tw hL' hP hl hσ hbσ
        exact (hTan L' P σ _ hb' hd hgen).2
      exact ⟨key R' hRr' (hbox P hP hl).2.1 (g1 L' P hL'.1.fd hP hl (hloc.trans (hN.trans inf_le_left))),
        fun np => key S' hSr' ((hbox P hP hl).2.2 np).2
          (g2 np L' P hL'.1.fd hP hl (hloc.trans (hN.trans inf_le_right)))⟩
    · intro L' tw hL' ι _ P ha hb' hc
      exact le_csSup (bdd L' tw hL') ⟨ι, inferInstance, P, ⟨ha, hb', hc⟩, rfl⟩
  · exact csSup_le' fun n ⟨ι, _i, P, hA, e⟩ => e ▸ (LocalTermBound.bound hT hD hL tw hL' hRr' hSr' hb hA).1
  · beta_reduce at hB
    have le' : L ≤ L' := PolarisedDeformation.hu.le_of_fieldTower₂ tw
    have hRL : IsRep (Gal L') R' := hRr'.mono (CharactersWithLocalConditions.Gal_anti le')
    intro P' hP' hl'
    obtain ⟨-, hd', hc'⟩ := SemistableRestriction.sRes hL tw hL' hP' hl' hRr' (hbox P' hP' hl').2.1
    refine ⟨_, hd', ?_⟩
    by_cases hm1 : m ≤ 1
    · exact fun j hj => ⟨nodup_small ((hc' j hj).trans_le hm1), hc' j hj⟩
    have hne : (sums l m pol L' R' S').Nonempty := by
      by_contra hE
      rw [Set.not_nonempty_iff_eq_empty] at hE
      rw [hE, csSup_empty] at hB
      have h0 : 0 < Module.finrank ℚ (kp L') := by
        have := PolarisedDeformation.th2.finiteDimensional_kp₂ hL'.1.fd
        exact Module.finrank_pos
      have h2' : 0 < m * (m - 1) / 2 := by
        apply Nat.div_pos _ two_pos
        exact le_trans (by omega) (Nat.mul_le_mul (show 2 ≤ m by omega) (show 1 ≤ m - 1 by omega))
      have : 0 < Module.finrank ℚ (kp L') * (if pol then m * (m - 1) / 2 else m * (m - 1)) := by
        split_ifs
        · exact Nat.mul_pos h0 h2'
        · exact Nat.mul_pos h0 (by rw [← two_half m]; omega)
      exact absurd hB (by simp only [bot_eq_zero', nonpos_iff_eq_zero]; omega)
    obtain ⟨ι, _i, P, hA, e⟩ := Nat.sSup_mem hne (bdd L' tw hL')
    have hreg := (LocalTermBound.bound hT hD hL tw hL' hRr' hSr' hb hA).2 (e ▸ hB)
    obtain ⟨i, s, hs, rfl⟩ := hA.2.2 P' hP' hl'
    obtain ⟨hPi, hli, -⟩ := hA.1 i
    obtain ⟨-, hdi, -⟩ := SemistableRestriction.sRes hL tw hL' hPi hli hRr' (hbox _ hPi hli).2.1
    by_cases hsL : s ∈ Gal L'
    · exact hI l m L' (P i) R' s hL' hPi hli hsL hRL hdi hd' (hreg i).1
    · have hS : PadicHodge.D.dR m l L' (P i) S' (hty m L' (P i) S') ∧ Regular m (P i) (hty m L' (P i) S') := by
        by_cases p : pol
        · obtain ⟨c, hc⟩ := hpc p
          have hgT : FramedDeformation.IsBlockInducedHom True L (Gal (kp L)) a r' := by rw [← eq_true p]; exact hg'
          obtain ⟨x, y⟩ := hPo l m L L' a r' R' S' (P i) c hL hL' le' hgT he'
            (fun g hg => (hblk g hg).2) hRr' hSr' hc hPi hli hdi
          exact ⟨x, y (hreg i).1⟩
        · exact ⟨(SemistableRestriction.sRes hL tw hL' hPi hli hSr' ((hbox _ hPi hli).2.2 p).2).2.1,
            (hreg i).2 p⟩
      exact hO l m pol L L' a r' R' S' (P i) s hL hL' le' hg' he' (fun g hg => (hblk g hg).2) hRr' hSr'
        hPi hli hs hsL hS.1 hd' hS.2

end SemistableCompatibility
end
end
section

open IsLocalRing Ideal PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink BreuilKisin BreuilKisin.PointClosedness

namespace SemistableCompatibility.SemistableWeightTwist
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem toNat_eq {lo hi : ℤ} (h : lo ≤ hi) : (((hi - lo).toNat : ℕ) : ℤ) = hi - lo :=
  Int.toNat_of_nonneg (by omega)

theorem monodromy_le_of_jordanType (hW : T.WeilDeligneLaws p) {J : Matrix (Fin n) (Fin n) ℤ} {H : Subgroup (Γ p)} {τ : LRep p n}
    (h : TyL J H τ) : LeL J H τ := by
  obtain ⟨r, w⟩ := h
  refine ⟨r, _, w, ?_⟩
  have hn := (hW.str n H τ r _ w).1
  have hj := (hW.jordanForm (Qp p) n _ (J.map (Int.castRingHom (Qp p))) hn).2.2 J
  exact hj.1.2 fun i => (hj.2 i).le

theorem jordanType_congr_on_open {H : Subgroup (Γ p)} {τ τ' : LRep p n} (J : Matrix (Fin n) (Fin n) ℤ)
    (o : IsOpen (H : Set (Γ p))) (e : ∀ g ∈ H, τ' g = τ g) (s : TyL J H τ) : TyL J H τ' := by
  obtain ⟨r, w⟩ := s
  exact ⟨r, (local_properties_restrict_iso (local_admissibility_laws p) (H := H) (ρ := τ) (ρ' := τ') o le_rfl (X := 1) (by simpa using e)).2.2.2.2 r _ w⟩

theorem jordanType_twist {E : PadicCoeffField p} {H : Subgroup (Γ p)} {J : Matrix (Fin n) (Fin n) ℤ} (c : ℤ)
    {τ : Γ p → GL (Fin n) (OE E)} (s : TyL J H (toL τ)) : TyL J H (toL (tw c τ)) := by
  obtain ⟨r, w⟩ := s
  exact ⟨_, PhiModuleTheory.G.wdTwist p n H _ _ c r _ (fun g _ => toL_tw_val c τ g) w⟩

theorem monodromy_le_twist {E : PadicCoeffField p} {H : Subgroup (Γ p)} {J : Matrix (Fin n) (Fin n) ℤ} (c : ℤ)
    {τ : Γ p → GL (Fin n) (OE E)} (l : LeL J H (toL τ)) : LeL J H (toL (tw c τ)) := by
  obtain ⟨r, N, w, hN⟩ := l
  exact ⟨_, N, PhiModuleTheory.G.wdTwist p n H _ _ c r N (fun g _ => toL_tw_val c τ g) w, hN⟩

theorem swt_twist_Icc {lo hi : ℤ} (hlh : lo ≤ hi) {E : PadicCoeffField p} {H : Subgroup (Γ p)} {τ : Γ p → GL (Fin n) (OE E)}
    (s : SWt H (toL τ) (Set.Icc 0 ((hi - lo).toNat : ℤ))) : SWt H (toL (tw (-lo) τ)) (Set.Icc lo hi) := by
  have htw := (local_admissibility_laws p).twist n H (toL τ) (toL (tw (-lo) τ)) (-lo) fun g _ => toL_tw_val (-lo) τ g
  refine ⟨htw.2.1 s.1, fun γ i hi' => ?_⟩
  rw [htw.2.2.2 γ i] at hi'
  have := s.2 γ _ hi'
  rw [toNat_eq hlh] at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem swt_of_likeN (hN : T.SemistableRepLaws p) {H : Subgroup (Γ p)} {τ τ' : LRep p n} {S : Set ℤ} (s : SWt H τ S)
    (l : HasSemistableTypeOf H τ τ') : SWt H τ' S := by
  refine ⟨l.1, fun γ i hi => ?_⟩
  obtain ⟨M, -, hM⟩ := ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ (hN.dR _ _ _ s.1)).2 γ
  have h' := l.2.2.1 γ M hM
  rw [← h' i] at hi
  exact s.2 γ i (by rw [← hM i]; exact hi)
end SemistableCompatibility.SemistableWeightTwist
end
section

open IsLocalRing Ideal PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink BreuilKisin BreuilKisin.PointClosedness

namespace SemistableCompatibility.JordanTypeComparison
attribute [local instance] padicIntAlgebra₂
open SemistableCompatibility.SemistableWeightTwist SemistableCompatibility.SemistableWeightBox
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
  {ρb : Rep n (kl p)} {P : Ideal Zb} {j : Qb →+* Qp p} {k : Fld}

theorem keyJ (hLoc : T.BoundedMonodromyLocalStructure p) (hN : T.SemistableRepLaws p) (hW : T.WeilDeligneLaws p) (t : LocalLiftingRing.At p k P)
    (fd : FiniteDimensional ℚ_[p] E) (u : LocalLiftingRing.IsUniv E (loc k P) ρb R ρ) (hj : Ind j P)
    {J : Matrix (Fin n) (Fin n) ℤ} {lo hi : ℤ} (hlh : lo ≤ hi)
    (z : FiniteExtensionPoint R) {C : Type} [CommRing C] [Algebra ℤ_[p] C] {o : OE z.F →ₐ[ℤ_[p]] C}
    {y : C →ₐ[ℤ_[p]] OE z.F} (th : Thick o y) (f : R.R →ₐ[ℤ_[p]] C)
    (fo : f.comp (oR R) = o.comp (inc z.le)) (fy : y.toRingHom.comp f.toRingHom = z.x.toRingHom)
    (hc : (∀ r ∈ maximalIdeal R.R, ∃ m, (p : C) ∣ f.toRingHom r ^ m) →
      IsSpannedByInvariantsMonodromyLe J (localGaloisComap j k P) (tw lo (psh f.toRingHom (rG j ρ))) (hi - lo).toNat)
    (ad : IsSemistableBoundedWeights (localGaloisComap j k P) (tw lo (psh z.x.toRingHom (rG j ρ))) (hi - lo).toNat)
    (ty : TyL J (localGaloisComap j k P) (toL (tw lo (psh z.x.toRingHom (rG j ρ)))))
    (sw : SWt (localGaloisComap j k P) (toL (tw lo (psh z.x.toRingHom (rG j ρ)))) (Set.Icc 0 ((hi - lo).toNat : ℤ)))
    {B C₁ : Type} [CommRing B] [CommRing C₁] (φ : B →+* C₁) (oB : OE z.F →+* B) (q : C →+* C₁)
    (b1 : IsUnit (p : B)) (b2 : Function.Surjective φ) (b3 : ∀ b, φ b = 0 → IsNilpotent b)
    (b4 : φ.comp oB = q.comp o.toRingHom) : ∃ f' : R.R →+* B, (∀ r, φ (f' r) = q (f r)) ∧
      (∀ a, f' (oR R a) = oB (inc z.le a)) ∧ idS R ρ (loc k P) (IsSemistableInRangeMonodromyLe J lo hi k P) ≤ RingHom.ker f' := by
  have := t.1
  have fy' : ∀ r, y (f r) = z.x r := fun r => DFunLike.congr_fun fy r
  have nil : ∀ r ∈ maximalIdeal R.R, ∃ m, (p : C) ∣ f.toRingHom r ^ m := fun r hr => by
    obtain ⟨m, c, hc⟩ := z.nil r hr
    obtain ⟨N, hN⟩ := th.nil (f r ^ m - p * o c) (by
      have : y (o c) = c := DFunLike.congr_fun th.sec c
      rw [map_sub, map_pow, map_mul, map_natCast, fy', this]; exact sub_eq_zero.2 hc)
    have := sub_dvd_pow_sub_pow (f r ^ m) (f r ^ m - p * o c) N
    rw [hN, sub_zero, sub_sub_cancel, ← pow_mul] at this
    exact ⟨_, (dvd_mul_right _ _).trans this⟩
  have ey : psh y.toRingHom (tw lo (psh f.toRingHom (rG j ρ))) =
      tw lo (psh z.x.toRingHom (rG j ρ)) := by rw [psh_tw _ y.commutes, psh_psh, fy]
  obtain ⟨A, _, _, oA, ρA, a1, a2, a3, a4, a5, a6⟩ := hLoc z.F n (hi - lo).toNat _ _ C o y
    (tw lo (psh f.toRingHom (rG j ρ))) J z.fd (isOpen_localGaloisSubgroup hj k) (isOpen_localGaloisSubgroup hj k) le_rfl th
    (hom_tw (hom_psh_rG_of_isHom _ u.1.hom) _) (isPadicContinuousAtOne_tw (Cts_psh_rG _ u.1.cont nil) _) (hc nil)
    (by rw [ey]; exact ad) (by rw [ey]; exact ty)
  have inv : ∀ g, cz (-lo) g * cz lo g = (1 : ℤ_[p]) := fun g => by
    rw [← cyclotomicZPow_add, neg_add_cancel, cyclotomicZPow_zero]
  obtain ⟨F₀, f1, f2, f3⟩ := ext_A t fd u hj z oA a1 (hom_tw a2 (-lo)) (isPadicContinuousAtOne_tw a3 (-lo)) fun g hg b c => by
    have := (a4 g hg b c).mul_left (algebraMap ℤ_[p] A (cz (-lo) g))
    rw [tw_val_apply, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, mul_sub, ← mul_assoc, ← map_mul,
      inv, map_one, one_mul] at this
    rw [tw_val_apply, ← fy']; exact this
  obtain ⟨F, F1, F2, F3⟩ := a6 B C₁ φ oB q b1 b2 b3 b4
  have F1' : ∀ x, F (oA x) = oB x := fun x => DFunLike.congr_fun F1 x
  have f1' : ∀ x, F₀ (oR R x) = oA (inc z.le x) := fun x => DFunLike.congr_fun f1 x
  have b4' : ∀ x, φ (oB x) = q (o x) := fun x => DFunLike.congr_fun b4 x
  have := th.ff.1
  refine ⟨F.comp F₀.toRingHom, uniq (F := φ.comp F) fd u hj z.fd ?_ (bdd_fin o q) f2 nil
    (fun x => ?_) fun g hg b c => ?_, fun x => (congrArg F (f1' x)).trans (F1' _), fun r hr => ?_⟩
  · obtain ⟨m, b, hb⟩ := F2
    refine ⟨m, fun i => φ (b i), fun x => (hb x).imp fun c e => ?_⟩
    rw [RingHom.comp_apply, e, map_sum, ← b4]
    simp only [map_mul, RingHom.comp_apply]
  · change φ (F (F₀ _)) = q (f _)
    rw [f1', F1', b4']
    exact congrArg q (DFunLike.congr_fun fo x).symm
  · have e1 : F₀ ((rG j ρ g).val b c) = (tw (-lo) ρA g).val b c :=
      congrArg (fun u => u.val b c) (f3 g hg)
    have e2 : φ (F ((ρA g).val b c)) = q ((tw lo (psh f.toRingHom (rG j ρ)) g).val b c) :=
      congrArg (fun u => u.val b c) (F3 g hg)
    change φ (F (F₀ _)) = q (f _)
    rw [e1, tw_val_apply, map_mul, map_mul, e2, ← oA.commutes, F1', b4', o.commutes, ← map_mul, tw_val_apply,
      ← mul_assoc, ← map_mul, inv, map_one, one_mul]
    rfl
  · have : F₀ r = 0 := by_contra fun c => by
      obtain ⟨E', l, x, x1, x2, x3, -, x5⟩ := a5 _ c
      refine x3 ((mem_boxIdeal_iff (local_admissibility_laws p) hN t fd u hj).1 hr ⟨E', z.le.trans l, x1, x.comp F₀,
        AlgHom.ext fun s => (congrArg x (f1' s)).trans (DFunLike.congr_fun x2 _)⟩ ?_)
      rw [ey] at x5
      have s := swt_twist_Icc hlh (swt_of_likeN hN sw x5)
      have lq := monodromy_le_twist (-lo) (monodromy_le_of_jordanType hW (x5.2.2.2 J ty))
      have eq : ∀ g ∈ localGaloisComap j k P, toL (psh (x.comp F₀).toRingHom (rG j ρ)) g =
          toL (tw (-lo) (psh x.toRingHom ρA)) g := fun g hg => by
        rw [← psh_tw x.toRingHom x.commutes (-lo) ρA]
        exact congrArg (fun u => Matrix.GeneralLinearGroup.map (OE E').val.toRingHom
          (Matrix.GeneralLinearGroup.map x.toRingHom u)) (f3 g hg)
      exact ⟨semistableWeights_congr₂ (local_admissibility_laws p) hN (fun g hg => eq g hg) s, monodromyLe_congr (local_admissibility_laws p) J (isOpen_localGaloisSubgroup hj k) eq lq⟩
    exact (congrArg F this).trans (map_zero F)
end SemistableCompatibility.JordanTypeComparison
end
section

open IsLocalRing Ideal PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink BreuilKisin BreuilKisin.PointClosedness

namespace SemistableCompatibility.JordanTypeComparisonSecond
attribute [local instance] padicIntAlgebra₂
open SemistableCompatibility.SemistableWeightTwist SemistableCompatibility.JordanTypeComparison
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
  {ρb : Rep n (kl p)} {P : Ideal Zb} {j : Qb →+* Qp p} {k : Fld}

theorem key2J (hLoc : T.BoundedMonodromyLocalStructure p) (hN : T.SemistableRepLaws p) (hW : T.WeilDeligneLaws p) (cl : T.ClJ)
    (sit : PerfectRingCohomology.UniversalLiftingRingData k P E ρb R ρ) (hj : Ind j P) {J : Matrix (Fin n) (Fin n) ℤ} {lo hi : ℤ} (hlh : lo ≤ hi)
    (z : FiniteExtensionPoint R) (ad : IsSemistableBoundedWeights (localGaloisComap j k P) (tw lo (psh z.x.toRingHom (rG j ρ))) (hi - lo).toNat)
    (ty : TyL J (localGaloisComap j k P) (toL (tw lo (psh z.x.toRingHom (rG j ρ)))))
    (sw : SWt (localGaloisComap j k P) (toL (tw lo (psh z.x.toRingHom (rG j ρ)))) (Set.Icc 0 ((hi - lo).toNat : ℤ)))
    {A : Type} [CommRing A] [Algebra ℤ_[p] A] [IsNoetherianRing A]
    (o : OE z.F →ₐ[ℤ_[p]] A) (y : A →ₐ[ℤ_[p]] OE z.F) (ι : R.R →ₐ[ℤ_[p]] A) (yo : ∀ a, y (o a) = a)
    (io : ∀ a, ι (oR R a) = o (inc z.le a)) (yi : ∀ r, y (ι r) = z.x r)
    {B C₁ : Type} [CommRing B] [CommRing C₁] (φ : B →+* C₁) (oB : OE z.F →+* B) (g : A →+* C₁)
    {N : ℕ} (h1 : RingHom.ker y.toRingHom ^ N ≤ RingHom.ker g) (h2 : ∀ a, g a = 0 → y a = 0)
    (g'' : ∀ r ∈ idS R ρ (loc k P) (IsSemistableInRangeMonodromyLe J lo hi k P), g (ι r) = 0)
    (b1 : IsUnit (p : B)) (b2 : Function.Surjective φ) (b3 : ∀ b, φ b = 0 → IsNilpotent b)
    (b4 : ∀ a, φ (oB a) = g (o a)) : ∃ f' : R.R →+* B, (∀ r, φ (f' r) = g (ι r)) ∧
      (∀ a, f' (oR R a) = oB (inc z.le a)) ∧ idS R ρ (loc k P) (IsSemistableInRangeMonodromyLe J lo hi k P) ≤ RingHom.ker f' := by
  have := z.fd
  have ff := isFiniteFlatAlgebra_quotient_ker_of_pow_le o y.toRingHom yo g (by simpa using b1.map φ) h1
  refine keyJ hLoc hN hW sit.at' sit.fd sit.univ hj hlh z (o := (Ideal.Quotient.mkₐ ℤ_[p] _).comp o)
    (y := Ideal.Quotient.liftₐ (RingHom.ker g) y h2)
    ⟨ff, AlgHom.ext yo, fun c hc => ?_⟩
    ((Ideal.Quotient.mkₐ ℤ_[p] _).comp ι) (AlgHom.ext fun a => congrArg (Ideal.Quotient.mk _) (io a))
    (RingHom.ext yi) (fun nil => ((cl n p k P E ρb R ρ J lo hi hlh sit).2 j hj _ _ ff nil
      fun r hr => Ideal.Quotient.eq_zero_iff_mem.2 (g'' r hr)).1) ad ty sw φ oB
    (RingHom.kerLift g) b1 b2 b3 (RingHom.ext b4)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact ⟨N, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (h1 (pow_mem_pow hc N))⟩
end SemistableCompatibility.JordanTypeComparisonSecond
end
section

open IsLocalRing Ideal PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink BreuilKisin BreuilKisin.PointClosedness

namespace SemistableCompatibility
namespace SemistableBoxSmoothAt
attribute [local instance] padicIntAlgebra₂
open SemistableCompatibility.SemistableWeightTwist SemistableCompatibility.JordanTypeComparison SemistableCompatibility.JordanTypeComparisonSecond
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
  {ρb : Rep n (kl p)} {P : Ideal Zb} {k : Fld}

theorem formallySmoothAtQuotient_of_monodromyType (hLoc : T.BoundedMonodromyLocalStructure p) (hN : T.SemistableRepLaws p) (hW : T.WeilDeligneLaws p) (cl : T.ClJ) (hSq : T.SqP p)
    (hI : T.SemistableIntegralPeriods p) (sit : PerfectRingCohomology.UniversalLiftingRingData k P E ρb R ρ) {J : Matrix (Fin n) (Fin n) ℤ} {lo hi : ℤ} (hlh : lo ≤ hi)
    (x : R.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (σ : Rep n (Ol p))
    (hpt : LocalLiftingRing.IsPt (loc k P) ρ ((Algebra.ofId (LocalLiftingRing.OE E) (Ql p)).comp x : R.R →+* Ql p) σ)
    (hty : HasMonodromyTypeAt J k P σ) : FormallySmoothAtQuotient R.R (idS R ρ (loc k P) (IsSemistableInRangeMonodromyLe J lo hi k P)) x := by
  intro B C _ _ _ _ aB aC φ hφ f hI0 hf hx
  obtain ⟨N, hN'⟩ := artinian_exists_forall_ideal_pow_eq_bot aC
  obtain ⟨M, hM⟩ := artinian_exists_forall_ideal_pow_eq_bot aB
  obtain ⟨-, _, ⟨π⟩⟩ := aC
  obtain ⟨j, hj⟩ := exists_ind sit.at'.2.1 sit.at'.2.2
  have fd := sit.fd
  have := sit.at'.1
  let xq : R.R →ₐ[LocalLiftingRing.OE E] Ql p := (Algebra.ofId (LocalLiftingRing.OE E) (Ql p)).comp x
  let z : FiniteExtensionPoint R := ⟨E, le_rfl, fd, ⟨xq.toRingHom.codRestrict (OE E) fun r =>
    ⟨(x r).2.1, LocalLiftingRing.pt_le R xq r⟩, fun a => Subtype.ext (xq.commutes _)⟩,
    AlgHom.ext fun a => Subtype.ext (xq.commutes _)⟩
  have e : LocalLiftingRing.IsPt (loc k P) ρ (z.pt : R.R →+* Ql p) σ := hpt
  have zx : ∀ r, z.x r = 0 ↔ π (f r) = 0 := fun r => by
    have e' := hx π r
    constructor
    · intro h; apply Subtype.ext; rw [e']; exact congrArg (fun a : OE E => (a : Qp p)) h
    · intro h; apply Subtype.ext; change (x r : Ql p) = 0; rw [← e', h]; rfl
  have g' : idS R ρ (loc k P) (IsSemistableInRangeMonodromyLe J lo hi k P) ≤ RingHom.ker z.x.toRingHom := fun r hr =>
    (zx r).2 (by rw [show f r = 0 from hI0 hr, map_zero])
  have cpt := (cl n p k P E ρb R ρ J lo hi hlh sit).2 j hj (OE E) z.x.toRingHom (ffO fd) z.nil g'
  obtain ⟨d, P₁, Q₁, i₁, e₁, -⟩ := cpt.1
  have ad := hSq (OE E) n _ (localGaloisComap j k P) _ (ffO fd) inferInstance (isOpen_localGaloisSubgroup hj k) ⟨d, P₁, Q₁, i₁, e₁⟩ cpt.2
  have sw := ((hI E n _ (localGaloisComap j k P) _ fd (z.rep hj sit.at'.1 sit.univ.1 lo)).1).1 ad
  have eq : ∀ g ∈ localGaloisComap j k P, toL (psh z.x.toRingHom (rG j ρ)) g = localPullbackRep j σ g := fun g hg => e _ hg
  have ty := jordanType_twist lo (jordanType_congr_on_open J (isOpen_localGaloisSubgroup hj k) eq (hty j hj))
  obtain ⟨f', a, b, c⟩ := key2J hLoc hN hW cl sit hj hlh z ad ty sw (oR R) z.x (AlgHom.id _ _)
    (fun a => DFunLike.congr_fun z.comp a) (fun _ => rfl) (fun _ => rfl) (φ : B →+* C)
    ((algebraMap E B).comp ((LocalLiftingRing.A.oe E).comp (eO E).toRingHom)) f (N := N)
    (fun r hr => by
      have : RingHom.ker z.x.toRingHom ≤ (RingHom.ker π).comap f := fun s hs => (zx s).1 hs
      have := le_comap_pow f N (pow_right_mono this N hr)
      rwa [hN' _ (RingHom.ker_ne_top π)] at this)
    (fun r hr => (zx r).2 (by rw [hr, map_zero])) (fun r hr => hI0 hr)
    (by simpa using (IsUnit.mk0 (p : E) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).map
          (algebraMap E B)) hφ
    (fun b hb => ⟨M, by
      have := pow_mem_pow (show b ∈ RingHom.ker φ from hb) M
      rwa [hM _ (RingHom.ker_ne_top φ)] at this⟩)
    fun a => (φ.commutes _).trans (hf _).symm
  exact ⟨f', c, fun o => b ((eO E).symm o), RingHom.ext a⟩
end SemistableBoxSmoothAt

theorem smJ_of (hLoc : ∀ (p : ℕ) [Fact p.Prime], T.BoundedMonodromyLocalStructure p) (hN : ∀ (p : ℕ) [Fact p.Prime], T.SemistableRepLaws p)
    (hW : ∀ (p : ℕ) [Fact p.Prime], T.WeilDeligneLaws p) (hSq : ∀ (p : ℕ) [Fact p.Prime], T.SqP p)
    (hI : ∀ (p : ℕ) [Fact p.Prime], T.SemistableIntegralPeriods p) (cl : T.ClJ) : T.SmJ := by
  intro n p _ k P E ρb R ρ J lo hi x σ hlh sit hpt _ hty
  exact SemistableBoxSmoothAt.formallySmoothAtQuotient_of_monodromyType (hLoc p) (hN p) (hW p) cl (hSq p) (hI p) sit hlh x σ hpt hty
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.DeformedFamilies

namespace SemistableCompatibility.MonodromyComparison
noncomputable section
open SemistableCompatibility.CoefficientMapCompatibility SemistableCompatibility.MonodromyFrobeniusRelation
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p}

theorem map_mx_map_mx_of_comp_eq {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
    {o : OE E →ₐ[ℤ_[p]] A} {x : A →ₐ[ℤ_[p]] A'} {o' : OE E →ₐ[ℤ_[p]] A'} (h : x.comp o = o')
    (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))) : (N.map (mx o).B).map (mx x).B = N.map (mx o').B :=
  Matrix.ext fun i j => by simp only [Matrix.map_apply, mx_B_mx_B_eq_comp, h]

theorem likeN_invariant_conj {H : Subgroup (Γ p)} {x y y' : LRep p n} (h : HasSemistableTypeOf H x y) (X : GL (Fin n) (Qp p))
    (e : ∀ g, y' g = X * y g * X⁻¹) : IsRepL H y' ∧ HasSemistableTypeOf H x y' := by
  have k := (local_admissibility_laws p).res n H H y y' X 1 h.1.1.1 (fun g hg => by simpa using hg) fun g _ => by simpa using e g
  have d := k.2.2.1 h.2.1
  refine ⟨d.1, k.2.1 h.1, d, fun γ M hM => ?_, fun J t => ?_⟩
  · exact ((k.2.2.2.1 ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ h.2.1)).2 γ M).1 (by simpa using h.2.2.1 γ M hM)
  · obtain ⟨r, hr⟩ := h.2.2.2 J t
    exact ⟨_, k.2.2.2.2 r _ hr⟩
section
variable [FiniteDimensional ℚ_[p] E]

theorem galN_map_of_over (hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) {lam : Sg E → Fin n → ℕ}
    {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
    {o : OE E →ₐ[ℤ_[p]] A} (hA : Coef p A) (hA' : Coef p A') {δ : Dat lam o} {N H ρ} (h : GalN δ N H ρ)
    (x : A →ₐ[ℤ_[p]] A') {o' : OE E →ₐ[ℤ_[p]] A'} {δ' : Dat lam o'} (e : Over x δ δ') :
    GalN δ' (N.map (mx x).B) H (psh x.toRingHom ρ) := by
  have k : ∀ g (s : A) i j, s ∣ ((ρ g).val - 1) i j →
      x s ∣ ((psh x.toRingHom ρ g).val - 1) i j := fun g s i j hs => by
    convert map_dvd x hs using 1
    by_cases e : i = j <;> simp [e, psh]
  refine
  { mon := ⟨h.mon.nil.map (RingHom.mapMatrix (mx x).B), fun i j => ?_, by rw [e.2.1]; exact rel_map x h.mon.rel⟩
    op := h.op
    hom := hom_psh x.toRingHom h.hom
    one := fun g hg i j => by simpa using k g _ i j (h.one g hg i j)
    cont := fun m => (h.cont m).imp fun U hU => ⟨hU.1, fun g a b i j => by
      simpa using k g _ i j (hU.2 g a b i j)⟩
    inv := fun g hg => isKummerExpEquivariant_baseChange hE hC (fun g hg => h.inv g hg) h.mon.nil x e g hg
    fixN := fun g hg => map_fix x (h.fixN g hg)
    fixγ := fun g hg => ?_
    fixE := h.fixE }
  · obtain ⟨U, hU, hg⟩ := h.mon.sm i j
    refine ⟨U, hU, fun g hg' => ?_⟩
    simp only [Matrix.map_apply]
    rw [← coeffMap_galois_comm]
    exact congrArg _ (hg g hg')
  · have e2 := congrArg (·.map (xD x)) (h.fixγ g hg)
    simp only [Matrix.map_mul] at e2
    rw [e.2.2, ← rexp_map_baseChange hE hC x h.mon.nil, map_iota hA hA' x]
    refine Eq.trans ?_ e2
    congr 1
    ext i j; exact (xD_gD_comm x g _).symm

theorem eqvN_l (hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) {H : Subgroup (Γ p)} {ρ} (x : MonodromyPointDatum E n H ρ)
    {m : ℕ} {w₁ : Fin m → Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))}
    {w₂ : Fin m → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p (OE E))}
    (h : ∀ i, IsEquivariantCommutingMonodromy x (AlgHom.id _ _) (w₁ i) (w₂ i)) {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (hA : Coef p A) (o : OE E →ₐ[ℤ_[p]] A) (s : Fin m → A) :
    IsEquivariantCommutingMonodromy x o (lB o s w₁) (lD o s w₂) where
  e1 g hg := by
    have : (lB o s w₁).map (gB A g) = lB o s fun i => (w₁ i).map (gB _ g) := by
      ext a b
      simp only [lB, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
        map_mul, galois_coefficient, coeffMap_galois_comm]
    rw [this]
    exact congrArg (lB o s) (funext fun i => (h i).e1 g hg)
  c1 := by
    have idN : x.N.map (mx (AlgHom.id ℤ_[p] (OE E))).B = x.N := Matrix.ext fun _ _ => coeffMap_id_apply _
    have k : ∀ i, (w₁ i).map (mx o).B * x.N.map (mx o).B = x.N.map (mx o).B * (w₁ i).map (mx o).B :=
      fun i => by
        have := congrArg (·.map (mx o).B) (h i).c1
        simpa only [idN, Matrix.map_mul] using this
    rw [lB, Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_mul, Matrix.mul_smul, k]
  e2 g hg := by
    have hO : Coef p (OE E) := (nat.fin E inferInstance).1
    have idN : x.N.map (mx (AlgHom.id ℤ_[p] (OE E))).B = x.N := Matrix.ext fun _ _ => coeffMap_id_apply _
    have eR : ((rexp x.N g).map (iota p (OE E))).map (xD o) =
        (rexp (x.N.map (mx o).B) g).map (iota p A) := by
      rw [← map_iota hO hA o, rexp_map_baseChange hE hC o x.gal.mon.nil]
    have k : ∀ i, (rexp (x.N.map (mx o).B) g).map (iota p A) * ((w₂ i).map (gD _ g)).map (xD o) =
        (w₂ i).map (xD o) * (rexp (x.N.map (mx o).B) g).map (iota p A) := fun i => by
      have := congrArg (·.map (xD o)) ((h i).e2 g hg)
      simp only [idN, Matrix.map_mul, eR] at this
      exact this
    have : (lD o s w₂).map (gD A g) = lD o s fun i => (w₂ i).map (gD _ g) := by
      ext a b
      simp only [lD, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
        map_mul, gD_aD_eq_self, xD_gD_comm]
    rw [this, lD, lD, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul, k]

theorem compareN {H : Subgroup (Γ p)} {C : Type} [CommRing C] [Algebra ℤ_[p] C]
    {lam : Sg E → Fin n → ℕ} {o : OE E →ₐ[ℤ_[p]] C} (hC : Coef p C) (y : C →ₐ[ℤ_[p]] OE E)
    (δ₀ : Dat lam (AlgHom.id ℤ_[p] (OE E))) (δ δ' : Dat lam o) (h1 : δ'.A0 = δ.A0) (h2 : δ'.γ = δ.γ)
    {N ρ ρ'} (a : IsKummerExpEquivariant δ N H ρ) (a' : IsKummerExpEquivariant δ' N H ρ') (c₀ : Matrix (Fin n) (Fin n) (OE E))
    (e : δ.P.map (mx y).B = δ₀.P) (e' : δ'.P.map (mx y).B = c₀.map (aB _) * δ₀.P) :
    ∃ (c : Matrix (Fin n) (Fin n) C) (k : ℕ), c.map y = (p : OE E) ^ k • c₀ ∧
      ∀ g ∈ H, (ρ' g).val * c = c * (ρ g).val := by
  have hO : Coef p (OE E) := (nat.fin E inferInstance).1
  obtain ⟨c, -, k, -, hc⟩ := δ.uq (coord C hC) (max C hC) (drs C hC) (fs C hC) δ' h1 h2
  refine ⟨c, k, ?_, fun g hg => δ.galois_matrix_unique₂ (coord C hC) (max C hC) g ?_⟩
  · apply Matrix.map_injective (f := aB (p := p) (OE E)) ((max _ hO).inj.comp (coord _ hO).inj)
    refine right_cancel (pow_mem (max _ hO).t_nzd _) δ₀.PQ ?_
    have := congrArg (·.map (mx y).B) hc
    simp only [Matrix.map_mul, map_smul_one, map_pow, map_natCast, e, e'] at this ⊢
    rw [Matrix.smul_mul, this]
    congr 1; ext i j; exact (baseChange_coefficient y _).symm
  · have := congrArg (·.map (gB C g)) hc
    simp only [Matrix.map_mul, map_smul_one, map_pow, map_natCast, matrix_map_coefficient_map_galois] at this
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← this, Matrix.mul_smul, a' g hg,
      Matrix.mul_assoc, a g hg, ← Matrix.smul_mul, hc, Matrix.mul_assoc]
end
end
end SemistableCompatibility.MonodromyComparison
end
section

open scoped TensorProduct Matrix
open PadicHodge Ideal BreuilKisin BreuilKisin.DeformedFamilies

namespace SemistableCompatibility
open SemistableCompatibility.CoefficientMapCompatibility SemistableCompatibility.MonodromyFrobeniusRelation SemistableCompatibility.MonodromyComparison
variable {p : ℕ} [Fact p.Prime]

theorem locC_of_famC_fPtC_artC (hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) (hFam : T.FixedMonodromyDeformationAdmissible p) (hP : T.FixedMonodromyFamilyPoints p) (hArt : T.SemistableDeformationLiftsToDatum p) :
    T.BoundedMonodromyLocalStructure p := by
  intro E n h H N₀ C _ _ o y ρ J hE' hH hN le th hom cts a1 a2 a3
  obtain ⟨x, δ', m, a, c, w₁, w₂, η₁, η₂, dfm, eP, act, hc, eqv, l1, l2⟩ :=
    hArt E n h H N₀ C o y ρ J hH hN le th hom cts a1 a2 a3
  change _ = lB o c w₁ at l1
  change _ = lD o c w₂ at l2
  have L5 := l5 coord max drs fs nat (deRham_component_decomposition (p := p))
  have hC0 := (BreuilKisin.fn p C th.ff).1
  obtain ⟨hA1, -, -, uq1, ev1⟩ := BreuilKisin.tat p E m hE'
  obtain ⟨hA, sep, ex, -, -⟩ := BreuilKisin.tat p E (m + n * n) hE'
  obtain ⟨κ, M, hF⟩ := hFam E n H _ x hH _ (integersToTateAlgebra E m) hA1
  obtain ⟨k, hk⟩ := small κ M w₁ w₂ hA1 (integersToTateAlgebra E m)
  obtain ⟨δ1, ρ1, isFirstOrderDeformation_dual, act1, hom1, gal1, cong1, last⟩ :=
    hF _ _ (eqvN_l hE hC x eqv hA1 _ _) (hk (sT E m)).1 (hk (sT E m)).2
  obtain ⟨C', _, _, i, y', d, ff, hi, hd, nil, ext⟩ := thick_ext th c hc (a + k)
  have hC' := (BreuilKisin.fn p C' ff).1
  obtain ⟨f, hf, fs'⟩ := ev1 C' (i.comp o) d hC'
  have yd : ∀ l, y' (d l) = 0 := fun l => by
    have := congrArg y' (hd l)
    rw [map_mul, map_pow, map_natCast, ← AlgHom.comp_apply y' i, hi, hc] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ fun e => (Fact.out : p.Prime).ne_zero
      (by exact_mod_cast congrArg Subtype.val e))
  obtain ⟨δf, ovf, -⟩ := (L5 _ E n _ _ δ1 hA1).map C' f _ hC' hf
  obtain ⟨δi, ovi, -⟩ := (L5 _ E n _ _ δ' hC0).map C' i _ hC' rfl
  have sd : (fun l => (p : C') ^ a * f (p ^ k * sT E m l)) = fun l => i (c l) := funext fun l => by
    rw [map_mul, map_pow, map_natCast, fs', ← mul_assoc, ← pow_add, hd]
  have y0 : (y'.comp f).comp (integersToTateAlgebra E m) = AlgHom.id _ _ := by
    rw [AlgHom.comp_assoc, hf, ← AlgHom.comp_assoc, hi, th.sec]
  have z0 : (fun l => (y'.comp f) (p ^ k * sT E m l)) = fun _ => 0 := funext fun l => by
    rw [map_mul, AlgHom.comp_apply y' f (sT E m l), fs', yd, mul_zero]
  obtain ⟨c₀, hc₀⟩ := last (y'.comp f) y0 (by rw [lB_map, z0]; simp [lB]) (by rw [lD_map_algHom, z0]; simp [lD])
  have nilo : IsNilpotent (x.N.map (mx o).B) := x.gal.mon.nil.map (RingHom.mapMatrix (mx o).B)
  have nil1 : IsNilpotent (x.N.map (mx (integersToTateAlgebra E m)).B) := x.gal.mon.nil.map (RingHom.mapMatrix (mx (integersToTateAlgebra E m)).B)
  have actI : IsKummerExpEquivariant δi (x.N.map (mx (i.comp o)).B) H (psh i.toRingHom ρ) := by
    have := isKummerExpEquivariant_baseChange hE hC act nilo i ovi
    rwa [map_mx_map_mx_of_comp_eq rfl] at this
  have actF : IsKummerExpEquivariant δf (x.N.map (mx (i.comp o)).B) H (psh f.toRingHom ρ1) := by
    have := isKummerExpEquivariant_baseChange hE hC act1 nil1 f ovf
    rwa [map_mx_map_mx_of_comp_eq hf] at this
  obtain ⟨cc, k', hcc, tw⟩ := compareN hC' y' x.δ δi δf (Units.ext (by
      have e : (lB (integersToTateAlgebra E m) (fun l => p ^ k * sT E m l) w₁).map (mx f).B = η₁.map (mx i).B := by
        apply smul_cancel (isUnit_p_bmaxPlus.pow a).mem_nonZeroDivisors
        rw [lB_map, lB_smul, sd, hf, ← lB_map, ← l1, map_smul_one, map_pow, map_natCast]
      rw [ovf.2.1, ovi.2.1, isFirstOrderDeformation_dual.A0, dfm.A0]
      simp only [Matrix.map_mul, Matrix.map_add _ (map_add _), e, Matrix.map_one _ (map_zero _) (map_one _)]
      congr 1; ext i j; simp only [Matrix.map_apply, mx_B_mx_B_eq_comp, hf])) (Units.ext (by
      have e : (lD (integersToTateAlgebra E m) (fun l => p ^ k * sT E m l) w₂).map (xD f) = η₂.map (xD i) := by
        apply smul_cancel ((drs C' hC').p_unit.pow a).mem_nonZeroDivisors
        rw [lD_map_algHom, p_pow_smul_lD, sd, hf, ← lD_map_algHom, ← l2, map_smul_one, map_pow, map_natCast]
      rw [ovf.2.2, ovi.2.2, isFirstOrderDeformation_dual.γ, dfm.γ]
      simp only [Matrix.map_mul, Matrix.map_add _ (map_add _), e, Matrix.map_one _ (map_zero _) (map_one _)]
      congr 1; ext i j; simp only [Matrix.map_apply, xD_xD_eq_comp, hf]))
    actI actF (1 + (p : OE E) • c₀) (by
      rw [ovi.1, ← eP]; ext i j; simp only [Matrix.map_apply, mx_B_mx_B_eq_comp, hi]) (by
      rw [ovf.1, ← hc₀]; ext i j; simp only [Matrix.map_apply, mx_B_mx_B_eq_comp])
  obtain ⟨j, hj, js⟩ := ev1 _ (integersToTateAlgebra E (m + n * n)) (fun l => sT E _ (Fin.castAdd (n * n) l)) hA
  let Z : Matrix (Fin n) (Fin n) (Tate E (m + n * n)) := c₀.map (integersToTateAlgebra E _) +
    Matrix.of fun a b => sT E _ (Fin.natAdd m (finProdFinEquiv (a, b)))
  obtain ⟨U, hU⟩ := unit_near hA.2 (Y := 1 + (p : Tate E (m + n * n)) • Z) isUnit_one fun i j => by simp
  refine ⟨Tate E (m + n * n), inferInstance, inferInstance, integersToTateAlgebra E _,
    fun g => U⁻¹ * psh j.toRingHom ρ1 g * U, hA, fun a ha b hb => ?_, fun l => ?_, fun g hg => ?_,
    fun a ha => ?_, fun B C₁ _ _ φ oB q hp sj nl e => ?_⟩
  · simp only [hom_psh j.toRingHom hom1 a ha b hb, mul_assoc, mul_inv_cancel_left]
  · obtain ⟨V, v1, v2⟩ := gal1.cont l
    refine ⟨V ⊓ x.N₀, v1.inter x.gal.op, fun g hg _ => dvd_conj _ U _ 1 (fun a b => ?_) (by simp)⟩
    convert map_dvd j (v2 g hg.1 hg.2 a b) using 1
    · simp
    · by_cases e : a = b <;> simp [e]
  · refine dvd_conj _ U _ ((ρ g).val.map fun z => integersToTateAlgebra E _ (y z)) (fun a b => ?_) fun a b => ?_
    · convert map_dvd j (cong1 g hg a b) using 1
      · simp
      · rw [map_sub, ← AlgHom.comp_apply j (integersToTateAlgebra E m), hj]; rfl
    · rw [hU, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, add_sub_add_left_eq_sub,
        Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
      exact Dvd.intro _ rfl
  · obtain ⟨E', le', x', hE2, hx, h0, -⟩ := sep a ha
    have hx' : (x'.comp j).comp (integersToTateAlgebra E m) = inc le' := by rw [AlgHom.comp_assoc, hj, hx]
    have hO' : Coef p (OE E') := (nat.fin E' hE2).1
    obtain ⟨δx, ovx, -⟩ := (L5 _ E n _ _ δ1 hA1).map _ (x'.comp j) _ hO' hx'
    have actx : IsKummerExpEquivariant δx (x.N.map (mx (inc le')).B) H (psh (x'.comp j).toRingHom ρ1) := by
      have := isKummerExpEquivariant_baseChange hE hC act1 nil1 (x'.comp j) ovx
      rwa [map_mx_map_mx_of_comp_eq hx'] at this
    have galx : GalN δx (x.N.map (mx (inc le')).B) x.N₀ (psh (x'.comp j).toRingHom ρ1) := by
      have := galN_map_of_over hE hC hA1 hO' gal1 (x'.comp j) ovx
      rwa [map_mx_map_mx_of_comp_eq hx'] at this
    refine ⟨E', le', x', hE2, hx, h0, likeN_invariant_conj (hP E E' le' n H _ x δx _ hH hE2 actx
      (hom_psh _ hom1) galx).2
      (Matrix.GeneralLinearGroup.map ((OE E').val.toRingHom.comp x'.toRingHom) U⁻¹) fun g => ?_⟩
    simp only [toL, psh, map_mul, map_inv, inv_inv]
    rfl
  · have hp1 : IsUnit (p : C₁) := by simpa using hp.map φ
    obtain ⟨q', hq⟩ := ext C₁ q hp1
    obtain ⟨v, hv⟩ := hp1
    have hq' : ∀ z, q' (i z) = q z := RingHom.congr_fun hq
    have e' : ∀ z, φ (oB z) = q (o z) := RingHom.congr_fun e
    choose lf hlf using sj
    let t : Fin (m + n * n) → C₁ := Fin.addCases (fun l => q' (d l)) fun l =>
      v⁻¹.val ^ (k' + 1) * q' (cc (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2 -
        i (o (y' (cc (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2))))
    have yo : ∀ z, y' (i (o z)) = z := fun z => by
      rw [← AlgHom.comp_apply y' i, hi, ← AlgHom.comp_apply y o, th.sec]; rfl
    obtain ⟨F, F1, F2, F3⟩ := ex B oB (fun l => lf (t l)) hp fun l => by
      obtain ⟨M, hM⟩ : IsNilpotent (t l) := by
        refine Fin.addCases (fun l => ?_) (fun l => ?_) l
        · simpa [t] using (nil _ (yd l)).map q'
        · simp only [t, Fin.addCases_right]
          exact (Commute.all _ _).isNilpotent_mul_left ((nil _ (by rw [map_sub, yo, sub_self])).map q')
      exact IsNilpotent.of_pow (nl _ (by rw [map_pow, hlf, hM]))
    have F1' : ∀ z, F (integersToTateAlgebra E _ z) = oB z := RingHom.congr_fun F1
    have key : φ.comp (F.comp j.toRingHom) = q'.comp ((RingHom.id C').comp f.toRingHom) := by
      have e2 : φ.comp oB = q'.comp (i.comp o).toRingHom := RingHom.ext fun z => (e' z).trans (hq' _).symm
      refine uq1 C₁ (φ.comp oB) _ _ ⟨v, hv⟩ (RingHom.ext fun z => ?_) (RingHom.ext fun z => ?_)
        (bdd_comp F3 φ _) (e2 ▸ bdd_comp (bdd_fin ff (i.comp o)) q' _) fun l => ?_
      · exact congrArg φ ((congrArg F (AlgHom.congr_fun hj z)).trans (F1' z))
      · exact (congrArg q' (AlgHom.congr_fun hf z)).trans (RingHom.congr_fun e2 z).symm
      · change φ (F (j _)) = q' (f _)
        rw [js, F2, hlf, fs']; simp [t]
    refine ⟨F, F1, F3, fun g hg => ?_⟩
    have eU : v.val ^ k' • (Matrix.GeneralLinearGroup.map (φ.comp F) U).val = cc.map q' := by
      change _ • U.val.map _ = _
      ext a b
      have h1 := congrArg (fun z => q' (i (o z))) (congrFun (congrFun hcc a) b)
      have h2 : v.val ^ (k' + 1) * v⁻¹.val ^ (k' + 1) = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
      have h3 : q (o ((1 : Matrix (Fin n) (Fin n) (OE E)) a b)) = φ (F ((1 : Matrix (Fin n) (Fin n) (Tate E (m + n * n))) a b)) := by
        rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
      simp only [hU, Z, Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply, smul_eq_mul, map_add,
        map_mul, map_pow, map_natCast, RingHom.comp_apply, Matrix.of_apply, F1', F2, hlf, e', t,
        Fin.addCases_right, Equiv.symm_apply_apply, map_sub, hq', h3, ← hv] at h1 ⊢
      linear_combination -h1 + (q' (cc a b) - q (o (y' (cc a b)))) * h2
    have t1 := congrArg (·.map q') (tw g hg)
    simp only [Matrix.map_mul, ← eU, Matrix.mul_smul, Matrix.smul_mul] at t1
    have t2 := smul_cancel (v.isUnit.pow k').mem_nonZeroDivisors t1
    simp only [psh, map_mul, map_inv]
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    refine Units.ext (Eq.trans ?_ (t2.trans ?_))
    · rw [Units.val_mul]; congr 1; ext a b; exact RingHom.congr_fun key _
    · rw [Units.val_mul]; congr 1; ext a b; exact hq' _
end SemistableCompatibility
end
section

namespace SemistableCompatibility

theorem famSt_blockC (hE : ∀ (p : ℕ) [Fact p.Prime], T.NilpotentExpLaws p) (hC : ∀ (p : ℕ) [Fact p.Prime], T.LogCocycleLaws p)
    (hI : ∀ (p : ℕ) [Fact p.Prime], T.PeriodInvariants₂ p) (hSq : ∀ (p : ℕ) [Fact p.Prime], T.SqP p)
    (hInt : ∀ (p : ℕ) [Fact p.Prime], T.SemistableIntegralPeriods p) (hN : ∀ (p : ℕ) [Fact p.Prime], T.SemistableRepLaws p)
    (hW : ∀ (p : ℕ) [Fact p.Prime], T.WeilDeligneLaws p) (hR : ∀ (p : ℕ) [Fact p.Prime], T.MonodromyDatumPoints p)
    (hSS : ∀ (p : ℕ) [Fact p.Prime], T.SStMax p) (hWD : ∀ (p : ℕ) [Fact p.Prime], T.WeilDeligneOfPeriodMatrix p)
    (hG : ∀ (p : ℕ) [Fact p.Prime], T.TwistedDatumGaloisAction p) (hCl : T.ClJ) : T.FamSt :=
  have hLoc : ∀ (p : ℕ) [Fact p.Prime], T.BoundedMonodromyLocalStructure p := fun p _ =>
    locC_of_famC_fPtC_artC (hE p) (hC p) (fixedMonodromyDeformationAdmissible_of_laws (hE p) (hC p) (hG p)) (fixedMonodromyFamilyPoints_of_laws (hE p) (hI p) (hSS p) (hW p) (hR p))
      (artinian_statement_of_jordan_lifting (hE p) (hC p) (hI p) (hWD p) (monodromyJordanConjugacy_of_weilDeligneLaws (hW p)) nilIdealJordanLifting_holds (hW p))
  have hA := SemistableLocalTheory.all hN
  famSt (smJ_of hLoc hN hW hSq hInt hCl) uMin dilation_property (fun p _ => change_of_lattice_family_swissCheese (hN p)) hA.1 hA.2.1 hA.2.2 hCl hN hW

theorem semistableLinksAtPRefined_of_purityLaws (hE : ∀ (p : ℕ) [Fact p.Prime], T.NilpotentExpLaws p) (hC : ∀ (p : ℕ) [Fact p.Prime], T.LogCocycleLaws p)
    (hI : ∀ (p : ℕ) [Fact p.Prime], T.PeriodInvariants₂ p) (hSq : ∀ (p : ℕ) [Fact p.Prime], T.SqP p)
    (hInt : ∀ (p : ℕ) [Fact p.Prime], T.SemistableIntegralPeriods p) (hN : ∀ (p : ℕ) [Fact p.Prime], T.SemistableRepLaws p)
    (hW : ∀ (p : ℕ) [Fact p.Prime], T.WeilDeligneLaws p) (hR : ∀ (p : ℕ) [Fact p.Prime], T.MonodromyDatumPoints p)
    (hSS : ∀ (p : ℕ) [Fact p.Prime], T.SStMax p) (hWD : ∀ (p : ℕ) [Fact p.Prime], T.WeilDeligneOfPeriodMatrix p)
    (hG : ∀ (p : ℕ) [Fact p.Prime], T.TwistedDatumGaloisAction p) (hCl : T.ClJ) (hReg : T.BoxReg) (hTan : T.SemistableGenericTangentBound)
    (hPu : ∀ (p : ℕ) [Fact p.Prime], T.PurityLaws p) : T.SemistableLinksAtPRefined :=
  semistableLinksAtPRefined_of_laws (EichlerShimuraIwahori.boxSLaw hCl hReg hTan)
    (famSt_blockC hE hC hI hSq hInt hN hW hR hSS hWD hG hCl) hPu

end SemistableCompatibility

end
