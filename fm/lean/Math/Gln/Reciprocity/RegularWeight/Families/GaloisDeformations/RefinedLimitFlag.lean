import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.FrobeniusFlagConjugation
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.RefinedBlockLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.RamifiedExtension
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.BlockCompoundMatrix
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.LocalLimitInvariance
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.LimitConjugation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RefinementsAtP.ExtensionContainingConjugates
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.ConjugationConditions
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.Main
import Gln.Reciprocity.RegularWeight.Families.WeightChange.FramedBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.BlockConjugation
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.GaloisPointData
import Gln.Reciprocity.RegularWeight.Families.WeightChange.DiscDensity
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.ConjugateDecompositionGroups
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.TransportAtPlace
import Gln.Reciprocity.RegularWeight.Families.LocalDatum.PlaceProperties
import Gln.Reciprocity.RegularWeight.Families.ClassicalModules.StandardLattice
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.DecompositionRestriction
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.Integrality
import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.PermutationPath
import Gln.Reciprocity.RegularWeight.Families.WeightSteps.StepRing
section

open scoped Matrix
open PadicHodge

noncomputable section
namespace ChangeOfWeight
namespace FlagConjugationIdentification
variable {p : ℕ} [Fact p.Prime]

theorem identB_aux : ChangeOfWeight.T.IdentB p := by
  intro n₀ m c S H C H' f T π ρ ρ₂ x₂ w₁ a hS hH' hop hRD hEmb hβ hρ₂ hSSt2 hne h0 hL
  obtain ⟨β, hβ⟩ := hβ
  obtain ⟨E', hE', ρ₁, ρ', β₁, β', h1, h2, wt, wt', hR1, hR', -, hlim⟩ := hL
  obtain ⟨E₀, hE₀, hB⟩ := SemistableCompatibility.FiniteExtContainingConjugates.exists_big hop
  have hle : E' ≤ E' ⊔ E₀ := le_sup_left
  have hBig : PeriodModule.Big H' (E' ⊔ E₀) := ConjugateRefinedLimit.big_mono le_sup_right hB
  obtain ⟨M₀, hM₀, hI⟩ := SemistableCompatibility.BlockE.idFin p (E' ⊔ E₀) H' f (n₀ * m) (n₀ * m) T π hBig hEmb
  have hSpt : SSt H' (S.pt C 0) := (hS.adm 0 (Nat.zero_le 1) H' hH' hop f hRD).1
  have hc1 : ∀ g ∈ H', toL (ConjugateRefinedLimit.extendCoeffGL hle ρ₁) g = (β₁⁻¹ * β) * S.pt C 0 g * (β₁⁻¹ * β)⁻¹ := fun g hg =>
    Units.ext (by
      rw [Units.val_mul, Units.val_mul]
      exact ConjugateRefinedLimit.eq_conj_of_common_intertwiner (ρ g) _ _ β₁ β (h1 g hg) (hβ g hg))
  have hc2 : ∀ g ∈ H', toL (ConjugateRefinedLimit.extendCoeffGL hle ρ') g = (β'⁻¹ * 1) * x₂ g * (β'⁻¹ * 1)⁻¹ := fun g hg =>
    Units.ext (by
      rw [Units.val_mul, Units.val_mul]
      exact ConjugateRefinedLimit.eq_conj_of_common_intertwiner (ρ₂ g) _ _ β' 1 (h2 g hg) (by rw [hρ₂ g hg, Units.val_one, Matrix.mul_one, Matrix.one_mul]))
  obtain ⟨Z, hZ⟩ := hI (fun h => (ConjugateRefinedLimit.extendCoeffGL hle ρ₁ h).val) (fun h => (ConjugateRefinedLimit.extendCoeffGL hle ρ' h).val)
    (toL (ConjugateRefinedLimit.extendCoeffGL hle ρ₁)) (toL (ConjugateRefinedLimit.extendCoeffGL hle ρ')) a (ConjugateRefinedLimit.isRep_extendCoeffGL hle hR1)
    (ConjugateRefinedLimit.isRep_extendCoeffGL hle hR') (fun g _ => rfl) (fun g _ => rfl) (semistable_conj_of_isOpen hop _ hc1 hSpt) (semistable_conj_of_isOpen hop _ hc2 hSSt2)
    h0 hne
  obtain ⟨j, hj, n, M, w, s, A', hM, hws, -, -, hLP, hA'⟩ := hlim M₀ hM₀ Z
  have hLP' : Classicality.LimPts H' f T π (n₀ * m) M (PeriodModule.twistedBlockSum n j (fun h => (ConjugateRefinedLimit.extendCoeffGL hle ρ₁ h).val)
      fun h => (ConjugateRefinedLimit.extendCoeffGL hle ρ' h).val) w s A' :=
    NonPolarizableAndCovers.RootsOfUnityFieldCounting.limPts_congr hLP rfl (fun g _ => by
      rw [ConjugateRefinedLimit.twistedBlock_eq_smul_fromBlocks, ConjugateRefinedLimit.twistedBlock_eq_smul_fromBlocks, ConjugateRefinedLimit.extendCoeffGL_map_val, ConjugateRefinedLimit.extendCoeffGL_map_val]) (fun _ _ => rfl)
  have hq : ((p : Qp p) ^ f) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨hFc, hχc⟩ := PeriodModule.LimitUntwisting.cyc_pow (PhiModuleTheory.T.deRhamBasis_laws p) (PeriodModule.cycFAll p) E' hop f n
  have hY : ∀ g ∈ H', (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks
      ((ConjugateRefinedLimit.extendCoeffGL hle ρ₁ g).val) 0 0 (PeriodModule.cyclotomicTwist₂ j (fun h => (ConjugateRefinedLimit.extendCoeffGL hle ρ' h).val) g))).map
      (OE (E' ⊔ E₀)).val = ((epsL g ^ n : (Qp p)ˣ) : Qp p) •
      PeriodModule.twistedBlockSum n j (fun h => (ConjugateRefinedLimit.extendCoeffGL hle ρ₁ h).val) (fun h => (ConjugateRefinedLimit.extendCoeffGL hle ρ' h).val) g :=
    fun g _ => by
      unfold PeriodModule.twistedBlockSum
      rw [PeriodModule.CrystallinePartialProducts.cyclotomicTwist_map_val, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
        one_smul]
  have hL1 := PeriodModule.LimitUntwisting.limPts_shift_weights_of_smul (PhiModuleTheory.T.deRhamBasis_laws p) (EichlerShimuraIwahori.laws_holds p) (Nat.le_add_right _ _) n _
    (zpow_ne_zero _ (inv_ne_zero hq)) _ (fun g _ => hχc g) hFc hY hLP'
  have hL2 := UnitLiftTwistLimit.limPts_A (B := a) hL1 (fun i hi1 hi2 => by
    rw [hA' i hi1 hi2, ← mul_assoc, ← mul_pow, ← mul_zpow, inv_mul_cancel₀ hq, one_zpow, one_pow, one_mul]) h0
  have hF := hZ j hj M (fun δ l => w δ l - n) s hM
    (fun δ δ' hk => ⟨by simp only [(hws δ δ' hk).1], (hws δ δ' hk).2⟩) hL2
  have hF' := hasWeilDeligneFlag_of_conj hop _ hc1 hF
  refine ⟨fun l => a (l.val + 1) / a l.val, ?_, fun i hi => (prod_ratio_telescope a hne h0 i hi).symm⟩
  unfold SemistableCompatibility.IsStableFlagFrobeniusEigenvalues
  convert hF' using 2 with i
  exact prod_ratio_telescope a hne h0 i.val (Nat.lt_succ_iff.1 i.2)

end FlagConjugationIdentification
end ChangeOfWeight
end
end
section

namespace ChangeOfWeight

theorem identBHolds (p : ℕ) [Fact p.Prime] : ChangeOfWeight.T.IdentB p := FlagConjugationIdentification.identB_aux

theorem limAt2OfHolds (p : ℕ) [Fact p.Prime] : ChangeOfWeight.T.LimAt2Of p := by
  intro H f T π m ρ ρ₂ w₁ a hL
  obtain ⟨E', hE', ρ₁, ρ', β, β', h1, -, hL2⟩ := hL
  exact ⟨E', hE', ρ₁, β, h1, ρ', hL2⟩

end ChangeOfWeight
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField
open FramedDeformation (OPt spanAlgebraMapPow)

noncomputable section
namespace ChangeOfWeight
namespace PowerIdealReduction

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem powIdeal_le_max (fd : FiniteDimensional ℚ_[l] E) {ϖ : OE E} (hϖ : ‖(ϖ : Ql l)‖ < 1) {c : ℕ} (hc : 1 ≤ c) :
    spanAlgebraMapPow ϖ c (LocalLiftingRing.integersCompleteLocal E fd).R ≤ maximalIdeal (LocalLiftingRing.integersCompleteLocal E fd).R := by
  unfold FramedDeformation.spanAlgebraMapPow
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact Ideal.pow_mem_of_mem _ ((LocalLiftingRing.integersCompleteLocal E fd).lam ϖ hϖ) c (by omega)

theorem mem_spanAlgebraMapPow_of_le {ϖ : OE E} {c c' : ℕ} (h : c' ≤ c) {z : OE E} (hz : z ∈ spanAlgebraMapPow ϖ c (OE E)) : z ∈ spanAlgebraMapPow ϖ c' (OE E) := by
  unfold FramedDeformation.spanAlgebraMapPow at *
  rw [Ideal.mem_span_singleton] at *
  exact (pow_dvd_pow _ h).trans hz

def pointReductionModPow (A₀ : CompleteNoetherianLocalAlgebra E) (a₀ : OPt A₀) (ϖ : OE E) (N c : ℕ) (hc : c ≤ N) :
    A₀.R ⧸ spanAlgebraMapPow ϖ N A₀.R →ₐ[OE E] OE E ⧸ spanAlgebraMapPow ϖ c (OE E) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ (OE E) (spanAlgebraMapPow ϖ c (OE E))).comp a₀) (by
    intro a ha
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    unfold FramedDeformation.spanAlgebraMapPow at ha ⊢
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, map_pow, AlgHom.commutes, Ideal.mem_span_singleton]
    exact Dvd.dvd.mul_left (pow_dvd_pow _ hc) _)

theorem pointReductionModPow_mk (A₀ : CompleteNoetherianLocalAlgebra E) (a₀ : OPt A₀) (ϖ : OE E) (N c : ℕ) (hc : c ≤ N) (a : A₀.R) :
    pointReductionModPow A₀ a₀ ϖ N c hc (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (a₀ a) := rfl
end

end PowerIdealReduction
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField
open FramedDeformation (OPt spanAlgebraMapPow)

noncomputable section
namespace ChangeOfWeight
namespace PowerIdealReduction

section
variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}

theorem sub_mem_spanAlgebraMapPow_of_mk_eq (I : PatchingInputRecord L n₀ mC l ι E) (c' : ℕ) (h1c : 1 ≤ c') (hcc : c' ≤ I.c) (yS : OPt I.D.R₀)
    (hyS1 : ∀ P : I.D.T, ∀ g ∈ AutomorphyLiftingStatement.loc I.D.F P.1,
      (I.D.ρ (Sum.inl P) g).map I.x₀ = ((I.D.ρ (Sum.inl P) g).map yS).map (algebraMap (OE E) I.Λ.R))
    (hyS3 : ∀ k z, I.yk k z - yS z ∈ spanAlgebraMapPow I.ϖ (I.c + 1) (OE E))
    {Rt : CompleteNoetherianLocalAlgebra E} (v : Rt.R →ₐ[OE E] I.Λ.R) (d₀ : OPt Rt)
    (hvd : ∀ (C : CompleteNoetherianLocalAlgebra E) (s : I.Λ.R →ₐ[OE E] C.R), s.comp I.x₀ = (Algebra.ofId (OE E) C.R).comp yS →
      s.comp v = (Algebra.ofId (OE E) C.R).comp d₀)
    (z : Rt.R) (a' : I.A.R) (ha : Ideal.Quotient.mk _ a' = I.j (v z)) :
    d₀ z - I.a₀ a' ∈ spanAlgebraMapPow I.ϖ c' (OE E) := by
  have fd := I.top.ok.fd
  have hcN : c' ≤ I.N := hcc.trans I.top.cN
  let B : CompleteNoetherianLocalAlgebra E := LocalLiftingRing.A.quotientCompleteLocal (LocalLiftingRing.integersCompleteLocal E fd) (spanAlgebraMapPow I.ϖ c' (OE E)) (powIdeal_le_max fd I.top.unif.1 h1c)
  let s : I.Λ.R →ₐ[OE E] B.R := (pointReductionModPow I.A I.a₀ I.ϖ I.N c' hcN).comp I.j
  have hx : s.comp I.x₀ = (Algebra.ofId (OE E) B.R).comp yS := by
    refine PeriodModule.GlobalCurveFamily.algHom_ext_of_map_family_eq I.top.ok I.top.polarization_condition _ _ fun w g hg => ?_
    rcases w with P | w
    · have e := hyS1 P g hg
      ext i i'
      have e' := congrFun (congrFun e i) i'
      simp only [Matrix.map_apply] at e' ⊢
      rw [AlgHom.comp_apply, e', AlgHom.commutes]
      rfl
    · ext i i'
      simp only [Matrix.map_apply]
      have ep := congrFun (congrFun (I.top.pts (Sum.inr w) g hg).1 i) i'
      have er := congrFun (congrFun (I.top.real w 0 g hg) i) i'
      simp only [Matrix.map_apply] at ep er
      obtain ⟨a₂, ha₂⟩ := Ideal.Quotient.mk_surjective (I.j (I.rt g i i'))
      have hend := (I.top.path.ends g (FramedDeformation.ChainPointScalars.decompositionGroup_le_gal₄ _ _ _ _ hg) i i' a₂ ha₂).1
      show pointReductionModPow I.A I.a₀ I.ϖ I.N c' hcN (I.j (I.x₀ _)) = Ideal.Quotient.mk _ (yS _)
      rw [ep, ← ha₂, pointReductionModPow_mk]
      refine Ideal.Quotient.eq.2 ?_
      have h3 := mem_spanAlgebraMapPow_of_le (show c' ≤ I.c + 1 by omega) (hyS3 0 (I.D.ρ (Sum.inr w) g i i'))
      have h4 := mem_spanAlgebraMapPow_of_le hcN hend
      rw [er] at h3
      have := Ideal.sub_mem _ h3 h4
      rwa [sub_sub_sub_cancel_left] at this
  have e := congrArg (fun f => f z) (hvd B s hx)
  simp only [AlgHom.comp_apply] at e
  change pointReductionModPow I.A I.a₀ I.ϖ I.N c' hcN (I.j (v z)) = Ideal.Quotient.mk _ (d₀ z) at e
  rw [← ha, pointReductionModPow_mk] at e
  exact Ideal.Quotient.eq.1 e.symm
end

end PowerIdealReduction
end ChangeOfWeight
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing
open IwahoriModel (Rank)
open scoped Classical

noncomputable section
namespace ChangeOfWeight

namespace LoAdM

theorem weight_eq_of_limAt {p : ℕ} [hp : Fact p.Prime] {m : ℕ} {R Em Tp : Type} [CommRing R] (Pd : PlacesOverPData p m R Em Tp)
    (hK : PeriodModule.K3B p) (hemb : ∀ v, Classicality.EmbeddingRepresentatives (Pd.H v) (Pd.f v) (Pd.T v) (Pd.π v)) (y : R →+* PadicHodge.Qp p) (Sv : Finset Em)
    (lam w : Em → Fin m → ℤ) (u : Tp → PadicHodge.Qp p) (hB : Pd.BaseAt y Sv lam u)
    (hL : ∀ v, LimAt (Pd.H v) (Pd.f v) (Pd.T v) (Pd.π v) (fun γ => (Pd.ρ v (PadicHodge.res (Pd.j v) γ)).map y) (Pd.hw w v)
      (Pd.aU lam u v)) (v : Pd.V) (δ : PadicHodge.Γ p) (hδ : Pd.em v δ ∈ Sv) : w (Pd.em v δ) = lam (Pd.em v δ) := by
  obtain ⟨E₀, fd, g, IsB, kB, IsA, lo, hi, ρ₀, η₀, wt, ew, β, hBig, hπE, hRp, hBOK, hCr, hew, hcnj, hIsB, hwt⟩ := hB v
  have hK3 := @hK E₀ fd (Pd.H v) (Pd.f v) m g (Pd.T v) (Pd.π v) IsB kB IsA lo hi ρ₀ η₀ wt (Pd.hw w v) ew
    (Pd.aU lam u v) _ β hBig (hemb v) hπE hRp hBOK hCr hew hcnj (hL v)
  let σ : PadicHodge.Sg E₀ := ((δ⁻¹ : PadicHodge.Γ p) : PadicHodge.Qp p →ₐ[ℚ_[p]] PadicHodge.Qp p).comp E₀.val
  have hC : PeriodModule.Cmp δ σ := fun a => rfl
  have hw1 := (hK3.2 δ σ hC ((hIsB δ σ hC).2 hδ)).trans (hwt δ hδ).symm
  funext k
  have := congrFun hw1 k.rev
  simp only [PlacesOverPData.hw, Fin.rev_rev, add_left_inj] at this
  exact this

end LoAdM

theorem badModulesVanishAtBasePoint_of_limits (h1 : Classicality.T.LimitPointConclusion) (h2 : ChangeOfWeight.T.TrLim) (h3 : ∀ (p : ℕ) [Fact p.Prime], ChangeOfWeight.T.LimAt2Of p) :
    ChangeOfWeight.T.GaloisInputAtBasePoint := by
  intro l q hl
  have hA0 := @h1 l q hl
  obtain ⟨n₀, hA2⟩ := hA0
  refine ⟨n₀, ?_⟩
  intro _ E L _ _ U _ Λ 𝒬 ix J S hA _ O' _ LB 𝔇 W ϖ s hSl hAG _ B _ _ _ hB eB D cx Pd C Gl Sv lam w M u 𝒦 z f _ y hsurj heB hlam hBad hIsBad hAnch hu hzf hfu hGal hOk
    hBase
  obtain ⟨Φ, ρ, Θ, N₀, Mf, hcx, hRes, hΘ, hZ, hr, hχ, hβ⟩ := hGal
  by_contra hV
  have hE : EndC W z Φ ρ lam w := hA2 E L U Λ 𝒬 ix J S hA hB O' LB 𝔇 W ϖ s B eB lam w M u 𝒦 z f Φ ρ Θ N₀ Mf hSl
    hAG.fd hAG.coefficientConditions hAG.emb hAG.two hAG.gj hAG.gl hAG.hS hAG.hQ hAG.hix hAG.free hAG.unr hAG.deg hAG.many hAG.iw
    hAG.away hr hAG.loc.hyp (fun e => Ideal.mem_span_singleton.1 (hAG.loc.loc.inSpan e)) hAG.eta hsurj heB
    (fun e => ⟨hlam e, (hBad.2 e).1⟩) hIsBad (fun j => hAnch M j) hu hzf hfu hV hRes hΘ hZ
  choose cj hcj using Gl.pair
  have hDeR : Pd.DeR y := by
    intro v
    obtain ⟨E₀, fd, g, IsB, kB, IsA, lo, hi, ρ₀, η₀, wt, ew, β, hBig, hπE, hRp, hBOK, hCr, hew, hcnj, hIsB, hwt⟩ :=
      hBase v
    exact ⟨E₀, fd, ρ₀, β, hcnj, hRp, fun δ => ⟨wt δ, hBOK.2.2.2.1 δ⟩⟩
  have hL2 := @h2 l q hl n₀ _ E L _ _ U _ Λ 𝒬 ix J S hA _ O' _ LB 𝔇 W ϖ s hSl hAG _ D cx Pd C Gl cj z y Φ ρ lam w hOk
    (hcx ▸ hZ.base.2.2.2) hcx hcj hχ hβ hDeR hE
  obtain ⟨⟨e, heS, hne⟩, -⟩ := hBad
  have hmemE : e ∈ {e' | W.LA.pl (W.D.em e') = C.pv (C.pv.symm (W.LA.pl (W.D.em e)))} :=
    (C.pv.apply_symm_apply _).symm
  obtain ⟨δ, -, hδe⟩ := (C.em (C.pv.symm (W.LA.pl (W.D.em e)))).surjOn hmemE
  have hδS : Pd.em (C.pv.symm (W.LA.pl (W.D.em e))) δ ∈ Sv := by rw [hδe]; exact heS
  have key := LoAdM.weight_eq_of_limAt Pd (@PeriodModule.k3B_holds l hl) hOk.emb y Sv lam w _ hBase
    (fun v => @h3 l hl _ _ _ _ _ _ _ _ _ (hL2 v)) _ δ hδS
  rw [hδe] at key
  exact hne key

end ChangeOfWeight
end
end
section

open scoped Classical Matrix
open PadicHodge

noncomputable section
namespace ChangeOfWeight

theorem identPHolds (p : ℕ) [Fact p.Prime] (h1 : ChangeOfWeight.T.IdentB p) (h2 : ChangeOfWeight.T.AllowedSwapPath p) : ChangeOfWeight.T.IdentP p := by
  intro n₀ mC c K R Em Tp _ Pd cj Hv Cv St k₀ lam w y u u₀ hk0 hPl hconj hP hπ htU1 htU2 htU3 hMul hu hLim hOrd
  have hx2 : ∀ v, ∃ x₂ : LRep p (n₀ * mC), SSt (Pd.H v) x₂ ∧
      ∀ γ ∈ Pd.H v, (((Pd.ρ (cj v) (PadicHodge.res (Pd.j v) γ)).map y)⁻¹)ᵀ = (x₂ γ).val := by
    intro v
    obtain ⟨hPe, hmax, hind⟩ := hP v
    have hind' : PadicHodge.Ind (Pd.j (cj v)) (Pd.P v) := hPe ▸ (hP (cj v)).2.2
    obtain ⟨γ₀, hγ⟩ := LarsenPink.exists_gal hmax hind hind'
    obtain ⟨β, hβ⟩ := hconj (cj v)
    have hK := hPl (cj v)
    have hA := (hK.1.ok k₀).adm 0 (Nat.zero_le 1) (Pd.H (cj v)) hK.2.1 hK.2.2.op (Pd.f (cj v)) hK.2.2.rd
    unfold SemistableCompatibility.IsStableFlagFrobeniusEigenvalues SemistableCompatibility.IsSemistableWithWeilDeligneFlag at hA
    have hres : ∀ g, PadicHodge.res (Pd.j (cj v)) (γ₀ * g * γ₀⁻¹) = PadicHodge.res (Pd.j v) g := fun g => by
      rw [LarsenPink.res_conj hγ]; congr 1; group
    have hmem : ∀ g ∈ Pd.H v, γ₀ * g * γ₀⁻¹ ∈ Pd.H (cj v) := by
      intro g hg
      simp only [PlacesOverPData.H, PadicHodge.localGaloisComap, Subgroup.mem_comap] at hg ⊢
      rw [hres, hPe]; exact hg
    refine LoAdM.dualSSt _ _ (hPl v).2.2.op _ hA.1 γ₀ hmem _ β fun g hg => ?_
    have := hβ _ (hmem g hg)
    rwa [hres] at this
  choose x₂ hx₂ using hx2
  have key : ∀ v, ∃ α : Fin (n₀ * mC) → PadicHodge.Qp p, SemistableCompatibility.IsStableFlagFrobeniusEigenvalues (Pd.H v) (Pd.f v) ((St v k₀).pt (Cv v) 0) α ∧
      ∀ i ≤ n₀ * mC, Pd.aU lam u v i = ∏ l : Fin (n₀ * mC), if l.val < i then α l else 1 := by
    intro v
    obtain ⟨hK, hle, hE⟩ := hPl v
    exact h1 n₀ mC c (St v k₀) (Hv v) (Cv v) (Pd.H v) (Pd.f v) (Pd.T v) (Pd.π v)
      (fun γ => (Pd.ρ v (PadicHodge.res (Pd.j v) γ)).map y)
      (fun γ => (((Pd.ρ (cj v) (PadicHodge.res (Pd.j v) γ)).map y)⁻¹)ᵀ) (x₂ v) (Pd.hw w v) (Pd.aU lam u v)
      (hK.ok k₀) hle hE.op hE.rd hE (hconj v) (hx₂ v).2 (hx₂ v).1
      (fun i _ => LoAdM.aU_ne_zero Pd lam u hπ hu v i) (LoAdM.aUzero Pd lam u hMul v) (hLim v)
  choose α hα using key
  have hαne : ∀ v l, α v l ≠ 0 := by
    intro v l
    have h := LoAdM.aU_ne_zero Pd lam u hπ hu v (l.val + 1)
    rw [(hα v).2 (l.val + 1) l.isLt] at h
    have := Finset.prod_ne_zero_iff.1 h l (Finset.mem_univ _)
    simpa using this
  exact h2 (n₀ * mC) R Em Tp Pd lam α (fun v l => (St v k₀).twistedFrobeniusEigenvalue 0 l ^ Pd.f v) u u₀ hπ htU1 htU2 htU3 hαne
    (fun v => (hPl v).1.admissibleOrderMovesToFirstStep k₀ hk0 (Pd.H v) (hPl v).2.1 (hPl v).2.2.op (Pd.f v) (hPl v).2.2.rd (α v) (hα v).1)
    ⟨hMul, fun v i hi => by simpa using (hα v).2 i hi⟩ hOrd

end ChangeOfWeight
end
end
section

namespace ChangeOfWeight.RefinedLimit
theorem trLim : ChangeOfWeight.T.TrLim := ChangeOfWeight.trLimHolds ChangeOfWeight.residueFieldCard_holds
theorem identP (p : ℕ) [Fact p.Prime] : ChangeOfWeight.T.IdentP p := ChangeOfWeight.identPHolds p (ChangeOfWeight.identBHolds p) (ChangeOfWeight.swapPath_holds p)
theorem badModulesVanishAtBasePoint_of_endpoint (h : Classicality.T.LimitPointConclusion) : ChangeOfWeight.T.GaloisInputAtBasePoint := ChangeOfWeight.badModulesVanishAtBasePoint_of_limits h trLim fun p _ => ChangeOfWeight.limAt2OfHolds p
theorem plainLim (h : ChangeOfWeight.T.PlainA2) : ChangeOfWeight.T.PlainLim := ChangeOfWeight.plainLimHolds h trLim fun p _ => ChangeOfWeight.limAt2OfHolds p
theorem closed : ChangeOfWeight.T.PlaceLocalFieldTheory ∧ ChangeOfWeight.T.PlaceDataExists ∧ ChangeOfWeight.T.PlaceUniformiserConjugates ∧ ChangeOfWeight.T.DeRhamOfBlockCondition ∧ ChangeOfWeight.T.LowIneq ∧ ChangeOfWeight.T.GalLoc ∧ ChangeOfWeight.T.PatchedRingHasInternalPoints :=
  ⟨ChangeOfWeight.placeLocalFacts_holds, ChangeOfWeight.placeDatum_exists_holds, ChangeOfWeight.placeUniformizer_holds, ChangeOfWeight.deRham_of_holds, ChangeOfWeight.lowIneqHolds, ChangeOfWeight.galLocHolds, ChangeOfWeight.patchedRingHasInternalPoints_holds⟩
end ChangeOfWeight.RefinedLimit
end
section

theorem UnitaryCusps.StepRingEndpoints.stepDimEqHolds : UnitaryCusps.StepRingEndpoints.StepDimEq := by
  intro L _ _ n₀ mC l _ ι E I r b hind heV
  exact ChangeOfWeight.OrbitIndexDimension.stepDim_of I r b hind fun v => (heV v).1
end
section

namespace UnitaryCusps.StepRingEndpoints

theorem vdOfHolds : PathEndCongruence := by
  intro L _ _ n₀ mC l _ ι E I c' h1c hcc yS hyS1 hyS2 hyS3 Rt v d₀ hvd z a' ha
  exact ChangeOfWeight.PowerIdealReduction.sub_mem_spanAlgebraMapPow_of_mk_eq I c' h1c hcc yS hyS1 hyS3 v d₀ hvd z a' ha

end UnitaryCusps.StepRingEndpoints
end
