import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightChains.GaloisDatum
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.TaylorWilesInertia
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.DiagonalBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.CommutatorLimits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.ComplexConjugations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.GlobalData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.BlockConjugation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.FiniteOrbits
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.TangentSpaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.FamiliesAwayFromEll
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace LiftChainLocalSteps
open ChainPointScalars ChainThirdLink ChainExistenceTangent TwC1 TwC2 TwC3

theorem chainY_of (h1 : FramedDeformation.T.TanBd) (h2 : FramedDeformation.T.LinPath) : FramedDeformation.LiftChainLocalSteps.T.ChainY := by
  intro l _ E m D ϖ x c N dp r A Λ t j a₀ a₁ rt x₀ y₀ y₁ Rp ρ f Jp hD hU hc hx hdiv hA h0 h1' hP hrt
    hx₀ hy₀ hL hJ htan hBex hoff
  have hdvd : ϖ ^ c ∣ ϖ ^ N := dvd_of_mul_right_dvd hdiv
  have hJ0 : Jp ≤ RingHom.ker (y₀.comp f) := by
    obtain ⟨B, φB, b, -, -, hJB, -, hb, -⟩ := hBex
    intro w hw
    rw [RingHom.mem_ker, ← hb, AlgHom.comp_apply, RingHom.mem_ker.1 (hJB hw), map_zero]
  have hw := fun P g hg i i' => congr_one_mod_pow_at_finite_places hD hdvd hP hrt hy₀ hL hBex P g hg i i'
  have hx0' : ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map x₀ = rt g := fun v g hg => (hx₀ v g hg).1
  choose hgen σP hσP using hoff
  let σA : D.T → G → BlockMatrix₃ m A.R := fun P => if h : (l : Zb) ∈ P.1 then fun _ => 1 else σP P h
  have hσA : ∀ P (h : (l : Zb) ∉ P.1), σA P = σP P h := fun P h => dif_neg h
  have hlam : ∀ P : D.T, (l : Zb) ∉ P.1 → OneMod (AutomorphyLiftingStatement.loc D.F P.1) (maximalIdealExtension E (OE E)) D.R' :=
    fun P h g hg i i' => by
      have := span_pt a₁ ((hσP P h).2.1 g hg i i')
      rw [Matrix.sub_apply, map_sub, alg_one] at this
      rw [← (hσP P h).2.2.1 g hg]
      exact lam_of (norm_lt hU hc) this
  obtain ⟨ym1, hym1, L1⟩ := link1Y ChainStatements.constantLift_holds ChainStatements.liftSpecialisesIntegral_holds
    (ChainStatements.famLink_holds ChainStatements.mapPreservesLift_holds) ChainStatements.realFam_holds ChainStatements.discDom_holds hD hU hx hdiv hA h0 h1'
    hP hrt hx0' hy₀ hw hL hJ hJ0
  obtain ⟨ym2, hym2, L2⟩ := link2Y ChainStatements.constantLift_holds ChainStatements.liftSpecialisesIntegral_holds
    (ChainStatements.famLink_holds ChainStatements.mapPreservesLift_holds) ChainStatements.discDom_holds σA hD hU hdiv hA hP hrt hx0' hy₀ hw hL hJ hJ0
    (fun P h => by rw [hσA P h]; exact ⟨(hσP P h).1, (hσP P h).2.1, (hσP P h).2.2.1⟩) ym1 hym1
  have L3 := link3Y ChainStatements.mapPreservesLift_holds ChainStatements.constantLift_holds ChainStatements.liftSpecialisesIntegral_holds
    (ChainStatements.famLink_holds ChainStatements.mapPreservesLift_holds) ChainStatements.pSer_holds (ChainStatements.offLin_holds h2) ChainStatements.ptMax_holds h2 σA
    hD hU hx hdiv hA h0 hP hrt hx0' (fun v g hg => (hx₀ v g hg).2) hL hJ hBex
    (fun P h => by rw [hσA P h]; exact ⟨(hσP P h).1, (hσP P h).2.1, (hσP P h).2.2.2.2⟩) ym2 hym2
  have T0 : TanLe D.J (D.dim dp) y₀ := tan_at h1 ChainStatements.lPart_holds hD hL hJ htan (fun _ _ _ => rfl)
    (fun P h => ⟨hlam P h, genB_congr (fun g hg => (hy₀ (Sum.inl P) (inl_off h) g hg).symm) (hgen P h)⟩)
  have T1 : TanLe D.J (D.dim dp) ym1 := tan_at h1 ChainStatements.lPart_holds hD hL hJ htan
    (fun P g hg => hym1 (Sum.inl P.1) g hg)
    (fun P h => ⟨hlam P h, genB_congr
      (fun g hg => ((hym1 (Sum.inl P) g hg).trans (hy₀ (Sum.inl P) (inl_off h) g hg)).symm) (hgen P h)⟩)
  have T2 : TanLe D.J (D.dim dp) ym2 := tan_at h1 ChainStatements.lPart_holds hD hL hJ htan
    (fun P g hg => by
      rw [hym2 (Sum.inl P.1) g hg]
      simp only [secondMiddlePointComponents, Sum.elim_inl, if_pos P.2])
    (fun P h => ⟨hlam P h, genB_congr (fun g hg => by
      rw [hym2 (Sum.inl P) g hg]; simp only [secondMiddlePointComponents, Sum.elim_inl, if_neg h, hσA P h])
      (hσP P h).2.2.2.1⟩)
  exact ⟨T0, .head ⟨T0, L1⟩ (.head ⟨T1, L2⟩ (.single ⟨T2, L3⟩))⟩

end LiftChainLocalSteps
end FramedDeformation

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace PrimePowerMembership
open ChainPointScalars ChainFirstLink

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem algHom_one_apply {R S : Type} [CommRing R] [CommRing S] [Algebra (OE E) R] [Algebra (OE E) S]
    (φ : R →ₐ[OE E] S) (i i' : Fin m ⊕ Fin m) : φ ((1 : BlockMatrix₃ m R) i i') = (1 : BlockMatrix₃ m S) i i' := by
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

theorem l_pow_mem {ϖ : OE E} {c c₁ : ℕ} (hU : Unif ϖ) (h : ‖(l : Ql l)‖ ^ c₁ ≤ ‖(ϖ : Ql l)‖ ^ c)
    {R : Type} [CommRing R] [Algebra (OE E) R] : (l : R) ^ c₁ ∈ spanAlgebraMapPow ϖ c R := by
  have hϖ : (ϖ : Ql l) ≠ 0 := by
    intro h0
    obtain ⟨d, hd⟩ := hU.2 (l : OE E) norm_natCast_coefficientRing_lt_one
    have := congrArg (fun z : OE E => (z : Ql l)) hd
    simp [h0] at this
    exact (Fact.out : l.Prime).ne_zero this
  have hd : ϖ ^ c ∣ (l : OE E) ^ c₁ :=
    dvd_of_norm (by push_cast; exact pow_ne_zero _ hϖ) (by push_cast; simpa [norm_pow] using h)
  have e : (l : R) ^ c₁ = algebraMap (OE E) R ((l : OE E) ^ c₁) := by simp
  rw [e]
  exact algebraMap_mem_spanAlgebraMapPow (by rw [spanAlgebraMapPow_self]; exact Ideal.mem_span_singleton.2 hd)

end PrimePowerMembership
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace LiftChainLink
open ChainPointScalars ChainFirstLink PrimePowerMembership

theorem link (h1 : T.TanBd) : LiftChainLocalSteps.T.LinkOverEll := by
  intro l _ E m D ϖ c N dp c₁ r A Λ j a₀ a₁ rt x₀ y y' Rp ρ f Jp hD hU hcN hl hP hrt hx₀ hy hR hL hJ hT hF
  have fd := hD.fd
  have hdvd : ϖ ^ c ∣ ϖ ^ N := pow_dvd_pow ϖ hcN
  refine ⟨?_, ?_⟩
  · rw [hJ]
    exact h1 l E m D Rp ρ f Jp dp y hD hL (fun P hP => ⟨(hR P hP).1, genB_congr
      (fun g hg => ((hy (Sum.inl P) (fun P' h => by obtain rfl := Sum.inl.inj h; exact hP) g hg).1).symm)
      (hR P hP).2⟩) hT
  obtain ⟨B, φ, b, b', hBd, hJB, hOne, hb, hb'⟩ := hF
  let σ : FramedPlace D.F D.T → G → BlockMatrix₃ m B.R :=
    Sum.elim (fun P => if h : (l : Zb) ∈ P.1 then fun g => (ρ ⟨P, h⟩ g).map φ
      else fun g => (D.R' g).map (algebraMap (OE E) B.R))
      (fun _ g => (D.R' g).map (algebraMap (OE E) B.R))
  have hlocL : ∀ P : D.T, ∀ g ∈ dgp D.F D.T D.c (Sum.inl P), g ∈ AutomorphyLiftingStatement.loc D.L P.1 := fun P g hg => by
    rw [← loc_eq D hD P.1 P.2]; exact hg
  have hLft : ∀ v, IsContinuousLift D.pol D.L D.a D.R' (dgp D.F D.T D.c v) B (σ v) := by
    rintro (P | v)
    · by_cases h : (l : Zb) ∈ P.1
      · simp only [σ, Sum.elim_inl, dif_pos h]
        show IsContinuousLift D.pol D.L D.a D.R' (AutomorphyLiftingStatement.loc D.F P.1) B _
        rw [loc_eq D hD P.1 P.2]
        exact ChainStatements.mapPreservesLift_holds l E m D.pol D.L D.a D.R' _ Rp B (ρ ⟨P, h⟩) φ (hL.1.1 ⟨P, h⟩)
      · simp only [σ, Sum.elim_inl, dif_neg h]
        exact ChainStatements.constantLift_holds l E m D.pol D.L D.a D.R' D.R' _ B fd (isIntegralLift_mono hD.lift (decompositionGroup_le_gal₄ _ _ _ _))
    · exact ChainStatements.constantLift_holds l E m D.pol D.L D.a D.R' D.R' _ B fd (isIntegralLift_mono hD.lift (decompositionGroup_le_gal₄ _ _ _ _))
  let e : A.R →ₐ[OE E] B.R := (Algebra.ofId _ B.R).comp a₀
  have e1 : ∀ b₀ : OPt B, b₀.comp e = a₀ := fun b₀ => by ext w; simp [e]
  have hRc : ∀ g ∈ Gal D.F, ∀ i i' (s : A.R), Ideal.Quotient.mk _ s = j (rt g i i') →
      ((D.R' g).map (algebraMap (OE E) B.R)) i i' - e s ∈ spanAlgebraMapPow ϖ c B.R := fun g hg i i' s hs => by
    have := algebraMap_mem_spanAlgebraMapPow (R := B.R) (hP.ends g hg i i' s hs).1
    rw [map_sub] at this
    exact spanAlgebraMapPow_le_of_dvd hdvd this
  have := ChainStatements.famLink_holds ChainStatements.mapPreservesLift_holds l E m D ϖ c N A Λ B j rt x₀ Rp ρ f Jp e φ σ b b' y y'
    hD hU hdvd hL hJ hBd (l_ne_of_pt b) hJB hLft hx₀ ?_ ?_ ?_
  · rwa [e1, e1] at this
  · intro P g hg
    simp only [σ, Sum.elim_inl, dif_pos P.2]
  · rintro (P | v) g hg i i' s hs
    · have hg' := decompositionGroup_le_gal₄ _ _ _ _ hg
      by_cases h : (l : Zb) ∈ P.1
      · obtain ⟨-, -, k2, -⟩ := one_cong hP hg' (hrt P g hg) i i'
        have h6 := spanAlgebraMapPow_le_of_dvd (R := B.R) hdvd (map_mem_spanAlgebraMapPow₂ e (k2 s hs))
        rw [map_sub, algHom_one_apply] at h6
        have h5 := hOne ⟨P, h⟩ g (hlocL P g hg) i i'
        rw [Matrix.sub_apply] at h5
        have h5' := (Ideal.span_singleton_le_iff_mem _).2 (l_pow_mem hU hl) h5
        have := sub_mem h5' h6
        rw [sub_sub_sub_cancel_right] at this
        simpa [σ, dif_pos h] using this
      · simp only [σ, Sum.elim_inl, dif_neg h]
        exact hRc g hg' i i' s hs
    · exact hRc g (decompositionGroup_le_gal₄ _ _ _ _ hg) i i' s hs
  · rintro (P | v) g hg
    · by_cases h : (l : Zb) ∈ P.1
      · simp only [σ, Sum.elim_inl, dif_pos h]
        exact ⟨by rw [← map_comp', hb, map_comp', hL.2 ⟨P, h⟩ g (hlocL P g hg)],
          by rw [← map_comp', hb', map_comp', hL.2 ⟨P, h⟩ g (hlocL P g hg)]⟩
      · have hv := hy (Sum.inl P) (fun P' h' => by obtain rfl := Sum.inl.inj h'; exact h) g hg
        simp only [σ, Sum.elim_inl, dif_neg h]
        rw [hv.1, hv.2, map_alg_pt, map_alg_pt]; exact ⟨rfl, rfl⟩
    · have hv := hy (Sum.inr v) (fun P' h' => by cases h') g hg
      simp only [σ, Sum.elim_inr]
      rw [hv.1, hv.2, map_alg_pt, map_alg_pt]; exact ⟨rfl, rfl⟩

end LiftChainLink
end FramedDeformation
end
end
section

namespace FramedDeformation
namespace LiftChainLocalSteps

theorem linkOverEll_of_tangentBound (h1 : FramedDeformation.T.TanBd) : FramedDeformation.LiftChainLocalSteps.T.LinkOverEll := LiftChainLink.link h1

end LiftChainLocalSteps
end FramedDeformation

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation
namespace TwS0

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

def comp (D : GlobalLiftingData l E m) : FramedPlace D.F D.T → G → BlockMatrix₃ m (OE E)
  | Sum.inl _ => fun _ => 1
  | Sum.inr _ => D.R'

theorem uniformiser_pow_ne_zero {ϖ : OE E} (hU : Unif ϖ) (d : ℕ) : ((ϖ ^ d : OE E) : Ql l) ≠ 0 := by
  have h0 : ϖ ≠ 0 := by
    rintro rfl
    have h := zero_dvd_iff.1 (hU.2 (l : OE E) LocalLiftingRing.norm_natCast_coefficientRing_lt_one)
    have h' : ((l : OE E) : Ql l) = 0 := by rw [h]; rfl
    exact LocalLiftingRing.l_ne (by simpa using h')
  intro h
  exact pow_ne_zero d h0 (by exact_mod_cast h)

theorem mem_span_uniformiser_pow {ϖ : OE E} (hU : Unif ϖ) (d : ℕ) {o : OE E}
    (h : ‖(o : Ql l)‖ ≤ ‖(ϖ : Ql l)‖ ^ d) : o ∈ Ideal.span {ϖ ^ d} :=
  Ideal.mem_span_singleton.2 (LocalLiftingRing.dvd_of_norm (uniformiser_pow_ne_zero hU d) (by simpa [norm_pow] using h))

theorem isIntegralLift_mono₂ {pol : Prop} {L : Fld} {a : G → OE E} {r₀ r : G → BlockMatrix₃ m (OE E)} {H H' : Subgroup G}
    (h : IsIntegralLift pol L a r₀ H r) (hH : H' ≤ H) : IsIntegralLift pol L a r₀ H' r :=
  ⟨⟨fun x hx y hy => h.gh.hom x (hH hx) y (hH hy), h.gh.one, fun g hg => h.gh.ev g (hH hg),
    fun g hg => h.gh.od g (hH hg), fun hp g hg => h.gh.orth hp g (hH hg)⟩,
   fun ε hε => let ⟨N, hN, hN'⟩ := h.cont ε hε; ⟨N, hN, fun g hg => hN' g (hH hg)⟩,
   fun g hg => h.red g (hH hg)⟩

theorem isIntegralLift_one (D : GlobalLiftingData l E m) (hOk : D.Ok) (hp : ¬ D.pol) (P : Ideal Zb) (hP : P ∈ D.T)
    (hR : ∀ g ∈ AutomorphyLiftingStatement.loc D.F P, ∀ s t, ‖(((D.R' g - 1) s t : OE E) : Ql l)‖ < 1) :
    IsIntegralLift D.pol D.L D.a D.R' (AutomorphyLiftingStatement.loc D.F P) (fun _ => 1) := by
  refine ⟨⟨fun _ _ _ _ => (mul_one 1).symm, rfl, fun g _ _ => ⟨?_, ?_⟩,
    fun g hg hg' => absurd (hOk.split P hP hg) hg', fun h => (hp h).elim⟩, ?_, ?_⟩
  · ext i j; simp [Matrix.toBlocks₁₂]
  · ext i j; simp [Matrix.toBlocks₂₁]
  · intro ε hε
    obtain ⟨N, hN, -⟩ := hOk.lift.cont ε hε
    exact ⟨N, hN, fun _ _ _ i j => by simp [hε.le]⟩
  · intro g hg i j
    have e : ((1 : BlockMatrix₃ m (OE E)) i j - D.R' g i j) = -((D.R' g - 1) i j) := by
      simp [Matrix.sub_apply]
    rw [e]
    simpa [norm_neg, norm_sub_rev] using hR g hg i j

end TwS0
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation
namespace TwSMain

theorem pointNearStepPoints₂ : LiftChainLocalSteps.T.PointNearStepPoints := by
  intro l _ E m D B M ϖ d c₁ Λ x₀ rt Ks yk hOk hp hd hU hOut hM hR hrt hx₀ hyk hykl hlc
  let S := integersCompleteLocal E hOk.fd
  have hTM : ∀ P : D.T, AutomorphyLiftingStatement.loc D.F P.1 ≤ Gal M := fun P =>
    hM P.1 (hOk.reps.1 P.1 P.2) fun hoff =>
      ((hOut P.1 (hOk.reps.1 P.1 P.2)).2 hoff) P.1 P.2 ⟨1, one_mem _, (one_smul _ _).symm⟩
  have hϖ : ‖((ϖ : OE E) : Ql l)‖ ^ d < 1 := pow_lt_one₀ (norm_nonneg _) hU.1 hd.ne'
  let σ : FramedPlace D.F D.T → G → BlockMatrix₃ m S.R := fun v g => (TwS0.comp D v g).map (algebraMap (OE E) S.R)
  have hσe : ∀ v g, σ v g = TwS0.comp D v g := fun v g => by ext i j; rfl
  have hσO : ∀ v, IsIntegralLift D.pol D.L D.a D.R' (dgp D.F D.T D.c v) (TwS0.comp D v) := by
    rintro (P | w)
    · exact TwS0.isIntegralLift_one D hOk hp P.1 P.2 fun g hg s t => (hR g (hTM P hg) s t).trans_lt hϖ
    · exact TwS0.isIntegralLift_mono₂ hOk.lift (Subgroup.zpowers_le.2 (D.c w).2)
  have hσ : ∀ v, IsContinuousLift D.pol D.L D.a D.R' (dgp D.F D.T D.c v) S (σ v) := fun v =>
    ChainStatements.constantLift_holds _ _ _ _ _ _ _ _ _ S hOk.fd (hσO v)
  obtain ⟨yS, hyS, -⟩ := hOk.locR.2 S σ hσ
  let yT : OPt D.R₀ := yS
  have hT1 : ∀ P : D.T, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, (D.ρ (Sum.inl P) g).map yT = 1 := fun P g hg =>
    (hyS (Sum.inl P) g hg).trans (hσe _ _)
  refine ⟨yT, fun P g hg => ?_, hT1, fun k x => ?_⟩
  · rw [hx₀ (Sum.inl P) g hg, hrt P g hg, hT1 P g hg]
    exact (Matrix.map_one _ (map_zero _) (map_one _)).symm
  have hle : spanAlgebraMapPow ϖ d S.R ≤ maximalIdeal S.R := by
    rw [spanAlgebraMapPow, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.pow_mem_of_mem _ (S.lam ϖ hU.1) d hd
  let Q := LocalLiftingRing.A.quotientCompleteLocal S (spanAlgebraMapPow ϖ d S.R) hle
  let π : S.R →ₐ[OE E] Q.R := Ideal.Quotient.mkₐ (OE E) (spanAlgebraMapPow ϖ d S.R)
  have hπ : ∀ u w : S.R, π u = π w ↔ u - w ∈ spanAlgebraMapPow ϖ d S.R := fun u w => Ideal.Quotient.eq
  have hpw : spanAlgebraMapPow ϖ d S.R = Ideal.span {ϖ ^ d} := rfl
  have hcong : ∀ v, ∀ g ∈ dgp D.F D.T D.c v, ∀ i j,
      ((D.ρ v g).map (yk k)) i j - TwS0.comp D v g i j ∈ Ideal.span {ϖ ^ d} := by
    rintro (P | w) g hg i j
    · by_cases hl : (l : Zb) ∈ P.1
      · have hg' : g ∈ AutomorphyLiftingStatement.loc D.L P.1 :=
          Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, hOk.split P.1 P.2 hg⟩
        have h1 := hykl k ⟨P, hl⟩ g hg' i j
        have hsub : Ideal.span {(l : OE E) ^ c₁} ≤ Ideal.span {ϖ ^ d} :=
          Ideal.span_le.2 (Set.singleton_subset_iff.2 (TwS0.mem_span_uniformiser_pow hU d (by simpa [norm_pow] using hlc)))
        simpa [TwS0.comp, Matrix.sub_apply] using hsub h1
      · rw [hyk k (Sum.inl P) (fun P' h => by obtain rfl := Sum.inl_injective h; exact hl) g hg]
        simpa [TwS0.comp, Matrix.sub_apply] using TwS0.mem_span_uniformiser_pow hU d (hR g (hTM P hg) i j)
    · rw [hyk k (Sum.inr w) (fun _ h => by cases h) g hg]; simp [TwS0.comp]
  let y' : D.R₀.R →ₐ[OE E] S.R := yk k
  let yS' : D.R₀.R →ₐ[OE E] S.R := yS
  have h12 : π.comp y' = π.comp yS' := by
    refine LocalHomUniqueness.loc_uniq hOk.locR Q (fun v g => (σ v g).map π)
      (fun v => ChainStatements.mapPreservesLift_holds _ _ _ _ _ _ _ _ _ _ _ _ (hσ v)) _ _ (fun v g hg => ?_)
      (fun v g hg => by rw [LocalHomUniqueness.map_comp, hyS v g hg])
    rw [LocalHomUniqueness.map_comp]
    ext i j
    show π _ = π _
    rw [hπ, hσe, hpw]
    exact hcong v g hg i j
  have := congrArg (fun h => h x) h12
  exact (hπ _ _).1 this

end TwSMain

namespace LiftChainLocalSteps
theorem pointNearStepPoints_holds : T.PointNearStepPoints := TwSMain.pointNearStepPoints₂
end LiftChainLocalSteps
end FramedDeformation

end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace TwWSt

def TangentBoundOverField {l : ℕ} [Fact l.Prime] {m : ℕ} (E : Cf l) (C : LocalRepCondition l m) (k : Fld) (P : Ideal Zb) (σ : Rep m (Ol l)) (t : ℕ) :
    Prop :=
  ∀ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep m R.R) (I : Ideal R.R) (y : Pt R), PerfectRingCohomology.UniversalLiftingRingData k P E (fun _ => 1) R ρ →
    (∀ (x : Pt R) σ', IsPt (AutomorphyLiftingStatement.loc k P) ρ (x : R.R →+* Ql l) σ' → (x ∈ V R I ↔ C k P σ')) →
    IsPt (AutomorphyLiftingStatement.loc k P) ρ (y : R.R →+* Ql l) σ → Module.finrank (Ql l) (Tan R (van R (V R I)) y) ≤ m ^ 2 + t

def BlkTan {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} (L' : Fld) {ι : Type} (P : ι → Ideal Zb) (Rp : CompleteNoetherianLocalAlgebra E)
    (ρ : ι → G → BlockMatrix₃ m Rp.R) (C : LocalRepCondition l m) (t : ι → ℕ) (y : OPt Rp) : Prop :=
  ∀ i, ∃ σ₁ σ₂ : Rep m (Ol l), (∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (gen σ₁ g).val = ((ρ i g).map y.pt).toBlocks₁₁ ∧
    (gen σ₂ g).val = ((ρ i g).map y.pt).toBlocks₂₂) ∧ TangentBoundOverField E C L' (P i) σ₁ (t i) ∧ TangentBoundOverField E C L' (P i) σ₂ (t i)

def LocalConditionIdealExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (L' : Fld) (r' : G → BlockMatrix₃ m (Ql l)) (C : LocalRepCondition l m) (E : Cf l)
  (ι : Type) [Fintype ι] (P : ι → Ideal Zb) (a₀ : G → OE E) (r'₀ : G → BlockMatrix₃ m (OE E)) (Rp : CompleteNoetherianLocalAlgebra E)
  (ρ : ι → G → BlockMatrix₃ m Rp.R), FiniteDimensional ℚ_[l] E → Fd L' →
  (∀ i, (P i).IsMaximal ∧ (l : Zb) ∈ P i ∧ AutomorphyLiftingStatement.loc (kp L') (P i) ≤ Gal L' ∧ Large E L' (P i) ∧
    ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), ∀ s u, ‖(r' g - 1) s u‖ < 1) →
  AgreesOn₂ (Gal (kp L')) r'₀ r' → IsLoc False L' a₀ r'₀ (fun i => AutomorphyLiftingStatement.loc L' (P i)) Rp ρ → C.Inv → C.Cut →
  ∃ J : Ideal Rp.R, (∀ y : Pt Rp, y ∈ V Rp J ↔ ∀ i, C.up2 L' (P i) fun g => (ρ i g).map y) ∧
    ∀ (t : ι → ℕ) (y : OPt Rp), BlkTan L' P Rp ρ C t y →
      TanLe J (Nat.card (Omg m False) * Fintype.card ι + ∑ i, 2 * t i) y

def StepPointsAndFamilies : Prop := ∀ (l : ℕ) [Fact l.Prime] (n₀ mC : ℕ) (L : Fld) (B : Finset ℕ) (a : G → Ql l)
  (r r' : G → BlockMatrix₃ (n₀ * mC) (Ql l)) (R R' : Rep (n₀ * mC) (Ol l)) (ν ν' : HodgeTateWeightFamily l) (𝒞 : LocalRepCondition l (n₀ * mC)),
  Pair False L B a r r' → Ext L r R → Ext L r' R' → IsRep (Gal L) R → 𝒞.Inv → 𝒞.Tr → 𝒞.Cut →
  SemistableCompatibility.WeightChangeHypothesisAtL L R' R ν' ν 𝒞 → LiftChainLocalSteps.HodgeTateGaloisInvariant L ν → LiftChainLocalSteps.HodgeTateGaloisInvariant L ν' →
  ∃ Ks : ℕ, ∀ (c₁ : ℕ) (N₀ : Fld), FiniteDimensional ℚ N₀ → ∃ Nf : Fld, FiniteDimensional ℚ Nf ∧
    Gal Nf ≤ Gal N₀ ∧ ∀ L' : Fld, FieldTower₃ L L' → Fd L' → ∀ E₀ : Cf l, FiniteDimensional ℚ_[l] E₀ →
    ∃ E₁ : Cf l, FiniteDimensional ℚ_[l] E₁ ∧ E₀ ≤ E₁ ∧ ∀ E : Cf l, E₁ ≤ E → FiniteDimensional ℚ_[l] E →
    ∀ (ι : Type) [Fintype ι] (P : ι → Ideal Zb) (a₀ : G → OE E) (rE rE' : G → BlockMatrix₃ (n₀ * mC) (OE E)) (Rp : CompleteNoetherianLocalAlgebra E)
      (ρ : ι → G → BlockMatrix₃ (n₀ * mC) Rp.R) (y₀ y₁ : OPt Rp),
      (∀ i, (P i).IsMaximal ∧ (l : Zb) ∈ P i ∧ AutomorphyLiftingStatement.loc (kp L') (P i) ≤ Gal L' ⊓ Gal Nf) →
      (∀ i j, Same (kp L') (P i) (P j) → i = j) →
      (∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ∃ i, Same (kp L') (P i) P') →
      (∀ g ∈ Gal (kp L'), (a₀ g : Ql l) = a g) → AgreesOn₂ (Gal (kp L')) rE r → AgreesOn₂ (Gal (kp L')) rE' r' →
      IsLoc False L' a₀ rE' (fun i => AutomorphyLiftingStatement.loc L' (P i)) Rp ρ →
      (∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), (ρ i g).map y₀ = rE' g ∧ (ρ i g).map y₁ = rE g) →
      ∀ J : Ideal Rp.R, (∀ y : Pt Rp, y ∈ V Rp J ↔ ∀ i, 𝒞.up2 L' (P i) fun g => (ρ i g).map y) →
      ∃ yk : Fin (Ks + 1) → OPt Rp,
        BlkTan L' P Rp ρ 𝒞 (fun i => PerfectRingCohomology.deg l L' (P i) * (n₀ * mC * (n₀ * mC - 1) / 2)) y₀ ∧
        (∀ k, BlkTan L' P Rp ρ 𝒞 (fun i => PerfectRingCohomology.deg l L' (P i) * (n₀ * mC * (n₀ * mC - 1) / 2)) (yk k)) ∧
        LiftChainLocalSteps.FamilyJoiningPoints Rp ρ (fun i => AutomorphyLiftingStatement.loc L' (P i)) J c₁ y₀ (yk 0) ∧
        LiftChainLocalSteps.FamilyJoiningPoints Rp ρ (fun i => AutomorphyLiftingStatement.loc L' (P i)) J c₁ (yk (Fin.last Ks)) y₁ ∧
        LiftChainLocalSteps.StepsLoc L' P Rp ρ c₁ Ks yk ν ν' ∧
        ∀ k i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), ∀ s t, ((ρ i g).map (yk k) - 1) s t ∈ Ideal.span {(l : OE E) ^ c₁}

theorem localDataOverEll_of_ideal_of_points (hJ : LocalConditionIdealExists) (hP : StepPointsAndFamilies) : LiftChainLocalSteps.T.LocalDataOverEll := by
  intro l _ n₀ mC L B a r r' R R' ν ν' 𝒞 hPr hE hE' hR hInv hTr hCut hAt hν hν'
  obtain ⟨Ks, hK⟩ := hP l n₀ mC L B a r r' R R' ν ν' 𝒞 hPr hE hE' hR hInv hTr hCut hAt hν hν'
  refine ⟨Ks, fun c₁ => ?_⟩
  obtain ⟨N₀, fN₀, hN₀⟩ := hPr.cont (1 / 2) (by norm_num)
  obtain ⟨Nf, fNf, hNf, hF⟩ := hK c₁ N₀ fN₀
  refine ⟨Nf, fNf, fun L' hT hFd => ?_⟩
  obtain ⟨E₀, fE₀, hE₀⟩ := KernelBoundLargeness.largeAll l L' hFd
  obtain ⟨E₁, fE₁, hle, hE1⟩ := hF L' hT hFd E₀ fE₀
  refine ⟨E₁, fE₁, fun E hE1E fE ι _ P a₀ rE rE' Rp ρ y₀ y₁ hPi hd hcov ha hr hr' hloc hy => ?_⟩
  have hLL : Gal L' ≤ Gal L := GenericAtPFamily.gal_anti (GenericAtPFamily.le_of_tower₁₀ hT)
  have hkp : Gal L' ≤ Gal (kp L') := GenericAtPFamily.gal_anti inf_le_left
  have hkpL : Gal L ≤ Gal (kp L) := GenericAtPFamily.gal_anti inf_le_left
  obtain ⟨J, hJV, hJT⟩ := hJ l (n₀ * mC) L' r' 𝒞 E ι P a₀ rE' Rp ρ fE hFd (fun i => ⟨(hPi i).1, (hPi i).2.1,
    le_trans (hPi i).2.2 inf_le_left, fun j hj x hx => hE1E (hle (hE₀ (P i) j hj x hx)),
    fun g hg s u => lt_of_le_of_lt ((hN₀ g (hkpL (hLL hg.2)) (hNf ((hPi i).2.2 ⟨hg.1, hkp hg.2⟩).2) s u).2)
      (by norm_num)⟩) hr' hloc hInv hCut
  obtain ⟨yk, t0, tk, h1, h2, h3, h4⟩ :=
    hE1 E hE1E fE ι P a₀ rE rE' Rp ρ y₀ y₁ hPi hd hcov ha hr hr' hloc hy J hJV
  exact ⟨J, yk, _, hJV, rfl, hJT _ _ t0, fun k => hJT _ _ (tk k), h1, h2, h3, h4⟩

end TwWSt
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation.DiagonalBlockLift FramedDeformation.VanishingLocusPoints FramedDeformation.DerivationDeterminedByBlocks FramedDeformation.TangentSpaceBlockBound

noncomputable section
namespace FramedDeformation
namespace LiftChainIdealCut

theorem bound2 (pol : Prop) (ι : Type) [Fintype ι] (m : ℕ) (t : ι → ℕ) :
    ∑ q : {p : ι × Bool // pol → p.2 = true}, (m ^ 2 + if q.1.2 then t q.1.1 else t q.1.1) ≤
      Nat.card (Omg m pol) * Fintype.card ι + ∑ i, 2 * t i := by
  rw [bound pol ι m t t, Nat.card_eq_fintype_card]
  refine Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ?_) _
  split_ifs <;> omega

theorem jCut_of_det (hDet : FramedDeformation.TangentBoundStatements₂.Det) : TwWSt.LocalConditionIdealExists := by
  intro l _ m L' r' C E ι _ P a₀ r'₀ Rp ρ fE hFd hP hagr hloc hInv hCut
  have fdL : FiniteDimensional ℚ L' := hFd.1.fd
  have hHL : ∀ i, AutomorphyLiftingStatement.loc L' (P i) ≤ Gal L' := fun i => inf_le_right
  have hkp : Gal L' ≤ Gal (kp L') := fun g hg =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x ((show kp L' ≤ L' from inf_le_left) hx)
  have hr0 : ∀ i, ∀ g ∈ AutomorphyLiftingStatement.loc L' (P i), ∀ s u, ‖(((r'₀ g - 1) s u : OE E) : Ql l)‖ < 1 := by
    intro i g hg s u
    have h := (hP i).2.2.2.2 g hg s u
    rw [← hagr g (hkp (hHL i hg))] at h
    convert h using 2
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.map_apply]
    split_ifs <;> simp
  have hlift : ∀ p : ι × Bool, IsLift E (AutomorphyLiftingStatement.loc L' (P p.1)) (fun _ => 1) (maximalIdeal Rp.R)
      (bu p.2 (ρ p.1) (AutomorphyLiftingStatement.loc L' (P p.1))) := fun p => isLift_diagBlockUnit (hloc.1 p.1) (hHL p.1) (hr0 p.1) p.2
  choose Ru ρu hU using fun p : ι × Bool =>
    univ_exists l m E L' (P p.1) (fun _ => 1) fE fdL (hP p.1).1 (over_one E _)
  choose f hf using fun p => ((hU p).2 Rp _ (hlift p)).exists
  have hS : ∀ p, PerfectRingCohomology.UniversalLiftingRingData L' (P p.1) E (fun _ => 1) (Ru p) (ρu p) := fun p =>
    ⟨⟨fdL, (hP p.1).1, (hP p.1).2.1⟩, fE, (hP p.1).2.2.2.1, hU p⟩
  choose I hI using fun p => hCut L' (P p.1) E (Ru p) (ρu p) (hS p)
  have hpush : ∀ p (y : Pt Rp), ∀ g ∈ AutomorphyLiftingStatement.loc L' (P p.1),
      (push ((y.comp (f p) : (Ru p).R →ₐ[OE E] Ql l) : (Ru p).R →+* Ql l) (ρu p) g).val =
        bk p.2 ((ρ p.1 g).map y) := by
    intro p y g hg
    rw [AlgHom.comp_toRingHom, push_comp]
    show ((push (f p : (Ru p).R →+* Rp.R) (ρu p) g).val).map y = _
    rw [hf p g hg]
    rw [bu_val_eq_bk (hloc.1 p.1).gh (hHL p.1) p.2 hg]
    exact (diagBlock_map (y : Rp.R →+* Ql l) p.2 (ρ p.1 g)).symm
  have hpt : ∀ p (y : Pt Rp), y.comp (f p) ∈ V _ (I p) ↔ ∃ ρ' : Rep m (Ol l),
      (∀ g ∈ AutomorphyLiftingStatement.loc L' (P p.1), (gen ρ' g).val = bk p.2 ((ρ p.1 g).map y)) ∧ C L' (P p.1) ρ' :=
    fun p y => pt_iff C hInv (hS p) (hI p) _ _ (hpush p y)
  refine ⟨⨆ q : {p : ι × Bool // False → p.2 = true}, (van (Ru q.1) (V (Ru q.1) (I q.1))).map (f q.1),
    fun y => ?_, fun t y₀ hbt => ?_⟩
  · rw [mem_V_iSup]
    simp only [V_van]
    constructor
    · intro h i
      exact ⟨(hpt (i, true) y).1 (h ⟨(i, true), fun x => absurd x id⟩),
        (hpt (i, false) y).1 (h ⟨(i, false), fun x => absurd x id⟩)⟩
    · rintro h ⟨⟨i, b⟩, hb⟩
      cases b
      · exact (hpt (i, false) y).2 (h i).2
      · exact (hpt (i, true) y).2 (h i).1
  · have hle : ∀ q : {p : ι × Bool // False → p.2 = true}, (van (Ru q.1) (V (Ru q.1) (I q.1))).map (f q.1) ≤
        ⨆ q : {p : ι × Bool // False → p.2 = true}, (van (Ru q.1) (V (Ru q.1) (I q.1))).map (f q.1) :=
      fun q => le_iSup (fun q : {p : ι × Bool // False → p.2 = true} => (van (Ru q.1) (V (Ru q.1) (I q.1))).map (f q.1)) q
    have : ∀ q : {p : ι × Bool // False → p.2 = true}, Module.Finite (Ql l)
        (Tan (Ru q.1) (van (Ru q.1) (V (Ru q.1) (I q.1))) (y₀.pt.comp (f q.1))) := fun q => tan_fin _ _ _ fE
    let Φ : Tan Rp (⨆ q : {p : ι × Bool // False → p.2 = true}, (van (Ru q.1) (V (Ru q.1) (I q.1))).map (f q.1))
        y₀.pt →ₗ[Ql l] ((q : {p : ι × Bool // False → p.2 = true}) →
          Tan (Ru q.1) (van (Ru q.1) (V (Ru q.1) (I q.1))) (y₀.pt.comp (f q.1))) :=
      { toFun := fun D q => ⟨D.1.comp (f q.1).toLinearMap, tan_comp (f q.1) (hle q) y₀.pt D.2⟩
        map_add' := fun D D' => by funext q; apply Subtype.ext; exact LinearMap.add_comp _ _ _
        map_smul' := fun c D => by funext q; apply Subtype.ext; exact LinearMap.smul_comp _ _ _ }
    have hinj : Function.Injective Φ := by
      intro D₁ D₂ h
      apply Subtype.ext
      have hd : D₁.1 - D₂.1 = 0 := by
        refine det_app hDet fE hloc hHL y₀ (D₁.1 - D₂.1) (fun a b => ?_) fun v g hg b hb i j => ?_
        · simp only [LinearMap.sub_apply, D₁.2.1, D₂.2.1]; ring
        · have e := congrArg (fun F => (F ⟨(v, b), hb⟩).1 ((ρu (v, b) g).val i j)) h
          have e2 : bk b (ρ v g) i j = f (v, b) ((ρu (v, b) g).val i j) := by
            rw [← bu_val_eq_bk (hloc.1 v).gh (hHL v) b hg, ← hf (v, b) g hg]; rfl
          rw [e2, LinearMap.sub_apply, sub_eq_zero]; exact e
      exact sub_eq_zero.1 hd
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_pi_tan] at h1
    refine le_trans h1 (le_trans (Finset.sum_le_sum
      (g := fun q : {p : ι × Bool // False → p.2 = true} => m ^ 2 + if q.1.2 then t q.1.1 else t q.1.1) fun q _ => ?_)
      (by
        convert bound2 False ι m t using 2 <;> first | rfl | exact Subsingleton.elim _ _ | (congr 1; exact Subsingleton.elim _ _)))
    obtain ⟨⟨i, b⟩, hb⟩ := q
    obtain ⟨σ₁, σ₂, hσ, ht1, ht2⟩ := hbt i
    cases b
    · show _ ≤ m ^ 2 + t i
      exact ht2 (Ru (i, false)) (ρu _) (I _) _ (hS (i, false)) (hI (i, false))
        fun g hg => Units.ext ((hpush (i, false) y₀.pt g hg).trans (hσ g hg).2.symm)
    · show _ ≤ m ^ 2 + t i
      exact ht1 (Ru (i, true)) (ρu _) (I _) _ (hS (i, true)) (hI (i, true))
        fun g hg => Units.ext ((hpush (i, true) y₀.pt g hg).trans (hσ g hg).1.symm)

theorem jCut_holds : TwWSt.LocalConditionIdealExists := jCut_of_det FramedDeformation.TangentBoundStatements₂.det_holds

end LiftChainIdealCut
end FramedDeformation
end
end
