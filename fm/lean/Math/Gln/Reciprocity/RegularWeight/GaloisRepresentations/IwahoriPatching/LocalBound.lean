import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Approximation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.UnipotentDimension
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.IntegralPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Statements
import Gln.Reciprocity.RegularWeight.GaloisCohomology.GreenbergWiles.LocalExistence
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.GlobalDataStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.GlobalData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.FiniteOrbits
import Gln.Reciprocity.RegularWeight.Algebra.Polynomials.IntegralExtensionHomomorphism
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.HodgeTypeIntersection
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
set_option linter.unusedVariables false
namespace FramedDeformation.LocalBoundAwayFromEll

theorem prime_notMem_comap_ker {l : ℕ} [Fact l.Prime] {E : Cf l} {B Ω Rv A : CompleteNoetherianLocalAlgebra E} (z₀ : FramedDeformation.OPt B) (ι' : B.R →ₐ[OE E] Ω.R)
    (hinj : Function.Injective ι') (ph : A.R →ₐ[OE E] Ω.R) (f : Rv.R →ₐ[OE E] A.R) :
    (l : Rv.R) ∉ (RingHom.ker ph).comap f := by
  intro hm
  rw [Ideal.mem_comap, RingHom.mem_ker, map_natCast, map_natCast] at hm
  have h1 : (l : B.R) = 0 := hinj (by rw [map_natCast, hm, map_zero])
  have h2 : ((l : OE E) : Ql l) = 0 := by
    have := congrArg (fun x => ((z₀ x : OE E) : Ql l)) h1
    simpa [map_natCast] using this
  have h3 : ((l : ℕ) : Ql l) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero
  exact h3 (by simpa using h2)
end FramedDeformation.LocalBoundAwayFromEll

namespace FramedDeformation.LocalBoundAwayFromEll

theorem residualRep_eq_one_of_reduction_eq_one {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} (R' : G → BlockMatrix₃ m (OE E)) (r : Rep m (Ol l))
    (S : Subgroup G) (ρb : Rep m (kl l))
    (hb : ∀ g ∈ S, ∀ i j, (ρb g).val i j = rs E ((R' g).toBlocks₁₁ i j))
    (hR : ∀ g ∈ S, (R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen r g).val)
    (ht : ∀ g ∈ S, red r g = 1) : ∀ g ∈ S, ρb g = 1 := by
  intro g hg
  ext i j
  rw [hb g hg i j]
  have e3 : (((R' g).toBlocks₁₁ i j : OE E) : Ql l) = (((r g).val i j : Ol l) : Ql l) := by
    have := congrFun (congrFun (hR g hg) i) j
    simpa [gen, Matrix.map_apply] using this
  have e2 := congrArg (fun x : GL (Fin m) (kl l) => x.val i j) (ht g hg)
  simp only [red, Matrix.GeneralLinearGroup.map_apply] at e2
  simp only [rs, RingHom.comp_apply]
  rw [← e2]
  congr 1
  exact Subtype.ext e3

end FramedDeformation.LocalBoundAwayFromEll

namespace FramedDeformation.LocalBoundStatements
open FramedDeformation.IwahoriSelfPatching FramedDeformation.ZAsSt2

theorem localBoundResiduallyTrivial_holds (hT : AutomorphyLifting.X.TameLiftingRingDimension) : LocalBoundResiduallyTrivial := by
  intro l _ m K _ ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph h hu P hU hl ρb Rv ρ f hb hUv hρ
  have hmax : P.1.IsMaximal := h.ok.reps.1 P.1 P.2
  have hnout : ¬ PolarisedDeformation.GreenbergWilesCohomology.Out D.F D.T P.1 := fun ho => ho P.1 P.2 ⟨1, (Gal D.F).one_mem, (one_smul _ _).symm⟩
  have hoff : ¬ Off B₀ P.1 := fun ho => hnout ((h.out P.1 hmax).2 ho)
  have htr := h.rd.triv P.1 hmax hoff hU
  have hL := h.hL
  have hsub : ∀ g ∈ loc D.L P.1, g ∈ Gal K := fun g hg => by
    rw [hL] at hg; exact (Subgroup.mem_inf.mp hg).2
  have h1 : ∀ g ∈ loc D.L P.1, ρb g = 1 :=
    FramedDeformation.LocalBoundAwayFromEll.residualRep_eq_one_of_reduction_eq_one D.R' r _ ρb hb (fun g hg => h.hR g (hsub g hg))
      (fun g hg => htr g (by rw [hL] at hg; exact hg))
  have hA : TameTaylorWilesSystems.Away l D.L P.1 := by
    rw [hL]; exact ⟨inferInstance, hmax, hl⟩
  have hk : (RingHom.ker ph).IsPrime := by
    have := h.dom; exact RingHom.ker_isPrime _
  have hpr : ((RingHom.ker ph).comap f).IsPrime := by
    have := hk; exact Ideal.comap_isPrime f _
  exact hT l m E D.L P.1 ρb Rv ρ hA h.ok.fd hUv h1 _ hpr
    (FramedDeformation.LocalBoundAwayFromEll.prime_notMem_comap_ker z₀ ι' h.inj ph f)

end FramedDeformation.LocalBoundStatements

end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
set_option linter.unusedVariables false
namespace FramedDeformation.LocalBoundAtEll
open FramedDeformation.IwahoriSelfPatching FramedDeformation.ZAsSt2 FramedDeformation.LocalBoundStatements

theorem ell_ne {l : ℕ} [Fact l.Prime] {E : Cf l} {B Ω : CompleteNoetherianLocalAlgebra E} (ι' : B.R →ₐ[OE E] Ω.R)
    (hι : Function.Injective ι') (z₀ : OPt B) : ((l : ℕ) : Ω.R) ≠ 0 := by
  intro h0
  have h1 : ι' ((l : ℕ) : B.R) = ι' 0 := by rw [map_natCast, map_zero]; exact h0
  have h2 := congrArg z₀ (hι h1)
  rw [map_natCast, map_zero] at h2
  have h3 := congrArg (fun o : OE E => (o : Ql l)) h2
  push_cast at h3
  exact (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) h3

theorem ll : LL := by
  intro l _ m K _ ι wt π r B₀ U₀ w P₀ ϖ u φ lo hi E D q Q U Dn B η X z₀ ub N N' Ω ι' ph h hu P hlP ρb Rv ρ f hb
    hU hf
  have hfdL : FiniteDimensional ℚ D.L := h.ok.cm.fd
  have hmax := h.ok.reps.1 P.1 P.2
  have hLg : Large E D.L P.1 := by rw [h.hL]; exact h.lar P.1 hmax hlP
  have S : PerfectRingCohomology.UniversalLiftingRingData D.L P.1 E ρb Rv ρ := ⟨⟨hfdL, hmax, hlP⟩, h.ok.fd, hLg, hU⟩
  obtain ⟨J, hcut, hJ, -⟩ := AutomorphyLifting.X.TameUnipotentConjugacy.box PerfectRingCohomology.dimLe S lo hi
  have hle : J ≤ (RingHom.ker ph).comap f := by
    intro a ha
    by_contra ha'
    have := h.dom
    have hne : ph (f a) ∉ (⊥ : Ideal Ω.R) := fun h0 => ha' (by
      rw [Ideal.mem_comap, RingHom.mem_ker]; exact (Submodule.mem_bot _).1 h0)
    have hl0 : ((l : ℕ) : Ω.R) ∉ (⊥ : Ideal Ω.R) := fun h0 => ell_ne ι' h.inj z₀ ((Submodule.mem_bot _).1 h0)
    obtain ⟨z, -, hz⟩ := (LocalLiftingRing.dens l E Ω h.ok.fd).1 ⊥ Ideal.isPrime_bot hl0 (ph (f a)) hne
    let y : Pt D.R₀ := z.comp ph
    have hy : y ∈ V D.R₀ D.J := by
      intro b hb
      rw [RingHom.mem_ker]
      show z (ph b) = 0
      rw [RingHom.mem_ker.1 (h.hJ hb), map_zero]
    obtain ⟨ρ', hρ', hbox⟩ := (h.hV y).1 hy P hlP
    let x : Pt Rv := y.comp f
    have hpt : IsPt (loc D.L P.1) ρ (x : Rv.R →+* Ql l) ρ' := by
      intro g hg
      have hg' : g ∈ loc K P.1 := by rw [← h.hL]; exact hg
      apply Units.ext
      rw [hρ' g hg']
      show (ρ g).val.map x = _
      have e1 : (ρ g).val.map x = ((ρ g).val.map f).map y := by rw [Matrix.map_map]; rfl
      rw [e1, hf g hg]
      ext i j
      rfl
    have hLift := ((LocalLiftingRing.ptInt l E Rv x h.ok.fd).2.2 m (loc D.L P.1) ρb ρ hU.1).2 ρ' hpt
    have hxJ := hcut ρ' 1 x (by rw [h.hL]; exact hbox) hLift (by rw [LocalLiftingRing.conjRep_one₂]; exact hpt)
    exact hz (RingHom.mem_ker.1 (hxJ ha))
  exact (PolarisedDeformation.ca1.quotientKrullDim_antitone (sup_le_sup_right hle _)).trans hJ

end FramedDeformation.LocalBoundAtEll
end
end
section

namespace FramedDeformation.IwahoriSelfPatching

theorem localBoundAtEll_holds : FramedDeformation.LocalBoundStatements.LL := FramedDeformation.LocalBoundAtEll.ll

end FramedDeformation.IwahoriSelfPatching

end
section

set_option linter.unusedVariables false

theorem FramedDeformation.ZAsSt2.discriminantDimensionCount_of_boxDim (hDS : FramedDeformation.IwahoriSelfPatching.T.DimSum) (hDU : FramedDeformation.IwahoriSelfPatching.T.UnipotentLiftDimensionBound) (hFR : FramedDeformation.IwahoriSelfPatching.T.FrobRc)
    (hTD : AutomorphyLifting.X.TameLiftingRingDimension) (hBD : FramedDeformation.IwahoriSelfPatching.T.BoxDim) (hBL : FramedDeformation.T.BoxLaw) : FramedDeformation.ZAsSt2.DiscriminantDimensionCount :=
  FramedDeformation.LocalBoundStatements.discriminantDimensionCount_of_localBounds hDS (FramedDeformation.IwahoriLocalBound.localBoundVanishingDiscriminant_of_dimensionBound hDU hFR) (FramedDeformation.IwahoriLocalBound.localBoundUnipotentPlaces_of_dimensionBound hDU) (FramedDeformation.LocalBoundStatements.localBoundResiduallyTrivial_holds hTD)
    FramedDeformation.IwahoriSelfPatching.localBoundAtEll_holds FramedDeformation.InfinitePlaceCount.placeCount_holds

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation
namespace ZGlSt

def GradedModelExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) wt
  (π : Cusp K (Fin m)) (r : Rep m (Ol l)) (B : Finset ℕ) (U : Set (Ideal Zb)) (E₁ : Cf l),
  FramedDeformation.IwahoriSelfPatching.Ready K ι wt π r B U → FiniteDimensional ℚ_[l] E₁ →
  ∃ (E : Cf l) (a : G → OE E) (R' : G → BlockMatrix₃ m (OE E)), E₁ ≤ E ∧ FiniteDimensional ℚ_[l] E ∧
    IsIntegralLift True K a R' (Gal (kp K)) R' ∧
    (∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal (kp K), R' g = 1) ∧
    (∀ (v : InfinitePlace (kp K)) (c : G), c ∈ Gal (kp K) → WeilDeligneTheory.IsConjAt (kp K) v c → a c = 1) ∧
    (∀ g ∈ Gal K, (a g : Ql l) * eps l g ^ (m - 1) = 1) ∧
    (∀ g ∈ Gal K, (R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen r g).val) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → P ∉ U → ∀ g ∈ loc K P, ∀ s u,
      ‖(((R' g - 1) s u : OE E) : Ql l)‖ < 1) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Large E K P) ∧
    Submodule.span (Ql l) {X | ∃ g ∈ Gal K, X = (R' g).toBlocks₁₁.map ((↑) : OE E → Ql l)} = ⊤ ∧
    ∃ h ∈ Gal K, ∃ t : Fin m → OE E, Function.Injective t ∧
      (R' h).toBlocks₁₁.charpoly = ∏ i, (Polynomial.X - Polynomial.C (t i))

def BoxVanishingIdealLocus : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (E : Cf l) (K : Fld) (T : Finset (Ideal Zb))
  (c : InfinitePlace (kp K) → Gal (kp K)) (a : G → OE E) (R' : G → BlockMatrix₃ m (OE E)) (R₀ : CompleteNoetherianLocalAlgebra E)
  (ρ : FramedPlace (kp K) T → G → BlockMatrix₃ m R₀.R) (lo hi : ℤ), FiniteDimensional ℚ_[l] E → Fd K → 0 < m → lo ≤ hi →
  (∀ v, WeilDeligneTheory.IsConjAt (kp K) v (c v)) → (∀ P ∈ T, P.IsMaximal ∧ loc (kp K) P ≤ Gal K) →
  (∀ P ∈ T, (l : Zb) ∈ P → Large E K P ∧ ∀ g ∈ loc K P, ∀ s u, ‖(((R' g - 1) s u : OE E) : Ql l)‖ < 1) →
  IsIntegralLift True K a R' (Gal (kp K)) R' → IsLoc True K a R' (dgp (kp K) T c) R₀ ρ →
  ∃ J : Ideal R₀.R, (∀ y : Pt R₀, y ∈ V R₀ J ↔
      ∀ P : T, (l : Zb) ∈ P.1 → (crystallineBoxCondition l m lo hi).up K P.1 fun g => (ρ (Sum.inl P) g).map y) ∧
    IsFrameInvariantIdeal True (dgp (kp K) T c) ρ J

def TEx : Prop := PolarisedDeformation.K.Fl → ∀ (F : Fld) (B : Finset ℕ) (P₀ : Ideal Zb), FiniteDimensional ℚ F →
  P₀.IsMaximal → ¬ Off B P₀ → ∃ T : Finset (Ideal Zb), P₀ ∈ T ∧ GreenbergWilesCohomology.Reps F T ∧
    (∀ P ∈ T, P.IsMaximal ∧ ¬ Off B P) ∧ ∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out F T P ↔ Off B P)


theorem globalDataWithPrescribedPlace_of (hM : GradedModelExists) (hJ : BoxVanishingIdealLocus) (hT : TEx) (hF : PolarisedDeformation.K.Fl) : FramedDeformation.IwahoriSelfPatching.T.GlobalDataWithPrescribedPlace := by
  intro l _ m K _ ι wt π r B U P₀ lo hi E₁ hR hP₀ hlh hE₁
  obtain ⟨E, a, R', hE₁E, hE, hlf, hunr, hsym, heps, hblk, htriv, hlarge, hirr, hreg⟩ :=
    hM l m K ι wt π r B U E₁ hR hE₁
  have fd : Fd K := hR.seed.bf.fd
  have hcm : CM (kp K) K := fd.1
  have hfF : FiniteDimensional ℚ (kp K) := hcm.tr.1
  have hNF : NumberField (kp K) := @NumberField.mk _ _ inferInstance hfF
  have hpos : 0 < m := lt_trans Nat.zero_lt_one hR.seed.one
  obtain ⟨hP₀m, hP₀o, -, -⟩ := hR.iwahoriPlaces P₀ hP₀
  obtain ⟨T, hP₀T, hreps, hTm, hout⟩ := hT hF (kp K) B P₀ hfF hP₀m hP₀o
  have hcx : ∀ v : InfinitePlace (kp K), ∃ c : Gal (kp K), WeilDeligneTheory.IsConjAt (kp K) v c := fun v =>
    ⟨⟨_, AutomorphicRepresentationsGL.conjAt_mem (hcm.tr.2.isReal v) (AutomorphicRepresentationsGL.exists_conjAt _ v).choose_spec⟩,
      (AutomorphicRepresentationsGL.exists_conjAt _ v).choose_spec⟩
  choose cc hcc using hcx
  have hdg : ∀ v, dgp (kp K) T cc v ≤ Gal (kp K) := by
    rintro (P | v)
    · show AutomorphyLiftingStatement.loc (kp K) P.1 ≤ _; exact inf_le_right
    · show Subgroup.zpowers (cc v : G) ≤ _; exact (Subgroup.zpowers_le).2 (cc v).2
  obtain ⟨R₀, ρ, hR₀⟩ := FramedDeformation.locEx_holds l E m True K a R' (FramedPlace (kp K) T) (dgp (kp K) T cc) hE
    (fun v => ⟨FramedDeformation.good_decompositionGroup l (kp K) T cc hfF (fun P hP => (hTm P hP).1) hcc v, IntegralLiftCongruence.isIntegralLift_of_le hlf (hdg v)⟩)
  have hspl : ∀ P ∈ T, AutomorphyLiftingStatement.loc (kp K) P ≤ Gal K := fun P hP => hR.spl P (hTm P hP).1 (hTm P hP).2
  have hUl : ∀ P ∈ T, (l : Zb) ∈ P → P ∉ U := fun P _ hl hU => (hR.iwahoriPlaces P hU).2.2.1 hl
  obtain ⟨J, hV, hInv⟩ := hJ l m E K T cc a R' R₀ ρ lo hi hE fd hpos hlh hcc
    (fun P hP => ⟨(hTm P hP).1, hspl P hP⟩)
    (fun P hP hl => ⟨hlarge P (hTm P hP).1 hl, htriv P (hTm P hP).1 (hTm P hP).2 (hUl P hP hl)⟩) hlf hR₀
  refine ⟨E, ⟨True, kp K, K, T, cc, a, R', R₀, ρ, J⟩, hE₁E, trivial, rfl, rfl,
    ⟨hE, hpos, hcm, hreps, ⟨P₀, hP₀T⟩, fun P hm ho => (hout P hm).1 ho l hR.ell Fact.out, hspl, hcc, hlf,
      fun P hm ho _ g hg => hunr P hm ((hout P hm).1 ho) g hg, fun _ v => hsym v _ (cc v).2 (hcc v), hR₀, hInv,
      hirr, hreg⟩, hP₀T, hlarge, heps, hblk, hout, hV⟩

end ZGlSt
end FramedDeformation
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res

namespace FramedDeformation
namespace ZGlA

theorem tEx_holds : ZGlSt.TEx := by
  intro hF F B P₀ fF hP₀ hn₀
  let D : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off B P}
  have r0 : GreenbergWilesCohomology.Reps F {P₀} := ⟨by simpa using hP₀, by simp⟩
  obtain ⟨T, hsub, hR, hTD, hout⟩ := hF.2.2.1 D F B {P₀} fF (fun P hP => hP) r0
    (by intro P hP; rw [Finset.mem_singleton] at hP; subst hP; exact ⟨hP₀, hn₀⟩)
  refine ⟨T, hsub (Finset.mem_singleton_self P₀), hR, hTD, fun P hP => ⟨fun ho => ?_, fun ho P' hP' hs => ?_⟩⟩
  · by_contra hn
    exact hout P ⟨hP, hn⟩ ho
  · obtain ⟨g, -, e⟩ := hs
    apply (hTD P' hP').2
    have := PlacesAwayLemmas.off_smul ho g⁻¹
    rwa [e, inv_smul_smul] at this

theorem globalDataWithPrescribedPlace_of2 (hM : ZGlSt.GradedModelExists) (hJ : ZGlSt.BoxVanishingIdealLocus) (hF : PolarisedDeformation.K.Fl) : FramedDeformation.IwahoriSelfPatching.T.GlobalDataWithPrescribedPlace :=
  ZGlSt.globalDataWithPrescribedPlace_of hM hJ tEx_holds hF

end ZGlA
end FramedDeformation
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing FramedDeformation.DiagonalBlockLift FramedDeformation.VanishingLocusPoints FramedDeformation.DerivationDeterminedByBlocks FramedDeformation.TangentSpaceBlockBound

noncomputable section
namespace FramedDeformation
namespace ZGlJ

theorem boxVanishingIdealLocus_holds : ZGlSt.BoxVanishingIdealLocus := by
  intro l _ m E K T c a R' R₀ ρ lo hi fE hFd _ hlh hc hT hTl hlf hloc
  obtain ⟨hInv, -, hCut, -, -⟩ := FramedDeformation.boxLaw_holds l m lo hi hlh
  have hUp : ((crystallineBoxCondition l m lo hi).up).Inv True := FramedDeformation.DefiniteSystemTruncation.InvUp_holds l m _ hInv
  have fdK : FiniteDimensional ℚ K := hFd.1.fd
  have hle : ∀ i : {P : T // (l : Zb) ∈ P.1}, AutomorphyLiftingStatement.loc K i.1.1 = AutomorphyLiftingStatement.loc (kp K) i.1.1 :=
    fun i => IntegralLiftCongruence.loc_eq (hT _ i.1.2).2
  have hHL : ∀ i : {P : T // (l : Zb) ∈ P.1}, AutomorphyLiftingStatement.loc K i.1.1 ≤ Gal K := fun i => inf_le_right
  have hL : ∀ i : {P : T // (l : Zb) ∈ P.1}, IsContinuousLift True K a R' (AutomorphyLiftingStatement.loc K i.1.1) R₀ (ρ (Sum.inl i.1)) :=
    fun i => by rw [hle i]; exact hloc.1 (Sum.inl i.1)
  have hlift : ∀ i : {P : T // (l : Zb) ∈ P.1}, IsLift E (AutomorphyLiftingStatement.loc K i.1.1) (fun _ => 1) (maximalIdeal R₀.R)
      (bu true (ρ (Sum.inl i.1)) (AutomorphyLiftingStatement.loc K i.1.1)) := fun i =>
    isLift_diagBlockUnit (hL i) (hHL i) (hTl _ i.1.2 i.2).2 true
  choose Ru ρu hU using fun i : {P : T // (l : Zb) ∈ P.1} =>
    univ_exists l m E K i.1.1 (fun _ => 1) fE fdK (hT _ i.1.2).1 (over_one E _)
  choose f hf using fun i => ((hU i).2 R₀ _ (hlift i)).exists
  have hS : ∀ i : {P : T // (l : Zb) ∈ P.1}, PerfectRingCohomology.UniversalLiftingRingData K i.1.1 E (fun _ => 1) (Ru i) (ρu i) := fun i =>
    ⟨⟨fdK, (hT _ i.1.2).1, i.2⟩, fE, (hTl _ i.1.2 i.2).1, hU i⟩
  choose I hI using fun i => hCut K i.1.1 E (Ru i) (ρu i) (hS i)
  have hpush : ∀ i (y : Pt R₀), ∀ g ∈ AutomorphyLiftingStatement.loc K i.1.1,
      (push ((y.comp (f i) : (Ru i).R →ₐ[OE E] Ql l) : (Ru i).R →+* Ql l) (ρu i) g).val =
        bk true ((ρ (Sum.inl i.1) g).map y) := by
    intro i y g hg
    rw [AlgHom.comp_toRingHom, push_comp]
    show ((push (f i : (Ru i).R →+* R₀.R) (ρu i) g).val).map y = _
    rw [hf i g hg, bu_val_eq_bk (hL i).gh (hHL i) true hg]
    exact (diagBlock_map (y : R₀.R →+* Ql l) true (ρ (Sum.inl i.1) g)).symm
  have hpt : ∀ i (y : Pt R₀), y.comp (f i) ∈ V _ (I i) ↔
      (crystallineBoxCondition l m lo hi).up K i.1.1 fun g => (ρ (Sum.inl i.1) g).map y :=
    fun i y => pt_iff _ hInv (hS i) (hI i) _ _ (hpush i y)
  have hV : ∀ y : Pt R₀, y ∈ V R₀ (⨆ i, (van (Ru i) (V (Ru i) (I i))).map (f i)) ↔
      ∀ P : T, (l : Zb) ∈ P.1 → (crystallineBoxCondition l m lo hi).up K P.1 fun g => (ρ (Sum.inl P) g).map y := by
    intro y
    rw [mem_V_iSup]
    simp only [V_van]
    exact ⟨fun h P hP => (hpt ⟨P, hP⟩ y).1 (h ⟨P, hP⟩), fun h i => (hpt i y).2 (h i.1 i.2)⟩
  refine ⟨_, hV, fun y y' α hα hcomm hy => (hV y').2 fun P hP => ?_⟩
  refine IntegralLiftCongruence.localCondition_congr hUp K P.1 (α (Sum.inl P)) (hα _) (fun g hg => hcomm (Sum.inl P) g ?_)
    (fun g _ i j => IntegralLiftCongruence.pt_le fE y' _) ((hV y).1 hy P hP)
  show g ∈ AutomorphyLiftingStatement.loc (kp K) P.1
  rw [← hle ⟨P, hP⟩]
  exact hg

end ZGlJ
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Matrix FramedDeformation.GradedHomFromPairing FramedDeformation.GradedHomCyclotomicCharacter FramedDeformation.GradedHomRationality FramedDeformation.GradedHomContinuity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.GlobalPolarisedPair

theorem pair_of {l : ℕ} [Fact l.Prime] {m : ℕ} {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ}
    {wt : (K →+* ℂ) → Fin m → ℤ} {π : Cusp K (Fin m)} {r : Rep m (Ol l)} {B : Finset ℕ} {U : Set (Ideal Zb)}
    (hR : FramedDeformation.IwahoriSelfPatching.Ready K ι wt π r B U) {c : G} {X : GL (Fin m) (Ol l)} (hc : GreenbergWilesCohomology.Conj c) (hX : IsSymmetricPerfectPairing K c r X) :
    Pair True K B (aa (Gal K) c (bq l m)) (rT K c r X) (rT K c r X) := by
  have fd : Fd K := hR.seed.bf.fd
  have hcm : CM (kp K) K := fd.1
  have fK : FiniteDimensional ℚ K := hcm.fd
  have hrep : IsRep (Gal K) r := hR.seed.attachedInitial.1
  have hae : AutomorphyLifting.UnrAe K r := ⟨B, fun P hP ho => (hR.off P hP ho).2⟩
  obtain ⟨E2, f2, h2⟩ := FramedDeformation.CyclotomicConjugationRationality.rat_holds l m K r fK hrep hae
  obtain ⟨E, fE, -, le2, hXE⟩ := FramedDeformation.GradedHomCoefficientField.coef E2 E2 f2 f2 X X
  have Hh := hyp (m := m) hcm hrep hc hX
  have blk : ∀ g ∈ Gal K, (rT K c r X g).toBlocks₁₁ = (gen r g).val := fun g hg => rr_upperLeft_block g hg
  have hinf : ∀ h ∈ CyclotomicTowerGroup l K, h ∈ Gal K := fun h hh => (Subgroup.mem_inf.1 hh).1
  have eS : RegSet K (rT K c r X) = RegularSemisimpleElements K r := Set.ext fun h =>
    ⟨fun ⟨a1, a2⟩ => ⟨a1, by rwa [blk h (hinf h a1)] at a2⟩,
     fun ⟨a1, a2⟩ => ⟨a1, by rwa [blk h (hinf h a1)]⟩⟩
  have bigE : (fun h => (rT K c r X h).toBlocks₁₁) '' RegSet K (rT K c r X) =
      (fun h => (gen r h).val) '' RegularSemisimpleElements K r := by
    rw [eS]; exact Set.image_congr fun h hh => blk h (hinf h hh.1)
  refine ⟨?_, fd, hR.ell, gHom Hh True K rfl, gHom Hh True K rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hR.seed.one; omega
  · intro _ c' hc'
    rw [aa_of_not_mem _ (hcm.cx c' hc'), bq_eq_eps_inv_pow, _root_.mul_inv_rev, inv_eq_of_mul_eq_one_right (PolarisedDeformation.hf.conj_sq hc),
      inv_eq_of_mul_eq_one_right (PolarisedDeformation.hf.conj_sq hc'), LocalLiftingRing.B.eps_mul, FramedDeformation.CyclotomicConjugationRationality.epsConj_holds l c hc,
      FramedDeformation.CyclotomicConjugationRationality.epsConj_holds l c' hc']
    norm_num
  · refine ⟨E, fE, fun g hg => ?_⟩
    obtain ⟨ha, hr⟩ := rat (m := m) hcm hc E (fun g hg i j => le2 (h2 g hg i j)) (fun i j => (hXE i j).1) g hg
    exact ⟨ha, fun i j => ⟨hr i j, hr i j⟩⟩
  · intro ε hε
    obtain ⟨N1, n1, k1⟩ := FramedDeformation.GradedHomContinuity.cont (c := c) (X := X) hrep hε
    refine ⟨N1 ⊔ K, inferInstance, fun g _ hg i j => ?_⟩
    have gL : g ∈ Gal K := Gal_anti le_sup_right hg
    have g1 : g ∈ Gal N1 := Gal_anti le_sup_left hg
    exact ⟨k1 g gL g1 i j, k1 g gL g1 i j⟩
  · intro g _ i j; simp
  · intro P hP ho g hg
    have hl : (l : Zb) ∉ P := ho l hR.ell Fact.out
    exact ⟨unr hcm hP hl (hR.off P hP ho).2 g hg, unr hcm hP hl (hR.off P hP ho).2 g hg⟩
  · rw [bigE]; exact hR.big
  · rw [bigE]; exact hR.big

end FramedDeformation.GlobalPolarisedPair
end
end
