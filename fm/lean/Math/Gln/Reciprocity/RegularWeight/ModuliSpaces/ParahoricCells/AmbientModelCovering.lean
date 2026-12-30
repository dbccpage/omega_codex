import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.BaseSchemes
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.ComplexFibre
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Specialisation.ExtremeCell
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.InfiniteLevelPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.HomomorphismLifts
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HomomorphismBaseChange
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace IwahoriModel
open IwahoriModel (Rank)
variable [Rank]
namespace GenericFibreModels
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [EtaleCohomologyTheory.Trait O K]

theorem qsG (A : NearbyCycles.IntegralModel₂ O K) : IsQuasiCompactSeparated A.G := by
  have : IsAffineHom (specMapOfRingHom₂ (algebraMap O K)) := inferInstance
  have : IsAffineHom A.g := MorphismProperty.of_isPullback A.sq.flip this
  have : QuasiCompact A.g := inferInstance
  have : IsSeparated A.g := inferInstance
  have hc : CompactSpace A.M := A.qs.qc
  refine ⟨?_, ?_⟩
  · exact ⟨by simpa using QuasiCompact.isCompact_preimage (f := A.g) Set.univ isOpen_univ isCompact_univ⟩
  · have : IsSeparated (A.g ≫ terminal.from A.M) := inferInstance
    exact ⟨by simpa using this⟩

theorem genericFibre_locallyOfFiniteType (A : NearbyCycles.IntegralModel₂ O K) : LocallyOfFiniteType A.fG :=
  MorphismProperty.of_isPullback A.sq A.lft

abbrev modelOfAmbient {n : ℕ} (A : MiddleDegreeVanishing.SmoothAmbientOverTrait O K n) (hd : Dense (Set.range A.g)) : NearbyCycles.IntegralModel₂ O K :=
  haveI : Smooth A.f := SmoothOfRelativeDimension.smooth n _
  { M := A.X, f := A.f, G := A.Xe, g := A.g, fG := A.fe, sq := A.sqe, dense := hd }

theorem dense_of_iso {n : ℕ} (A : NearbyCycles.IntegralModel₂ O K) (B : MiddleDegreeVanishing.SmoothAmbientOverTrait O K n) (e : A.M ≅ B.X) (e' : A.G ≅ B.Xe)
    (h : e'.hom ≫ B.g = A.g ≫ e.hom) : Dense (Set.range B.g) := by
  have h1 : Dense (e.hom.base '' Set.range A.g) :=
    (Scheme.homeoOfIso e).isDenseEmbedding.dense_image.2 A.dense
  refine h1.mono ?_
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨e'.hom x, by rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]⟩

theorem qp_modelOfAmbient {n : ℕ} (A : MiddleDegreeVanishing.SmoothAmbientOverTrait O K n) (hd : Dense (Set.range A.g)) : (modelOfAmbient A hd).QP :=
  haveI : Smooth A.f := SmoothOfRelativeDimension.smooth n _
  haveI : LocallyOfFiniteType (A.j ≫ A.fb) := by rw [A.jf]; infer_instance
  haveI : LocallyOfFiniteType A.j := locallyOfFiniteType_of_comp A.j A.fb
  ⟨A.Xb, A.fb, A.j, A.proj, A.jf, inferInstance⟩

theorem mono_spm_algebraMap : Mono (specMapOfRingHom₂ (algebraMap O K)) := by
  have := (inferInstance : EtaleCohomologyTheory.Trait O K).op
  infer_instance

theorem covering_comp_genericFibre {A' A : NearbyCycles.IntegralModel₂ O K} (p : NearbyCycles.Cov A' A) : p.d ≫ A.fG = A'.fG := by
  have := mono_spm_algebraMap (O := O) (K := K)
  rw [← cancel_mono (specMapOfRingHom₂ (algebraMap O K)), Category.assoc, ← A.sq.w, ← Category.assoc, p.w, Category.assoc, p.ov,
    A'.sq.w]

def coveringToAmbientModel {n : ℕ} {A' M₀ : NearbyCycles.IntegralModel₂ O K} (p : NearbyCycles.Cov A' M₀) (B : MiddleDegreeVanishing.SmoothAmbientOverTrait O K n) (hd : Dense (Set.range B.g))
    (e : M₀.M ≅ B.X) (e' : M₀.G ≅ B.Xe) (h2 : e.hom ≫ B.f = M₀.f) (h3 : e'.hom ≫ B.g = M₀.g ≫ e.hom) :
    NearbyCycles.Cov A' (modelOfAmbient B hd) where
  π := p.π ≫ e.hom
  ov := by rw [Category.assoc]; exact (congrArg _ h2).trans p.ov
  d := p.d ≫ e'.hom
  w := by
    change (p.d ≫ e'.hom) ≫ B.g = A'.g ≫ p.π ≫ e.hom
    rw [Category.assoc, h3, ← Category.assoc, p.w, Category.assoc]

theorem down_aeval {σ : Type} (f : MvPolynomial σ ℤ) :
    ULift.ringEquiv (MvPolynomial.aeval (fun g => (ULift.up (MvPolynomial.X g) : ULift.{1} (MvPolynomial σ ℤ))) f) = f := by
  have : (ULift.ringEquiv.toRingHom.comp
      (MvPolynomial.aeval (fun g => (ULift.up (MvPolynomial.X g) : ULift.{1} (MvPolynomial σ ℤ)))).toRingHom) =
      RingHom.id _ := MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by simp; rfl)
  exact RingHom.congr_fun this f

theorem comp_aeval {σ : Type} {M : Type*} [Semiring M] (ρI : MvPolynomial σ ℤ →+* M) (f : MvPolynomial σ ℤ) :
    (ρI.comp ULift.ringEquiv.toRingHom)
      (MvPolynomial.aeval (fun g => (ULift.up (MvPolynomial.X g) : ULift.{1} (MvPolynomial σ ℤ))) f) = ρI f := by
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, down_aeval]

end GenericFibreModels
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open AlgebraicGeometry
noncomputable section
namespace IwahoriModel
abbrev systemModel {c : UnitaryVanishing.AllPlacesAboveLSetting} {ν : NearbyCycles.TraitValuation c.𝒪} (G : UnitaryVanishing.ModuliLinkedSystem c ν) : NearbyCycles.IntegralModel₂ c.𝒪 c.Ω := G.G.X
def ExtTop : Prop := ∀ (p k : ℕ) (ι : Type) [Fintype ι] (Φ : TraitSchemeProperty) (W : Tower p ι Φ) (J : W.Fam W.X)
  (ν : NearbyCycles.TraitValuation (W.cz W.X J).𝒪) (G : UnitaryVanishing.ModuliLinkedSystem (W.cz W.X J) ν), p.Prime → 0 < k →
  NearbyCycles.ExtensionByZeroVanishingBelow (ZMod (p ^ k)) (W.cz W.X J).dm (systemModel G) (G.b ⁻¹ᵁ G.V)
def CorrFamiliesExist : Prop := ∀ (p : ℕ) (ι : Type) [Fintype ι] (Φ : TraitSchemeProperty) (W : Tower p ι Φ) (T : ι → ℕ → MiddleDegreeVanishing.GenericallyEtaleCorrespondence W.X.A), W.IsTraitHeckeCorrespondence T →
  ∃ J : W.Fam W.X, ∀ a j (h : j ≤ 2 * Rank.r), 1 ≤ j → IsogenyCorrespondence.IsBaseChangeHeckeCorr (c := W.X.cy) (J a j h) (T a j)
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated EtaleHypercohomology done Coef)
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]

theorem towerCohomologicalInput_holds (hM : ModelSchemeHypotheses) (hGW : ModelSystemExists) (hKT : GenericFibrePointsExist) (hRot : RotationChainOfWords) (hE : EndAbs) (hR : RestAll)
    (hCz : IwahoriModel.CorrFamiliesExist) (hTop : IwahoriModel.ExtTop) (hC : ∀ p k : ℕ, p.Prime → 0 < k → NearbyCycles.UniformAbstractVanishing (ZMod (p ^ k)) p)
    (hG : ∀ p k : ℕ, p.Prime → 0 < k → NearbyCycles.GenEq (ZMod (p ^ k))) (hL : ∀ c : IwahoriModel.IsogenyCorrespondence.Cy, NearbyCycles.LiftP c.𝒪 c.Ω)
    (hSD : NearbyCycles.SpecialisationAtGaloisLevel) (hSM : NearbyCycles.SpecialisationForSmoothModel) (hER : ∀ p : ℕ, p.Prime → NearbyCycles.ExtRot p) :
    IwahoriModel.TowerCohomologicalInput NearbyCycles.BijectiveSpecialisationModPrime := by
  intro d
  refine ⟨2 * bdR d * bdB d, ?_⟩
  intro p k hp hk ι _ hd W T hT b hb R _ ρ t ht0 htH
  subst hd
  let _ : DecidableEq ι := Classical.decEq ι
  obtain ⟨J, hJ⟩ := hCz p ι (NearbyCycles.BijectiveSpecialisationModPrime p) W T hT
  obtain ⟨⟨ν, hν⟩, -, -, -, ⟨M₀, -, -, ⟨e, e', he1, he2, he3, -⟩, hcov⟩, -⟩ := hM.modelBaseChangeExists₂ (W.cz W.X J)
  obtain ⟨G⟩ := hGW (W.cz W.X J) ν hν
  have hRe := hR _ _ _ _ _ _ ν _ G.G
  obtain ⟨p0, hp0⟩ := hcov _ G.X ⟨G.G.X, G.b, G.sq⟩
  have hdn : Dense (Set.range W.X.A.g) := IwahoriModel.GenericFibreModels.dense_of_iso M₀.A W.X.A e e' he3
  let p' := IwahoriModel.GenericFibreModels.coveringToAmbientModel p0 W.X.A hdn e e' he2 he3
  have hπ2 : p'.d ≫ W.X.A.fe = G.G.X.fG := IwahoriModel.GenericFibreModels.covering_comp_genericFibre p'
  have hπ1 : p'.d ≫ W.X.A.g ≫ W.X.a = G.G.X.g ≫ G.b ≫ G.X.π := by
    change (p0.d ≫ e'.hom) ≫ W.X.A.g ≫ W.X.a = _
    rw [Category.assoc, ← Category.assoc e'.hom, he3, Category.assoc, he1, ← Category.assoc, p0.w, Category.assoc]
    exact congrArg _ hp0
  obtain ⟨hU, hTT, ⟨KT0⟩, hiso⟩ := hKT (W.cz W.X J) ν G T p'.d (fun a j h hj => hJ a j h hj) hπ1 hπ2
  have hpu : IsUnit ((p : ℕ) : (W.cz W.X J).𝒪) := by simpa using W.pu.map W.b.r
  have hpl : p ≠ W.b.L.l := by
    intro h
    have hm := W.b.ov.1
    rw [← h] at hm
    exact (IsLocalRing.mem_maximalIdeal _).1 hm W.pu
  have hndvd : ¬ p ∣ W.b.L.l := fun h => hpl ((Nat.prime_dvd_prime_iff_eq hp W.b.L.prime).1 h)
  have hlu : IsUnit ((W.b.L.l : ℕ) : ZMod (p ^ k)) :=
    (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right k ((Nat.coprime_primes W.b.L.prime hp).2 (Ne.symm hpl)))
  have hNpos : 0 < 2 * bdR (Fintype.card ι) * bdB (Fintype.card ι) := by
    have hr := Rank.pos
    have hd := Fintype.card_pos (α := ι) (h := W.ne)
    exact Nat.mul_pos (Nat.mul_pos two_pos (Nat.mul_pos hd (Nat.mul_pos (Nat.mul_pos two_pos hr) hr)))
      (pow_pos (pow_pos two_pos _) _)
  have : Coef (ZMod (p ^ k)) p k := ⟨hp, hk, ⟨RingEquiv.refl _⟩⟩
  have hext : NearbyCycles.ExtensionByZeroVanishingBelow (ZMod (p ^ k)) (W.cz W.X J).dm G.G.X (G.G.Y (dMin ι)) :=
    hRot (W.cz W.X J) ν G (fun Y => NearbyCycles.ExtensionByZeroVanishingBelow (ZMod (p ^ k)) (W.cz W.X J).dm G.G.X Y)
      (fun γ Y' Y h1 h2 h3 hY => ((hER p hp _ _ hpu (hL _) (ZMod (p ^ k)) k _ G.G.X G.G.X γ Y' Y G.G.qp G.G.qp
        h1 h2 h3).1 hY)) (by rw [G.hV]; exact hTop p k ι (NearbyCycles.BijectiveSpecialisationModPrime p) W J ν G hp hk)
  have : IsFinite W.πA := MorphismProperty.of_isPullback W.sqA inferInstance
  have : Etale W.πA := MorphismProperty.of_isPullback W.sqA inferInstance
  have : Surjective W.πA := MorphismProperty.of_isPullback W.sqA inferInstance
  have hbij := hSD _ _ _ p k W.X₀.A W.X.A W.πA W.X₀.S.X W.X.S.X W.π W.X₀.a W.X.a W.Δ W.σ hp W.isPGroup₂ W.gal W.sqA W.ovA
    hpu W.spc hk
  have hspc : NearbyCycles.SpecialFibreRestrictionInjective (ZMod (p ^ k)) (IwahoriModel.GenericFibreModels.modelOfAmbient W.X.A hdn) :=
    hSM _ _ _ _ W.X.A (IwahoriModel.GenericFibreModels.modelOfAmbient W.X.A hdn) (Iso.refl _) (Category.id_comp _) hbij
  have := IwahoriModel.GenericFibreModels.qsG G.G.X
  have := IwahoriModel.GenericFibreModels.qsG (IwahoriModel.GenericFibreModels.modelOfAmbient W.X.A hdn)
  have := IwahoriModel.GenericFibreModels.genericFibre_locallyOfFiniteType G.G.X
  have := IwahoriModel.GenericFibreModels.genericFibre_locallyOfFiniteType (IwahoriModel.GenericFibreModels.modelOfAmbient W.X.A hdn)
  obtain ⟨ρI, hρI, hfin⟩ := hE (ZMod (p ^ k)) W.E ι W.v W.b.L.l (W.cz W.X J).lne (AlgebraicClosure ℚ) G.G.X.G W.X.A.Xe
    G.G.X.fG W.X.A.fe p'.d _ _ KT0 b (hG p k hp hk) G.G.T.one hπ2 hlu hiso
  refine hfin _ hNpos ?_ R ρ t ht0 (fun a j h1 h2 => htH a j h1 h2)
  intro P φ hφ τ hτ z
  obtain ⟨m, hm⟩ := hC p k hp hk _ _ ν _ _ _ _ (G.G.toSys hRe) (IwahoriModel.GenericFibreModels.modelOfAmbient W.X.A hdn) p' hpu hndvd (hL _)
    (IwahoriModel.GenericFibreModels.qp_modelOfAmbient W.X.A hdn) inferInstance hspc hext b hb (ULift (MvPolynomial (UOperatorIndex ι) ℤ))
    (ρI.comp (ULift.ringEquiv : ULift.{1} (MvPolynomial (UOperatorIndex ι) ℤ) ≃+* _).toRingHom)
    (fun g => ULift.up (.X g)) (fun g => hρI g) φ hφ τ hτ z
  refine ⟨m, fun r => ?_⟩
  have h1 := hm r
  have h5 := IwahoriModel.GenericFibreModels.comp_aeval ρI
    (r * (∏ g, MvPolynomial.X g) ^ m * clearedRootDifferenceProduct ι W.b.L.l ^ (2 * bdR (Fintype.card ι) * bdB (Fintype.card ι)))
  have h6 : MvPolynomial.aeval (fun g => (ULift.up (MvPolynomial.X g) : ULift.{1} (MvPolynomial (UOperatorIndex ι) ℤ)))
      (r * (∏ g, MvPolynomial.X g) ^ m * clearedRootDifferenceProduct ι W.b.L.l ^ (2 * bdR (Fintype.card ι) * bdB (Fintype.card ι))) =
      MvPolynomial.aeval (fun g => (ULift.up (MvPolynomial.X g) : ULift.{1} (MvPolynomial (UOperatorIndex ι) ℤ))) r *
        (∏ g, (ULift.up (MvPolynomial.X g) : ULift.{1} (MvPolynomial (UOperatorIndex ι) ℤ))) ^ m *
        MvPolynomial.aeval (fun g => (ULift.up (MvPolynomial.X g) : ULift.{1} (MvPolynomial (UOperatorIndex ι) ℤ)))
          (clearedRootDifferenceProduct ι W.b.L.l) ^ (2 * bdR (Fintype.card ι) * bdB (Fintype.card ι)) := by
    simp only [map_mul, map_pow, map_prod, MvPolynomial.aeval_X]
  rw [← h5, h6]
  exact h1

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace IwahoriModel
namespace SpecialFibreQuasiSeparated
theorem gLift {As M C SX Xs R S𝒪 S0 : SmallScheme₂} (i : As ⟶ M) (fs : As ⟶ R) (fM : M ⟶ S𝒪) (res : R ⟶ S𝒪) (b : M ⟶ C)
    (r : S𝒪 ⟶ S0) (π : C ⟶ SX) (fS : SX ⟶ S0) (ia : Xs ⟶ SX) (fX : Xs ⟶ R)
    (h1 : IsPullback i fs fM res) (h2 : IsPullback b fM (π ≫ fS) r) (h3 : IsPullback ia fX fS (res ≫ r)) :
    ∃ g : As ⟶ Xs, g ≫ fX = fs ∧ IsPullback (i ≫ b) g π ia := by
  have T1 := h1.paste_horiz h2
  let g : As ⟶ Xs := h3.lift ((i ≫ b) ≫ π) fs (by simpa [Category.assoc] using T1.w)
  have hg1 : g ≫ ia = (i ≫ b) ≫ π := h3.lift_fst _ _ _
  have hg2 : g ≫ fX = fs := h3.lift_snd _ _ _
  refine ⟨g, hg2, IsPullback.of_bot (v₂₁ := fX) (v₂₂ := fS) (h₃₁ := res ≫ r) ?_ hg1.symm h3⟩
  rw [hg2]; exact T1
instance ciRes (O : Type) [CommRing O] [IsLocalRing O] : IsClosedImmersion (specMapOfRingHom₂ (residue O)) :=
  IsClosedImmersion.spec_of_surjective _ (residue_surjective (R := O))
theorem specialFibre_quasiCompact_separated {O : Type} [CommRing O] [IsLocalRing O] {X Xs : SmallScheme₂} [IsQuasiCompactSeparated X] (f : X ⟶ Sp O) (i : Xs ⟶ X)
    (fs : Xs ⟶ Sp (ResidueField O)) (h : IsPullback i fs f (specMapOfRingHom₂ (residue O))) : IsQuasiCompactSeparated Xs := by
  have : IsClosedImmersion i := MorphismProperty.of_isPullback (P := @IsClosedImmersion) h.flip inferInstance
  exact IsQuasiCompactSeparated.of_hom i
end SpecialFibreQuasiSeparated
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace IwahoriModel
open SpecialFibreQuasiSeparated
theorem extTop_of (hE : ExtremeCellVanishingPullback) (hF : NearbyCycles.ExtFin)
    (hMd : ∀ p k : ℕ, p.Prime → 0 < k → NearbyCycles.ModelProperties (ZMod (p ^ k)) p)
    (hL : ∀ c : IwahoriModel.IsogenyCorrespondence.Cy, NearbyCycles.LiftP c.𝒪 c.Ω) : ExtTop := by
  intro p k ι _ Φ W J ν G hp hk As i fs hpb
  have hu : IsUnit (p : W.b.𝒪) := by simpa using W.pu.map W.b.r
  obtain ⟨g, hg, P1⟩ := gLift i fs _ _ G.b _ G.X.π _ _ _ hpb G.sq (W.X.A.sqs.paste_horiz W.X.sq)
  have : IsProper g := MorphismProperty.of_isPullback (P := @IsProper) P1 G.X.isProperProj
  have : IsFinite W.πA := MorphismProperty.of_isPullback (P := @IsFinite) W.sqA inferInstance
  have : Etale W.πA := MorphismProperty.of_isPullback (P := @Etale) W.sqA inferInstance
  have : Surjective W.πA := MorphismProperty.of_isPullback (P := @Surjective) W.sqA inferInstance
  have : IsFinite W.πs := MorphismProperty.of_isPullback (P := @IsFinite) W.sqs inferInstance
  have : Etale W.πs := MorphismProperty.of_isPullback (P := @Etale) W.sqs inferInstance
  have : Surjective W.πs := MorphismProperty.of_isPullback (P := @Surjective) W.sqs inferInstance
  have : IsQuasiCompactSeparated W.X₀.A.Xs := specialFibre_quasiCompact_separated _ _ _ W.X₀.A.sqs
  have : IsQuasiCompactSeparated W.X.A.Xs := specialFibre_quasiCompact_separated _ _ _ W.X.A.sqs
  have : Smooth W.X₀.A.f := SmoothOfRelativeDimension.smooth (Rank.r ^ 2 * Fintype.card ι) _
  have : LocallyOfFiniteType W.X₀.A.fs :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) W.X₀.A.sqs inferInstance
  have sqI := ((isPullback_morphismRestrict i (G.b ⁻¹ᵁ G.V)).paste_horiz
    (isPullback_morphismRestrict G.b G.V)).paste_vert P1
  let : DecidableEq (W.cz W.X J).ι := (W.cz W.X J).dι
  obtain ⟨Ys₀, π₀, μ, hf, he, hμ, hV⟩ := hE p ι Φ W J G.X G.V _ _ _ G.cell sqI
  have := hf
  have := he
  have : IsFinite μ := MorphismProperty.of_isPullback (P := @IsFinite) hμ.flip inferInstance
  have hPB : (systemModel G).HasProperBaseChange (ZMod (p ^ k)) := (hMd p k hp hk _ _ hu (hL W.X.cy)).2.1 _ G.G.qp
  have hw : i ≫ (systemModel G).f = g ≫ (W.X.A.fs ≫ specMapOfRingHom₂ (residue W.b.𝒪)) := by
    rw [← Category.assoc, hg]; exact hpb.w
  have hsep : IsSeparated (W.X.A.fs ≫ specMapOfRingHom₂ (residue W.b.𝒪)) :=
    IsSeparated.of_comp _ (terminal.from (Sp W.b.𝒪))
  have : IsClosedImmersion i :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hpb.flip inferInstance
  have : IsSeparated (pullback.fst (systemModel G).f (W.X.A.fs ≫ specMapOfRingHom₂ (residue W.b.𝒪))) :=
    MorphismProperty.of_isPullback (P := @IsSeparated) (IsPullback.of_hasPullback _ _).flip hsep
  have : IsClosedImmersion (pullback.lift i g hw ≫ pullback.fst _ _) := by
    rw [pullback.lift_fst]; infer_instance
  have hci : IsClosedImmersion (pullback.lift i g hw) := IsClosedImmersion.of_comp _ (pullback.fst _ _)
  have hPBC : EtaleCohomologyTheory.UniversalPushforwardBaseChange (ZMod (p ^ k)) g := hPB _ i g hw hci inferInstance
  have key := hF _ _ _ p k _ _ _ W.U₀ π₀ W.πs _ _ W.π _ _ W.Δ W.σ hp W.isPGroup₂ W.gal
    (W.sqs.paste_horiz W.sqA) hk hu inferInstance W.X₀.A.fs hV (systemModel G) (G.b ⁻¹ᵁ G.V) As i fs hpb g hPBC
    (by rw [W.ovs, hg]) μ hμ.w
    (fun y₀ z h => ⟨hμ.lift y₀ z h, ⟨hμ.lift_fst _ _ _, hμ.lift_snd _ _ _⟩, fun v ⟨h1, h2⟩ =>
      hμ.hom_ext (by rw [h1, hμ.lift_fst]) (by rw [h2, hμ.lift_snd])⟩)
  exact key i fs hpb
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
namespace IsogenyEquivTransfer
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ HasStepTypesAtClosedPoint IsogenyChainsAtPoint)
open IwahoriModel.SG (Lev)
variable {p : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty}

def StepTr (W : Tower p ι Φ) {i i' : Lev W.b.D} {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)}
    {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)} {J : W.Fam X} {J' : W.Fam X'} {Jf : ι → Finset ℕ}
    (Y : FlagLevelScheme (W.cz X J) (sJ Jf)) (Y' : FlagLevelScheme (W.cz X' J') (sJ Jf)) (A : ι → Finset ℕ × Finset ℕ) (m : Y'.C ⟶ Y.C)
    (x : Sp X'.cy.κ ⟶ Y'.C) : Prop :=
  ∀ (K' : IsogenyChainsAtPoint (c := W.cz X' J') Y' X'.cy.sκ x) (K : IsogenyChainsAtPoint (c := W.cz X J) Y X.cy.sκ (x ≫ m)) a,
    (∀ b ∈ (A a).1, (K'.C a).StM X'.cy.κ b (b + 1) ↔ (K.C a).StM X.cy.κ b (b + 1)) ∧
    (∀ b ∈ (A a).2, (K'.C a).StE X'.cy.κ b (b + 1) ↔ (K.C a).StE X.cy.κ b (b + 1))

theorem hasType_iff_of_stepTransfer (hCh : UnitaryVanishing.IsogenyChainsExist) (W : Tower p ι Φ) {i i' : Lev W.b.D} {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)}
    {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)} {J : W.Fam X} {J' : W.Fam X'} {Jf : ι → Finset ℕ}
    (Y : FlagLevelScheme (W.cz X J) (sJ Jf)) (Y' : FlagLevelScheme (W.cz X' J') (sJ Jf)) (A : ι → Finset ℕ × Finset ℕ) (m : Y'.C ⟶ Y.C)
    (x : Sp X'.cy.κ ⟶ Y'.C) (hJ : UnitaryVanishing.OkJ Jf) (hx : x ≫ Y'.toXL₀.f = specMapOfRingHom₂ X'.cy.sκ)
    (hx' : (x ≫ m) ≫ Y.toXL₀.f = specMapOfRingHom₂ X.cy.sκ) (hT : StepTr W Y Y' A m x) :
    (HasStepTypesAtClosedPoint (c := W.cz X' J') (Jf := Jf) Y' A x ↔ HasStepTypesAtClosedPoint (c := W.cz X J) (Jf := Jf) Y A (x ≫ m)) := by
  constructor
  · intro h K a
    obtain ⟨K'⟩ := (hCh (W.cz X' J') Jf Y' _ X'.cy.sκ hJ).1 x hx
    exact ⟨fun b hb => ((hT K' K a).1 b hb).1 ((h K' a).1 b hb),
      fun b hb => ((hT K' K a).2 b hb).1 ((h K' a).2 b hb)⟩
  · intro h K' a
    obtain ⟨K⟩ := (hCh (W.cz X J) Jf Y _ X.cy.sκ hJ).1 (x ≫ m) hx'
    exact ⟨fun b hb => ((hT K' K a).1 b hb).2 ((h K a).1 b hb),
      fun b hb => ((hT K' K a).2 b hb).2 ((h K a).2 b hb)⟩

theorem over_m (W : Tower p ι Φ) {i i' : Lev W.b.D} {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)}
    {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)} {J : W.Fam X} {J' : W.Fam X'} {Jf : ι → Finset ℕ}
    (Y : FlagLevelScheme (W.cz X J) (sJ Jf)) (Y' : FlagLevelScheme (W.cz X' J') (sJ Jf)) (δ : W.b.D.G) (a : X'.S.X ⟶ X.S.X) (m : Y'.C ⟶ Y.C)
    (hH : W.IsHeckeMapPrimeToL X X' δ a) (hm : m ≫ Y.π = Y'.π ≫ a) (x : Sp X'.cy.κ ⟶ Y'.C)
    (hx : x ≫ Y'.toXL₀.f = specMapOfRingHom₂ X'.cy.sκ) : (x ≫ m) ≫ Y.toXL₀.f = specMapOfRingHom₂ X.cy.sκ := by
  rw [← hx]
  change (x ≫ m) ≫ Y.π ≫ X.S.f = x ≫ Y'.π ≫ X'.S.f
  rw [← hH.hk.1]
  simp only [Category.assoc]
  rw [reassoc_of% hm]

section Alg
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {O : Type} [CommRing O] [StarRing O] {V : Type} [Fintype V] {L : SplitPlaceIdempotents O V} {T : Type} [CommRing T] {g : ℕ}
  {w : V} {t t' : ℕ} {X X' : AbelianSchemeWithAction O T g} {c : Cl.Pic X.X.A} {c' : Cl.Pic X'.X.A} {J J' : Finset ℕ}

theorem etaleStep_transfer (C : UnitaryVanishing.IsogenyChainAtPlace L w t X c J) (C' : UnitaryVanishing.IsogenyChainAtPlace L w t' X' c' J') (ψ : Hom X'.X X.X) (A : Type) [CommRing A]
    [Algebra T A] (a b : ℕ) (hpr : ∀ x : X'.X.P A, L.IsPrimaryPoint X' w x → L.IsPrimaryPoint X w (Hom.app ψ _ x))
    (hsu : ∀ y : X.X.P A, L.IsPrimaryPoint X w y → ∃ x, L.IsPrimaryPoint X' w x ∧ Hom.app ψ _ x = y)
    (hk : ∀ n, n = a ∨ n = b → ∀ x : X'.X.P A, L.IsPrimaryPoint X' w x →
      (Hom.app (C'.y n).f _ x = 0 ↔ Hom.app (C.y n).f _ (Hom.app ψ _ x) = 0)) :
    C'.StE A a b ↔ C.StE A a b := by
  constructor
  · rintro ⟨x, hx, hb, ha⟩
    exact ⟨_, hpr x hx, (hk b (Or.inr rfl) x hx).1 hb, fun h => ha ((hk a (Or.inl rfl) x hx).2 h)⟩
  · rintro ⟨y, hy, hb, ha⟩
    obtain ⟨x, hx, rfl⟩ := hsu y hy
    exact ⟨x, hx, (hk b (Or.inr rfl) x hx).2 hb, fun h => ha ((hk a (Or.inl rfl) x hx).1 h)⟩

theorem stM_tr (C : UnitaryVanishing.IsogenyChainAtPlace L w t X c J) (C' : UnitaryVanishing.IsogenyChainAtPlace L w t' X' c' J') (ψ : Hom X'.X X.X) (A : Type) [CommRing A]
    [Algebra T A] (a b : ℕ) (hpr : ∀ x : X'.X.P A, L.IsPrimaryPoint X' (L.c w) x → L.IsPrimaryPoint X (L.c w) (Hom.app ψ _ x))
    (hsu : ∀ y : X.X.P A, L.IsPrimaryPoint X (L.c w) y → ∃ x, L.IsPrimaryPoint X' (L.c w) x ∧ Hom.app ψ _ x = y)
    (hk : ∀ n, n = a ∨ n = b → ∀ x : X'.X.P A, L.IsPrimaryPoint X' (L.c w) x →
      (Hom.app (C'.y n).f _ x = 0 ↔ Hom.app (C.y n).f _ (Hom.app ψ _ x) = 0)) :
    C'.StM A a b ↔ C.StM A a b := by
  constructor
  · rintro ⟨x, hx, ha, hb⟩
    exact ⟨_, hpr x hx, (hk a (Or.inl rfl) x hx).1 ha, fun h => hb ((hk b (Or.inr rfl) x hx).2 h)⟩
  · rintro ⟨y, hy, ha, hb⟩
    obtain ⟨x, hx, rfl⟩ := hsu y hy
    exact ⟨x, hx, (hk a (Or.inl rfl) x hx).2 ha, fun h => hb ((hk b (Or.inr rfl) x hx).1 h)⟩

theorem app_nsmul_id {Z : AbS T g} (N : ℕ) {S : Scheme} (t₀ : S ⟶ _root_.UnitaryShimuraModels.Sp T) (y : Z.Pt t₀) :
    Hom.app (N • Hom.id Z) t₀ y = N • y := by
  induction N with
  | zero => exact map_zero (Pt.res Z y.1 y.2)
  | succ k ih =>
    rw [add_nsmul, one_nsmul, Hom.add_app, ih, add_nsmul, one_nsmul]
    congr 1

theorem primary_map_of_oLinear {v : V} (ψ : Hom X'.X X.X) (hψ : IsOrderLinearHom X'.i X.i ψ) {S : Scheme} {t₀ : S ⟶ _root_.UnitaryShimuraModels.Sp T} (y : X'.X.Pt t₀)
    (h : L.IsPrimaryPoint X' v y) : L.IsPrimaryPoint X v (Hom.app ψ t₀ y) := by
  obtain ⟨n, h1, h2⟩ := h
  refine ⟨n, ?_, ?_⟩
  · rw [← map_nsmul, h1, map_zero]
  · show Hom.app (End.h (X.i _)) t₀ (Hom.app ψ t₀ y) = 0
    rw [← Hom.comp_app, ← hψ, Hom.comp_app]
    exact (congrArg _ h2).trans (map_zero _)

theorem primary_nsmul {v : V} {S : Scheme} {t₀ : S ⟶ _root_.UnitaryShimuraModels.Sp T} (k : ℕ) (y : X.X.Pt t₀) (h : L.IsPrimaryPoint X v y) : L.IsPrimaryPoint X v (k • y) := by
  obtain ⟨n, h1, h2⟩ := h
  refine ⟨n, by rw [smul_comm, h1, smul_zero], ?_⟩
  show Hom.app (End.h (X.i _)) t₀ (k • y) = 0
  rw [map_nsmul]
  exact (congrArg _ h2).trans (nsmul_zero _)

theorem primary_surjective_of_coprime_degree (hl : L.l.Prime) {v : V} (ψ : Hom X'.X X.X) (χ : Hom X.X X'.X) (N : ℕ) (hN : ¬ L.l ∣ N)
    (hχ : IsOrderLinearHom X.i X'.i χ) (hψχ : Hom.comp ψ χ = N • Hom.id _) {S : Scheme} {t₀ : S ⟶ _root_.UnitaryShimuraModels.Sp T} (y : X.X.Pt t₀)
    (hy : L.IsPrimaryPoint X v y) : ∃ y', L.IsPrimaryPoint X' v y' ∧ Hom.app ψ t₀ y' = y := by
  obtain ⟨n, h1, h2⟩ := hy
  have hc : Nat.Coprime N (L.l ^ n) := (Nat.Coprime.pow_right n ((Nat.coprime_comm).1 ((hl.coprime_iff_not_dvd).2 hN)))
  have : NeZero (L.l ^ n) := ⟨pow_ne_zero _ hl.ne_zero⟩
  obtain ⟨N', hmod⟩ : ∃ N' : ℕ, (N * N') % (L.l ^ n) = 1 % (L.l ^ n) := by
    refine ⟨(((ZMod.unitOfCoprime N hc)⁻¹ : (ZMod (L.l ^ n))ˣ) : ZMod (L.l ^ n)).val, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast
    rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime N hc, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hred : ∀ k : ℕ, k • y = (k % (L.l ^ n)) • y := by
    intro k
    conv_lhs => rw [← Nat.mod_add_div k (L.l ^ n)]
    rw [add_nsmul, mul_nsmul', smul_comm, h1, smul_zero, add_zero]
  refine ⟨N' • Hom.app χ t₀ y, primary_nsmul _ _ (primary_map_of_oLinear χ hχ y ⟨n, h1, h2⟩), ?_⟩
  rw [map_nsmul, ← Hom.comp_app, hψχ, app_nsmul_id, smul_smul, hred, Nat.mul_comm N' N, hmod, ← hred, one_nsmul]

end Alg

end IsogenyEquivTransfer
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
namespace IsogenyEquivTransfer
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ IsogenyChainsAtPoint)
open IwahoriModel.SG (Lev)
open _root_.UnitaryShimuraModels.AbS (Hom)
open _root_.UnitaryShimuraModels (IsOrderLinearHom)

theorem exists_lift_closedPoint_dvr (hDv : UnitaryVanishing.IntegralPointFromDVR) {c : AllPlacesAboveLSetting} {S : Set (c.ι × ℕ)} (Y : FlagLevelScheme c S) (x : Sp c.κ ⟶ Y.C)
    (hx : x ≫ Y.toXL₀.f = specMapOfRingHom₂ c.sκ) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (_ : IsDiscreteValuationRing T) (ρ : T →+* c.𝒪) (s : c.O₀ →+* T)
      (z : Sp T ⟶ Y.C), IsLocalHom ρ ∧ Function.Injective ρ ∧ ρ.comp s = c.r ∧
        specMapOfRingHom₂ ((residue c.𝒪).comp ρ) ≫ z = x ∧ z ≫ Y.toXL₀.f = specMapOfRingHom₂ s := by
  let _ := c.sΩ.toAlgebra
  have := Y.flat
  have := Y.isProperProj
  have : LocallyOfFiniteType c.S.f := by
    have := c.proj.isProper
    rw [← c.jf]; infer_instance
  have := IsogenyCorrespondence.AmbientCorrespondenceLifts.qcS c.toCx
  have hinj : Function.Injective c.sΩ := Subtype.val_injective.comp c.rinj
  have : FaithfulSMul c.O₀ c.Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have := IsogenyCorrespondence.AmbientCorrespondenceLifts.alg_sΩ c.toCy
  have hg := ((_root_.UnitaryShimuraModels.clos_holds c.O₀ (FractionRing c.O₀)).2 Y.C _ Y.toXL₀.f _ _
    (IsPullback.of_hasPullback _ (specMapOfRingHom₂ (algebraMap c.O₀ (FractionRing c.O₀))))).2.1 (x (closedPoint _))
  obtain ⟨y, hy, hyx⟩ := _root_.UnitaryShimuraModels.specL_holds c.O₀ c.Ω c.𝒪 c.r rfl Y.C Y.toXL₀.f x hx hg
  obtain ⟨T, i1, i2, i3, ρ, s, z, h1, h2, h3, h4, h5⟩ := hDv c.toCy Y.C Y.toXL₀.f y hy
  exact ⟨T, i1, i2, i3, ρ, s, z, h1, h2, h3, by
    rw [← hyx, ← h4, ← Category.assoc]; congr 1
    first | exact _root_.UnitaryShimuraModels.Cl.specMap_comp_eq₁₃ ρ (residue c.𝒪) | exact Spec.map_comp _ _ | (simp [← Spec.map_comp]; rfl) | rfl, h5⟩


theorem aff_local {T : Type} [CommRing T] [IsLocalRing T] {Z : SmallScheme₂} (x : Sp T ⟶ Z) :
    ∃ U : Z.Opens, IsAffineOpen U ∧ ⊤ ≤ x ⁻¹ᵁ U := by
  obtain ⟨U, hU, hp, -⟩ := exists_isAffineOpen_mem_and_subset (x := x.base (closedPoint T)) (U := ⊤) trivial
  exact ⟨U, hU, fun q _ => (IsLocalRing.specializes_closedPoint (R := T) q).mem_open (x ⁻¹ᵁ U).2 hp⟩

theorem isUnit_natCast_of_prime_not_dvd {O : Type} [CommRing O] [IsLocalRing O] {l M : ℕ} (hl : l.Prime) (hm : (l : O) ∈ maximalIdeal O)
    (h : ¬ l ∣ M) : IsUnit (M : O) := by
  have hc : IsCoprime (l : ℤ) (M : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_or_dvd_of_prime hl M).resolve_right h)
  obtain ⟨u, v, e⟩ := hc.map (Int.castRingHom O)
  by_contra hu
  apply (maximalIdeal.isMaximal O).ne_top
  rw [Ideal.eq_top_iff_one, ← e]
  simp only [eq_intCast, Int.cast_natCast]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ ((mem_maximalIdeal _).2 hu))

theorem not_dvd_of_isUnit_cast {O : Type} [CommRing O] [IsLocalRing O] {l n : ℕ} (hm : (l : O) ∈ maximalIdeal O)
    (h : IsUnit (n : O)) : ¬ l ∣ n := by
  rintro ⟨c, rfl⟩
  rw [Nat.cast_mul] at h
  exact (mem_maximalIdeal _).1 (Ideal.mul_mem_right _ _ hm) h

def GenCl {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {R : Type} [CommRing R] (s₀ : 𝓞 k →+* R)
    {i₁ i₂ : Lev D} {A : Type} [CommRing A] (s : R →+* A) (δ : D.G) (mm : ℕ) (u : IwahoriModel.SG.NaiveModuliObject i₁ A)
    (u' : IwahoriModel.SG.NaiveModuliObject i₂ A) (φ : Hom u.X u'.X) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (σ : A →+* Ω) (v : IwahoriModel.SG.NaiveModuliObject i₁ Ω) (v' : IwahoriModel.SG.NaiveModuliObject i₂ Ω)
    (g : v.X.A ⟶ u.X.A) (g' : v'.X.A ⟶ u'.X.A) (φΩ : Hom v.X v'.X) (p p' : IwahoriModel.SG.InfiniteLevelPoint D ((σ.comp s).comp s₀))
    (θ : Hom p.X v.X) (θ' : Hom p'.X v'.X), Function.Injective (σ.comp s) → u.IsNaiveObjectBaseChange σ v g → u'.IsNaiveObjectBaseChange σ v' g' →
    Hom.m φΩ ≫ g' = g ≫ Hom.m φ →
    IwahoriModel.SG.Rel δ p p' → IwahoriModel.SG.IsLevelImageBy i₁ p v θ → IwahoriModel.SG.IsLevelImageBy i₂ p' v' θ' →
    ∀ y, Hom.app φΩ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θ' _ (p'.μ.η (mm • y))

variable {p : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty}

theorem isog_T (hHk : SG.HomBaseChangeLift.HeckeMapAffineIsogeny) (W : Tower p ι Φ) {i i' : Lev W.b.D}
    {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)} {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)} {δ : W.b.D.G}
    {a : X'.S.X ⟶ X.S.X} (hH : W.IsHeckeMapPrimeToL X X' δ a) {T : Type} [CommRing T] [IsLocalRing T] (s : W.b.O₀ →+* T)
    (x : Sp T ⟶ X'.S.X) (u' : IwahoriModel.SG.NaiveModuliObject i' T) (u : IwahoriModel.SG.NaiveModuliObject i T) (h' : X'.cx.IsObjectAtPoint s x u')
    (h : X.cx.IsObjectAtPoint s (x ≫ a) u) :
    ∃ (mm n : ℕ) (ψ : Hom u'.X u.X) (χ : Hom u.X u'.X), ¬ W.b.L.l ∣ mm ∧ ¬ W.b.L.l ∣ n ∧ 0 < n ∧ IsOrderLinearHom u'.ι u.ι ψ ∧
      IsOrderLinearHom u.ι u'.ι χ ∧ Hom.comp χ ψ = n • Hom.id _ ∧ Hom.comp ψ χ = n • Hom.id _ ∧ GenCl W.b.s₀ s δ mm u' u ψ := by
  have hU : ∀ M, ¬ W.b.L.l ∣ M → IsUnit (M : W.b.O₀) := fun M hM => isUnit_natCast_of_prime_not_dvd W.b.L.prime W.b.ov.1 hM
  obtain ⟨M, hM, hMΛ⟩ := hH.int
  have hI := (hHk W.b.k W.b.D i i' δ W.b.O₀ W.b.s₀ X.S X'.S a W.b.inj X.ok X'.ok (hU _ X.hm) (hU _ X'.hm)
    (SmoothOfRelativeDimension.smooth (Rank.r ^ 2 * Fintype.card ι) _)
    (SmoothOfRelativeDimension.smooth (Rank.r ^ 2 * Fintype.card ι) _) hH.conj ⟨M, Nat.pos_of_ne_zero (by rintro rfl; exact hM (dvd_zero _)), hU _ hM, hMΛ⟩
    hH.hk).2
  obtain ⟨mm, n, -, hn, hmn, hnu, H⟩ := hI
  obtain ⟨U, hUa, hUx⟩ := aff_local x
  obtain ⟨φ, ψ, l1, l2, c1, c2, g⟩ := H T x s u' u U hUa hUx h' (by
    have h2 := h; simp only [IsogenyCorrespondence.Cx.IsObjectAtPoint, Category.assoc] at h2; exact h2)
  exact ⟨mm, n, φ, ψ, fun h => not_dvd_of_isUnit_cast W.b.ov.1 hnu (h.trans hmn), not_dvd_of_isUnit_cast W.b.ov.1 hnu, hn, l1, l2, c1, c2, g⟩

end IsogenyEquivTransfer
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
namespace IsogenyChainBaseChange
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ IsogenyChainsAtPoint)
open IwahoriModel.SG (Lev)
open IwahoriModel.IsogenyCorrespondence (toAbelianSchemeWithAction)
open _root_.UnitaryShimuraModels.AbS (Hom)
open _root_.UnitaryShimuraModels (IsOrderLinearHom)

variable {p : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty}

theorem chains_isogeny_baseChange (hCh : UnitaryVanishing.IsogenyChainsExist)
    (W : Tower p ι Φ) {i i' : Lev W.b.D} {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)}
    {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)} {J : W.Fam X} {J' : W.Fam X'} {Jf : ι → Finset ℕ}
    (Y : FlagLevelScheme (W.cz X J) (sJ Jf)) (Y' : FlagLevelScheme (W.cz X' J') (sJ Jf)) (m : Y'.C ⟶ Y.C) (hJ : UnitaryVanishing.OkJ Jf)
    {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (s : W.b.O₀ →+* T) (z : Sp T ⟶ Y'.C)
    (KT' : IsogenyChainsAtPoint (c := W.cz X' J') Y' s z) (KT : IsogenyChainsAtPoint (c := W.cz X J) Y s (z ≫ m))
    {T' : Type} [CommRing T'] [IsNoetherianRing T'] [IsLocalRing T'] (σ : T →+* T') (s₁ : W.b.O₀ →+* T')
    (x : Sp T' ⟶ Y'.C) (x₂ : Sp T' ⟶ Y.C) (hs : σ.comp s = s₁) (hx : specMapOfRingHom₂ σ ≫ z = x) (hx₂ : specMapOfRingHom₂ σ ≫ (z ≫ m) = x₂)
    (N : ℕ) (ψ : Hom KT'.u.X KT.u.X) (χ : Hom KT.u.X KT'.u.X) (hN : ¬ W.b.L.l ∣ N)
    (hψ : IsOrderLinearHom KT'.u.ι KT.u.ι ψ) (hχ : IsOrderLinearHom KT.u.ι KT'.u.ι χ) (hχψ : Hom.comp χ ψ = N • Hom.id _)
    (hψχ : Hom.comp ψ χ = N • Hom.id _) (e : ι) (hT : ∀ n ∈ Jf e, W.b.L.Eqv (W.w e) ((KT'.C e).y n).f (Hom.comp ((KT.C e).y n).f ψ) ∧
        W.b.L.Eqv (W.b.L.c (W.w e)) ((KT'.C e).y n).f (Hom.comp ((KT.C e).y n).f ψ)) :
    ∃ (K' : IsogenyChainsAtPoint (c := W.cz X' J') Y' s₁ x) (K : IsogenyChainsAtPoint (c := W.cz X J) Y s₁ x₂)
      (ψ : Hom (toAbelianSchemeWithAction K'.u).X (toAbelianSchemeWithAction K.u).X) (χ : Hom (toAbelianSchemeWithAction K.u).X (toAbelianSchemeWithAction K'.u).X) (N : ℕ), ¬ W.b.L.l ∣ N ∧
      IsOrderLinearHom (toAbelianSchemeWithAction K'.u).i (toAbelianSchemeWithAction K.u).i ψ ∧ IsOrderLinearHom (toAbelianSchemeWithAction K.u).i (toAbelianSchemeWithAction K'.u).i χ ∧
      Hom.comp ψ χ = N • Hom.id _ ∧ Hom.comp χ ψ = N • Hom.id _ ∧
      ∀ n ∈ Jf e, W.b.L.Eqv (W.w e) ((K'.C e).y n).f (Hom.comp ((K.C e).y n).f ψ) ∧
        W.b.L.Eqv (W.b.L.c (W.w e)) ((K'.C e).y n).f (Hom.comp ((K.C e).y n).f ψ) := by
  subst hs hx hx₂
  obtain ⟨K', e', hb', hc'⟩ := (hCh (W.cz X' J') Jf Y' T s hJ).2.1 z KT' T' σ
  obtain ⟨K, e₂, hb, hc⟩ := (hCh (W.cz X J) Jf Y T s hJ).2.1 (z ≫ m) KT T' σ
  have o' : IsActionBaseChange σ (toAbelianSchemeWithAction KT'.u) (toAbelianSchemeWithAction K'.u) e' := ⟨hb'.1, hb'.2.1⟩
  have o : IsActionBaseChange σ (toAbelianSchemeWithAction KT.u) (toAbelianSchemeWithAction K.u) e₂ := ⟨hb.1, hb.2.1⟩
  obtain ⟨ψ', hψ'⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom hb'.1 hb.1 ψ
  obtain ⟨χ', hχ'⟩ := DivisibilityAtPlaceDescent.exists_baseChange_hom hb.1 hb'.1 χ
  refine ⟨K', K, ψ', χ', N, hN, DivisibilityAtPlaceDescent.orderLinear_baseChange o' o hψ' hψ, DivisibilityAtPlaceDescent.orderLinear_baseChange o o' hχ' hχ, ?_, ?_, fun n hn => ?_⟩
  · exact DivisibilityAtPlaceDescent.baseChange_hom_unique hb.1 (DivisibilityAtPlaceDescent.baseChange_hom_comp hχ' hψ')
      (by rw [hψχ]; exact DivisibilityAtPlaceDescent.baseChange_hom_nsmul hb.1 hb.1 N DivisibilityAtPlaceDescent.baseChange_hom_id)
  · exact DivisibilityAtPlaceDescent.baseChange_hom_unique hb'.1 (DivisibilityAtPlaceDescent.baseChange_hom_comp hψ' hχ')
      (by rw [hχψ]; exact DivisibilityAtPlaceDescent.baseChange_hom_nsmul hb'.1 hb'.1 N DivisibilityAtPlaceDescent.baseChange_hom_id)
  obtain ⟨ea', hC'⟩ := hc' e
  obtain ⟨ea, hC⟩ := hc e
  obtain ⟨y1, -, y2⟩ := hC'.2.2 n hn
  obtain ⟨z1, -, z2⟩ := hC.2.2 n hn
  have hh := DivisibilityAtPlaceDescent.baseChange_hom_comp hψ' z2
  have D := fun (w : W.b.D.I) (H : W.b.L.Eqv w ((KT'.C e).y n).f (Hom.comp ((KT.C e).y n).f ψ)) =>
    (⟨DivisibilityAtPlaceDescent.dvdAt_baseChange W.b.L w o' y1 z1 y2 hh H.1, DivisibilityAtPlaceDescent.dvdAt_baseChange W.b.L w o' z1 y1 hh y2 H.2⟩ :
      W.b.L.Eqv w ((K'.C e).y n).f (Hom.comp ((K.C e).y n).f ψ'))
  exact ⟨D _ (hT n hn).1, D _ (hT n hn).2⟩

end IsogenyChainBaseChange
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open EtaleCohomologyTheory (Sp specMapOfRingHom₂ SmallScheme₂)
noncomputable section
namespace IwahoriModel
open UnitaryVanishing (AllPlacesAboveLSetting FlagLevelScheme sJ IsogenyChainsAtPoint)
open IwahoriModel.SG (Lev)
open IwahoriModel.IsogenyCorrespondence (toAbelianSchemeWithAction)
open _root_.UnitaryShimuraModels.AbS (Hom)
open _root_.UnitaryShimuraModels (IsOrderLinearHom)

variable {p : ℕ} {ι : Type} [Fintype ι] {Φ : TraitSchemeProperty}

theorem chains_baseChange_closedPoint (hCh : UnitaryVanishing.IsogenyChainsExist)
    (W : Tower p ι Φ) {i i' : Lev W.b.D} {X : TowerLevelModel W.b i (Rank.r ^ 2 * Fintype.card ι)}
    {X' : TowerLevelModel W.b i' (Rank.r ^ 2 * Fintype.card ι)} {J : W.Fam X} {J' : W.Fam X'} {Jf : ι → Finset ℕ}
    (Y : FlagLevelScheme (W.cz X J) (sJ Jf)) (Y' : FlagLevelScheme (W.cz X' J') (sJ Jf)) (m : Y'.C ⟶ Y.C) (hJ : UnitaryVanishing.OkJ Jf)
    (x : Sp X'.cy.κ ⟶ Y'.C)
    {T : Type} [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] (ρ : T →+* X'.cy.𝒪) (s : W.b.O₀ →+* T)
    (z : Sp T ⟶ Y'.C) (hρs : ρ.comp s = X'.cy.r) (hzx : specMapOfRingHom₂ ((residue X'.cy.𝒪).comp ρ) ≫ z = x)
    (KT' : IsogenyChainsAtPoint (c := W.cz X' J') Y' s z) (KT : IsogenyChainsAtPoint (c := W.cz X J) Y s (z ≫ m))
    (N : ℕ) (ψ : Hom KT'.u.X KT.u.X) (χ : Hom KT.u.X KT'.u.X) (hN : ¬ W.b.L.l ∣ N)
    (hψ : IsOrderLinearHom KT'.u.ι KT.u.ι ψ) (hχ : IsOrderLinearHom KT.u.ι KT'.u.ι χ) (hχψ : Hom.comp χ ψ = N • Hom.id _)
    (hψχ : Hom.comp ψ χ = N • Hom.id _) (e : ι) (hT : ∀ n ∈ Jf e, W.b.L.Eqv (W.w e) ((KT'.C e).y n).f (Hom.comp ((KT.C e).y n).f ψ) ∧
        W.b.L.Eqv (W.b.L.c (W.w e)) ((KT'.C e).y n).f (Hom.comp ((KT.C e).y n).f ψ)) :
    ∃ (K' : IsogenyChainsAtPoint (c := W.cz X' J') Y' X'.cy.sκ x) (K : IsogenyChainsAtPoint (c := W.cz X J) Y X.cy.sκ (x ≫ m))
      (ψ : Hom (toAbelianSchemeWithAction K'.u).X (toAbelianSchemeWithAction K.u).X) (χ : Hom (toAbelianSchemeWithAction K.u).X (toAbelianSchemeWithAction K'.u).X) (N : ℕ), ¬ W.b.L.l ∣ N ∧
      IsOrderLinearHom (toAbelianSchemeWithAction K'.u).i (toAbelianSchemeWithAction K.u).i ψ ∧ IsOrderLinearHom (toAbelianSchemeWithAction K.u).i (toAbelianSchemeWithAction K'.u).i χ ∧
      Hom.comp ψ χ = N • Hom.id _ ∧ Hom.comp χ ψ = N • Hom.id _ ∧
      ∀ n ∈ Jf e, W.b.L.Eqv (W.w e) ((K'.C e).y n).f (Hom.comp ((K.C e).y n).f ψ) ∧
        W.b.L.Eqv (W.b.L.c (W.w e)) ((K'.C e).y n).f (Hom.comp ((K.C e).y n).f ψ) :=
  IsogenyChainBaseChange.chains_isogeny_baseChange hCh W Y Y' m hJ s z KT' KT ((residue X'.cy.𝒪).comp ρ) X.cy.sκ x (x ≫ m)
    (by rw [RingHom.comp_assoc, hρs]) hzx (by rw [← hzx, Category.assoc]) N ψ χ hN hψ hχ hχψ hψχ e hT

end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel
namespace PrimeToLValuationEquiv
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {V : Type} [Fintype V]
  {L : SplitPlaceIdempotents O V} {g : ℕ} {R : Type} [CommRing R] [IsNoetherianRing R]

theorem assoc3 {g₁ g₂ g₃ g₄ : ℕ} {A₁ : AbS R g₁} {A₂ : AbS R g₂} {A₃ : AbS R g₃}
    {A₄ : AbS R g₄} (f₃ : Hom A₃ A₄) (f₂ : Hom A₂ A₃) (f₁ : Hom A₁ A₂) :
    Hom.comp (Hom.comp f₃ f₂) f₁ = Hom.comp f₃ (Hom.comp f₂ f₁) :=
  Hom.ext' (by simp only [Hom.comp_m, Category.assoc])

theorem eqv_tr (hK : LocalIsogenyCalculus) {w : V} {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction O R g} (f₁ : Hom X.X Y₁.X) (f₂ : Hom X.X Y₂.X)
    (f₃ : Hom X.X Y₃.X) (q₁ : IsLinearQuasiInvertible f₁) (q₂ : IsLinearQuasiInvertible f₂) (q₃ : IsLinearQuasiInvertible f₃) (h₁ : L.Eqv w f₁ f₂) (h₂ : L.Eqv w f₂ f₃) :
    L.Eqv w f₁ f₃ := by
  have D := fun (Y Y' : AbelianSchemeWithAction O R g) (a : Hom X.X Y.X) (b : Hom X.X Y'.X) (qa : IsLinearQuasiInvertible a) (qb : IsLinearQuasiInvertible b) =>
    ((hK.dv O V L g R).2.2.2.2.2 w X Y Y' a b qa qb.1).1
  refine ⟨(D _ _ f₁ f₃ q₁ q₃).2 ?_, (D _ _ f₃ f₁ q₃ q₁).2 ?_⟩
  · exact fun T _ _ x hx => ((D _ _ f₂ f₃ q₂ q₃).1 h₂.1) T x (((D _ _ f₁ f₂ q₁ q₂).1 h₁.1) T x hx)
  · exact fun T _ _ x hx => ((D _ _ f₂ f₁ q₂ q₁).1 h₁.2) T x (((D _ _ f₃ f₂ q₃ q₂).1 h₂.2) T x hx)

theorem eqv_precomp (hK : LocalIsogenyCalculus) {w : V} {Z X Y₁ Y₂ : AbelianSchemeWithAction O R g} (f₁ : Hom X.X Y₁.X) (f₂ : Hom X.X Y₂.X) (h : Hom Z.X X.X)
    (qh : IsLinearQuasiInvertible h) (q₁ : IsLinearQuasiInvertible f₁) (q₂ : IsLinearQuasiInvertible f₂) (e : L.Eqv w f₁ f₂) : L.Eqv w (Hom.comp f₁ h) (Hom.comp f₂ h) :=
  ⟨(((hK.dv O V L g R).2.2.2.2.2 w X Y₁ Y₂ f₁ f₂ q₁ q₂.1).2.1 Z h qh).2 e.1,
    (((hK.dv O V L g R).2.2.2.2.2 w X Y₂ Y₁ f₂ f₁ q₂ q₁.1).2.1 Z h qh).2 e.2⟩

theorem oLin_mul_endomorphism (X : AbelianSchemeWithAction O R g) (k : ℕ) : IsOrderLinearHom X.i X.i (L.mul X k) := fun b => by
  simp only [SplitPlaceIdempotents.mul, Hom.comp_nsmul, Hom.nsmul_comp, Hom.comp_id, Hom.id_comp]

theorem isQ_mul_endomorphism (X : AbelianSchemeWithAction O R g) (k : ℕ) : IsLinearQuasiInvertible (L.mul X k) :=
  ⟨oLin_mul_endomorphism X k, Hom.id _, L.l ^ k, pow_pos L.prime.pos _, by simp only [SplitPlaceIdempotents.mul, Hom.id_comp]⟩

theorem dvdAt_of_factor (hK : LocalIsogenyCalculus) {w : V} {X Y Y' : AbelianSchemeWithAction O R g} {f : Hom X.X Y.X} {f' : Hom X.X Y'.X}
    (ρ : Hom Y.X Y'.X) (h : Hom.comp ρ f = f') : L.DividesAtPlace w f f' :=
  ⟨1, ρ, ((hK.dv O V L g R).1 w).1, by rw [map_one, ← h]; exact Hom.comp_id _⟩

theorem eqv_psi (hK : LocalIsogenyCalculus) (w : V) {X Y Z : AbelianSchemeWithAction O R g} (h : Hom X.X Y.X) (ψ : Hom Y.X Z.X) (χ : Hom Z.X Y.X)
    (N : ℕ) (hN : ¬ L.l ∣ N) (c : Hom.comp χ ψ = N • Hom.id _) : L.Eqv w h (Hom.comp ψ h) := by
  refine ⟨dvdAt_of_factor hK ψ rfl, ⟨(N : O), χ, ((hK.dv O V L g R).1 w).2.2.2.2.2.1 N hN, ?_⟩⟩
  rw [IwahoriModel.OrderActionQuasiInverse.act_nat, ← assoc3, c, Hom.comp_nsmul, Hom.nsmul_comp, Hom.comp_id, Hom.id_comp]

theorem eqv_mul (hK : LocalIsogenyCalculus) (u : V) {X' X Y' Y : AbelianSchemeWithAction O R g} (f' : Hom X'.X Y'.X) (f : Hom X.X Y.X) (ψ : Hom X'.X X.X)
    (χ : Hom X.X X'.X) (N : ℕ) (hN : ¬ L.l ∣ N) (c : Hom.comp χ ψ = N • Hom.id _) (k : ℕ)
    (qf' : IsLinearQuasiInvertible f') (qf : IsLinearQuasiInvertible f) (qψ : IsLinearQuasiInvertible ψ) (h₁ : L.Eqv u f' (L.mul X' k)) (h₂ : L.Eqv u f (L.mul X k)) :
    L.Eqv u f' (Hom.comp f ψ) := by
  have e1 := eqv_psi (L := L) hK u (L.mul X' k) ψ χ N hN c
  have hc : Hom.comp ψ (L.mul X' k) = Hom.comp (L.mul X k) ψ := by
    simp only [SplitPlaceIdempotents.mul, Hom.comp_nsmul, Hom.nsmul_comp, Hom.comp_id, Hom.id_comp]
  rw [hc] at e1
  have e2 := eqv_precomp hK (L.mul X k) f ψ qψ (isQ_mul_endomorphism X k) qf ⟨h₂.2, h₂.1⟩
  have q3 := (hK.dv O V L g R).2.2.1 X' X X ψ (L.mul X k) qψ (isQ_mul_endomorphism X k)
  have q4 := (hK.dv O V L g R).2.2.1 X' X Y ψ f qψ qf
  exact eqv_tr hK _ _ _ qf' q3 q4 (eqv_tr hK _ _ _ qf' (isQ_mul_endomorphism X' k) q3 h₁ e1) e2

section edge
variable [IsLocalRing R] {w : V} {t : ℕ} {X : AbelianSchemeWithAction O R g} {c : Cl.Pic X.X.A} {J : Finset ℕ} (C : UnitaryVanishing.IsogenyChainAtPlace L w t X c J)

theorem mul_comp_mul_eq_add (X : AbelianSchemeWithAction O R g) (j k : ℕ) : Hom.comp (L.mul X j) (L.mul X k) = L.mul X (j + k) := by
  simp only [SplitPlaceIdempotents.mul, Hom.comp_nsmul, Hom.comp_id, smul_smul, pow_add, mul_comm]

theorem isQ_chain_map_of_mem (a : ℕ) (ha : a ∈ J) : IsLinearQuasiInvertible (C.y a).f := by
  have hf := (C.typ a ha).2.toAtW
  exact ⟨hf.lin, by obtain ⟨f₀, h0⟩ := hf.qi; exact ⟨f₀, _, pow_pos L.prime.pos _, h0⟩⟩

theorem eqv_0w (hK : LocalIsogenyCalculus) (h0 : 0 ∈ J) : L.Eqv w (C.y 0).f (L.mul X 0) := by
  have hT := (C.typ 0 h0).2
  have hq := isQ_chain_map_of_mem C 0 h0
  have hd : L.HasKernelDegreeAtPlace w (C.y 0).f 0 := by simpa using hT.dg
  have hv := ((hK.dg O V L g R w X _ X (C.y 0).f hq).2.2.2.2.1).1 hd
  have e0 : L.mul X 0 = Hom.id X.X := by simp [SplitPlaceIdempotents.mul]
  exact ⟨by rw [e0]; exact hv, dvdAt_of_factor hK (C.y 0).f (by rw [e0, Hom.comp_id])⟩

theorem eqv_0c (hK : LocalIsogenyCalculus) (hm1 : L.HasKernelDegreeAtPlace (L.c w) (L.mul X 1) (2 * Rank.r)) (h0 : 0 ∈ J) :
    L.Eqv (L.c w) (C.y 0).f (L.mul X 2) := by
  have hT := (C.typ 0 h0).2
  have hq := isQ_chain_map_of_mem C 0 h0
  obtain ⟨g', hg'⟩ := hT.toAtW.qi
  have hv1 : L.DividesAtPlace (L.c w) (C.y 0).f (L.mul X 2) := dvdAt_of_factor hK g' hg'
  have hd : L.HasKernelDegreeAtPlace (L.c w) (C.y 0).f (2 * Rank.r + 2 * Rank.r) := by simpa using hT.dgc
  have hm2 : L.HasKernelDegreeAtPlace (L.c w) (L.mul X 2) (2 * Rank.r + 2 * Rank.r) := by
    have := (hK.dg O V L g R (L.c w) X X X (L.mul X 1) (isQ_mul_endomorphism X 1)).2.2.1 (L.mul X 1) _ _ (isQ_mul_endomorphism X 1) hm1 hm1
    rwa [mul_comp_mul_eq_add] at this
  exact ⟨hv1, ((hK.dg O V L g R (L.c w) X _ X (C.y 0).f hq).2.2.2.1 (L.mul X 2) _ _ (isQ_mul_endomorphism X 2) hd hm2 hv1).2 rfl⟩

theorem eqv_rw (hK : LocalIsogenyCalculus) (h0 : 2 * Rank.r ∈ J) : L.Eqv w (C.y (2 * Rank.r)).f (L.mul X 1) := by
  have hT := (C.typ _ h0).2
  have hq := isQ_chain_map_of_mem C _ h0
  have hd : L.HasKernelDegreeAtPlace w (C.y (2 * Rank.r)).f (2 * Rank.r) := by simpa using hT.dg
  exact ⟨hT.dv, ((hK.dg O V L g R w X _ X (C.y (2 * Rank.r)).f hq).2.2.2.1 (L.mul X 1) _ _ (isQ_mul_endomorphism X 1) hd C.hgt
    hT.dv).2 rfl⟩

theorem eqv_rc (hK : LocalIsogenyCalculus) (ht : ¬ L.l ∣ t) (h0 : 2 * Rank.r ∈ J) :
    L.Eqv (L.c w) (C.y (2 * Rank.r)).f (L.mul X 1) := by
  have hT := (C.typ _ h0).2
  have hv := (eqv_rw C hK h0).2
  obtain ⟨g', hg'⟩ := hT.toAtW.qi
  have hA := (hK.atPlace₃ O V L g R w X X X c c c).1 1
  have hmm : Hom.comp (L.mul X 1) (L.mul X 1) = L.mul X 2 := mul_comp_mul_eq_add X 1 1
  have F1 := (hK.fw O V L g R w 2 t X _ X c (C.y (2 * Rank.r)).c c (C.y (2 * Rank.r)).f
    (L.mul X 1) ht (C.y (2 * Rank.r)).pol C.pol).1 g' (L.mul X 1) hT.toAtW.lin (oLin_mul_endomorphism X 1) hg' hmm
    hT.toAtW.mult hA.mult
  have F2 := (hK.fw O V L g R w 2 t X X _ c c (C.y (2 * Rank.r)).c (L.mul X 1)
    (C.y (2 * Rank.r)).f ht C.pol (C.y (2 * Rank.r)).pol).1 (L.mul X 1) g' (oLin_mul_endomorphism X 1) hT.toAtW.lin hmm hg'
    hA.mult hT.toAtW.mult
  exact ⟨F2.1.1 hv, F1.1.1 hT.dv⟩

end edge

end PrimeToLValuationEquiv
end IwahoriModel
end
end
