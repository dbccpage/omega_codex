import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.InfiniteLevelPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ParahoricCells.NormalisedValuation
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ExtremeCell.OrdinaryLocus
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.ClosedSubschemeCriterion
import Gln.Reciprocity.RegularWeight.ModuliSpaces.PELModuli.Main
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ParahoricCells.TangentChains
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.MultiplierClosed
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ParahoricCells.ChainExistence
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.Specialisation
import Gln.Reciprocity.RegularWeight.ModuliSpaces.ParahoricCells.ChainTypeLocal
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModels.BaseSchemes
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace UnitaryVanishing.GenericFibreDensity
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)

theorem genPt {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
    (y : Sp K) : ((spm (algebraMap O K)) y).asIdeal = ⊥ := by
  have := y.isPrime
  have hy : y.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
  change Ideal.comap (algebraMap O K) y.asIdeal = ⊥
  rw [hy, ← RingHom.ker_eq_comap_bot]
  exact (RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective O K)

theorem denseGen {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
    {M G : SmallScheme₄} {f : M ⟶ Sp O} [Flat f] {g : G ⟶ M} {fG : G ⟶ Sp K}
    (sq : IsPullback g fG f (spm (algebraMap O K))) : Dense (Set.range g) := by
  have hsub : ∀ x : M, (∃ y : Sp K, spm (algebraMap O K) y = f x) → x ∈ Set.range g := by
    rintro x ⟨y, hy⟩
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
    refine ⟨sq.isoPullback.inv z, ?_⟩
    rw [← Scheme.Hom.comp_apply, sq.isoPullback_inv_fst, hz]
  obtain ⟨y₀⟩ : Nonempty (Sp K) := inferInstance
  intro x
  have hsp : spm (algebraMap O K) y₀ ⤳ f x := by
    refine (PrimeSpectrum.le_iff_specializes (R := O) (spm (algebraMap O K) y₀) (f x)).1 ?_
    change (spm (algebraMap O K) y₀).asIdeal ≤ (f x).asIdeal
    rw [genPt]
    exact bot_le
  obtain ⟨x', hx', hfx'⟩ := Flat.generalizingMap f hsp
  exact specializes_iff_mem_closure.1 hx' |> fun h => closure_mono (Set.singleton_subset_iff.2 (hsub x' ⟨y₀, hfx'.symm⟩)) h

end UnitaryVanishing.GenericFibreDensity
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing.GenericFibreDensity
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open _root_.IwahoriModel.SG IwahoriModel.IsogenyCorrespondence

theorem smA (c : Cy) : Smooth c.A.f := SmoothOfRelativeDimension.smooth c.dm c.A.f

abbrev ambientSchemeModel (c : Cy) : NearbyCycles.IntegralModel₂ c.𝒪 c.Ω where
  M := c.A.X
  f := c.A.f
  lft := by have := smA c; infer_instance
  G := c.A.Xe
  g := c.A.g
  fG := c.A.fe
  sq := c.A.sqe
  dense := by
    have := (inferInstance : EtaleCohomologyTheory.Trait c.𝒪 c.Ω).fr
    have := smA c
    exact denseGen c.A.sqe

abbrev ambientBaseChange (c : Cy) : ModelBaseChange₃ c c.S.f := ⟨ambientSchemeModel c, c.a, c.sq⟩

section
variable (c : AllPlacesAboveLSetting) {S : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) (M : ModelBaseChange₃ c.toCy X.toXL₀.f)

def pi0 : M.A.M ⟶ c.A.X := c.sq.lift (M.b ≫ X.π) M.A.f (by rw [Category.assoc]; exact M.sq.w)

theorem pi0_sq : IsPullback M.b (pi0 c X M) X.π c.a := by
  refine IsPullback.of_bot (v₂₁ := c.A.f) (v₂₂ := c.S.f) ?_ (c.sq.lift_fst _ _ _).symm c.sq
  rw [pi0, c.sq.lift_snd]
  exact M.sq

def d0 : M.A.G ⟶ c.A.Xe := c.A.sqe.lift (M.A.g ≫ pi0 c X M) M.A.fG
  (by rw [Category.assoc, pi0, c.sq.lift_snd]; exact M.A.sq.w)

theorem d0_sq : IsPullback M.A.g (d0 c X M) (pi0 c X M) c.A.g := by
  refine IsPullback.of_bot (v₂₁ := c.A.fe) (v₂₂ := c.A.f) ?_ (c.A.sqe.lift_fst _ _ _).symm c.A.sqe
  rw [d0, c.A.sqe.lift_snd]
  have : pi0 c X M ≫ c.A.f = M.A.f := c.sq.lift_snd _ _ _
  rw [this]
  exact M.A.sq

theorem genericCover_isFinite_and_etale : IsFinite (d0 c X M) ∧ Etale (d0 c X M) := by
  have pb := c.A.sqe.paste_horiz c.sq
  rw [AmbientCorrespondenceLifts.specMap_algebraMap_comp_generic] at pb
  exact X.et c.Ω c.sΩ c.A.Xe M.A.G (c.A.g ≫ c.a) c.A.fe (M.A.g ≫ M.b) (d0 c X M)
    (Subtype.val_injective.comp c.rinj) pb ((d0_sq c X M).paste_horiz (pi0_sq c X M))

def levelModelCovering : NearbyCycles.Cov M.A (ambientSchemeModel c.toCy) where
  π := pi0 c X M
  ov := c.sq.lift_snd _ _ _
  pr := by
    have := X.isProperProj
    exact MorphismProperty.of_isPullback (P := @IsProper) (pi0_sq c X M) this
  d := d0 c X M
  w := c.A.sqe.lift_fst _ _ _
  fin := (genericCover_isFinite_and_etale c X M).1
  et := (genericCover_isFinite_and_etale c X M).2
end

theorem part0' (c : AllPlacesAboveLSetting) : ∃ M₀ : ModelBaseChange₃ c.toCy c.S.f, M₀.A.QP ∧ SmoothOfRelativeDimension c.dm M₀.A.f ∧
    (∃ (e : M₀.A.M ≅ c.A.X) (e' : M₀.A.G ≅ c.A.Xe), e.hom ≫ c.a = M₀.b ∧ e.hom ≫ c.A.f = M₀.A.f ∧
      e'.hom ≫ c.A.g = M₀.A.g ≫ e.hom ∧ e'.hom ≫ c.A.fe = M₀.A.fG) ∧
    ∀ (S : Set (c.ι × ℕ)) (X : FlagLevelScheme c S) (M : ModelBaseChange₃ c.toCy X.toXL₀.f), ∃ p : NearbyCycles.Cov M.A M₀.A, p.π ≫ M₀.b = M.b ≫ X.π := by
  refine ⟨ambientBaseChange c.toCy, ⟨c.A.Xb, c.A.fb, c.A.j, c.A.proj, c.A.jf, inferInstance⟩, c.A.sm,
    ⟨Iso.refl _, Iso.refl _, by simp [ambientBaseChange], by simp [ambientBaseChange, ambientSchemeModel], by simp [ambientBaseChange, ambientSchemeModel], by simp [ambientBaseChange, ambientSchemeModel]⟩,
    fun S X M => ⟨levelModelCovering c X M, c.sq.lift_fst _ _ _⟩⟩

end UnitaryVanishing.GenericFibreDensity
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing.GenericFibreDensity
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open _root_.IwahoriModel.SG IwahoriModel.IsogenyCorrespondence

section
variable {c : AllPlacesAboveLSetting} {S : Set (c.ι × ℕ)} (X : FlagLevelScheme c S)

abbrev pbX : SmallScheme₄ := pullback X.π c.a
abbrev fX : pbX X ⟶ Sp c.𝒪 := pullback.snd X.π c.a ≫ c.A.f

theorem sqX : IsPullback (pullback.fst X.π c.a) (fX X) X.toXL₀.f (spm c.r) :=
  (IsPullback.of_hasPullback X.π c.a).paste_vert c.sq

theorem prX : IsProper (pullback.snd X.π c.a) := by
  have := X.isProperProj
  infer_instance

theorem qsX : EtaleCohomologyTheory.IsQuasiCompactSeparated (pbX X) := by
  have := prX X
  have := smA c.toCy
  have : CompactSpace (pbX X) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd X.π c.a)
  exact ⟨this, AmbientCorrespondenceLifts.sepOf (fX X)⟩

theorem locallyOfFiniteType_structureMap₃ : LocallyOfFiniteType (fX X) := by
  have := prX X
  have := smA c.toCy
  infer_instance

theorem flX : Flat (fX X) := by
  have := X.flat
  exact MorphismProperty.of_isPullback (P := @Flat) (sqX X) this

abbrev integralModelPullback : NearbyCycles.IntegralModel₂ c.𝒪 c.Ω where
  M := pbX X
  f := fX X
  qs := qsX X
  lft := locallyOfFiniteType_structureMap₃ X
  G := pullback (fX X) (spm (algebraMap c.𝒪 c.Ω))
  g := pullback.fst _ _
  fG := pullback.snd _ _
  sq := IsPullback.of_hasPullback _ _
  dense := by
    have := (inferInstance : EtaleCohomologyTheory.Trait c.𝒪 c.Ω).fr
    have := flX X
    exact denseGen (IsPullback.of_hasPullback _ _)

abbrev mbX : ModelBaseChange₃ c.toCy X.toXL₀.f := ⟨integralModelPullback X, pullback.fst X.π c.a, sqX X⟩

theorem qpX : (integralModelPullback X).QP := by
  obtain ⟨Xb, fb, m, hp, hm, hq⟩ := X.qp
  have P := IsPullback.of_hasPullback fb (spm c.r)
  refine ⟨_, pullback.snd fb (spm c.r), P.lift (pullback.fst X.π c.a ≫ m) (fX X) ?_, hp.bc c.r P,
    P.lift_snd _ _ _, ?_⟩
  · rw [Category.assoc, hm]
    exact (sqX X).w
  · have Q : IsPullback (pullback.fst X.π c.a) (P.lift (pullback.fst X.π c.a ≫ m) (fX X)
        (by rw [Category.assoc, hm]; exact (sqX X).w)) m (pullback.fst fb (spm c.r)) := by
      refine IsPullback.of_bot (v₂₁ := pullback.snd fb (spm c.r)) (v₂₂ := fb) ?_ (P.lift_fst _ _ _).symm P
      rw [P.lift_snd, hm]
      exact sqX X
    exact MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) Q hq
end

theorem exists_quasiProjective_model (c : AllPlacesAboveLSetting) : ∀ (S : Set (c.ι × ℕ)) (X : FlagLevelScheme c S), ∃ M : ModelBaseChange₃ c.toCy X.toXL₀.f, M.A.QP :=
  fun _ X => ⟨mbX X, qpX X⟩

end UnitaryVanishing.GenericFibreDensity
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing.GenericFibreDensity
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open _root_.IwahoriModel.SG IwahoriModel.IsogenyCorrespondence

theorem exists_specializes_in_genericFibre {c : AllPlacesAboveLSetting} {S : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) (t : X.C) :
    ∃ t', t' ⤳ t ∧ ((X.π ≫ c.S.f) t').asIdeal = ⊥ := by
  have := X.flat
  have hsp : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum c.O₀) ⤳ X.toXL₀.f t :=
    (PrimeSpectrum.le_iff_specializes _ _).1 bot_le
  obtain ⟨t', h1, h2⟩ := Flat.generalizingMap X.toXL₀.f hsp
  exact ⟨t', h1, by rw [h2]⟩

theorem exists_levelTransition_map {c : AllPlacesAboveLSetting} {S S' : Set (c.ι × ℕ)} (X : FlagLevelScheme c S) (X' : FlagLevelScheme c S') (h : S' ⊆ S) :
    ∃ m : X.C ⟶ X'.C, m ≫ X'.π = X.π ∧ ∀ x hx, m ≫ X'.pr x hx = X.pr x (h hx) := by
  have := X.red
  refine X'.lift X.C X.π (fun x hx => X.pr x (h hx)) this (exists_specializes_in_genericFibre X) (fun x hx => X.ov x (h hx)) ?_
  intro Ω _ _ _ s t hs ht
  obtain ⟨p, hp⟩ := X.surj Ω s t hs ht
  exact ⟨p, hp.1, fun x hx => hp.2 x (h hx)⟩

section
variable {c : AllPlacesAboveLSetting} {S S' : Set (c.ι × ℕ)} {X : FlagLevelScheme c S} {X' : FlagLevelScheme c S'} (M : ModelBaseChange₃ c.toCy X.toXL₀.f)
  (M' : ModelBaseChange₃ c.toCy X'.toXL₀.f) {m : X.C ⟶ X'.C} (hm : m ≫ X'.π = X.π)
include hm

theorem fm : m ≫ X'.toXL₀.f = X.toXL₀.f := by
  rw [XL₀.f, ← Category.assoc, hm]

def piV : M.A.M ⟶ M'.A.M := M'.sq.lift (M.b ≫ m) M.A.f (by rw [Category.assoc, fm hm]; exact M.sq.w)

theorem modelTransition_comp_projection : piV M M' hm ≫ pi0 c X' M' = pi0 c X M := by
  apply c.sq.hom_ext
  · rw [Category.assoc, pi0, pi0, c.sq.lift_fst, c.sq.lift_fst, ← Category.assoc, piV, M'.sq.lift_fst,
      Category.assoc, hm]
  · rw [Category.assoc, pi0, pi0, c.sq.lift_snd, c.sq.lift_snd, piV, M'.sq.lift_snd]

def dV : M.A.G ⟶ M'.A.G := M'.A.sq.lift (M.A.g ≫ piV M M' hm) M.A.fG
  (by rw [Category.assoc, piV, M'.sq.lift_snd]; exact M.A.sq.w)

theorem dV_comp_d0 : dV M M' hm ≫ d0 c X' M' = d0 c X M := by
  apply c.A.sqe.hom_ext
  · rw [Category.assoc, d0, d0, c.A.sqe.lift_fst, c.A.sqe.lift_fst, ← Category.assoc, dV, M'.A.sq.lift_fst,
      Category.assoc, modelTransition_comp_projection]
  · rw [Category.assoc, d0, d0, c.A.sqe.lift_snd, c.A.sqe.lift_snd, dV, M'.A.sq.lift_snd]

def modelTransitionCovering : NearbyCycles.Cov M.A M'.A where
  π := piV M M' hm
  ov := M'.sq.lift_snd _ _ _
  pr := by
    have : IsProper (piV M M' hm ≫ pi0 c X' M') := by rw [modelTransition_comp_projection]; exact (levelModelCovering c X M).pr
    have := (levelModelCovering c X' M').pr
    exact IsProper.of_comp _ (pi0 c X' M')
  d := dV M M' hm
  w := M'.A.sq.lift_fst _ _ _
  fin := by
    have := (genericCover_isFinite_and_etale c X' M').1
    have : IsFinite (dV M M' hm ≫ d0 c X' M') := by rw [dV_comp_d0]; exact (genericCover_isFinite_and_etale c X M).1
    exact IsFinite.of_comp _ (d0 c X' M')
  et := by
    have := (genericCover_isFinite_and_etale c X' M').2
    have : Etale (dV M M' hm ≫ d0 c X' M') := by rw [dV_comp_d0]; exact (genericCover_isFinite_and_etale c X M).2
    exact Etale.of_comp _ (d0 c X' M')
end

theorem exists_transition_covering_compatible (c : AllPlacesAboveLSetting) : ∀ (S S' : Set (c.ι × ℕ)) (X : FlagLevelScheme c S) (X' : FlagLevelScheme c S') (h : S' ⊆ S) (M : ModelBaseChange₃ c.toCy X.toXL₀.f)
    (M' : ModelBaseChange₃ c.toCy X'.toXL₀.f), ∃ (m : X.C ⟶ X'.C) (p : NearbyCycles.Cov M.A M'.A), m ≫ X'.π = X.π ∧
      (∀ x hx, m ≫ X'.pr x hx = X.pr x (h hx)) ∧ p.π ≫ M'.b = M.b ≫ m := by
  intro S S' X X' h M M'
  obtain ⟨m, hm, hpr⟩ := exists_levelTransition_map X X' h
  exact ⟨m, modelTransitionCovering M M' hm, hm, hpr, M'.sq.lift_fst _ _ _⟩

end UnitaryVanishing.GenericFibreDensity
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing.GenericFibreDensity
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open _root_.IwahoriModel.SG IwahoriModel.IsogenyCorrespondence

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc pullback.lift_snd_assoc
  IsPullback.lift_fst IsPullback.lift_snd IsPullback.lift_fst_assoc IsPullback.lift_snd_assoc
section
variable {A S A' S' B' B C T : SmallScheme₄} {a : A ⟶ S} {fA : A ⟶ B'} {fS : S ⟶ B} {b : B' ⟶ B}
  {a' : A' ⟶ S'} {fA' : A' ⟶ B'} {fS' : S' ⟶ B}
  {c₁ : C ⟶ S'} {c₂ : C ⟶ S} {bT : T ⟶ C} {t₁ : T ⟶ A'} {t₂ : T ⟶ A}
theorem finLift2 (sq : IsPullback a fA fS b) (sq' : IsPullback a' fA' fS' b) (ov : c₁ ≫ fS' = c₂ ≫ fS)
    (ovT : t₁ ≫ fA' = t₂ ≫ fA) (hb : IsPullback bT t₂ c₂ a) (h1 : t₁ ≫ a' = bT ≫ c₁)
    (hf : IsFinite (pullback.lift c₁ c₂ ov)) : IsFinite (pullback.lift t₁ t₂ ovT) := by
  let μ : pullback fA' fA ⟶ pullback fS' fS := pullback.lift (pullback.fst _ _ ≫ a') (pullback.snd _ _ ≫ a)
    (by simp only [Category.assoc, sq.w, sq'.w, pullback.condition_assoc])
  have hc : bT ≫ pullback.lift c₁ c₂ ov = pullback.lift t₁ t₂ ovT ≫ μ := by
    apply pullback.hom_ext <;> simp [μ, h1, hb.w]
  have P : IsPullback bT (pullback.lift t₁ t₂ ovT) (pullback.lift c₁ c₂ ov) μ := by
    refine ⟨⟨hc⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => hb.lift s.fst (s.snd ≫ pullback.snd _ _) ?_) (fun s => hb.lift_fst _ _ _) ?_ ?_⟩⟩
    · have := congr($(s.condition) ≫ pullback.snd _ _)
      simpa [μ] using this
    · intro s
      have e₁ := congr($(s.condition) ≫ pullback.fst _ _)
      simp only [Category.assoc, pullback.lift_fst, μ] at e₁
      apply pullback.hom_ext
      · apply sq'.hom_ext
        · simp [h1, e₁]
        · simp [ovT, pullback.condition]
      · simp
    · intro s m h₁ h₂
      apply hb.hom_ext
      · simpa using h₁
      · simp [← h₂]
  exact MorphismProperty.of_isPullback P hf
end

section
variable {c : AllPlacesAboveLSetting}

theorem isFinite_and_etale_genericFibre_baseChange {Y C : SmallScheme₄} {f : Y ⟶ Sp c.O₀} (M : ModelBaseChange₃ c.toCy f) {q : C ⟶ Y} (hq : GenEt c q f)
    (N : NearbyCycles.IntegralModel₂ c.𝒪 c.Ω) (b' : N.M ⟶ C) (c' : N.M ⟶ M.A.M) (P : IsPullback b' c' q M.b)
    (hf : N.f = c' ≫ M.A.f) (d : N.G ⟶ M.A.G) (hd : d ≫ M.A.g = N.g ≫ c') (hd' : d ≫ M.A.fG = N.fG) :
    IsFinite d ∧ Etale d := by
  have L : IsPullback N.g d c' M.A.g := by
    refine IsPullback.of_bot (v₂₁ := M.A.fG) (v₂₂ := M.A.f) ?_ hd.symm M.A.sq
    rw [hd', ← hf]
    exact N.sq
  have pb := M.A.sq.paste_horiz M.sq
  rw [AmbientCorrespondenceLifts.specMap_algebraMap_comp_generic] at pb
  exact hq c.Ω c.sΩ M.A.G N.G (M.A.g ≫ M.b) M.A.fG (N.g ≫ b') d (Subtype.val_injective.comp c.rinj) pb
    (L.paste_horiz P)

end
end UnitaryVanishing.GenericFibreDensity
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing.GenericFibreDensity
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open _root_.IwahoriModel.SG IwahoriModel.IsogenyCorrespondence

section
variable {c : AllPlacesAboveLSetting} {S S' : Set (c.ι × ℕ)} {X : FlagLevelScheme c S} {X' : FlagLevelScheme c S'} {a : c.ι} {j : ℕ} {hj : j ≤ 2 * Rank.r}
  {g : IwahoriModel.LocalGL₃ (c.v a)} (γ : HeckeCorrespondenceScheme₃ X X' a j hj g) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (M' : ModelBaseChange₃ c.toCy X'.toXL₀.f)

abbrev cM : SmallScheme₄ := pullback γ.c₂ M.b
abbrev cc₂ : cM γ M ⟶ M.A.M := pullback.snd _ _
abbrev correspondenceBaseChangeFst : cM γ M ⟶ γ.C := pullback.fst _ _
abbrev cf : cM γ M ⟶ Sp c.𝒪 := cc₂ γ M ≫ M.A.f

theorem isPullback_correspondenceBaseChangeFst : IsPullback (correspondenceBaseChangeFst γ M) (cf γ M) (γ.c₂ ≫ X.toXL₀.f) (spm c.r) :=
  (IsPullback.of_hasPullback γ.c₂ M.b).paste_vert M.sq

def cc₁ : cM γ M ⟶ M'.A.M := M'.sq.lift (correspondenceBaseChangeFst γ M ≫ γ.c₁) (cf γ M)
  (by rw [Category.assoc, γ.ov]; exact (isPullback_correspondenceBaseChangeFst γ M).w)

theorem cc₁_f : cc₁ γ M M' ≫ M'.A.f = cf γ M := M'.sq.lift_snd _ _ _

theorem sq2 : IsPullback (correspondenceBaseChangeFst γ M) (cc₁ γ M M') γ.c₁ M'.b := by
  refine IsPullback.of_bot (v₂₁ := M'.A.f) (v₂₂ := X'.toXL₀.f) ?_ (M'.sq.lift_fst _ _ _).symm M'.sq
  rw [cc₁_f, γ.ov]
  exact isPullback_correspondenceBaseChangeFst γ M

theorem qsC : EtaleCohomologyTheory.IsQuasiCompactSeparated (cM γ M) := by
  have := γ.pr₂
  have : CompactSpace (cM γ M) := QuasiCompact.compactSpace_of_compactSpace (cc₂ γ M)
  exact ⟨this, AmbientCorrespondenceLifts.sepOf (cf γ M)⟩

theorem locallyOfFiniteType_cf : LocallyOfFiniteType (cf γ M) := by
  have := γ.pr₂
  infer_instance

abbrev correspondenceModel : NearbyCycles.IntegralModel₂ c.𝒪 c.Ω where
  M := cM γ M
  f := cf γ M
  qs := qsC γ M
  lft := locallyOfFiniteType_cf γ M
  G := pullback (cf γ M) (spm (algebraMap c.𝒪 c.Ω))
  g := pullback.fst _ _
  fG := pullback.snd _ _
  sq := IsPullback.of_hasPullback _ _
  dense := by
    have := (inferInstance : EtaleCohomologyTheory.Trait c.𝒪 c.Ω).fr
    have : Flat (cf γ M) := by
      have := γ.flat
      exact MorphismProperty.of_isPullback (P := @Flat) (isPullback_correspondenceBaseChangeFst γ M) this
    exact denseGen (IsPullback.of_hasPullback _ _)

def cd₂ : (correspondenceModel γ M).G ⟶ M.A.G := M.A.sq.lift (pullback.fst _ _ ≫ cc₂ γ M) (pullback.snd _ _)
  (by rw [Category.assoc]; exact pullback.condition)

def cd₁ : (correspondenceModel γ M).G ⟶ M'.A.G := M'.A.sq.lift (pullback.fst _ _ ≫ cc₁ γ M M') (pullback.snd _ _)
  (by rw [Category.assoc, cc₁_f]; exact pullback.condition)

theorem fe₂ : IsFinite (cd₂ γ M) ∧ Etale (cd₂ γ M) :=
  isFinite_and_etale_genericFibre_baseChange M γ.et₂ (correspondenceModel γ M) (correspondenceBaseChangeFst γ M) (cc₂ γ M) (IsPullback.of_hasPullback _ _) rfl (cd₂ γ M)
    (M.A.sq.lift_fst _ _ _) (M.A.sq.lift_snd _ _ _)

theorem fe₁ : IsFinite (cd₁ γ M M') ∧ Etale (cd₁ γ M M') :=
  isFinite_and_etale_genericFibre_baseChange M' γ.et₁ (correspondenceModel γ M) (correspondenceBaseChangeFst γ M) (cc₁ γ M M') (sq2 γ M M') (cc₁_f γ M M').symm (cd₁ γ M M')
    (M'.A.sq.lift_fst _ _ _) (M'.A.sq.lift_snd _ _ _)

def correspondenceBaseChange : NearbyCycles.ModelCorrespondence M'.A M.A where
  C := correspondenceModel γ M
  c₁ := cc₁ γ M M'
  c₂ := cc₂ γ M
  o₁ := cc₁_f γ M M'
  o₂ := rfl
  fin := finLift2 M.sq M'.sq γ.ov _ (IsPullback.of_hasPullback _ _) (M'.sq.lift_fst _ _ _) γ.fin
  pr₁ := by
    have := γ.pr₁
    exact MorphismProperty.of_isPullback (P := @IsProper) (sq2 γ M M') this
  pr₂ := by
    have := γ.pr₂
    infer_instance
  d₁ := cd₁ γ M M'
  d₂ := cd₂ γ M
  w₁ := M'.A.sq.lift_fst _ _ _
  w₂ := M.A.sq.lift_fst _ _ _
  fin₁ := (fe₁ γ M M').1
  et₁ := (fe₁ γ M M').2
  fin₂ := (fe₂ γ M).1
  et₂ := (fe₂ γ M).2
end

theorem exists_modelCorrespondence_baseChange (c : AllPlacesAboveLSetting) : ∀ (S S' : Set (c.ι × ℕ)) (X : FlagLevelScheme c S) (X' : FlagLevelScheme c S') a j hj g (γ : HeckeCorrespondenceScheme₃ X X' a j hj g)
    (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (M' : ModelBaseChange₃ c.toCy X'.toXL₀.f), ∃ Γ : NearbyCycles.ModelCorrespondence M'.A M.A, IsCorrespondenceBaseChange γ.toXC₀ M M' Γ :=
  fun _ _ _ _ _ _ _ _ γ M M' => ⟨correspondenceBaseChange γ M M', correspondenceBaseChangeFst γ M, IsPullback.of_hasPullback _ _, sq2 γ M M'⟩

end UnitaryVanishing.GenericFibreDensity
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing
namespace GenericFibreDensity

theorem vPart (c : AllPlacesAboveLSetting) : ∃ ν : NearbyCycles.TraitValuation c.𝒪, ν.v c.L.l = 1 := by
  have hl : (c.L.l : c.O₀) ∈ maximalIdeal c.O₀ := c.ov.1
  have hl0 : (c.L.l : c.O₀) ≠ 0 := Nat.cast_ne_zero.2 c.lne
  have hL : ((c.L.l : ℕ) : c.𝒪) = c.r (c.L.l : c.O₀) := (map_natCast c.r _).symm
  have hL0 : ((c.L.l : ℕ) : c.𝒪) ≠ 0 := by
    rw [hL]
    exact fun h => hl0 (c.rinj (by rw [h, map_zero]))
  have hLu : ¬ IsUnit ((c.L.l : ℕ) : c.𝒪) := by
    rw [hL]
    exact fun h => (mem_maximalIdeal _).1 hl (isUnit_of_map_unit c.r _ h)
  have hP : ∀ a : c.𝒪, a ≠ 0 → ∃ m k : ℕ, 0 < m ∧ Associated (a ^ m) (((c.L.l : ℕ) : c.𝒪) ^ k) := by
    intro a ha
    rw [hL]
    exact asPow c.𝒪 c.r c.rinj hl hl0 c.alg a ha
  exact ⟨normalisedTraitValuation hL0 hLu hP, normalisedTraitValuation_apply_eq_one hL0 hLu hP⟩

end GenericFibreDensity

theorem modelBaseChangeExists_holds : ModelBaseChangeExists := fun c =>
  ⟨GenericFibreDensity.vPart c, GenericFibreDensity.exists_quasiProjective_model c, GenericFibreDensity.exists_modelCorrespondence_baseChange c, GenericFibreDensity.exists_transition_covering_compatible c, GenericFibreDensity.part0' c,
    fun A => ⟨GenericFibreDensity.idCorrespondence A, GenericFibreDensity.idCorrespondence_spec A⟩⟩

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
open IwahoriModel (Rank)
variable [Rank]
namespace UnitaryVanishing
namespace DifferentialDeterminantBaseChange
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}

theorem isDifferentialDetAt_baseChange (hK : ModuliProblemHypotheses) (hD : DK) (E : PlaceEmbeddings c.L c.O₀) (x : c.ι × ℕ) {T T' : Type} [CommRing T] [IsNoetherianRing T]
    [CommRing T'] [IsNoetherianRing T'] (σ : T →+* T') (s : c.O₀ →+* T)
    (y : Sp T ⟶ (c.SubgroupSchemeAtPlace x.1 x.2).C) (u u' : NaiveModuliObject c.i T) (φ : Hom u.X u'.X) (δ : T) :
    (c.SubgroupSchemeAtPlace x.1 x.2).Rep s y u u' φ → IsDifferentialDetAt (E.map s) (c.w x.1) (X := toAbelianSchemeWithAction u) (Y := toAbelianSchemeWithAction u') φ δ →
    ∃ (v v' : NaiveModuliObject c.i T') (φ' : Hom v.X v'.X), (c.SubgroupSchemeAtPlace x.1 x.2).Rep (σ.comp s) (spm σ ≫ y) v v' φ' ∧
      IsDifferentialDetAt (E.map (σ.comp s)) (c.w x.1) (X := toAbelianSchemeWithAction v) (Y := toAbelianSchemeWithAction v') φ' (σ δ) := by
  intro hR hD0
  obtain ⟨F, F', rfl⟩ := hD0
  have hO := hK.objAt c.cx
  have hu := (c.SubgroupSchemeAtPlace x.1 x.2).at₂ hR
  have hu' := (c.SubgroupSchemeAtPlace x.1 x.2).at₁ hR
  have hs2 : (spm σ ≫ y ≫ (c.SubgroupSchemeAtPlace x.1 x.2).c₂) ≫ c.S.f = spm (σ.comp s) := by
    erw [Category.assoc, hO.2.1 T s _ u hu]
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  have hs1 : (spm σ ≫ y ≫ (c.SubgroupSchemeAtPlace x.1 x.2).c₁) ≫ c.S.f = spm (σ.comp s) := by
    erw [Category.assoc, hO.2.1 T s _ u' hu']
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl
  obtain ⟨v, hv⟩ := hO.1 T' (σ.comp s) _ hs2
  obtain ⟨v', hv'⟩ := hO.1 T' (σ.comp s) _ hs1
  obtain ⟨g, hg⟩ := (hO.2.2.1 T T' s σ _ u v hu).1 hv
  obtain ⟨g', hg'⟩ := (hO.2.2.1 T T' s σ _ u' v' hu').1 hv'
  obtain ⟨b, hb⟩ := _root_.UnitaryShimuraModels.bcHom_holds T T' σ _ _ u.X v.X g u'.X v'.X g' hg.1 hg'.1
  refine ⟨v, v', b φ, (c.SubgroupSchemeAtPlace x.1 x.2).bc σ v v' (b φ) g g' hR hg hg' (hb φ).1, ?_⟩
  obtain ⟨G, G', hG⟩ := (hD.frCalc c.D.O c.D.I c.L c.D.g T (E.map s) (c.w x.1)).2.2 T' σ (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction u') (toAbelianSchemeWithAction v)
    (toAbelianSchemeWithAction v') g g' ⟨hg.1, hg.2.1⟩ ⟨hg'.1, hg'.2.1⟩ F F'
  refine ⟨G, G', ?_⟩
  have e := hG φ (b φ) (hb φ).1 (c.w x.1)
  rw [RingHom.map_det]
  exact (congrArg Matrix.det e).symm

theorem ev_nat {Y : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B] (τ : A →+* B) (w : Sp A ⟶ Y) (W : Y.Opens)
    (h : ⊤ ≤ w ⁻¹ᵁ W) (h' : ⊤ ≤ (spm τ ≫ w) ⁻¹ᵁ W) (s : Γ(Y, W)) :
    (Scheme.ΓSpecIso (.of B)).hom ((spm τ ≫ w).appLE W ⊤ h' s) =
      τ ((Scheme.ΓSpecIso (.of A)).hom (w.appLE W ⊤ h s)) := by
  rw [← appLE_appLE (spm τ) w W ⊤ ⊤ h le_top]
  have e := spec_const τ ((Scheme.ΓSpecIso (.of A)).hom (w.appLE W ⊤ h s))
  rw [Iso.hom_inv_id_apply] at e
  rw [e, Iso.inv_hom_id_apply]

theorem locDet_of_computesStalkDet (hK : ModuliProblemHypotheses) (hD : DK) (X : FlagLevelScheme c (sJ Jf)) (V : X.C.Opens) (x : c.ι × ℕ) (δV : Γ(X.C, V))
    (h : ComputesStalkDet X V x δV) : LocDet X V x δV := by
  intro E hE T _ _ _ ρ s z hx u u' φ δ hV hρ hR hD0
  let q : Ideal T := (maximalIdeal c.𝒪).comap ρ
  have hunit : ∀ t : q.primeCompl, IsUnit (ρ t) := fun t => by
    by_contra hc
    exact t.2 ((mem_maximalIdeal _).2 hc)
  let σ : T →+* Localization.AtPrime q := algebraMap T _
  let ρ' : Localization.AtPrime q →+* c.𝒪 := IsLocalization.lift hunit
  have hρ' : ρ'.comp σ = ρ := IsLocalization.lift_comp hunit
  obtain ⟨v, v', φ', hR', hD'⟩ := isDifferentialDetAt_baseChange hK hD E x σ s (z ≫ X.pr x hx) u u' φ δ hR hD0
  have hz' : ⊤ ≤ (spm σ ≫ z) ⁻¹ᵁ V := top_of_closed (R := Localization.AtPrime q) _ (by
    have e : (spm σ ≫ z) (closedPoint (Localization.AtPrime q)) = (spm ρ ≫ z) (closedPoint c.𝒪) := by
      show z ((spm σ) (closedPoint _)) = z ((spm ρ) (closedPoint c.𝒪))
      congr 1
      apply PrimeSpectrum.ext
      exact IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime q) q
    show (spm σ ≫ z) (closedPoint (Localization.AtPrime q)) ∈ V
    rw [e]
    exact hV trivial)
  have hS := h E hE _ (σ.comp s) (spm σ ≫ z) hx v v' φ' (σ δ) hz' (by rwa [Category.assoc]) hD'
  have hm := hS.map ρ'
  rw [← RingHom.comp_apply, hρ'] at hm
  refine hm.trans (Associated.of_eq ?_)
  have e0 : spm ρ' ≫ spm σ = spm ρ := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext hρ'
  have e2 : spm ρ ≫ z = spm ρ' ≫ spm σ ≫ z := by
    rw [← Category.assoc, e0]
  have h3 : ⊤ ≤ (spm ρ' ≫ spm σ ≫ z) ⁻¹ᵁ V := by
    rw [← e2]
    exact hV
  rw [← ev_nat ρ' (spm σ ≫ z) V hz' h3]
  exact congrArg _ (appLE_congr e2.symm _ _ _ _ _)

end DifferentialDeterminantBaseChange
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
open IwahoriModel (Rank)
variable [Rank]
namespace UnitaryVanishing
namespace DifferentialDeterminantBaseChange
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}

theorem embeddings_ext {T : Type} [CommRing T] (E E' : PlaceEmbeddings c.L T) (h : E.χ = E'.χ) : E = E' := by
  cases E; cases E'; cases h; rfl

theorem detTo (hK : ModuliProblemHypotheses) (hD : DK) (E : PlaceEmbeddings c.L c.O₀) (x : c.ι × ℕ) {T T' : Type} [CommRing T] [IsNoetherianRing T]
    [CommRing T'] [IsNoetherianRing T'] (σ : T →+* T') (s : c.O₀ →+* T)
    (y : Sp T ⟶ (c.SubgroupSchemeAtPlace x.1 x.2).C) (u u' : NaiveModuliObject c.i T) (φ : Hom u.X u'.X) (δ : T)
    (v v' : NaiveModuliObject c.i T') (ψ : Hom v.X v'.X) :
    (c.SubgroupSchemeAtPlace x.1 x.2).Rep s y u u' φ → IsDifferentialDetAt (E.map s) (c.w x.1) (X := toAbelianSchemeWithAction u) (Y := toAbelianSchemeWithAction u') φ δ →
    (c.SubgroupSchemeAtPlace x.1 x.2).Rep (σ.comp s) (spm σ ≫ y) v v' ψ →
      IsDifferentialDetAt (E.map (σ.comp s)) (c.w x.1) (X := toAbelianSchemeWithAction v) (Y := toAbelianSchemeWithAction v') ψ (σ δ) := by
  intro hR hD0 hR'
  obtain ⟨F, F', rfl⟩ := hD0
  have hO := hK.objAt c.cx
  have hu := (c.SubgroupSchemeAtPlace x.1 x.2).at₂ hR
  have hu' := (c.SubgroupSchemeAtPlace x.1 x.2).at₁ hR
  have hv := (c.SubgroupSchemeAtPlace x.1 x.2).at₂ hR'
  have hv' := (c.SubgroupSchemeAtPlace x.1 x.2).at₁ hR'
  rw [Category.assoc] at hv hv'
  obtain ⟨g, hg⟩ := (hO.2.2.1 T T' s σ _ u v hu).1 hv
  obtain ⟨g', hg'⟩ := (hO.2.2.1 T T' s σ _ u' v' hu').1 hv'
  obtain ⟨b, hb⟩ := _root_.UnitaryShimuraModels.bcHom_holds T T' σ _ _ u.X v.X g u'.X v'.X g' hg.1 hg'.1
  have hR2 := (c.SubgroupSchemeAtPlace x.1 x.2).bc σ v v' (b φ) g g' hR hg hg' (hb φ).1
  have hψ : ψ = b φ := ((c.SubgroupSchemeAtPlace x.1 x.2).eq_iff hR' hR2).1 rfl
  subst hψ
  obtain ⟨G, G', hG⟩ := (hD.frCalc c.D.O c.D.I c.L c.D.g T (E.map s) (c.w x.1)).2.2 T' σ (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction u') (toAbelianSchemeWithAction v)
    (toAbelianSchemeWithAction v') g g' ⟨hg.1, hg.2.1⟩ ⟨hg'.1, hg'.2.1⟩ F F'
  refine ⟨G, G', ?_⟩
  have e := hG φ (b φ) (hb φ).1 (c.w x.1)
  rw [RingHom.map_det]
  exact (congrArg Matrix.det e).symm

theorem fac_fromSpec {Y : Scheme.{0}} {V : Y.Opens} (hV : IsAffineOpen V) {T : Type} [CommRing T] (z : Sp T ⟶ Y)
    (h : ⊤ ≤ z ⁻¹ᵁ V) :
    spm ((Scheme.ΓSpecIso (.of T)).hom.hom.comp (z.appLE V ⊤ h).hom) ≫ hV.fromSpec = z := by
  have e1 := IsAffineOpen.SpecMap_appLE_fromSpec z hV (isAffineOpen_top (Sp T)) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at e1
  have e2 : spm ((Scheme.ΓSpecIso (.of T)).hom.hom.comp (z.appLE V ⊤ h).hom) =
      Spec.map (Scheme.ΓSpecIso (.of T)).hom ≫ Spec.map (z.appLE V ⊤ h) := by
    rw [← Spec.map_comp]; rfl
  rw [e2, Category.assoc, e1, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

theorem det_dvd (hD : DK) {T : Type} [CommRing T] (E : PlaceEmbeddings c.L T) (w : c.D.I) {X Y : IwahoriModel.AbelianSchemeWithAction c.D.O T c.D.g}
    (F : Frm E X) (G : Frm E Y) (φ : Hom X.X Y.X) (hl : IsOrderLinearHom X.i Y.i φ) (f' : Hom Y.X X.X)
    (hf : Hom.comp f' φ = c.L.mul X (2 * 1)) : (F.mat G w φ).det ∣ ((c.L.l : T) ^ (2 * Rank.r)) := by
  have fc := hD.frCalc c.D.O c.D.I c.L c.D.g T E w
  have hc := ((fc.1 X Y F G φ).2.2 hl).2.1 X F f'
  rw [hf, (fc.1 X X F F (Hom.id X.X)).2.1, (fc.2.1 X F).1] at hc
  refine ⟨(G.mat F w f').det, ?_⟩
  have e := congrArg Matrix.det hc
  rw [Matrix.det_mul, ← Nat.cast_smul_eq_nsmul T, Matrix.det_smul, Matrix.det_one, Fintype.card_fin] at e
  rw [mul_comm (F.mat G w φ).det, ← e]
  push_cast
  ring

theorem chartAt (hK : ModuliProblemHypotheses) (hD : DK) (hX : LevelChartExists) (X : FlagLevelScheme c (sJ Jf)) {I : Type} [Finite I] (κ : I → c.ι × ℕ)
    (hκ : ∀ i, κ i ∈ sJ Jf) (p : X.C) : ∃ (V : X.C.Opens) (δ : I → Γ(X.C, V)), p ∈ V ∧ IsAffineOpen V ∧
      (∀ i, δ i ∣ lCst X V) ∧ ∀ i, ComputesStalkDet X V (κ i) (δ i) := by
  obtain ⟨V, hV, hpV, -, ⟨K⟩⟩ := hX c Jf X p ⊤ trivial
  have := K.noe
  refine ⟨V, fun i => (K.F.mat (K.G _ (hκ i)) (c.w (κ i).1) (K.φ _ (hκ i))).det, hpV, hV, fun i => ?_, fun i => ?_⟩
  · have hA := ((c.SubgroupSchemeAtPlace (κ i).1 (κ i).2).atPlace₃ (K.rep _ (hκ i))).1
    obtain ⟨f', hf'⟩ := hA.qi
    have hl : lCst X V = ((c.L.l : Γ(X.C, V)) ^ (2 * Rank.r)) := by
      simp only [lCst, map_pow, map_natCast]
    rw [hl]
    exact det_dvd hD _ _ K.F (K.G _ _) _ hA.lin f' hf'
  · intro E hE T _ _ _ s z hx u u' φ δ h hR hD0
    have hEK : E = K.E := embeddings_ext _ _ (funext fun j => (hE j).trans (K.hE j).symm)
    rw [hEK] at hD0
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = (Scheme.ΓSpecIso (.of T)).hom.hom.comp (z.appLE V ⊤ h).hom := ⟨_, rfl⟩
    have hz : spm τ ≫ hV.fromSpec = z := by rw [hτ]; exact fac_fromSpec hV z h
    have hs : s = τ.comp K.s := by
      have h1 := (hK.objAt c.cx).2.1 T s _ u ((c.SubgroupSchemeAtPlace _ _).at₂ hR)
      have h2 : z ≫ X.toXL₀.f = spm s := by
        rw [← h1, XL₀.f, ← X.ov (κ i) hx]
        simp only [Category.assoc]
      rw [← hz, Category.assoc, K.ov] at h2
      have h3 : spm (τ.comp K.s) = spm s := by
        rw [← h2]
        show Spec.map _ = Spec.map _ ≫ Spec.map _
        rw [← Spec.map_comp]
        rfl
      exact (congrArg CommRingCat.Hom.hom (Spec.map_injective h3)).symm
    subst hs
    have hl := ((c.SubgroupSchemeAtPlace _ _).atPlace₃ hR).1.lin
    rw [← hz, Category.assoc] at hR
    have hD1 := detTo hK hD K.E (κ i) τ K.s (hV.fromSpec ≫ X.pr _ hx) K.u (K.v _ hx) (K.φ _ hx)
      (K.F.mat (K.G _ (hκ i)) (c.w (κ i).1) (K.φ _ (hκ i))).det u u' φ (K.rep _ hx) ⟨K.F, K.G _ hx, rfl⟩ hR
    obtain ⟨F, F', -⟩ := id hD0
    have fc := hD.frCalc c.D.O c.D.I c.L c.D.g T (K.E.map (τ.comp K.s)) (c.w (κ i).1)
    have ha := ((fc.1 _ _ F F' φ).2.2 hl).2.2 _ _ hD0 hD1
    rw [hτ] at ha
    exact ha

end DifferentialDeterminantBaseChange
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
open IwahoriModel (Rank)
variable [Rank]
namespace UnitaryVanishing
namespace DifferentialDeterminantBaseChange
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}

theorem germ_restrict_section {Y : Scheme} {W W' : Y.Opens} (h : W' ≤ W) (q : Y) (hq : q ∈ W') (s : Γ(Y, W)) :
    Y.presheaf.germ W' q hq (NearbyCycles.rsF h s) = Y.presheaf.germ W q (h hq) s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ _

theorem germ_nonZeroDivisor_of_dvd_prime (X : FlagLevelScheme c (sJ Jf)) (V : X.C.Opens) (q : X.C) (hq : q ∈ V) (d : Γ(X.C, V)) (hd : d ∣ lCst X V)
    (a : X.C.presheaf.stalk q) (ha : X.C.presheaf.germ V q hq d * a = 0) : a = 0 := by
  obtain ⟨e, he⟩ := hd
  apply germ_prime_pow_nonZeroDivisor X V q hq a
  rw [he, map_mul, mul_right_comm, ha, zero_mul]

theorem charts_of (hK : ModuliProblemHypotheses) (hD : DK) (hX : LevelChartExists) (X : FlagLevelScheme c (sJ Jf)) {I : Type} [Finite I] (κ : I → c.ι × ℕ)
    (hκ : ∀ i, κ i ∈ sJ Jf) : Charts X κ := by
  choose V δ hp hV hd hS using fun p => chartAt hK hD hX X κ hκ p
  refine ⟨V, δ, fun p => ⟨hp p, hV p⟩, hd, fun p i => locDet_of_computesStalkDet hK hD X _ _ _ (hS p i), ?_⟩
  intro p q i
  apply associated_of_germ_associated
  · intro r hr a ha
    rw [germ_restrict_section] at ha
    exact germ_nonZeroDivisor_of_dvd_prime X (V p) r _ (δ p i) (hd p i) a ha
  · intro r hr
    have := stalkNoeth X r
    obtain ⟨E, hE, s, u, u', φ, δ0, hR, hD0⟩ := exists_stalk_step_det hK hD X r (κ i) (hκ i)
    have hc : ∀ W : X.C.Opens, r ∈ W → ⊤ ≤ (X.C.fromSpecStalk r : Sp (X.C.presheaf.stalk r) ⟶ X.C) ⁻¹ᵁ W :=
      fun W hW => top_of_closed (R := X.C.presheaf.stalk r) _ (by
        show X.C.fromSpecStalk r (closedPoint (X.C.presheaf.stalk r)) ∈ W
        rw [Scheme.fromSpecStalk_closedPoint]
        exact hW)
    have h1 := hS p i E hE _ s _ (hκ i) u u' φ δ0 (hc _ hr.1) hR hD0
    have h2 := hS q i E hE _ s _ (hκ i) u u' φ δ0 (hc _ hr.2) hR hD0
    rw [ev_stalk _ r hr.1] at h1
    rw [ev_stalk _ r hr.2] at h2
    rw [germ_restrict_section, germ_restrict_section]
    exact h1.symm.trans h2

end DifferentialDeterminantBaseChange
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
open IwahoriModel (Rank)
variable [Rank]
namespace UnitaryVanishing

theorem degreesExist_of (hK : ModuliProblemHypotheses) (hD : DK) (hX : LevelChartExists) : ChainDegreeSystemExists := by
  intro c Jf X M ν I _ κ hκ
  exact DifferentialDeterminantBaseChange.exists_chainDegreeSystem_of_charts X M ν κ hκ (DifferentialDeterminantBaseChange.charts_of hK hD hX X κ hκ)

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
open IwahoriModel (Rank)
variable [Rank]
namespace UnitaryVanishing
open IwahoriModel (LocalGL₃ KLf VLf AbelianSchemeWithAction Tgt)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace NonOrdinarySpecialFibre
variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ} {X : FlagLevelScheme c (sJ Jf)}

def nonOrd (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (a : c.ι) : Set M.A.M :=
  {p | ∃ x : M.A.SpecialFibrePoints₂, x.pt = p ∧ ∃ u, c.cx.IsObjectAtPoint c.sκ (M.uq x ≫ X.π) u ∧ ¬ c.L.IsOrdinaryAtPlace₂ (c.w a) (toAbelianSchemeWithAction u)}

def spFib (M : ModelBaseChange₃ c.toCy X.toXL₀.f) : Set M.A.M := {p | (M.A.f p).asIdeal = maximalIdeal c.𝒪}

theorem spFib_closed (M : ModelBaseChange₃ c.toCy X.toXL₀.f) : IsClosed (spFib M) := by
  have h1 : IsClosed ({closedPoint c.𝒪} : Set (PrimeSpectrum c.𝒪)) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (maximalIdeal.isMaximal _)
  have h2 : spFib M = M.A.f ⁻¹' ({closedPoint c.𝒪} : Set (PrimeSpectrum c.𝒪)) := by
    ext p; simp only [spFib, Set.mem_setOf_eq]
    constructor
    · intro h; exact PrimeSpectrum.ext h
    · intro h; rw [show M.A.f p = closedPoint c.𝒪 from h]; rfl
  rw [h2]; exact h1.preimage M.A.f.continuous

theorem mem_spFib (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (x : M.A.SpecialFibrePoints₂) : x.pt ∈ spFib M := by
  obtain ⟨x1, hx⟩ := x
  have h : M.A.f (x1 (closedPoint c.κ)) = (spm (residue c.𝒪)) (closedPoint c.κ) := by
    exact congrArg (fun φ : Sp c.κ ⟶ Sp c.𝒪 => φ (closedPoint c.κ)) hx
  change (M.A.f (x1 (closedPoint c.κ))).asIdeal = _
  rw [h]
  change (maximalIdeal c.κ).comap (residue c.𝒪) = _
  ext y
  simp [Ideal.mem_comap, IsLocalRing.residue_eq_zero_iff]

theorem nonOrd_sub (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (a : c.ι) : nonOrd M a ⊆ spFib M := by
  rintro p ⟨x, rfl, -⟩; exact mem_spFib M x

theorem closure_nonOrdinary_subset_specialFibre (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (a : c.ι) : closure (nonOrd M a) ⊆ spFib M :=
  closure_minimal (nonOrd_sub M a) (spFib_closed M)

theorem spFib_disj (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (hm : maximalIdeal c.𝒪 ≠ ⊥) : Disjoint (spFib M) (Set.range M.A.g) := by
  rw [Set.disjoint_left]
  rintro p hp ⟨q, rfl⟩
  apply hm; rw [← hp]
  have h : M.A.f (M.A.g q) = (spm (algebraMap c.𝒪 c.Ω)) (M.A.fG q) := by
    exact congrArg (fun φ : M.A.G ⟶ Sp c.𝒪 => φ q) M.A.sq.w
  rw [h]
  haveI := (M.A.fG q).isPrime
  change ((M.A.fG q).asIdeal).comap (algebraMap c.𝒪 c.Ω) = ⊥
  rw [Ideal.eq_bot_of_prime (M.A.fG q).asIdeal]
  exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective c.𝒪 c.Ω)

theorem max_ne_bot (ν : NearbyCycles.TraitValuation c.𝒪) (hν : ν.v c.L.l = 1) : maximalIdeal c.𝒪 ≠ ⊥ := by
  intro hb
  have hl0 : ((c.L.l : ℕ) : c.𝒪) ≠ 0 := by
    intro h0
    have h1 := congrArg c.𝒪.subtype h0
    rw [map_natCast, map_zero] at h1
    exact c.lne (Nat.cast_eq_zero.mp h1)
  have hu : IsUnit ((c.L.l : ℕ) : c.𝒪) := by
    by_contra hn
    have h2 : ((c.L.l : ℕ) : c.𝒪) ∈ maximalIdeal c.𝒪 := hn
    rw [hb, Ideal.mem_bot] at h2; exact hl0 h2
  have h1 : ν.v 1 = 0 := by
    have h3 := ν.mul 1 1 one_ne_zero one_ne_zero; rw [mul_one] at h3; linarith
  have ha := (ν.dvd _ _ hl0 one_ne_zero).mp hu.dvd
  linarith

theorem objEx (hCh : IsogenyChainsExist) (hJ : OkJ Jf) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (x : M.A.SpecialFibrePoints₂) :
    ∃ u, c.cx.IsObjectAtPoint c.sκ (M.uq x ≫ X.π) u := by
  have hz : M.uq x ≫ X.toXL₀.f = spm c.sκ := by
    obtain ⟨x1, hx⟩ := x
    change (x1 ≫ M.b) ≫ X.toXL₀.f = _
    rw [Category.assoc, M.sq.w, ← Category.assoc, hx]
    exact (Spec.map_comp _ _).symm
  obtain ⟨K⟩ := (hCh c Jf X c.κ c.sκ hJ).1 (M.uq x) hz
  exact ⟨K.u, K.hu⟩

theorem mem_basicOpen_iff_eval_ne_zero (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (x : M.A.SpecialFibrePoints₂) (W : M.A.M.Opens) (h : Γ(M.A.M, W)) (hx : ⊤ ≤ x.1 ⁻¹ᵁ W) :
    x.pt ∈ M.A.M.basicOpen h ↔ x.1.appLE W ⊤ hx h ≠ 0 := by
  rw [Ne, ← AlgebraicGeometry.basicOpen_eq_bot_iff, Scheme.basicOpen_appLE, top_inf_eq]
  constructor
  · intro hp hb
    have hq : closedPoint c.κ ∈ x.1 ⁻¹ᵁ M.A.M.basicOpen h := hp
    rw [hb] at hq; exact hq
  · intro hb
    obtain ⟨p, hp⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hb
    have e : p = closedPoint c.κ := Subsingleton.elim _ _
    subst e; exact hp

end NonOrdinarySpecialFibre
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
open IwahoriModel (Rank)
variable [Rank]
namespace UnitaryVanishing
open IwahoriModel (LocalGL₃ KLf VLf AbelianSchemeWithAction Tgt)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.Md (AffineOpenSections fr exists_specMap_eq)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace NonOrdinarySpecialFibre

theorem prime_cast_residueField_eq_zero (c : AllPlacesAboveLSetting) : (c.L.l : c.κ) = 0 := by
  have h1 : (c.L.l : c.O₀) ∈ maximalIdeal c.O₀ := c.ov.1
  have h2 : c.r (c.L.l : c.O₀) ∈ maximalIdeal c.𝒪 := (map_mem_nonunits_iff c.r _).2 h1
  have h3 := (residue_eq_zero_iff _).2 h2
  rwa [map_natCast, map_natCast] at h3

theorem range_fr {Z : SmallScheme₄} (U : Z.affineOpens) : Set.range (fr U) = (U : Set Z) := by
  have hU : IsAffineOpen (U : Z.Opens) := U.2
  exact hU.range_fromSpec

theorem mem_fr_basic {Z : SmallScheme₄} (U : Z.affineOpens) (t : Γ(Z, U)) (p : Sp (AffineOpenSections U)) :
    p ∈ fr U ⁻¹ᵁ Z.basicOpen t ↔ t ∉ p.asIdeal := by
  have hU : IsAffineOpen (U : Z.Opens) := U.2
  have := hU.fromSpec_preimage_basicOpen t
  exact Iff.of_eq (congrArg (p ∈ ·) this)

theorem pt_fac {Z : SmallScheme₄} (U : Z.affineOpens) {K : Type} [Field K] (y : Sp K ⟶ Z)
    (hy : y (closedPoint K) ∈ (U : Z.Opens)) : ∃ τ : AffineOpenSections U →+* K, spm τ ≫ fr U = y := by
  have hr : Set.range y ⊆ Set.range (fr U) := by
    rw [range_fr]
    rintro _ ⟨p, rfl⟩
    have e : p = closedPoint K := Subsingleton.elim _ _
    subst e; exact hy
  obtain ⟨τ, hτ⟩ := exists_specMap_eq (IsOpenImmersion.lift (fr U) y hr)
  exact ⟨τ, by rw [hτ, IsOpenImmersion.lift_fac]⟩

theorem mem_basic {Z : SmallScheme₄} (U : Z.affineOpens) {K : Type} [Field K] (τ : AffineOpenSections U →+* K) (t : Γ(Z, U)) :
    (spm τ ≫ fr U) (closedPoint K) ∈ Z.basicOpen t ↔ τ t ≠ 0 := by
  have e1 : (spm τ ≫ fr U) (closedPoint K) ∈ Z.basicOpen t ↔
      (spm τ) (closedPoint K) ∈ (fr U) ⁻¹ᵁ Z.basicOpen t := Iff.rfl
  rw [e1, mem_fr_basic]
  change ¬ (τ t ∈ (closedPoint K).asIdeal) ↔ _
  have : (closedPoint K).asIdeal = maximalIdeal K := rfl
  rw [this, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not]

theorem specMap_comp₂₁ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (s : A →+* B) (σ : B →+* C) :
    spm (σ.comp s) = spm σ ≫ spm s := by
  simp only [spm, ← Spec.map_comp]; rfl

theorem noethS (c : AllPlacesAboveLSetting) : IsLocallyNoetherian c.S.X := by
  have : Smooth c.S.f := SmoothOfRelativeDimension.smooth c.dm c.S.f
  exact LocallyOfFiniteType.isLocallyNoetherian c.S.f

variable {c : AllPlacesAboveLSetting}
instance instIsAlgClosedKappa (c : AllPlacesAboveLSetting) : IsAlgClosed c.κ := EtaleCohomologyTheory.Trait.cl' (O := c.𝒪) (K := c.Ω)
instance isLocalHom_residueMap (c : AllPlacesAboveLSetting) : IsLocalHom c.sκ := inferInstanceAs (IsLocalHom ((residue c.𝒪).comp c.r))

theorem hasse_chart (hK : ModuliProblemHypotheses) (hD : DK) (w : c.D.I) (U : c.S.X.affineOpens) (s : c.O₀ →+* AffineOpenSections U)
    (hs : fr U ≫ c.S.f = spm s) (P : Sp (AffineOpenSections U)) : ∃ f r : Γ(c.S.X, U), f ∉ P.asIdeal ∧
      ∀ (τ : AffineOpenSections U →+* c.κ) (u' : NaiveModuliObject c.i c.κ), τ f ≠ 0 → τ.comp s = c.sκ → c.cx.IsObjectAtPoint c.sκ (spm τ ≫ fr U) u' →
        (τ r ≠ 0 ↔ c.L.IsOrdinaryAtPlace₂ w (toAbelianSchemeWithAction u')) := by
  have := noethS c
  have : IsNoetherianRing (AffineOpenSections U) := IsLocallyNoetherian.component_noetherian U
  have oa := hK.objAt
  obtain ⟨u, hu⟩ := (oa c.cx).1 (AffineOpenSections U) s (fr U) hs
  obtain ⟨E, -, hF⟩ := hD.frEx c.k c.D c.L c.O₀ c.s₀ c.ov c.ok.2.2
  have ko := ((oa c.cx).2.2.2.1 (AffineOpenSections U) s (fr U) u hu).1
  obtain ⟨f, hf, H⟩ := hF (AffineOpenSections U) s (toAbelianSchemeWithAction u) P ko
  let A := Localization.Away f
  let I : Ideal A := Ideal.span {((c.L.l : ℕ) : A)}
  let σ1 : AffineOpenSections U →+* A ⧸ I := (Ideal.Quotient.mk I).comp (algebraMap (AffineOpenSections U) A)
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing (Submonoid.powers f) A inferInstance
  have hl1 : ((c.L.l : ℕ) : A ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  have hf1 : IsUnit (σ1 f) :=
    (IsLocalization.Away.algebraMap_isUnit f).map (Ideal.Quotient.mk I)
  obtain ⟨u1, hu1⟩ := (oa c.cx).1 (A ⧸ I) (σ1.comp s) (spm σ1 ≫ fr U) (by rw [Category.assoc, hs]; exact (specMap_comp₂₁ s σ1).symm)
  obtain ⟨g, nb⟩ := ((oa c.cx).2.2.1 (AffineOpenSections U) (A ⧸ I) s σ1 (fr U) u u1 hu).1 hu1
  obtain ⟨F1⟩ := H (A ⧸ I) σ1 (toAbelianSchemeWithAction u1) g hf1 ⟨nb.1, nb.2.1⟩
  obtain ⟨h1, hh⟩ := (hD.hasseW _ _ c.L _ w).1 (A ⧸ I) (E.map (σ1.comp s)) (toAbelianSchemeWithAction u1) hl1 ⟨F1⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective h1
  obtain ⟨⟨r, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) y
  refine ⟨f, r, hf, fun τ u' hτf hτs hat => ?_⟩
  let τA : A →+* c.κ := IsLocalization.Away.lift f (isUnit_iff_ne_zero.2 hτf)
  have hI : I ≤ RingHom.ker τA := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_natCast]
    exact prime_cast_residueField_eq_zero c
  let τ1 : A ⧸ I →+* c.κ := Ideal.Quotient.lift I τA (fun a ha => hI ha)
  have hτ1 : τ1.comp σ1 = τ := by
    ext t
    show τ1 (Ideal.Quotient.mk I (algebraMap _ A t)) = τ t
    rw [Ideal.Quotient.lift_mk]
    exact IsLocalization.lift_eq _ t
  have hat' : c.cx.IsObjectAtPoint (τ1.comp (σ1.comp s)) (spm τ1 ≫ spm σ1 ≫ fr U) u' := by
    rw [← RingHom.comp_assoc, hτ1, hτs, ← Category.assoc, ← specMap_comp₂₁, hτ1]; exact hat
  obtain ⟨g', nb'⟩ := ((oa c.cx).2.2.1 (A ⧸ I) c.κ (σ1.comp s) τ1 (spm σ1 ≫ fr U) u1 u' hu1).1 hat'
  obtain ⟨Y', ⟨tw⟩⟩ := (hK.basicHypotheses.tw _ _ c.L _ c.κ (prime_cast_residueField_eq_zero c)).1 1 (toAbelianSchemeWithAction u')
  have hd := hh c.κ τ1 (toAbelianSchemeWithAction u') Y' g' tw ⟨nb'.1, nb'.2.1⟩
  have rk := (oa c.cx).2.2.2.2.2.2 c.κ c.sκ (spm τ ≫ fr U) u' hat
  rw [← (hD.hasseW _ _ c.L _ w).2 c.κ _ (toAbelianSchemeWithAction u') Y' tw _ (prime_cast_residueField_eq_zero c) rk hd]
  have hm : τ (m : AffineOpenSections U) ≠ 0 := by
    obtain ⟨k, hk⟩ := m.2
    rw [← hk, map_pow]; exact pow_ne_zero _ hτf
  have e : τ1 (Ideal.Quotient.mk I (IsLocalization.mk' A r m)) * τ m = τ r := by
    rw [← hτ1]
    simp only [RingHom.comp_apply, σ1, ← map_mul, IsLocalization.mk'_spec]
  constructor
  · intro h0 h1; apply h0; rw [← e, h1, zero_mul]
  · intro h0 h1; apply h0; have e' := e; rw [h1] at e'; exact (mul_eq_zero.1 e').resolve_right hm

theorem embeddings_map_map {T T' T'' : Type} [CommRing T] [CommRing T'] [CommRing T''] (E : PlaceEmbeddings c.L T) (a : T →+* T')
    (b : T' →+* T'') : (E.map a).map b = E.map (b.comp a) := rfl

theorem hasse_chart2 (hK : ModuliProblemHypotheses) (hD : DK) (w : c.D.I) (U : c.S.X.affineOpens) (s : c.O₀ →+* AffineOpenSections U)
    (hs : fr U ≫ c.S.f = spm s) (P : Sp (AffineOpenSections U)) : ∃ f r : Γ(c.S.X, U), f ∉ P.asIdeal ∧
      (∀ (τ : AffineOpenSections U →+* c.κ) (u' : NaiveModuliObject c.i c.κ), τ f ≠ 0 → τ.comp s = c.sκ → c.cx.IsObjectAtPoint c.sκ (spm τ ≫ fr U) u' →
        (τ r ≠ 0 ↔ c.L.IsOrdinaryAtPlace₂ w (toAbelianSchemeWithAction u'))) ∧
      ∀ (T : Type) [CommRing T] [IsNoetherianRing T] (σ : AffineOpenSections U →+* T) (v : NaiveModuliObject c.i T)
        (Y' : AbelianSchemeWithAction c.D.O T c.D.g) (τ : c.L.FrobeniusTwistData₃ 1 (toAbelianSchemeWithAction v) Y') (E₀ : PlaceEmbeddings c.L c.O₀), (∀ j, E₀.χ j = c.s₀.comp (c.D.τ j)) →
        IsUnit (σ f) → ((c.L.l : ℕ) : T) = 0 → c.cx.IsObjectAtPoint (σ.comp s) (spm σ ≫ fr U) v → σ r = 0 →
        IsDifferentialDetAt (E₀.map (σ.comp s)) w τ.V 0 := by
  have := noethS c
  have : IsNoetherianRing (AffineOpenSections U) := IsLocallyNoetherian.component_noetherian U
  have oa := hK.objAt
  obtain ⟨u, hu⟩ := (oa c.cx).1 (AffineOpenSections U) s (fr U) hs
  obtain ⟨E, hE, hF⟩ := hD.frEx c.k c.D c.L c.O₀ c.s₀ c.ov c.ok.2.2
  have ko := ((oa c.cx).2.2.2.1 (AffineOpenSections U) s (fr U) u hu).1
  obtain ⟨f, hf, H⟩ := hF (AffineOpenSections U) s (toAbelianSchemeWithAction u) P ko
  let A := Localization.Away f
  let I : Ideal A := Ideal.span {((c.L.l : ℕ) : A)}
  let σ1 : AffineOpenSections U →+* A ⧸ I := (Ideal.Quotient.mk I).comp (algebraMap (AffineOpenSections U) A)
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing (Submonoid.powers f) A inferInstance
  have hl1 : ((c.L.l : ℕ) : A ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  have hf1 : IsUnit (σ1 f) :=
    (IsLocalization.Away.algebraMap_isUnit f).map (Ideal.Quotient.mk I)
  obtain ⟨u1, hu1⟩ := (oa c.cx).1 (A ⧸ I) (σ1.comp s) (spm σ1 ≫ fr U) (by rw [Category.assoc, hs]; exact (specMap_comp₂₁ s σ1).symm)
  obtain ⟨g, nb⟩ := ((oa c.cx).2.2.1 (AffineOpenSections U) (A ⧸ I) s σ1 (fr U) u u1 hu).1 hu1
  obtain ⟨F1⟩ := H (A ⧸ I) σ1 (toAbelianSchemeWithAction u1) g hf1 ⟨nb.1, nb.2.1⟩
  obtain ⟨h1, hh⟩ := (hD.hasseW _ _ c.L _ w).1 (A ⧸ I) (E.map (σ1.comp s)) (toAbelianSchemeWithAction u1) hl1 ⟨F1⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective h1
  obtain ⟨⟨r, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) y
  refine ⟨f, r, hf, fun τ u' hτf hτs hat => ?_, fun T _ _ σ v Y' τ E₀ hE₀ hσf hl hat hr => ?_⟩
  · let τA : A →+* c.κ := IsLocalization.Away.lift f (isUnit_iff_ne_zero.2 hτf)
    have hI : I ≤ RingHom.ker τA := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_natCast]
      exact prime_cast_residueField_eq_zero c
    let τ1 : A ⧸ I →+* c.κ := Ideal.Quotient.lift I τA (fun a ha => hI ha)
    have hτ1 : τ1.comp σ1 = τ := by
      ext t
      show τ1 (Ideal.Quotient.mk I (algebraMap _ A t)) = τ t
      rw [Ideal.Quotient.lift_mk]
      exact IsLocalization.lift_eq _ t
    have hat' : c.cx.IsObjectAtPoint (τ1.comp (σ1.comp s)) (spm τ1 ≫ spm σ1 ≫ fr U) u' := by
      rw [← RingHom.comp_assoc, hτ1, hτs, ← Category.assoc, ← specMap_comp₂₁, hτ1]; exact hat
    obtain ⟨g', nb'⟩ := ((oa c.cx).2.2.1 (A ⧸ I) c.κ (σ1.comp s) τ1 (spm σ1 ≫ fr U) u1 u' hu1).1 hat'
    obtain ⟨Y', ⟨tw⟩⟩ := (hK.basicHypotheses.tw _ _ c.L _ c.κ (prime_cast_residueField_eq_zero c)).1 1 (toAbelianSchemeWithAction u')
    have hd := hh c.κ τ1 (toAbelianSchemeWithAction u') Y' g' tw ⟨nb'.1, nb'.2.1⟩
    have rk := (oa c.cx).2.2.2.2.2.2 c.κ c.sκ (spm τ ≫ fr U) u' hat
    rw [← (hD.hasseW _ _ c.L _ w).2 c.κ _ (toAbelianSchemeWithAction u') Y' tw _ (prime_cast_residueField_eq_zero c) rk hd]
    have hm : τ (m : AffineOpenSections U) ≠ 0 := by
      obtain ⟨k, hk⟩ := m.2
      rw [← hk, map_pow]; exact pow_ne_zero _ hτf
    have e : τ1 (Ideal.Quotient.mk I (IsLocalization.mk' A r m)) * τ m = τ r := by
      rw [← hτ1]
      simp only [RingHom.comp_apply, σ1, ← map_mul, IsLocalization.mk'_spec]
    constructor
    · intro h0 h1; apply h0; rw [← e, h1, zero_mul]
    · intro h0 h1; apply h0; have e' := e; rw [h1] at e'; exact (mul_eq_zero.1 e').resolve_right hm
  have eE : E₀ = E := by
    cases E₀; cases E; congr; funext j; exact (hE₀ j).trans (hE j).symm
  subst eE
  let σA : A →+* T := IsLocalization.Away.lift f hσf
  have hI : I ≤ RingHom.ker σA := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_natCast]
    exact hl
  let σ' : A ⧸ I →+* T := Ideal.Quotient.lift I σA (fun a ha => hI ha)
  have hσ' : σ'.comp σ1 = σ := by
    ext t
    show σ' (Ideal.Quotient.mk I (algebraMap _ A t)) = σ t
    rw [Ideal.Quotient.lift_mk]
    exact IsLocalization.lift_eq _ t
  have hat' : c.cx.IsObjectAtPoint (σ'.comp (σ1.comp s)) (spm σ' ≫ spm σ1 ≫ fr U) v := by
    rw [← RingHom.comp_assoc, hσ', ← Category.assoc, ← specMap_comp₂₁, hσ']; exact hat
  obtain ⟨g', nb'⟩ := ((oa c.cx).2.2.1 (A ⧸ I) T (σ1.comp s) σ' (spm σ1 ≫ fr U) u1 v hu1).1 hat'
  have hd := hh T σ' (toAbelianSchemeWithAction v) Y' g' τ ⟨nb'.1, nb'.2.1⟩
  rw [embeddings_map_map, ← RingHom.comp_assoc, hσ'] at hd
  have hm : IsUnit (σ (m : AffineOpenSections U)) := by
    obtain ⟨k, hk⟩ := m.2
    rw [← hk, map_pow]; exact hσf.pow _
  have e : σ' (Ideal.Quotient.mk I (IsLocalization.mk' A r m)) * σ m = σ r := by
    rw [← hσ']
    simp only [RingHom.comp_apply, σ1, ← map_mul, IsLocalization.mk'_spec]
  have h0 : σ' (Ideal.Quotient.mk I (IsLocalization.mk' A r m)) = 0 := by
    rw [hr] at e; exact (hm.mul_left_eq_zero).1 e
  rw [h0] at hd; exact hd

variable {Jf : c.ι → Finset ℕ} {X : FlagLevelScheme c (sJ Jf)}

theorem specMap_injective₂ {A B : Type} [CommRing A] [CommRing B] {σ σ' : A →+* B} (e : spm σ = spm σ') : σ = σ' := by
  have := Spec.map_injective e
  exact congrArg CommRingCat.Hom.hom this

theorem ordEqX (hK : ModuliProblemHypotheses) (hD : DK) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (a : c.ι) (x : M.A.SpecialFibrePoints₂) :
    ∃ (W : M.A.M.Opens) (h : Γ(M.A.M, W)), x.pt ∈ W ∧ ∀ x' : M.A.SpecialFibrePoints₂, x'.pt ∈ W → ∀ u',
      c.cx.IsObjectAtPoint c.sκ (M.uq x' ≫ X.π) u' → (c.L.IsOrdinaryAtPlace₂ (c.w a) (toAbelianSchemeWithAction u') ↔ x'.pt ∈ M.A.M.basicOpen h) := by
  have oa := hK.objAt
  let φ : M.A.M ⟶ c.S.X := M.b ≫ X.π
  obtain ⟨V, hVa, hpV, -⟩ := exists_isAffineOpen_mem_and_subset (x := φ x.pt) (U := ⊤) trivial
  let U : c.S.X.affineOpens := ⟨V, hVa⟩
  obtain ⟨s, hs⟩ := exists_specMap_eq (fr U ≫ c.S.f)
  have hpr : φ x.pt ∈ Set.range (fr U) := by rw [range_fr]; exact hpV
  obtain ⟨P, hP⟩ := hpr
  obtain ⟨f, r, hf, key⟩ := hasse_chart hK hD (c.w a) U s hs.symm P
  have hle : φ ⁻¹ᵁ c.S.X.basicOpen f ≤ φ ⁻¹ᵁ (U : c.S.X.Opens) :=
    fun p hp => c.S.X.basicOpen_le f hp
  refine ⟨φ ⁻¹ᵁ c.S.X.basicOpen f, φ.appLE U _ hle r, ?_, fun x' hx' u' hat => ?_⟩
  · show φ x.pt ∈ c.S.X.basicOpen f
    rw [← hP]; exact (mem_fr_basic U f P).2 hf
  have hy : M.uq x' ≫ X.π = x'.1 ≫ φ := Category.assoc _ _ _
  have hyU : (M.uq x' ≫ X.π) (closedPoint c.κ) ∈ (U : c.S.X.Opens) := by
    rw [hy]; exact c.S.X.basicOpen_le f hx'
  obtain ⟨τ, hτ⟩ := pt_fac U _ hyU
  have hτf : τ f ≠ 0 := by
    rw [← mem_basic, hτ, hy]; exact hx'
  have hτs : τ.comp s = c.sκ := by
    apply specMap_injective₂
    rw [specMap_comp₂₁, hs, ← Category.assoc, hτ]
    exact (oa c.cx).2.1 c.κ c.sκ _ u' hat
  rw [← hτ] at hat
  rw [← key τ u' hτf hτs hat, Scheme.basicOpen_appLE]
  constructor
  · intro h0; refine ⟨hx', ?_⟩
    show φ x'.pt ∈ c.S.X.basicOpen r
    have := (mem_basic U τ r).2 h0
    rw [hτ, hy] at this; exact this
  · intro h0
    have h1 : φ x'.pt ∈ c.S.X.basicOpen r := h0.2
    rw [← mem_basic U τ r, hτ, hy]; exact h1

end NonOrdinarySpecialFibre
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
open IwahoriModel (Rank)
variable [Rank]
namespace UnitaryVanishing
open IwahoriModel (LocalGL₃ KLf VLf AbelianSchemeWithAction Tgt)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.Md (AffineOpenSections fr exists_specMap_eq)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace NonOrdinarySpecialFibre

variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ} {X : FlagLevelScheme c (sJ Jf)}

theorem eq_of_jP_succ_eq {i i' : ℕ} (hi : i + 2 ≤ 2 * Rank.r) (h : jP (i' + 1) = jP (i + 1)) : i' = i := by
  by_contra hne
  have h1 : i + 1 ∈ jP (i' + 1) := by
    simp only [jP, jA, Finset.mem_erase, Finset.mem_range]; omega
  rw [h] at h1
  simp at h1

theorem tanZ (hK : ModuliProblemHypotheses) (hD : DK) (hCh : IsogenyChainsExist) {A : c.ι → Finset ℕ × Finset ℕ} {V : X.C.Opens}
    (a : c.ι) (i : ℕ) (hJ : OkJ Jf) (hT : OkT Jf A) (hV : IsCell X A V) (hJa : Jf a = jP (i + 1))
    (hi : i + 2 ≤ 2 * Rank.r) (x : Sp (TrivSqZeroExt c.κ (Fin c.dm → c.κ)) ⟶ X.C)
    (hx : x ≫ X.toXL₀.f = spm ((algebraMap c.κ _).comp c.sκ)) (hU : ⊤ ≤ x ⁻¹ᵁ V)
    (K : IsogenyChainsAtPoint X (c.sT (TrivSqZeroExt c.κ (Fin c.dm → c.κ))) x) (E₀ : PlaceEmbeddings c.L c.O₀)
    (hE₀ : ∀ j, E₀.χ j = c.s₀.comp (c.D.τ j)) (Y' : AbelianSchemeWithAction c.D.O (TrivSqZeroExt c.κ (Fin c.dm → c.κ)) c.D.g)
    (τ : c.L.FrobeniusTwistData₃ 1 ((K.C a).y i).Y Y') (hd : IsDifferentialDetAt (E₀.map (c.sT _)) (c.w a) τ.V 0) :
    ∃ l : (Fin c.dm → c.κ) →ₗ[c.κ] c.κ, l ≠ 0 ∧ spm (TrivSqZeroExt.map l).toRingHom ≫ x =
      spm (TrivSqZeroExt.map (0 : (Fin c.dm → c.κ) →ₗ[c.κ] c.κ)).toRingHom ≫ x := by
  let M := Fin c.dm → c.κ
  let _ := (fsT c.κ M).toAlgebra
  have hty := CellSmoothEtale.stepType_at_tangentVector hD hCh X A V hJ hT hV M x hx hU K
  have hgood : ∀ a, (K.C a).Good c.κ := by
    intro a
    obtain ⟨hm, he⟩ := hty a
    rcases (hT a).2 with ⟨hJa, hu, hc⟩ | ⟨i, hi, hJa, hu, hc⟩
    · refine Or.inl ⟨(A a).1, hJa, hu ▸ Finset.subset_union_left, hc, fun b hb => ⟨hm b, fun h => he b ?_⟩⟩
      have : b ∈ (A a).1 ∪ (A a).2 := by rw [hu]; simpa using hb
      exact (Finset.mem_union.1 this).resolve_left h
    · have hsub : (A a).1 ⊆ ((Finset.range (2 * Rank.r)).erase i).erase (i + 1) := hu ▸ Finset.subset_union_left
      refine Or.inr ⟨i, (A a).1, hJa, hi, fun b hb => ?_, fun h => ?_, fun h => ?_, hc,
        fun b hb hbi hbi1 => ⟨hm b, fun h => he b ?_⟩⟩
      · have := hsub hb; simp only [Finset.mem_erase, Finset.mem_range] at this; simp only [Finset.mem_range]; omega
      · have := hsub h; simp at this
      · have := hsub h; simp at this
      · have : b ∈ (A a).1 ∪ (A a).2 := by rw [hu]; simp only [Finset.mem_erase, Finset.mem_range]; omega
        exact (Finset.mem_union.1 this).resolve_left h
  have hwp : (K.C a).WdP c.κ i (A a).1 := by
    obtain ⟨hm, he⟩ := hty a
    rcases (hT a).2 with ⟨hJa', -, -⟩ | ⟨i', hi', hJa', hu, hc⟩
    · exfalso
      have h1 : i + 1 ∈ Jf a := by rw [hJa']; simp only [jA, Finset.mem_range]; omega
      rw [hJa] at h1; simp at h1
    · have e : i' = i := eq_of_jP_succ_eq hi (hJa'.symm.trans hJa)
      subst e
      have hsub : (A a).1 ⊆ ((Finset.range (2 * Rank.r)).erase i').erase (i' + 1) := hu ▸ Finset.subset_union_left
      refine ⟨hJa, hi, fun b hb => ?_, fun h => ?_, fun h => ?_, hc, fun b hb hbi hbi1 => ⟨hm b, fun h => he b ?_⟩⟩
      · have := hsub hb; simp only [Finset.mem_erase, Finset.mem_range] at this; simp only [Finset.mem_range]; omega
      · have := hsub h; simp at this
      · have := hsub h; simp at this
      · have : b ∈ (A a).1 ∪ (A a).2 := by rw [hu]; simp only [Finset.mem_erase, Finset.mem_range]; omega
        exact (Finset.mem_union.1 this).resolve_left h
  let Φ : Fam c.L c.i.t (toAbelianSchemeWithAction K.u) (pcl K.u) c.ι :=
    { w := c.w
      all := c.rep
      J := Jf
      C := K.C
      E := E₀.map (c.sT _)
      fr := K.fr E₀ hE₀
      rk := fun X₀ e h => CellSmoothEtale.rank_special_fibre_tangent hK hCh hJ X M x hx K X₀ e h
      good := hgood }
  obtain ⟨l, hl0, hl⟩ := hD.smZ c.D.O c.D.I c.L c.D.g c.κ M (prime_cast_residueField_eq_zero c) c.i.t (toAbelianSchemeWithAction K.u) (pcl K.u) c.ι Φ a i
    (A a).1 Y' τ c.ht hwp hd (by rw [Module.finrank_fin_fun, c.hdm])
  exact ⟨l, hl0, CellSmoothEtale.eqFam hK hD hCh X hJ M x K l hl.1 hl.2⟩

end NonOrdinarySpecialFibre
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
open IwahoriModel (Rank)
variable [Rank]
namespace UnitaryVanishing
open IwahoriModel (LocalGL₃ KLf VLf AbelianSchemeWithAction Tgt)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.Md (AffineOpenSections fr exists_specMap_eq)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace NonOrdinarySpecialFibre

def pointEvaluationHom {Y : Scheme.{0}} (V : Y.Opens) {T : Type} [CommRing T] (z : Sp T ⟶ Y) (h : ⊤ ≤ z ⁻¹ᵁ V) : Γ(Y, V) →+* T :=
  (Scheme.ΓSpecIso (.of T)).hom.hom.comp (z.appLE V ⊤ h).hom

theorem specMap_pointEvaluationHom_fromSpec {Y : Scheme.{0}} {V : Y.Opens} (hV : IsAffineOpen V) {T : Type} [CommRing T] (z : Sp T ⟶ Y)
    (h : ⊤ ≤ z ⁻¹ᵁ V) : spm (pointEvaluationHom V z h) ≫ hV.fromSpec = z := by
  have e1 := IsAffineOpen.SpecMap_appLE_fromSpec z hV (isAffineOpen_top (Sp T)) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at e1
  have e2 : spm (pointEvaluationHom V z h) = Spec.map (Scheme.ΓSpecIso (.of T)).hom ≫ Spec.map (z.appLE V ⊤ h) := by
    rw [← Spec.map_comp]; rfl
  rw [e2, Category.assoc, e1, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

theorem appLE_tw {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z) (U : Z.Opens) (V : Y.Opens) (W : X.Opens)
    (e₁ : V ≤ g ⁻¹ᵁ U) (e₂ : W ≤ f ⁻¹ᵁ V) (e : W ≤ (f ≫ g) ⁻¹ᵁ U) (s : Γ(Z, U)) :
    f.appLE V W e₂ (g.appLE U V e₁ s) = (f ≫ g).appLE U W e s := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

def sectionValueAt {Y : Scheme} {R : Type} [CommRing R] (z : Sp R ⟶ Y) (U : Y.Opens) (hz : ⊤ ≤ z ⁻¹ᵁ U) (s : Γ(Y, U)) : R :=
  (Scheme.ΓSpecIso (.of R)).hom (z.appLE U ⊤ hz s)

theorem sectionValueAt_eq_zero_iff {Y : Scheme} {R : Type} [CommRing R] (z : Sp R ⟶ Y) (U : Y.Opens) (hz : ⊤ ≤ z ⁻¹ᵁ U)
    (s : Γ(Y, U)) : sectionValueAt z U hz s = 0 ↔ z.appLE U ⊤ hz s = 0 := by
  unfold sectionValueAt
  constructor
  · intro h0
    have := congrArg (Scheme.ΓSpecIso (.of R)).inv h0
    rwa [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply, map_zero] at this
  · intro h0; rw [h0, map_zero]

theorem pointEvaluationHom_eq_zero_iff {Y : Scheme.{0}} (V : Y.Opens) {T : Type} [CommRing T] (z : Sp T ⟶ Y) (h : ⊤ ≤ z ⁻¹ᵁ V)
    (t : Γ(Y, V)) : pointEvaluationHom V z h t = 0 ↔ z.appLE V ⊤ h t = 0 :=
  sectionValueAt_eq_zero_iff z V h t

theorem unit_basic {Z : SmallScheme₄} (U : Z.affineOpens) {T : Type} [CommRing T] [IsLocalRing T] (σ : AffineOpenSections U →+* T)
    (t : Γ(Z, U)) (hm : (spm σ ≫ fr U) (closedPoint T) ∈ Z.basicOpen t) : IsUnit (σ t) := by
  have e1 : (spm σ) (closedPoint T) ∈ (fr U) ⁻¹ᵁ Z.basicOpen t := hm
  rw [mem_fr_basic] at e1
  by_contra hu
  apply e1
  change σ t ∈ (closedPoint T).asIdeal
  have : (closedPoint T).asIdeal = maximalIdeal T := rfl
  rw [this, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact hu

variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ} {X : FlagLevelScheme c (sJ Jf)}

theorem prime_cast_algebra_eq_zero (T : Type) [CommRing T] [Algebra c.κ T] : ((c.L.l : ℕ) : T) = 0 := by
  rw [← map_natCast (algebraMap c.κ T), prime_cast_residueField_eq_zero c, map_zero]

theorem chartPsi (hK : ModuliProblemHypotheses) (hD : DK) (w : c.D.I) (ψ : X.C ⟶ c.S.X) (hψ : ψ ≫ c.S.f = X.toXL₀.f) (q : X.C) :
    ∃ (U : X.C.Opens) (r : Γ(X.C, U)), q ∈ U ∧
      (∀ (x' : Sp c.κ ⟶ X.C) (hx' : ⊤ ≤ x' ⁻¹ᵁ U) (u : NaiveModuliObject c.i c.κ), x' ≫ X.toXL₀.f = spm c.sκ →
        c.cx.IsObjectAtPoint c.sκ (x' ≫ ψ) u → (c.L.IsOrdinaryAtPlace₂ w (toAbelianSchemeWithAction u) ↔ x'.appLE U ⊤ hx' r ≠ 0)) ∧
      ∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] [Algebra c.κ T] (z : Sp T ⟶ X.C)
        (hz : ⊤ ≤ z ⁻¹ᵁ U), z ≫ X.toXL₀.f = spm (c.sT T) → z.appLE U ⊤ hz r = 0 → ∀ (u : NaiveModuliObject c.i T),
        c.cx.IsObjectAtPoint (c.sT T) (z ≫ ψ) u → ∀ (E₀ : PlaceEmbeddings c.L c.O₀), (∀ j, E₀.χ j = c.s₀.comp (c.D.τ j)) →
        ∀ (Y' : AbelianSchemeWithAction c.D.O T c.D.g) (τ : c.L.FrobeniusTwistData₃ 1 (toAbelianSchemeWithAction u) Y'), IsDifferentialDetAt (E₀.map (c.sT T)) w τ.V 0 := by
  obtain ⟨V, hVa, hpV, -⟩ := exists_isAffineOpen_mem_and_subset (x := ψ q) (U := ⊤) trivial
  let U : c.S.X.affineOpens := ⟨V, hVa⟩
  obtain ⟨s, hs⟩ := exists_specMap_eq (fr U ≫ c.S.f)
  have hpr : ψ q ∈ Set.range (fr U) := by rw [range_fr]; exact hpV
  obtain ⟨P, hP⟩ := hpr
  obtain ⟨f, r, hf, key1, key2⟩ := hasse_chart2 hK hD w U s hs.symm P
  have hle : ψ ⁻¹ᵁ c.S.X.basicOpen f ≤ ψ ⁻¹ᵁ V := fun p hp => c.S.X.basicOpen_le f hp
  have gen : ∀ (T : Type) [CommRing T] [IsLocalRing T] (y : Sp T ⟶ X.C)
      (hy : ⊤ ≤ y ⁻¹ᵁ (ψ ⁻¹ᵁ c.S.X.basicOpen f)) (st : c.O₀ →+* T), y ≫ X.toXL₀.f = spm st →
      ∃ (_ : ⊤ ≤ (y ≫ ψ) ⁻¹ᵁ V) (σ : AffineOpenSections U →+* T), spm σ ≫ fr U = y ≫ ψ ∧ IsUnit (σ f) ∧ σ.comp s = st ∧
        (σ r = 0 ↔ y.appLE _ ⊤ hy (ψ.appLE V _ hle r) = 0) := by
    intro T _ _ y hy st hst
    have hV : ⊤ ≤ (y ≫ ψ) ⁻¹ᵁ V := fun p hp => hle (hy hp)
    obtain ⟨σ, hfac, hσ⟩ : ∃ σ : AffineOpenSections U →+* T, spm σ ≫ fr U = y ≫ ψ ∧ ∀ t : Γ(c.S.X, V),
        σ t = pointEvaluationHom V (y ≫ ψ) hV t := ⟨pointEvaluationHom V (y ≫ ψ) hV, specMap_pointEvaluationHom_fromSpec hVa _ hV, fun _ => rfl⟩
    have hm : (y ≫ ψ) (closedPoint T) ∈ c.S.X.basicOpen f := hy (Set.mem_univ _)
    refine ⟨hV, σ, hfac, unit_basic U σ f (by rw [hfac]; exact hm), ?_, ?_⟩
    · apply specMap_injective₂
      rw [specMap_comp₂₁, hs, ← Category.assoc, hfac, Category.assoc, hψ]; exact hst
    · rw [show σ r = pointEvaluationHom V (y ≫ ψ) hV r from hσ r, pointEvaluationHom_eq_zero_iff, appLE_tw y ψ V _ ⊤ hle hy hV r]
  refine ⟨ψ ⁻¹ᵁ c.S.X.basicOpen f, ψ.appLE V _ hle r, ?_, fun x' hx' u hxf hat => ?_,
    fun T _ _ _ _ z hz hzf h0 u hat E₀ hE₀ Y' τ => ?_⟩
  · show ψ q ∈ c.S.X.basicOpen f
    rw [← hP]; exact (mem_fr_basic U f P).2 hf
  · obtain ⟨-, σ, hfac, hu, hc, hr⟩ := gen c.κ x' hx' c.sκ hxf
    rw [← hfac] at hat
    rw [← key1 _ u hu.ne_zero hc hat]
    exact not_congr hr
  · obtain ⟨-, σ, hfac, hu, hc, hr⟩ := gen T z hz (c.sT T) hzf
    rw [← hfac] at hat
    have hd := key2 T σ u Y' τ E₀ hE₀ hu (prime_cast_algebra_eq_zero T) (by rw [hc]; exact hat) (hr.2 h0)
    rwa [hc] at hd

theorem hasseP (hK : ModuliProblemHypotheses) (hD : DK) (a : c.ι) (i : ℕ) (P : X.C ⟶ (c.SubgroupSchemeAtPlace a i).C) (hP : P ≫ (c.SubgroupSchemeAtPlace a i).c₂ = X.π)
    (q : X.C) : ∃ (U : X.C.Opens) (r : Γ(X.C, U)), q ∈ U ∧
      (∀ (x' : Sp c.κ ⟶ X.C) (hx' : ⊤ ≤ x' ⁻¹ᵁ U) (u' : NaiveModuliObject c.i c.κ), x' ≫ X.toXL₀.f = spm c.sκ →
        c.cx.IsObjectAtPoint c.sκ (x' ≫ X.π) u' → (c.L.IsOrdinaryAtPlace₂ (c.w a) (toAbelianSchemeWithAction u') ↔ x'.appLE U ⊤ hx' r ≠ 0)) ∧
      ∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] [Algebra c.κ T] (z : Sp T ⟶ X.C)
        (hz : ⊤ ≤ z ⁻¹ᵁ U), z ≫ X.toXL₀.f = spm (c.sT T) → z.appLE U ⊤ hz r = 0 → ∀ (u u' : NaiveModuliObject c.i T)
        (φ : Hom u.X u'.X), (c.SubgroupSchemeAtPlace a i).Rep (c.sT T) (z ≫ P) u u' φ → ∀ (E₀ : PlaceEmbeddings c.L c.O₀),
        (∀ j, E₀.χ j = c.s₀.comp (c.D.τ j)) → ∀ (Y' : AbelianSchemeWithAction c.D.O T c.D.g) (τ : c.L.FrobeniusTwistData₃ 1 (toAbelianSchemeWithAction u') Y'),
        IsDifferentialDetAt (E₀.map (c.sT T)) (c.w a) τ.V 0 := by
  have hψ : (P ≫ (c.SubgroupSchemeAtPlace a i).c₁) ≫ c.S.f = X.toXL₀.f := by
    rw [Category.assoc, (c.SubgroupSchemeAtPlace a i).ov, ← Category.assoc, hP]
  obtain ⟨U, r, hq, ha, hb⟩ := chartPsi hK hD (c.w a) (P ≫ (c.SubgroupSchemeAtPlace a i).c₁) hψ q
  refine ⟨U, r, hq, fun x' hx' u' hxf hat => ?_, fun T _ _ _ _ z hz hzf h0 u u' φ R E₀ hE₀ Y' τ => ?_⟩
  · have oa := hK.objAt c.cx
    have e : (x' ≫ P ≫ (c.SubgroupSchemeAtPlace a i).c₁) ≫ c.S.f = spm c.sκ := by
      rw [Category.assoc, hψ]; exact hxf
    obtain ⟨u'', hu''⟩ := oa.1 c.κ c.sκ _ e
    have hat2 : c.cx.IsObjectAtPoint c.sκ ((x' ≫ P) ≫ (c.SubgroupSchemeAtPlace a i).c₂) u' := by rw [Category.assoc, hP]; exact hat
    obtain ⟨φ, R⟩ := (c.SubgroupSchemeAtPlace a i).ex c.sκ (x' ≫ P) u' u'' hat2 (by rw [Category.assoc]; exact hu'')
    have hq' := IwahoriModel.IsogenyCorrespondence.HeckeCorrLegLiftUnique.isLinearQuasiInvertible_of_atW hK.basicHypotheses ((c.SubgroupSchemeAtPlace a i).atPlace₃ R).1
    have rk := oa.2.2.2.2.2.2 c.κ c.sκ _ u' hat
    have eo := ((hK.nilCalc _ _ c.L c.D.g c.κ (prime_cast_residueField_eq_zero c) (c.w a) (toAbelianSchemeWithAction u') rk).2.2.2.2.2.1 (toAbelianSchemeWithAction u'') φ hq').2.1
    rw [eo]
    exact ha x' hx' u'' hxf hu''
  · have h1 := (c.SubgroupSchemeAtPlace a i).at₁ R
    rw [Category.assoc] at h1
    exact hb T z hz hzf h0 u' h1 E₀ hE₀ Y' τ

end NonOrdinarySpecialFibre
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
open IwahoriModel (Rank)
variable [Rank]
namespace UnitaryVanishing
open IwahoriModel (LocalGL₃ KLf VLf AbelianSchemeWithAction Tgt)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.Md (AffineOpenSections fr exists_specMap_eq)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace NonOrdinarySpecialFibre

variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}

theorem divides_hom_trans (hK : ModuliProblemHypotheses) {T : Type} [CommRing T] [IsNoetherianRing T] (w : c.D.I)
    {X Y₁ Y₂ Y₃ : AbelianSchemeWithAction c.D.O T c.D.g} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X}
    {f₃ : Hom X.X Y₃.X} (h₁ : c.L.DividesAtPlace w f₁ f₂) (h₂ : c.L.DividesAtPlace w f₂ f₃) : c.L.DividesAtPlace w f₁ f₃ := by
  obtain ⟨b₁, ρ₁, u₁, e₁⟩ := h₁
  obtain ⟨b₂, ρ₂, u₂, e₂⟩ := h₂
  refine ⟨b₂ * b₁, Hom.comp ρ₂ ρ₁, ((hK.basicHypotheses.dv _ _ c.L c.D.g T).1 w).2.2.1 _ _ u₂ u₁, ?_⟩
  calc Hom.comp f₃ (End.h (X.i (b₂ * b₁))) = Hom.comp (Hom.comp f₃ (End.h (X.i b₂))) (End.h (X.i b₁)) := by
        rw [map_mul, Hom.comp_assoc]; rfl
    _ = Hom.comp ρ₂ (Hom.comp f₂ (End.h (X.i b₁))) := by rw [e₂, Hom.comp_assoc]
    _ = Hom.comp (Hom.comp ρ₂ ρ₁) f₁ := by rw [e₁, Hom.comp_assoc]

theorem isogeny_divides_of_trivial_kernel (hK : ModuliProblemHypotheses) {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T] {u : NaiveModuliObject c.i T}
    {w : c.D.I} {Y Y' : AbelianSchemeWithAction c.D.O T c.D.g} {cY : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A}
    {f : Hom (toAbelianSchemeWithAction u).X Y.X} (A : c.L.IsIsogenyOfHeckeType w (2 * Rank.r - 0) (pcl u) cY f) (f' : Hom (toAbelianSchemeWithAction u).X Y'.X) :
    c.L.DividesAtPlace w f f' := by
  have hq := IwahoriModel.IsogenyCorrespondence.HeckeCorrLegLiftUnique.isLinearQuasiInvertible_of_atW hK.basicHypotheses A.toAtW
  have d0 : c.L.HasKernelDegreeAtPlace w f 0 := by simpa using A.dg
  have D0 := ((hK.basicHypotheses.dg _ _ c.L c.D.g T w (toAbelianSchemeWithAction u) Y Y f hq).2.2.2.2.1).1 d0
  exact divides_hom_trans hK w D0 ⟨1, f', ((hK.basicHypotheses.dv _ _ c.L c.D.g T).1 w).1, by
    rw [map_one]; exact (Hom.comp_id _).trans (Hom.comp_id _).symm⟩

def chainReplaceBottom (hK : ModuliProblemHypotheses) {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T] {u : NaiveModuliObject c.i T} {w : c.D.I}
    {J : Finset ℕ} (C : IsogenyChainAtPlace c.L w c.i.t (toAbelianSchemeWithAction u) (pcl u) J)
    (t : Tgt (toAbelianSchemeWithAction u) c.i.t) (ht : c.L.IsIsogenyOfHeckeType w (2 * Rank.r - 0) (pcl u) t.c t.f) :
    IsogenyChainAtPlace c.L w c.i.t (toAbelianSchemeWithAction u) (pcl u) J where
  y := Function.update C.y 0 t
  pol := C.pol
  hgt := C.hgt
  bot := C.bot
  top := C.top
  typ := fun a ha => by
    by_cases h : a = 0
    · subst h; rw [Function.update_self]; exact ⟨Nat.zero_le _, ht⟩
    · rw [Function.update_of_ne h]; exact C.typ a ha
  dv := fun a ha b hb hab => by
    by_cases h1 : a = 0
    · subst h1; rw [Function.update_self]; exact isogeny_divides_of_trivial_kernel hK ht _
    · have h2 : b ≠ 0 := by omega
      rw [Function.update_of_ne h2, Function.update_of_ne h1]; exact C.dv a ha b hb hab

def setBotT (hK : ModuliProblemHypotheses) {X : FlagLevelScheme c (sJ Jf)} {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T]
    {s : c.O₀ →+* T} {x : Sp T ⟶ X.C} (K : IsogenyChainsAtPoint X s x) (a : c.ι) (t : Tgt (toAbelianSchemeWithAction K.u) c.i.t)
    (ht : c.L.IsIsogenyOfHeckeType (c.w a) (2 * Rank.r - 0) (pcl K.u) t.c t.f)
    (hF : ∀ E : PlaceEmbeddings c.L c.O₀, (∀ j, E.χ j = c.s₀.comp (c.D.τ j)) → Nonempty (Frm (E.map s) t.Y)) :
    IsogenyChainsAtPoint X s x where
  u := K.u
  hu := K.hu
  C := Function.update K.C a (chainReplaceBottom hK (K.C a) t ht)
  rep := fun x hx => by
    obtain ⟨u', φ, h, R, hy⟩ := K.rep x hx
    refine ⟨u', φ, h, R, ?_⟩
    by_cases ha : x.1 = a
    · subst ha
      rw [Function.update_self]
      show Function.update (K.C x.1).y 0 _ x.2 = _
      rw [Function.update_of_ne (Nat.one_le_iff_ne_zero.1 hx.1)]; exact hy
    · rw [Function.update_of_ne ha]; exact hy
  fr := fun E hE => ⟨(K.fr E hE).1, fun a' b hb => by
    by_cases ha : a' = a
    · subst ha
      rw [Function.update_self]
      by_cases h2 : b = 0
      · subst h2
        show Nonempty (Frm _ (Function.update (K.C a').y 0 _ 0).Y)
        rw [Function.update_self]; exact hF E hE
      · show Nonempty (Frm _ (Function.update (K.C a').y 0 _ b).Y)
        rw [Function.update_of_ne h2]; exact (K.fr E hE).2 a' b hb
    · rw [Function.update_of_ne ha]; exact (K.fr E hE).2 a' b hb⟩

theorem setBotT_bot (hK : ModuliProblemHypotheses) {X : FlagLevelScheme c (sJ Jf)} {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T]
    {s : c.O₀ →+* T} {x : Sp T ⟶ X.C} (K : IsogenyChainsAtPoint X s x) (a : c.ι)
    (t : Tgt (toAbelianSchemeWithAction K.u) c.i.t) (ht) (hF) : ((setBotT hK K a t ht hF).C a).y 0 = t := by
  show (Function.update K.C a (chainReplaceBottom hK (K.C a) t ht) a).y 0 = _
  rw [Function.update_self]
  exact Function.update_self (f := (K.C a).y) 0 t

variable {X : FlagLevelScheme c (sJ Jf)}

theorem mem_sJi {a : c.ι} {i : ℕ} (hJa : Jf a = jP (i + 1)) (hi : i + 2 ≤ 2 * Rank.r) (h1 : i ≠ 0) :
    (a, i) ∈ sJ Jf := by
  refine ⟨Nat.one_le_iff_ne_zero.2 h1, by show i < 2 * Rank.r; omega, ?_⟩
  show i ∈ Jf a
  rw [hJa]; simp only [jP, jA, Finset.mem_erase, Finset.mem_range]; omega

theorem chartI (hK : ModuliProblemHypotheses) (hD : DK) (hCh : IsogenyChainsExist) (hCS : CellSmoothness) {A : c.ι → Finset ℕ × Finset ℕ} {V : X.C.Opens}
    (a : c.ι) (i : ℕ) (hJ : OkJ Jf) (hT : OkT Jf A) (hV : IsCell X A V) (hJa : Jf a = jP (i + 1))
    (hi : i + 2 ≤ 2 * Rank.r) (q : X.C) : ∃ (U : X.C.Opens) (r : Γ(X.C, U)), q ∈ U ∧
      (∀ (x' : Sp c.κ ⟶ X.C) (hx' : ⊤ ≤ x' ⁻¹ᵁ U) (u' : NaiveModuliObject c.i c.κ), x' ≫ X.toXL₀.f = spm c.sκ →
        c.cx.IsObjectAtPoint c.sκ (x' ≫ X.π) u' → (c.L.IsOrdinaryAtPlace₂ (c.w a) (toAbelianSchemeWithAction u') ↔ x'.appLE U ⊤ hx' r ≠ 0)) ∧
      ∀ (z : Sp (TrivSqZeroExt c.κ (Fin c.dm → c.κ)) ⟶ X.C) (hz : ⊤ ≤ z ⁻¹ᵁ U),
        z ≫ X.toXL₀.f = spm ((algebraMap c.κ _).comp c.sκ) → ⊤ ≤ z ⁻¹ᵁ V → z.appLE U ⊤ hz r = 0 →
        ∃ l : (Fin c.dm → c.κ) →ₗ[c.κ] c.κ, l ≠ 0 ∧ spm (TrivSqZeroExt.map l).toRingHom ≫ z =
          spm (TrivSqZeroExt.map (0 : (Fin c.dm → c.κ) →ₗ[c.κ] c.κ)).toRingHom ≫ z := by
  obtain ⟨E₀, hE₀, -⟩ := hD.frEx c.k c.D c.L c.O₀ c.s₀ c.ov c.ok.2.2
  by_cases h0 : i = 0
  · subst h0
    haveI : IsIso (c.SubgroupSchemeAtPlace a 0).c₂ := KernelDivisibilityAtPoints.iso_two hK a (c.SubgroupSchemeAtPlace a 0) (by simp)
    have hP : (X.π ≫ inv (c.SubgroupSchemeAtPlace a 0).c₂) ≫ (c.SubgroupSchemeAtPlace a 0).c₂ = X.π := by simp
    obtain ⟨U, r, hq, ha, hb⟩ := hasseP hK hD a 0 _ hP q
    refine ⟨U, r, hq, ha, fun z hz hzf hzV hr0 => ?_⟩
    obtain ⟨K⟩ := (hCh c Jf X _ (c.sT _) hJ).1 z hzf
    have oa := hK.objAt c.cx
    have hu0 : c.cx.IsObjectAtPoint (c.sT (TrivSqZeroExt c.κ (Fin c.dm → c.κ)))
        ((z ≫ X.π ≫ inv (c.SubgroupSchemeAtPlace a 0).c₂) ≫ (c.SubgroupSchemeAtPlace a 0).c₂) K.u := by
      rw [Category.assoc, hP]; exact K.hu
    obtain ⟨u0, hu0'⟩ := oa.1 _ (c.sT (TrivSqZeroExt c.κ (Fin c.dm → c.κ)))
      ((z ≫ X.π ≫ inv (c.SubgroupSchemeAtPlace a 0).c₂) ≫ (c.SubgroupSchemeAtPlace a 0).c₁) (by
        rw [Category.assoc, Category.assoc, (c.SubgroupSchemeAtPlace a 0).ov, ← Category.assoc (X.π ≫ inv (c.SubgroupSchemeAtPlace a 0).c₂), hP]; exact hzf)
    obtain ⟨φ0, R0⟩ := (c.SubgroupSchemeAtPlace a 0).ex _ _ K.u u0 hu0 hu0'
    have ht := ((c.SubgroupSchemeAtPlace a 0).typ R0).1
    have pu0 := (oa.2.2.2.1 _ _ _ u0 hu0').2.2
    let t : Tgt (toAbelianSchemeWithAction K.u) c.i.t := ⟨toAbelianSchemeWithAction u0, pcl u0, pu0, φ0⟩
    let K' := setBotT hK K a t ht (fun E hE => KernelDivisibilityAtPoints.frm_of hK hD E hE _ hu0')
    have hy : (K'.C a).y 0 = t := setBotT_bot hK K a t ht _
    obtain ⟨Y', ⟨τ⟩⟩ := (hK.basicHypotheses.tw _ _ c.L _ (TrivSqZeroExt c.κ (Fin c.dm → c.κ)) (prime_cast_algebra_eq_zero _)).1 1 ((K'.C a).y 0).Y
    refine tanZ hK hD hCh a 0 hJ hT hV hJa hi z hzf hzV K' E₀ hE₀ Y' τ ?_
    revert τ
    rw [hy]
    intro τ
    exact hb _ z hz hzf hr0 K.u u0 φ0 R0 E₀ hE₀ Y' τ
  · have hx := mem_sJi hJa hi h0
    obtain ⟨U, r, hq, ha, hb⟩ := hasseP hK hD a i (X.pr (a, i) hx) (X.ov (a, i) hx) q
    refine ⟨U, r, hq, ha, fun z hz hzf hzV hr0 => ?_⟩
    obtain ⟨K⟩ := (hCh c Jf X _ (c.sT _) hJ).1 z hzf
    obtain ⟨u', φ, h, R, hy⟩ := K.rep (a, i) hx
    obtain ⟨Y', ⟨τ⟩⟩ := (hK.basicHypotheses.tw _ _ c.L _ (TrivSqZeroExt c.κ (Fin c.dm → c.κ)) (prime_cast_algebra_eq_zero _)).1 1 ((K.C a).y i).Y
    refine tanZ hK hD hCh a i hJ hT hV hJa hi z hzf hzV K E₀ hE₀ Y' τ ?_
    revert τ
    change ∀ τ : c.L.FrobeniusTwistData₃ 1 ((K.C (a, i).1).y (a, i).2).Y Y', _
    rw [hy]
    intro τ
    exact hb _ z hz hzf hr0 K.u u' φ R E₀ hE₀ Y' τ

end NonOrdinarySpecialFibre
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
open IwahoriModel (Rank)
variable [Rank]
namespace UnitaryVanishing
open IwahoriModel (LocalGL₃ KLf VLf AbelianSchemeWithAction Tgt)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.Md (AffineOpenSections fr exists_specMap_eq)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace NonOrdinarySpecialFibre

theorem top_cl {R : Type} [CommRing R] [IsLocalRing R] (W : (Sp R).Opens)
    (h : (closedPoint R : Sp R) ∈ W) : ⊤ ≤ W := by
  intro x _
  have hx : (x : PrimeSpectrum R) ⤳ closedPoint R :=
    (PrimeSpectrum.le_iff_specializes _ _).1 (le_maximalIdeal x.isPrime.ne_top)
  exact hx.mem_open W.2 h

theorem sectionValueAt_comp {Y : Scheme} {R S : Type} [CommRing R] [CommRing S] (ρ : R →+* S) (z : Sp R ⟶ Y) (U : Y.Opens)
    (hz : ⊤ ≤ z ⁻¹ᵁ U) (hz' : ⊤ ≤ (spm ρ ≫ z) ⁻¹ᵁ U) (s : Γ(Y, U)) :
    sectionValueAt (spm ρ ≫ z) U hz' s = ρ (sectionValueAt z U hz s) := by
  unfold sectionValueAt
  rw [← appLE_tw (spm ρ) z U ⊤ ⊤ hz le_top hz' s]
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ρ)
  have h2 : (spm ρ).appLE ⊤ ⊤ le_top = (spm ρ).appTop := rfl
  rw [h2]
  change ((spm ρ).appTop ≫ (Scheme.ΓSpecIso (.of S)).hom) _ = _
  rw [h]; rfl

theorem sectionValueAt_congr {Y : Scheme} {R : Type} [CommRing R] {z z' : Sp R ⟶ Y} (e : z = z') (U : Y.Opens)
    (hz : ⊤ ≤ z ⁻¹ᵁ U) (hz' : ⊤ ≤ z' ⁻¹ᵁ U) (s : Γ(Y, U)) : sectionValueAt z U hz s = sectionValueAt z' U hz' s := by
  subst e; rfl

instance locFst {κ M : Type} [Field κ] [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M] :
    IsLocalHom (TrivSqZeroExt.fstHom κ κ M).toRingHom :=
  ⟨fun _ ha => TrivSqZeroExt.isUnit_iff_isUnit_fst.2 ha⟩

theorem specMap_fstHom_closedPoint {κ M : Type} [Field κ] [AddCommGroup M] [Module κ M] [Module κᵐᵒᵖ M] [IsCentralScalar κ M] :
    (spm (TrivSqZeroExt.fstHom κ κ M).toRingHom) (closedPoint κ) = closedPoint (TrivSqZeroExt κ M) := by
  haveI : IsLocalHom (CommRingCat.Hom.hom (CommRingCat.ofHom (TrivSqZeroExt.fstHom κ κ M).toRingHom)) := locFst
  exact IsLocalRing.comap_closedPoint _

variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ} {X : FlagLevelScheme c (sJ Jf)}

theorem modelPoint_comp_structure (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (x : M.A.SpecialFibrePoints₂) : M.uq x ≫ X.toXL₀.f = spm c.sκ := by
  obtain ⟨x1, hx⟩ := x
  change (x1 ≫ M.b) ≫ X.toXL₀.f = _
  rw [Category.assoc, M.sq.w, ← Category.assoc, hx]
  exact (Spec.map_comp _ _).symm

theorem divAtX (hK : ModuliProblemHypotheses) (hD : DK) (hCh : IsogenyChainsExist) (hCS : CellSmoothness) {A : c.ι → Finset ℕ × Finset ℕ}
    {V : X.C.Opens} (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (a : c.ι) (i : ℕ)
    (hJ : OkJ Jf) (hT : OkT Jf A) (hV : IsCell X A V) (hJa : Jf a = jP (i + 1)) (hi : i + 2 ≤ 2 * Rank.r)
    (x : M.A.SpecialFibrePoints₂) (hxV : x.pt ∈ M.b ⁻¹ᵁ V) (u : NaiveModuliObject c.i c.κ) (hu : c.cx.IsObjectAtPoint c.sκ (M.uq x ≫ X.π) u)
    (hn : ¬ c.L.IsOrdinaryAtPlace₂ (c.w a) (toAbelianSchemeWithAction u)) : ∃ (W : M.A.M.Opens) (h : Γ(M.A.M, W)), x.pt ∈ W ∧
      (∀ x' : M.A.SpecialFibrePoints₂, x'.pt ∈ W → ∀ u', c.cx.IsObjectAtPoint c.sκ (M.uq x' ≫ X.π) u' →
        (c.L.IsOrdinaryAtPlace₂ (c.w a) (toAbelianSchemeWithAction u') ↔ x'.pt ∈ M.A.M.basicOpen h)) ∧
      ∃ (ξ : Sp (DualNumber c.κ) ⟶ M.A.M) (hξ : ⊤ ≤ ξ ⁻¹ᵁ W),
        ξ ≫ M.A.f = spm ((algebraMap _ _).comp (residue c.𝒪)) ∧
        spm (TrivSqZeroExt.fstHom c.κ _ _).toRingHom ≫ ξ = x.1 ∧ ξ.appLE W ⊤ hξ h ≠ 0 := by
  obtain ⟨U, r, hqU, ha, hb⟩ := chartI hK hD hCh hCS a i hJ hT hV hJa hi (M.b x.pt)
  have hle : M.b ⁻¹ᵁ U ≤ M.b ⁻¹ᵁ U := le_rfl
  have hqt : ∀ x' : M.A.SpecialFibrePoints₂, x'.pt ∈ M.b ⁻¹ᵁ U → ⊤ ≤ (M.uq x') ⁻¹ᵁ U := fun x' hx' =>
    top_cl _ (show M.b x'.pt ∈ U from hx')
  have hev : ∀ x' : M.A.SpecialFibrePoints₂, ∀ hx' : x'.pt ∈ M.b ⁻¹ᵁ U,
      (x'.pt ∈ M.A.M.basicOpen (M.b.appLE U _ hle r) ↔ (M.uq x').appLE U ⊤ (hqt x' hx') r ≠ 0) := by
    intro x' hx'
    rw [mem_basicOpen_iff_eval_ne_zero M x' _ _ (top_cl (x'.1 ⁻¹ᵁ (M.b ⁻¹ᵁ U)) hx'), appLE_tw]
  refine ⟨M.b ⁻¹ᵁ U, M.b.appLE U _ hle r, hqU, fun x' hx' u' hu' => ?_, ?_⟩
  · rw [hev x' hx', ha (M.uq x') (hqt x' hx') u' (modelPoint_comp_structure M x') hu']

  have x0f := modelPoint_comp_structure M x
  have hx0V : ⊤ ≤ (M.uq x) ⁻¹ᵁ V := top_cl _ hxV
  have := (hCS c Jf X A V hJ hT hV).1
  obtain ⟨z, hzf, hz0, hzi⟩ := hD.tanEx c.O₀ c.κ c.sκ c.dm X.C X.toXL₀.f V (M.uq x) x0f hx0V
  have hzO : ∀ O : X.C.Opens, M.uq x (closedPoint c.κ) ∈ O → ⊤ ≤ z ⁻¹ᵁ O := by
    intro O hO
    apply top_cl
    rw [← hz0] at hO
    change z ((spm (TrivSqZeroExt.fstHom c.κ c.κ (Fin c.dm → c.κ)).toRingHom) (closedPoint c.κ)) ∈ O at hO
    rw [specMap_fstHom_closedPoint] at hO; exact hO
  have hzU := hzO U hqU
  have hzV := hzO V hxV
  have hne : z.appLE U ⊤ hzU r ≠ 0 := fun h0 => by
    obtain ⟨l, hl0, hl⟩ := hb z hzU hzf hzV h0; exact hl0 (hzi l hl)
  have hv : sectionValueAt z U hzU r ≠ 0 := fun h0 => hne ((sectionValueAt_eq_zero_iff z U hzU r).1 h0)
  have hx0 : sectionValueAt (M.uq x) U (hqt x hqU) r = 0 := (sectionValueAt_eq_zero_iff _ _ _ r).2 (by
    by_contra hc; exact hn ((ha (M.uq x) (hqt x hqU) u x0f hu).2 hc))
  have hv1 : (sectionValueAt z U hzU r).fst = 0 := by
    have e := sectionValueAt_comp (TrivSqZeroExt.fstHom c.κ c.κ (Fin c.dm → c.κ)).toRingHom z U hzU
      (by rw [hz0]; exact hqt x hqU) r
    rw [← hx0, sectionValueAt_congr hz0.symm]; exact e.symm
  have hsnd : (sectionValueAt z U hzU r).snd ≠ 0 := fun h0 => hv (TrivSqZeroExt.ext hv1 h0)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hsnd
  let ρ : TrivSqZeroExt c.κ (Fin c.dm → c.κ) →+* DualNumber c.κ :=
    (TrivSqZeroExt.map (LinearMap.proj j : (Fin c.dm → c.κ) →ₗ[c.κ] c.κ)).toRingHom
  have hξ0f : (spm ρ ≫ z) ≫ X.toXL₀.f = spm ((algebraMap c.κ (DualNumber c.κ)).comp (residue c.𝒪)) ≫ spm c.r := by
    rw [Category.assoc, hzf, ← specMap_comp₂₁, ← specMap_comp₂₁]
    congr 1
    exact RingHom.ext fun t => by simp [ρ]
  let ξ := M.sq.lift (spm ρ ≫ z) (spm ((algebraMap c.κ (DualNumber c.κ)).comp (residue c.𝒪))) hξ0f
  have hξb : ξ ≫ M.b = spm ρ ≫ z := M.sq.lift_fst _ _ _
  have hξf : ξ ≫ M.A.f = spm ((algebraMap c.κ (DualNumber c.κ)).comp (residue c.𝒪)) := M.sq.lift_snd _ _ _
  have hξ : ⊤ ≤ ξ ⁻¹ᵁ (M.b ⁻¹ᵁ U) := fun p _ => by
    have h1 : z ((spm ρ) p) ∈ U := hzU (show (spm ρ) p ∈ (⊤ : (Sp _).Opens) from trivial)
    change (ξ ≫ M.b) p ∈ U
    rw [hξb]; exact h1
  refine ⟨ξ, hξ, hξf, ?_, ?_⟩
  · apply M.sq.hom_ext
    · rw [Category.assoc, hξb, ← Category.assoc, ← specMap_comp₂₁]
      change _ = M.uq x
      rw [← hz0]
      congr 2
      exact RingHom.ext fun t => by simp [ρ]
    · rw [Category.assoc, hξf, x.2, ← specMap_comp₂₁]
      congr 1
  · intro h0
    have hξU : ⊤ ≤ (ξ ≫ M.b) ⁻¹ᵁ U := fun p hp => hξ hp
    rw [appLE_tw ξ M.b U _ ⊤ hle hξ hξU] at h0
    have h1 := (sectionValueAt_eq_zero_iff _ U hξU r).2 h0
    rw [sectionValueAt_congr hξb U hξU (by rw [← hξb]; exact hξU),
      sectionValueAt_comp ρ z U hzU _ r] at h1
    apply hj
    have h2 := congrArg TrivSqZeroExt.snd h1
    simpa [ρ] using h2

end NonOrdinarySpecialFibre
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
open IwahoriModel (Rank)
variable [Rank]
namespace UnitaryVanishing
open IwahoriModel (LocalGL₃ KLf VLf AbelianSchemeWithAction Tgt)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence
namespace NonOrdinarySpecialFibre

variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ} {X : FlagLevelScheme c (sJ Jf)}

def OrdEq (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (a : c.ι) (W : M.A.M.Opens) (h : Γ(M.A.M, W)) : Prop :=
  ∀ x' : M.A.SpecialFibrePoints₂, x'.pt ∈ W → ∀ u', c.cx.IsObjectAtPoint c.sκ (M.uq x' ≫ X.π) u' →
    (c.L.IsOrdinaryAtPlace₂ (c.w a) (toAbelianSchemeWithAction u') ↔ x'.pt ∈ M.A.M.basicOpen h)

theorem ordEq (hK : ModuliProblemHypotheses) (hD : DK) (hCh : IsogenyChainsExist) (hMB : ModelBaseChangeExists) (hJ : OkJ Jf) (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (a : c.ι)
    (x : M.A.SpecialFibrePoints₂) : ∃ (W : M.A.M.Opens) (h : Γ(M.A.M, W)), x.pt ∈ W ∧ OrdEq M a W h :=
  ordEqX hK hD M a x

theorem divAt (hK : ModuliProblemHypotheses) (hD : DK) (hCh : IsogenyChainsExist) (hMB : ModelBaseChangeExists) (hCS : CellSmoothness) {A : c.ι → Finset ℕ × Finset ℕ}
    {V : X.C.Opens} (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (a : c.ι) (i : ℕ)
    (hJ : OkJ Jf) (hT : OkT Jf A) (hV : IsCell X A V) (hJa : Jf a = jP (i + 1)) (hi : i + 2 ≤ 2 * Rank.r)
    (x : M.A.SpecialFibrePoints₂) (hxV : x.pt ∈ M.b ⁻¹ᵁ V) (u : NaiveModuliObject c.i c.κ) (hu : c.cx.IsObjectAtPoint c.sκ (M.uq x ≫ X.π) u)
    (hn : ¬ c.L.IsOrdinaryAtPlace₂ (c.w a) (toAbelianSchemeWithAction u)) : ∃ (W : M.A.M.Opens) (h : Γ(M.A.M, W)), x.pt ∈ W ∧ OrdEq M a W h ∧
      ∃ (ξ : Sp (DualNumber c.κ) ⟶ M.A.M) (hξ : ⊤ ≤ ξ ⁻¹ᵁ W),
        ξ ≫ M.A.f = spm ((algebraMap _ _).comp (residue c.𝒪)) ∧
        spm (TrivSqZeroExt.fstHom c.κ _ _).toRingHom ≫ ξ = x.1 ∧ ξ.appLE W ⊤ hξ h ≠ 0 :=
  divAtX hK hD hCh hCS M a i hJ hT hV hJa hi x hxV u hu hn

theorem hasseLoc (hK : ModuliProblemHypotheses) (hD : DK) (hCh : IsogenyChainsExist) (hMB : ModelBaseChangeExists) (hCS : CellSmoothness)
    {A : c.ι → Finset ℕ × Finset ℕ} {V : X.C.Opens} (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (a : c.ι) (i : ℕ)
    (hJ : OkJ Jf) (hT : OkT Jf A) (hV : IsCell X A V) (hJa : Jf a = jP (i + 1)) (hi : i + 2 ≤ 2 * Rank.r)
    (x : M.A.SpecialFibrePoints₂) : ∃ (W : M.A.M.Opens) (h : Γ(M.A.M, W)), x.pt ∈ W ∧
    (∀ x' : M.A.SpecialFibrePoints₂, x'.pt ∈ W → ∀ u', c.cx.IsObjectAtPoint c.sκ (M.uq x' ≫ X.π) u' →
      (c.L.IsOrdinaryAtPlace₂ (c.w a) (toAbelianSchemeWithAction u') ↔ x'.pt ∈ M.A.M.basicOpen h)) ∧
    (x.pt ∈ M.b ⁻¹ᵁ V → x.pt ∉ M.A.M.basicOpen h →
      ∃ (ξ : Sp (DualNumber c.κ) ⟶ M.A.M) (hξ : ⊤ ≤ ξ ⁻¹ᵁ W),
        ξ ≫ M.A.f = spm ((algebraMap _ _).comp (residue c.𝒪)) ∧
        spm (TrivSqZeroExt.fstHom c.κ _ _).toRingHom ≫ ξ = x.1 ∧ ξ.appLE W ⊤ hξ h ≠ 0) := by
  obtain ⟨u, hu⟩ := objEx hCh hJ M x
  by_cases hc : x.pt ∈ M.b ⁻¹ᵁ V ∧ ¬ c.L.IsOrdinaryAtPlace₂ (c.w a) (toAbelianSchemeWithAction u)
  · obtain ⟨W, h, hxW, hE, htan⟩ := divAt hK hD hCh hMB hCS M a i hJ hT hV hJa hi x hc.1 u hu hc.2
    exact ⟨W, h, hxW, hE, fun _ _ => htan⟩
  · obtain ⟨W, h, hxW, hE⟩ := ordEq hK hD hCh hMB hJ M a x
    refine ⟨W, h, hxW, hE, fun hxV hxb => absurd ⟨hxV, fun ho => hxb ((hE x hxW u hu).mp ho)⟩ hc⟩
end NonOrdinarySpecialFibre
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
open IwahoriModel (Rank)
variable [Rank]
namespace UnitaryVanishing
open IwahoriModel (LocalGL₃ KLf VLf AbelianSchemeWithAction Tgt)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence

theorem NonOrdinarySpecialFibre.ordIff (hK : ModuliProblemHypotheses) (hD : DK) (hCh : IsogenyChainsExist) (hMB : ModelBaseChangeExists) (hCS : CellSmoothness) {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}
    {X : FlagLevelScheme c (sJ Jf)} {A : c.ι → Finset ℕ × Finset ℕ} {V : X.C.Opens} (M : ModelBaseChange₃ c.toCy X.toXL₀.f) (a : c.ι) (i : ℕ)
    (hJ : OkJ Jf) (hT : OkT Jf A) (hV : IsCell X A V) (hJa : Jf a = jP (i + 1)) (hi : i + 2 ≤ 2 * Rank.r)
    (x : M.A.SpecialFibrePoints₂) (u : NaiveModuliObject c.i c.κ) (hu : c.cx.IsObjectAtPoint c.sκ (M.uq x ≫ X.π) u) :
    x.pt ∈ closure (NonOrdinarySpecialFibre.nonOrd M a) ↔ ¬ c.L.IsOrdinaryAtPlace₂ (c.w a) (toAbelianSchemeWithAction u) := by
  constructor
  · intro hz ho
    obtain ⟨W, h, hxW, hiff, -⟩ := NonOrdinarySpecialFibre.hasseLoc hK hD hCh hMB hCS M a i hJ hT hV hJa hi x
    have hxb : x.pt ∈ M.A.M.basicOpen h := (hiff x hxW u hu).mp ho
    obtain ⟨p, hpU, ⟨x', rfl, u', hu', hn⟩⟩ :=
      mem_closure_iff.mp hz _ (M.A.M.basicOpen h).isOpen hxb
    exact hn ((hiff x' (M.A.M.basicOpen_le h hpU) u' hu').mpr hpU)
  · intro hn; exact subset_closure ⟨x, rfl, u, hu, hn⟩

theorem zLoc_of (hK : ModuliProblemHypotheses) (hD : DK) (hCh : IsogenyChainsExist) (hMB : ModelBaseChangeExists) (hCS : CellSmoothness) : NonOrdinaryLocusSmoothDivisor := by
  intro c Jf X A V M a i hJ hT hV hJa hi
  obtain ⟨⟨ν, hν⟩, -⟩ := hMB c
  refine ⟨closure (NonOrdinarySpecialFibre.nonOrd M a), isClosed_closure,
    (NonOrdinarySpecialFibre.spFib_disj M (NonOrdinarySpecialFibre.max_ne_bot ν hν)).mono_left (NonOrdinarySpecialFibre.closure_nonOrdinary_subset_specialFibre M a),
    fun x u hu => NonOrdinarySpecialFibre.ordIff hK hD hCh hMB hCS M a i hJ hT hV hJa hi x u hu, ?_⟩
  intro x hxV hxZ
  obtain ⟨W, h, hxW, hiff, htan⟩ := NonOrdinarySpecialFibre.hasseLoc hK hD hCh hMB hCS M a i hJ hT hV hJa hi x
  refine ⟨W, h, hxW, ?_, ?_⟩
  · intro x' hx'W
    obtain ⟨u', hu'⟩ := NonOrdinarySpecialFibre.objEx hCh hJ M x'
    rw [NonOrdinarySpecialFibre.ordIff hK hD hCh hMB hCS M a i hJ hT hV hJa hi x' u' hu', hiff x' hx'W u' hu']
  · obtain ⟨u, hu⟩ := NonOrdinarySpecialFibre.objEx hCh hJ M x
    have hn := (NonOrdinarySpecialFibre.ordIff hK hD hCh hMB hCS M a i hJ hT hV hJa hi x u hu).mp hxZ
    exact htan hxV (fun hb => hn ((hiff x hxW u hu).mpr hb))
end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
namespace UnitaryVanishing
theorem mk_of (hD : DK) (hk : KerPt) (hG : LocalGroupProperties) (hL : LevelModelsExist) (hC : CorrespondenceModelsExist) (hP : LevelModelGeometricPoints) : ModelSchemeHypotheses :=
  have hX := levelChartExists_of rkAll hD
  have hV := levelChartKernelsNested_of rkAll hD hP hk hG
  have ch := chainExists_of rkAll hD hP hk hG hX
  have sm := cellSmooth_of rkAll hD ch
  ⟨hk, hG, hL, hC, hP, ch, dvrPoint_of, modelBaseChangeExists_holds, degreesExist_of rkAll hD hX, cellEx_of rkAll hD ch hX hV, sm,
    zLoc_of rkAll hD ch modelBaseChangeExists_holds sm⟩
end UnitaryVanishing
end
