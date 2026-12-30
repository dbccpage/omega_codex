import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceExtension
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.Defs
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.SmoothProjectiveBaseChange
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Reciprocity.RegularWeight.Schemes.NormalisationTower.IntermediateStatements
section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.TraitModelGenericFibre

theorem dense_gen {O K : Type} [CommRing O] [Field K] [Algebra O K] [hT : EtaleCohomologyTheory.Trait O K] {X G : EtaleCohomologyTheory.SmallScheme₂}
    (f : X ⟶ EtaleCohomologyTheory.Sp O) [Flat f] (g : G ⟶ X) (fG : G ⟶ EtaleCohomologyTheory.Sp K)
    (sq : IsPullback g fG f (EtaleCohomologyTheory.specMapOfRingHom₂ (algebraMap O K))) : Dense (Set.range g) := by
  haveI := hT.dom
  haveI := hT.fr
  haveI : IsOpenImmersion (EtaleCohomologyTheory.specMapOfRingHom₂ (algebraMap O K)) := hT.op
  have hinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  intro x
  let η : PrimeSpectrum O := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : (η : EtaleCohomologyTheory.Sp O) ⤳ f x := (PrimeSpectrum.le_iff_specializes η _).1 bot_le
  obtain ⟨x', hx', hfx'⟩ := Flat.generalizingMap f hη
  have hr : x' ∈ Set.range g := by
    have h1 : x' ∈ Set.range (pullback.fst f (EtaleCohomologyTheory.specMapOfRingHom₂ (algebraMap O K))) := by
      rw [IsOpenImmersion.range_pullbackFst]
      show f x' ∈ ((EtaleCohomologyTheory.specMapOfRingHom₂ (algebraMap O K)).opensRange : Set _)
      rw [Scheme.Hom.coe_opensRange, hfx']
      refine ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K), ?_⟩
      apply PrimeSpectrum.ext
      show Ideal.comap (algebraMap O K) ⊥ = ⊥
      exact Ideal.comap_bot_of_injective _ hinj
    obtain ⟨y, hy⟩ := h1
    refine ⟨sq.isoPullback.inv y, ?_⟩
    rw [← hy, ← sq.isoPullback_inv_fst, Scheme.Hom.comp_apply]
  exact closure_mono (Set.singleton_subset_iff.2 hr) (specializes_iff_mem_closure.1 hx')

theorem quasiCompact_separated_of_isProper {R : Type} [CommRing R] {X : EtaleCohomologyTheory.SmallScheme₂} (f : X ⟶ EtaleCohomologyTheory.Sp R) [IsProper f] : EtaleCohomologyTheory.IsQuasiCompactSeparated X := by
  refine ⟨?_, ?_⟩
  · exact ⟨by simpa using QuasiCompact.isCompact_preimage (f := f) Set.univ isOpen_univ isCompact_univ⟩
  · have : IsSeparated (f ≫ terminal.from _) := inferInstance
    exact ⟨by simpa using this⟩

end IwahoriModel.TraitModelGenericFibre
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
noncomputable section
namespace IwahoriModel.TraitModelGenericFibre
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb] (Z : ITower M) {KI : Subgroup (UnitarySimilitudeGroupType B C)} (v : Over k w)

theorem specMap_toK_eq_toQ (w : Pl k) : UnitarySimilitudeShimura.spectrumMap₂ (algebraMap k Qb) ≫ UnitarySimilitudeShimura.spectrumMap₂ (LocalizedIntegers.toK w) = UnitarySimilitudeShimura.spectrumMap₂ (LocalizedIntegers.toQ w) := by
  simp only [UnitarySimilitudeShimura.spectrumMap₂]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl

theorem isProjective_iwahori_model (hL : IsOpenCompactConjugateInto K KI) : EtaleCohomologyTheory.IsProj (EtaleCohomologyTheory.Van.integralModelStructureMap v (Z.f KI)) :=
  EtaleCohomologyTheory.IsProj.bc (Z.proj KI hL) v.toO (IsPullback.of_hasPullback _ _)

def levelBaseChangeModel (hL : IsOpenCompactConjugateInto K KI) : NearbyCycles.IntegralModel₂ (ClosureValuationRing v.P) Qb :=
  haveI : IsProper (EtaleCohomologyTheory.Van.integralModelStructureMap v (Z.f KI)) := (isProjective_iwahori_model Z v hL).isProper
  haveI : Flat (EtaleCohomologyTheory.Van.integralModelStructureMap v (Z.f KI)) := by
    have := Z.flat KI hL
    unfold EtaleCohomologyTheory.Van.integralModelStructureMap; infer_instance
  { M := UnitarySimilitudeShimura.bc (Z.f KI) v.toO
    f := EtaleCohomologyTheory.Van.integralModelStructureMap v (Z.f KI)
    qs := quasiCompact_separated_of_isProper (EtaleCohomologyTheory.Van.integralModelStructureMap v (Z.f KI))
    G := UnitarySimilitudeShimura.bc (Z.f KI) (LocalizedIntegers.toQ w)
    g := EtaleCohomologyTheory.Van.gη v (Z.f KI)
    fG := EtaleCohomologyTheory.Van.fg (Z.f KI)
    sq := EtaleCohomologyTheory.Van.sqη' v (Z.f KI)
    dense := dense_gen _ _ _ (EtaleCohomologyTheory.Van.sqη' v (Z.f KI)) }

variable {K' : Subgroup (UnitarySimilitudeGroupType B C)} (hL : IsOpenCompactConjugateInto K KI) (hs : T.sm K') (hL' : IsOpenCompactConjugateInto K K')
  (hc : ∀ a ∈ K', (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ KI)

def piB : UnitarySimilitudeShimura.bc (T.f K') (algebraMap k Qb) ⟶ UnitarySimilitudeShimura.bc (Z.f KI) (LocalizedIntegers.toQ w) :=
  pullback.lift (pullback.fst _ _ ≫ Z.j K' hs hL' ≫ Z.τ 1 K' KI hL' hL hc) (pullback.snd _ _) (by
    rw [Category.assoc, Category.assoc, Z.τ_over, (Z.j_isPullback K' hs hL').w, ← Category.assoc, pullback.condition,
      Category.assoc, specMap_toK_eq_toQ])

def toGenericFibre₂ : T.S K' ⟶ UnitarySimilitudeShimura.bc (Z.f KI) (LocalizedIntegers.toK w) :=
  pullback.lift (Z.j K' hs hL' ≫ Z.τ 1 K' KI hL' hL hc) (T.f K') (by
    rw [Category.assoc, Z.τ_over, (Z.j_isPullback K' hs hL').w])

theorem toGenericFibre_eq : toGenericFibre₂ Z hL hs hL' hc = (Z.j_isPullback K' hs hL').isoPullback.hom ≫
    UnitarySimilitudeShimura.bcMap (LocalizedIntegers.toK w) (Z.τ 1 K' KI hL' hL hc) (Z.τ_over 1 K' KI hL' hL hc) := by
  apply pullback.hom_ext
  · rw [toGenericFibre₂, pullback.lift_fst, Category.assoc, EtaleCohomologyTheory.Van.bcMap_fst, ← Category.assoc, IsPullback.isoPullback_hom_fst]
  · rw [toGenericFibre₂, pullback.lift_snd, Category.assoc, EtaleCohomologyTheory.Van.bcMap_snd, IsPullback.isoPullback_hom_snd]

theorem isFinite_toGenericFibre : IsFinite (toGenericFibre₂ Z hL hs hL' hc) := by
  have := (Z.transition_finiteEtale 1 K' KI hL' hL hc).1
  rw [toGenericFibre_eq]; infer_instance

theorem etale_toGenericFibre : Etale (toGenericFibre₂ Z hL hs hL' hc) := by
  have := (Z.transition_finiteEtale 1 K' KI hL' hL hc).2
  rw [toGenericFibre_eq]; infer_instance

def genMap : UnitarySimilitudeShimura.bc (Z.f KI) (LocalizedIntegers.toQ w) ⟶ UnitarySimilitudeShimura.bc (Z.f KI) (LocalizedIntegers.toK w) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ (algebraMap k Qb)) (by
    rw [pullback.condition, Category.assoc, specMap_toK_eq_toQ])

theorem genMap_sq : IsPullback (genMap Z (KI := KI)) (pullback.snd (Z.f KI) (UnitarySimilitudeShimura.spectrumMap₂ (LocalizedIntegers.toQ w)))
    (pullback.snd (Z.f KI) (UnitarySimilitudeShimura.spectrumMap₂ (LocalizedIntegers.toK w))) (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap k Qb)) :=
  EtaleCohomologyTheory.Van.isPullback_baseChange_square (Z.f KI) _ _ _ (specMap_toK_eq_toQ w) _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

theorem isPullback_toGenericFibre : IsPullback (pullback.fst (T.f K') (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap k Qb))) (piB Z hL hs hL' hc)
    (toGenericFibre₂ Z hL hs hL' hc) (genMap Z) := by
  refine IsPullback.of_bot ?_ ?_ (genMap_sq Z)
  · rw [piB, pullback.lift_snd, toGenericFibre₂, pullback.lift_snd]; exact IsPullback.of_hasPullback _ _
  · apply pullback.hom_ext
    · rw [Category.assoc, toGenericFibre₂, pullback.lift_fst, Category.assoc, genMap, pullback.lift_fst, piB, pullback.lift_fst]
    · rw [Category.assoc, toGenericFibre₂, pullback.lift_snd, Category.assoc, genMap, pullback.lift_snd, ← Category.assoc, piB,
        pullback.lift_snd, pullback.condition]

theorem isFinite_toGeometricFibre : IsFinite (piB Z hL hs hL' hc) :=
  MorphismProperty.of_isPullback (P := @IsFinite) (isPullback_toGenericFibre Z hL hs hL' hc) (isFinite_toGenericFibre Z hL hs hL' hc)

theorem etale_toGeometricFibre : Etale (piB Z hL hs hL' hc) :=
  MorphismProperty.of_isPullback (P := @Etale) (isPullback_toGenericFibre Z hL hs hL' hc) (etale_toGenericFibre Z hL hs hL' hc)

theorem smooth_genericFibre (hL : IsOpenCompactConjugateInto K KI) (hK : T.sm K) (hLK : IsOpenCompactConjugateInto K K) (hcI : ∀ a ∈ KI, (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ K) :
    SmoothOfRelativeDimension (N - 1) (pullback.snd (Z.f KI) (UnitarySimilitudeShimura.spectrumMap₂ (LocalizedIntegers.toQ w))) := by
  have hst := smoothOfRelativeDimension_isStableUnderBaseChange.{0} (n := N - 1)
  refine hst.of_isPullback (genMap_sq Z) ?_
  have e1 : pullback.snd (Z.f KI) (UnitarySimilitudeShimura.spectrumMap₂ (LocalizedIntegers.toK w)) =
      UnitarySimilitudeShimura.bcMap (LocalizedIntegers.toK w) (Z.τ 1 KI K hL hLK hcI) (Z.τ_over 1 KI K hL hLK hcI) ≫
        (Z.j_isPullback K hK hLK).isoPullback.inv ≫ T.f K := by
    rw [IsPullback.isoPullback_inv_snd, EtaleCohomologyTheory.Van.bcMap_snd]
  have := (Z.transition_finiteEtale 1 KI K hL hLK hcI).2
  have := (T.sp K hK).1
  have h := (inferInstance : SmoothOfRelativeDimension (0 + (0 + (N - 1)))
    (UnitarySimilitudeShimura.bcMap (LocalizedIntegers.toK w) (Z.τ 1 KI K hL hLK hcI) (Z.τ_over 1 KI K hL hLK hcI) ≫
        (Z.j_isPullback K hK hLK).isoPullback.inv ≫ T.f K))
  rw [e1]; simpa using h

end IwahoriModel.TraitModelGenericFibre
end
end
section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
noncomputable section
namespace IwahoriModel.TraitModelGenericFibre
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
attribute [local instance] EtaleCohomologyTheory.algebra_localization_algClosure
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}
variable [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb] (Z : ITower M) {KI : Subgroup (UnitarySimilitudeGroupType B C)} (v : Over k w)

def baseSection (p : T.Pt) : EtaleCohomologyTheory.Sp (ClosureValuationRing v.P) ⟶ UnitarySimilitudeShimura.bc (Z.f KI) v.toO :=
  pullback.lift (Z.pt KI v p).1 (𝟙 _) (by rw [(Z.pt KI v p).2, Category.id_comp])

def baseIntegralPoint (hL : IsOpenCompactConjugateInto K KI) (p : T.Pt) : (levelBaseChangeModel Z v hL).Pt := ⟨baseSection Z v p, pullback.lift_snd _ _ _⟩

theorem baseIntegralPoint_fst (hL : IsOpenCompactConjugateInto K KI) (p : T.Pt) :
    (baseIntegralPoint Z v hL p).1 ≫ pullback.fst (Z.f KI) (UnitarySimilitudeShimura.spectrumMap₂ v.toO) = (Z.pt KI v p).1 := pullback.lift_fst _ _ _

theorem baseIntegralPoint_surj (hL : IsOpenCompactConjugateInto K KI) : Function.Surjective (baseIntegralPoint Z v hL) := by
  intro y
  let y1 : EtaleCohomologyTheory.Sp (ClosureValuationRing v.P) ⟶ UnitarySimilitudeShimura.bc (Z.f KI) v.toO := y.1
  have hy : y1 ≫ pullback.snd (Z.f KI) (UnitarySimilitudeShimura.spectrumMap₂ v.toO) = 𝟙 _ := y.2
  have hx : (y1 ≫ pullback.fst _ _) ≫ Z.f KI = UnitarySimilitudeShimura.spectrumMap₂ v.toO := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hy, Category.id_comp]
  obtain ⟨p, hp⟩ := Z.pt_surj KI v hL (Subtype.mk (y1 ≫ pullback.fst _ _) hx)
  refine ⟨p, Subtype.ext ?_⟩
  show baseSection Z v p = y1
  apply pullback.hom_ext
  · rw [baseSection, pullback.lift_fst, hp]
  · rw [baseSection, pullback.lift_snd, hy]

theorem baseIntegralPoint_eq (hL : IsOpenCompactConjugateInto K KI) (p p' : T.Pt) : baseIntegralPoint Z v hL p = baseIntegralPoint Z v hL p' ↔ ∃ a ∈ KI, p' = T.act p a := by
  rw [← Z.pt_eq KI v p p' hL]
  constructor
  · intro h
    have h1 : baseSection Z v p = baseSection Z v p' := congrArg Subtype.val h
    have h2 := congrArg (· ≫ pullback.fst (Z.f KI) (UnitarySimilitudeShimura.spectrumMap₂ v.toO)) h1
    simp only [baseSection, pullback.lift_fst] at h2
    exact Subtype.ext h2
  · intro h
    apply Subtype.ext
    show baseSection Z v p = baseSection Z v p'
    unfold baseSection; simp only [h]

variable {K' : Subgroup (UnitarySimilitudeGroupType B C)} (hL : IsOpenCompactConjugateInto K KI) (hs : T.sm K') (hL' : IsOpenCompactConjugateInto K K')
  (hc : ∀ a ∈ K', (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ KI)

theorem gen_eq (p : T.Pt) : (baseIntegralPoint Z v hL p).gen = pullback.lift (T.pt K' p).1 (𝟙 _) (by rw [(T.pt K' p).2]; simp) ≫
    piB Z hL hs hL' hc := by
  let g0 : EtaleCohomologyTheory.Sp Qb ⟶ UnitarySimilitudeShimura.bc (Z.f KI) (LocalizedIntegers.toQ w) := (baseIntegralPoint Z v hL p).gen
  have h1 : g0 ≫ EtaleCohomologyTheory.Van.gη v (Z.f KI) = UnitarySimilitudeShimura.spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ baseSection Z v p := by
    unfold g0 NearbyCycles.IntegralModel₂.Pt.gen; exact IsPullback.lift_fst _ _ _ _
  have h2 : g0 ≫ pullback.snd (Z.f KI) (UnitarySimilitudeShimura.spectrumMap₂ (LocalizedIntegers.toQ w)) = 𝟙 _ := by
    unfold g0 NearbyCycles.IntegralModel₂.Pt.gen; exact IsPullback.lift_snd _ _ _ _
  show g0 = _
  apply pullback.hom_ext
  · calc g0 ≫ pullback.fst _ _ = g0 ≫ EtaleCohomologyTheory.Van.gη v (Z.f KI) ≫ pullback.fst _ (UnitarySimilitudeShimura.spectrumMap₂ v.toO) := by
          rw [EtaleCohomologyTheory.Van.gη_fst]
      _ = UnitarySimilitudeShimura.spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt KI v p).1 := by
          rw [← Category.assoc, h1, Category.assoc, baseSection, pullback.lift_fst]
      _ = _ := by
          rw [Category.assoc, piB, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, ← Category.assoc,
            ← Z.pt_j K' hs hL' v p, Category.assoc, Z.pt_τ, T.act_one]
  · rw [h2, Category.assoc, piB, pullback.lift_snd, pullback.lift_snd]

theorem nonempty_iwahoriBase (hL : IsOpenCompactConjugateInto K KI) (hK : T.sm K) (hI : IsIwahoriSubgroup K KI ψ) : Nonempty (IwahoriBase Z KI v) := by
  have hle : KI ≤ K := fun a ha => ((hI a).1 ha).1
  obtain ⟨K', hK', hs, hn⟩ := T.small_cofinal K KI hK hL.1
  have hL' : IsOpenCompactConjugateInto K K' := ⟨(T.small_isOpen_isCompact K' hs).1, (T.small_isOpen_isCompact K' hs).2, 1, fun a ha => by simpa using (hK' ha).1⟩
  have hLK : IsOpenCompactConjugateInto K K := ⟨(T.small_isOpen_isCompact K hK).1, (T.small_isOpen_isCompact K hK).2, 1, fun a ha => by simpa using ha⟩
  have hc : ∀ a ∈ K', (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ KI := fun a ha => by simpa using (hK' ha).2
  have hcI : ∀ a ∈ KI, (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ K := fun a ha => by simpa using hle ha
  exact ⟨{
    X := levelBaseChangeModel Z v hL
    qp := ⟨_, _, 𝟙 _, isProjective_iwahori_model Z v hL, Category.id_comp _, inferInstance⟩
    proj := isProjective_iwahori_model Z v hL
    sm := smooth_genericFibre Z hL hK hLK hcI
    e := pullback.fst _ _
    e_isPullback := IsPullback.of_hasPullback _ _
    K' := K'
    smK' := hs
    le := fun a ha => (hK' ha).2
    nor := fun a ha b hb => hn a (hle ha) b hb
    π := piB Z hL hs hL' hc
    ovπ := pullback.lift_snd _ _ _
    fin := isFinite_toGeometricFibre Z hL hs hL' hc
    et := etale_toGeometricFibre Z hL hs hL' hc
    ptI := baseIntegralPoint Z v hL
    ptI_gen := gen_eq Z v hL hs hL' hc
    ptI_e := baseIntegralPoint_fst Z v hL
    ptI_surj := baseIntegralPoint_surj Z v hL
    ptI_eq := baseIntegralPoint_eq Z v hL }⟩

end IwahoriModel.TraitModelGenericFibre
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ}

theorem iwahoriBaseExists_holds [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb] (Z : ITower M) (KI : Subgroup (UnitarySimilitudeGroupType B C)) (v : Over k w) :
    IwahoriBaseExists Z KI v := fun ⟨hK, _, hI, hL, _⟩ => IwahoriModel.TraitModelGenericFibre.nonempty_iwahoriBase Z v hL.1 hK hI

end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped Classical
noncomputable section
namespace IwahoriModel.IntegralBaseValuation
open UnitarySimilitudeShimura DefiniteUnitaryGroup CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
theorem localRing_toQ_injective (P : Ideal Zb) [P.IsPrime] : Function.Injective (ClosureValuationRing.toQ P) := by
  unfold ClosureValuationRing.toQ
  rw [IsLocalization.lift_injective_iff]
  intro x y
  have h1 : Function.Injective (algebraMap Zb (ClosureValuationRing P)) :=
    IsLocalization.injective (ClosureValuationRing P) (M := P.primeCompl) (Ideal.primeCompl_le_nonZeroDivisors P)
  have h2 : Function.Injective (algebraMap Zb Qb) := RingOfIntegers.coe_injective
  exact ⟨fun h => by rw [h1 h], fun h => by rw [h2 h]⟩
theorem exists_uniformiser_at_place (k : Fld) [NumberField k] (w : Pl k) :
    ∃ π : k, Valued.v (algebraMap k (Ew k w) π) = WithZero.exp (-1 : ℤ) := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer k
  refine ⟨π, ?_⟩
  have := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (v := w) π
  rw [show (algebraMap k (Ew k w) π) = (π : w.adicCompletion k) from rfl, this, hπ]
section
variable {k : Fld} [NumberField k] {w : Pl k} (N : ℕ) [NeZero N] (v : Over k w) (f : Qb → ℝ)
  (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → f (a * b) = f a + f b)
  (hint : ∀ a, a ≠ 0 → (0 ≤ f a ↔ a ∈ (ClosureValuationRing.toQ v.P).range))
  (hw : ∀ (a : k) (n : ℤ), Valued.v (algebraMap k (Ew k w) a) = WithZero.exp (-n) → f (a : Qb) = n)
include hmul in
theorem f_pow (x : Qb) (hx : x ≠ 0) (n : ℕ) : f (x ^ n) = n * f x := by
  have h1 : f 1 = 0 := by have := hmul 1 1 one_ne_zero one_ne_zero; simp at this; linarith
  induction n with
  | zero => simp [h1]
  | succ n ih => rw [pow_succ, hmul _ _ (pow_ne_zero _ hx) hx, ih]; push_cast; ring
def normalizedValuationOf : NearbyCycles.TraitValuation (ClosureValuationRing v.P) where
  v a := f (ClosureValuationRing.toQ v.P a) / N
  mul a b ha hb := by
    have h := localRing_toQ_injective v.P
    rw [map_mul, hmul _ _ ((map_ne_zero_iff _ h).2 ha) ((map_ne_zero_iff _ h).2 hb), add_div]
  dvd a b ha hb := by
    have h := localRing_toQ_injective v.P
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have ha' := (map_ne_zero_iff _ h).2 ha
    have hb' := (map_ne_zero_iff _ h).2 hb
    rw [div_le_div_iff_of_pos_right hN]
    constructor
    · rintro ⟨c, rfl⟩
      have hc : c ≠ 0 := by rintro rfl; simp at hb
      have hc' := (map_ne_zero_iff _ h).2 hc
      rw [map_mul, hmul _ _ ha' hc']
      linarith [(hint _ hc').2 ⟨c, rfl⟩]
    · intro hle
      have hq : ClosureValuationRing.toQ v.P b / ClosureValuationRing.toQ v.P a ≠ 0 := div_ne_zero hb' ha'
      have hm := hmul _ _ ha' hq
      rw [mul_div_cancel₀ _ ha'] at hm
      obtain ⟨c, hc⟩ := (hint _ hq).1 (by linarith)
      refine ⟨c, h ?_⟩
      rw [map_mul, hc, mul_div_cancel₀ _ ha']
  sur r hr := by
    have h := localRing_toQ_injective v.P
    obtain ⟨π, hπ⟩ := exists_uniformiser_at_place k w
    have hπ1 : f (π : Qb) = 1 := by exact_mod_cast hw π 1 (by simpa using hπ)
    have hπ0 : (π : Qb) ≠ 0 := by
      intro h0
      have : π = 0 := by exact_mod_cast h0
      rw [this, map_zero, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
    have hqpos : 0 < r.den := r.den_pos
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq ((π : Qb) ^ (N * r.num.toNat)) hqpos
    have hx0 : x ≠ 0 := by
      rintro rfl; rw [zero_pow hqpos.ne'] at hx; exact pow_ne_zero _ hπ0 hx.symm
    have hfx : (r.den : ℝ) * f x = N * r.num.toNat := by
      rw [← f_pow f hmul x hx0, hx, f_pow f hmul _ hπ0, hπ1]; push_cast; ring
    have hnum : (r.num.toNat : ℝ) = r.num := by
      have : 0 ≤ r.num := Rat.num_nonneg.2 hr
      exact_mod_cast Int.toNat_of_nonneg this
    have hden : (0 : ℝ) < r.den := by exact_mod_cast hqpos
    have hfx' : f x = N * (r : ℝ) := by
      rw [Rat.cast_def, ← hnum]; field_simp; linarith
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
    have hxn : 0 ≤ f x := by rw [hfx']; exact mul_nonneg (Nat.cast_nonneg N) hr'
    obtain ⟨a, ha⟩ := (hint x hx0).1 hxn
    refine ⟨a, fun h0 => hx0 (by rw [← ha, h0, map_zero]), ?_⟩
    show f (ClosureValuationRing.toQ v.P a) / N = r
    rw [ha, hfx', mul_div_cancel_left₀ _ hN.ne']
end
end IwahoriModel.IntegralBaseValuation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped Classical
noncomputable section
namespace IwahoriModel.IntegralBaseValuation
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura DefiniteUnitaryGroup CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Matrix IwahoriModel.IwahoriLevelModel₂
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ} [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]
  {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w}
theorem level_self_of_standard (hs : IsStandardIwahoriSetup E₀ T K KI ψ) : IsOpenCompactConjugateInto K K :=
  ⟨(T.small_isOpen_isCompact _ hs.1).1, (T.small_isOpen_isCompact _ hs.1).2, 1, fun a ha => by simpa using ha⟩
theorem level_iwahori_of_standard (hs : IsStandardIwahoriSetup E₀ T K KI ψ) : IsOpenCompactConjugateInto K KI := hs.2.2.2.1.1
theorem conj_one_mem_of_mem_iwahori (hs : IsStandardIwahoriSetup E₀ T K KI ψ) : ∀ a ∈ KI, (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ K := fun a ha => by
  simpa using ((hs.2.2.1 a).1 ha).1
def mpG (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (b : IwahoriBase Z KI v) (g : UnitarySimilitudeGroupType B C) (hg : ∀ a ∈ KI, g⁻¹ * a * g ∈ K) : b.X.M ⟶ M.X :=
  b.e ≫ Z.τ g KI K (level_iwahori_of_standard hs) (level_self_of_standard hs) hg ≫ Z.e.hom
def frW (D : TorsionValuationDeterminantData M) (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (b : IwahoriBase Z KI v) (δ : UnitarySimilitudeGroupType B C) (hK : ∀ a ∈ KI, δ⁻¹ * a * δ ∈ K)
    (a a' : D.A) : b.X.M.Opens :=
  mpG hs b 1 (conj_one_mem_of_mem_iwahori hs) ⁻¹ᵁ D.U a ⊓ mpG hs b δ hK ⁻¹ᵁ D.U a'
theorem restrict_restrict_section {X : SmallScheme₃} {U V W : X.Opens} (h1 : W ≤ V) (h2 : V ≤ U) (s : Γ(X, U)) :
    NearbyCycles.rsF h1 (NearbyCycles.rsF h2 s) = NearbyCycles.rsF (h1.trans h2) s := by
  simp only [NearbyCycles.rsF]; rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
theorem comp_pre_top {X Y Z' : SmallScheme₃} (f : X ⟶ Y) (g : Y ⟶ Z') (U : Z'.Opens) (h : ⊤ ≤ f ⁻¹ᵁ (g ⁻¹ᵁ U)) :
    ⊤ ≤ (f ≫ g) ⁻¹ᵁ U := fun x hx => h hx
theorem red_eq_pt (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (Z : ITower M) (v : Over k w) (q : T.Pt) :
    (M.red v q).1 = spectrumMap₂ (IsLocalRing.residue (ClosureValuationRing v.P)) ≫ (Z.pt K v q).1 ≫ Z.e.hom := by
  let x : Pts M.f (LocalizedIntegers.toQ w) := ⟨(T.pt K q).1 ≫ M.j, by
    rw [Category.assoc, M.pb.w, ← Category.assoc, (T.pt K q).2]
    simp only [spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl⟩
  let yq : Pts M.f v.toO := ⟨(Z.pt K v q).1 ≫ Z.e.hom, by rw [Category.assoc, Z.e_over, (Z.pt K v q).2]⟩
  have hr : v.Red x ⟨spectrumMap₂ (IsLocalRing.residue (ClosureValuationRing v.P)) ≫ yq.1, by
      rw [Category.assoc, yq.2]; simp only [Over.toRes, spectrumMap₂, Spec.map_comp, CommRingCat.ofHom_comp]⟩ := by
    refine ⟨yq, ?_, rfl⟩
    show spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ (Z.pt K v q).1 ≫ Z.e.hom = (T.pt K q).1 ≫ M.j
    rw [← Category.assoc, Z.pt_j K hs.1 (level_self_of_standard hs), Category.assoc, Z.j_K]
  have := UnitarySimilitudeShimura.ShimuraTowerCohomology.red_unique v M.sp.2 (M.red_spec v q x rfl) hr
  rw [this]
theorem red_top (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (b : IwahoriBase Z KI v) (g : UnitarySimilitudeGroupType B C) (hg : ∀ a ∈ KI, g⁻¹ * a * g ∈ K)
    (p : T.Pt) (U : M.X.Opens) (h : ⊤ ≤ (b.ptI p).1 ⁻¹ᵁ (mpG hs b g hg ⁻¹ᵁ U)) :
    ⊤ ≤ (M.red v (T.act p g)).1 ⁻¹ᵁ U := by
  have e1 : (b.ptI p).1 ≫ mpG hs b g hg = (Z.pt K v (T.act p g)).1 ≫ Z.e.hom := by
    show (b.ptI p).1 ≫ b.e ≫ Z.τ g KI K (level_iwahori_of_standard hs) (level_self_of_standard hs) hg ≫ Z.e.hom = _
    rw [← Category.assoc, b.ptI_e, ← Category.assoc, Z.pt_τ]
  have h' := comp_pre_top _ _ U h
  rw [e1] at h'
  rw [red_eq_pt hs Z v]
  intro x hx
  exact h' (x := (spectrumMap₂ (IsLocalRing.residue (ClosureValuationRing v.P))).base x) trivial
def mpZ (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (Z : ITower M) (g : UnitarySimilitudeGroupType B C) (hg : ∀ a ∈ KI, g⁻¹ * a * g ∈ K) : Z.Z KI ⟶ M.X :=
  Z.τ g KI K (level_iwahori_of_standard hs) (level_self_of_standard hs) hg ≫ Z.e.hom
def frZ (D : TorsionValuationDeterminantData M) (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (Z : ITower M) (δ : UnitarySimilitudeGroupType B C) (hK : ∀ a ∈ KI, δ⁻¹ * a * δ ∈ K)
    (a a' : D.A) : (Z.Z KI).Opens :=
  mpZ hs Z 1 (conj_one_mem_of_mem_iwahori hs) ⁻¹ᵁ D.U a ⊓ mpZ hs Z δ hK ⁻¹ᵁ D.U a'
theorem frameOpen_eq_preimage (D : TorsionValuationDeterminantData M) (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (b : IwahoriBase Z KI v) (δ : UnitarySimilitudeGroupType B C)
    (hK : ∀ a ∈ KI, δ⁻¹ * a * δ ∈ K) (a a' : D.A) : frW D hs b δ hK a a' = b.e ⁻¹ᵁ frZ D hs Z δ hK a a' := rfl
theorem toValuationRing_injective (v : Over k w) : Function.Injective v.toO := by
  have hf : Function.Injective (algebraMap (𝓞 k) Zb) := FaithfulSMul.algebraMap_injective (𝓞 k) Zb
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective w.asIdeal.primeCompl x
  show IsLocalization.mk' (LocalizedIntegers w) a s = 0
  change v.toO (IsLocalization.mk' (LocalizedIntegers w) a s) = 0 at hx
  rw [Over.toO, Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hx
  obtain ⟨⟨m, hm⟩, hm0⟩ := hx
  have hm' : m ≠ 0 := fun h => hm (h ▸ v.P.zero_mem)
  have ha : algebraMap (𝓞 k) Zb a = 0 := (mul_eq_zero.mp hm0).resolve_left hm'
  rw [show a = 0 from hf (ha.trans (map_zero _).symm), IsLocalization.mk'_zero]
theorem app_constSection_pullback {X Y : SmallScheme₃} {R S : Type} [CommRing R] [CommRing S] (e : X ⟶ Y) (fX : X ⟶ Sp S) (fY : Y ⟶ Sp R)
    (φ : R →+* S) (hw : e ≫ fY = fX ≫ spectrumMap₂ φ) (U : Y.Opens) (t : R) :
    e.app U (fY.appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of R)).inv t)) =
      fX.appLE ⊤ (e ⁻¹ᵁ U) le_top ((Scheme.ΓSpecIso (.of S)).inv (φ t)) := by
  have h1 : (spectrumMap₂ φ).appTop ((Scheme.ΓSpecIso (.of R)).inv t) = (Scheme.ΓSpecIso (.of S)).inv (φ t) := by
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]; rfl
  rw [← h1, Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply]
  erw [Scheme.Hom.appLE_comp_appLE]
  have key : ∀ (g : X ⟶ Sp R) (hg : g = fX ≫ spectrumMap₂ φ) h, g.appLE ⊤ (e ⁻¹ᵁ U) h ((Scheme.ΓSpecIso (.of R)).inv t) =
      fX.appLE ⊤ (e ⁻¹ᵁ U) le_top ((spectrumMap₂ φ).appTop ((Scheme.ΓSpecIso (.of R)).inv t)) := by
    intro g hg h; subst hg
    rw [← Scheme.Hom.appLE_comp_appLE _ _ ⊤ ⊤ _ le_top le_top]
    rfl
  exact key _ hw _
theorem restrict_app_eq_app_restrict {X Y : SmallScheme₃} (e : X ⟶ Y) {U U' : Y.Opens} (h : U' ≤ U) (s : Γ(Y, U)) :
    NearbyCycles.rsF (e.preimage_mono h) (e.app U s) = e.app U' (NearbyCycles.rsF h s) := by
  simp only [NearbyCycles.rsF]
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  simp only [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
theorem appLE_app {O : Type} [CommRing O] {X Y : SmallScheme₃} (y : Sp O ⟶ X) (e : X ⟶ Y) (U : Y.Opens) (s : Γ(Y, U))
    (h : ⊤ ≤ y ⁻¹ᵁ (e ⁻¹ᵁ U)) (y' : Sp O ⟶ Y) (hy : y ≫ e = y') (h' : ⊤ ≤ y' ⁻¹ᵁ U) :
    y.appLE (e ⁻¹ᵁ U) ⊤ h (e.app U s) = y'.appLE U ⊤ h' s := by
  subst hy
  rw [Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
end IwahoriModel.IntegralBaseValuation
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Opposite
open IwahoriModel (Rank)
noncomputable section
namespace IwahoriModel.PointLiftGluing
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
variable [Rank]

section ev
variable {Y : SmallScheme₃} (x : Sp Qb ⟶ Y) {U : Y.Opens} (h : ⊤ ≤ x ⁻¹ᵁ U)

def evRing : Γ(Y, U) →+* Qb := (x.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of Qb)).hom).hom

theorem evalAtPoint_eq_evRing (s : Γ(Y, U)) : evQ x h s = evRing x h s := rfl

theorem evalAtPoint_presheaf_map {V : Y.Opens} (hVU : V ≤ U) (h' : ⊤ ≤ x ⁻¹ᵁ V) (s : Γ(Y, U)) :
    evQ x h' (Y.presheaf.map (homOfLE hVU).op s) = evQ x h s := by
  have e := Scheme.Hom.map_appLE x h' (homOfLE hVU).op
  show (Scheme.ΓSpecIso (.of Qb)).hom (x.appLE V ⊤ h' (Y.presheaf.map (homOfLE hVU).op s)) =
    (Scheme.ΓSpecIso (.of Qb)).hom (x.appLE U ⊤ h s)
  rw [← e]; rfl
end ev

variable {k : Fld} [NumberField k] {w : Pl k} {Z Y : SmallScheme₃} {f : Z ⟶ Sp (LocalizedIntegers w)} {g : Y ⟶ Sp k} {j : Y ⟶ Z}

abbrev constantSection (f : Z ⟶ Sp (LocalizedIntegers w)) (U : Z.Opens) (a : LocalizedIntegers w) : Γ(Z, U) :=
  f.appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv a)

theorem loc_k (w : Pl k) (ϖ : LocalizedIntegers w) (hϖ : Irreducible ϖ) : letI := UnitaryShimuraModels.GenericFibreUniqueness.localRingAlgebra w; IsLocalization.Away ϖ k := by
  letI := UnitaryShimuraModels.GenericFibreUniqueness.localRingAlgebra w
  haveI := UnitaryShimuraModels.GenericFibreUniqueness.localRing_frac w
  haveI := UnitaryShimuraModels.GenericFibreUniqueness.localRing_dvr w
  have hne : ∀ a : LocalizedIntegers w, a ≠ 0 → algebraMap (LocalizedIntegers w) k a ≠ 0 := fun a ha =>
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    exact IsUnit.mk0 _ (hne _ (pow_ne_zero _ hϖ.ne_zero))
  · intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := LocalizedIntegers w) z
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hb) hϖ
    refine ⟨⟨a * ↑u⁻¹, ⟨_, n, rfl⟩⟩, ?_⟩
    have hu : algebraMap (LocalizedIntegers w) k u ≠ 0 := hne _ u.ne_zero
    have hp : algebraMap (LocalizedIntegers w) k (ϖ ^ n) ≠ 0 := hne _ (pow_ne_zero _ hϖ.ne_zero)
    have hu' : algebraMap (LocalizedIntegers w) k ↑u⁻¹ * algebraMap (LocalizedIntegers w) k u = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    simp only [map_mul]
    field_simp
    linear_combination (-algebraMap (LocalizedIntegers w) k a) * hu'
  · intro x y hxy; exact ⟨1, by simp [IsFractionRing.injective (LocalizedIntegers w) k hxy]⟩

theorem loc_aff (hpb : IsPullback j g f (spectrumMap₂ (LocalizedIntegers.toK w))) (U : Z.Opens) (hU : IsAffineOpen U) (ϖ : LocalizedIntegers w)
    (hϖ : Irreducible ϖ) : letI := (j.app U).hom.toAlgebra; IsLocalization.Away (constantSection f U ϖ) Γ(Y, j ⁻¹ᵁ U) := by
  letI := UnitaryShimuraModels.GenericFibreUniqueness.localRingAlgebra w
  haveI := loc_k w ϖ hϖ
  haveI hoi : IsOpenImmersion (spectrumMap₂ (LocalizedIntegers.toK w)) := IsOpenImmersion.of_isLocalization (S := k) ϖ
  haveI : IsOpenImmersion j := by
    rw [← hpb.isoPullback_hom_fst]; infer_instance
  have hrange : j.opensRange = f ⁻¹ᵁ (spectrumMap₂ (LocalizedIntegers.toK w)).opensRange := by
    have e0 : j = hpb.isoPullback.hom ≫ pullback.fst f (spectrumMap₂ (LocalizedIntegers.toK w)) := hpb.isoPullback_hom_fst.symm
    have e1 := Scheme.Hom.opensRange_comp_of_isIso hpb.isoPullback.hom (pullback.fst f (spectrumMap₂ (LocalizedIntegers.toK w)))
    rw [Scheme.Hom.opensRange_pullbackFst] at e1
    rw [← e1]; ext1; simp only [Scheme.Hom.coe_opensRange]; rw [← e0]
  have hspm : (spectrumMap₂ (LocalizedIntegers.toK w)).opensRange =
      (Sp (LocalizedIntegers w)).basicOpen ((Scheme.ΓSpecIso (.of (LocalizedIntegers w))).inv ϖ) := by
    rw [basicOpen_eq_of_affine]; ext1; exact PrimeSpectrum.localization_away_comap_range k ϖ
  have hO : j ''ᵁ (j ⁻¹ᵁ U) = Z.basicOpen (constantSection f U ϖ) := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hrange, hspm,
      show Z.basicOpen (constantSection f U ϖ) = U ⊓ f ⁻¹ᵁ _ from Scheme.basicOpen_appLE f U ⊤ le_top _, inf_comm]
  have h' : j ''ᵁ (j ⁻¹ᵁ U) ≤ U := hO ▸ Z.basicOpen_le _
  have hl1 : ∀ (O : Z.Opens) (_ : O = Z.basicOpen (constantSection f U ϖ)) (h : O ≤ U),
      letI := (Z.presheaf.map (homOfLE h).op).hom.toAlgebra; IsLocalization.Away (constantSection f U ϖ) Γ(Z, O) := by
    rintro O rfl h; exact hU.isLocalization_basicOpen _
  let e := (j.appIso (j ⁻¹ᵁ U)).commRingCatIsoToRingEquiv
  have heq : (j.app U).hom = e.toRingHom.comp (Z.presheaf.map (homOfLE h').op).hom := by
    have := (Iso.comp_inv_eq _).1 (Scheme.Hom.app_appIso_inv j U)
    rw [this]; rfl
  letI := (Z.presheaf.map (homOfLE h').op).hom.toAlgebra
  have hl2 := (IsLocalization.isLocalization_iff_of_ringEquiv (Submonoid.powers (constantSection f U ϖ)) e).1 (hl1 _ hO h')
  convert hl2 using 2

theorem ev_spec {X : SmallScheme₃} {U : X.Opens} (hU : IsAffineOpen U) {R : Type} [CommRing R] (ρ : Γ(X, U) →+* R)
    (e : ⊤ ≤ (Spec.map (CommRingCat.ofHom ρ) ≫ hU.fromSpec) ⁻¹ᵁ U) (a : Γ(X, U)) :
    (Scheme.ΓSpecIso (.of R)).hom ((Spec.map (CommRingCat.ofHom ρ) ≫ hU.fromSpec).appLE U ⊤ e a) = ρ a := by
  have e1 : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U := hU.fromSpec_preimage_self.ge
  have e2 : (⊤ : (Sp R).Opens) ≤ Spec.map (CommRingCat.ofHom ρ) ⁻¹ᵁ ⊤ := by simp
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom ρ)) hU.fromSpec U ⊤ ⊤ e1 e2]
  have h1 : hU.fromSpec.appLE U ⊤ e1 = (Scheme.ΓSpecIso Γ(X, U)).inv := by
    simp only [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc]
    have hid : ∀ (i : op (⊤ : (Spec Γ(X, U)).Opens) ⟶ op ⊤), (Spec Γ(X, U)).presheaf.map i = 𝟙 _ :=
      fun i => by rw [Subsingleton.elim i (𝟙 _), CategoryTheory.Functor.map_id]
    rw [← Functor.map_comp]
    erw [hid, Category.comp_id]
  have h2 : (Spec.map (CommRingCat.ofHom ρ)).appLE ⊤ ⊤ e2 = (Spec.map (CommRingCat.ofHom ρ)).appTop := by
    exact Scheme.Hom.appLE_eq_app _
  rw [h1, h2, ← CommRingCat.comp_apply, Category.assoc, Scheme.ΓSpecIso_naturality]
  change ρ ((Scheme.ΓSpecIso Γ(X, U)).hom ((Scheme.ΓSpecIso Γ(X, U)).inv a)) = ρ a
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id]; rfl

theorem isoSpec_inv_spec_eq (R : Type) [CommRing R] : (Sp R).isoSpec.inv = Spec.map (Scheme.ΓSpecIso (.of R)).inv :=
  Iso.inv_ext (by rw [Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id])

theorem pt_aff (hpb : IsPullback j g f (spectrumMap₂ (LocalizedIntegers.toK w))) (U : Z.Opens) (hU : IsAffineOpen U) (v : Over k w)
    (ψ : Γ(Z, U) →+* ClosureValuationRing v.P) (hψ : ∀ a, ψ (constantSection f U a) = v.toO a) :
    ∃ (y : Pts f v.toO) (x : Sp Qb ⟶ Y) (h : ⊤ ≤ x ⁻¹ᵁ (j ⁻¹ᵁ U)), ⊤ ≤ y.1 ⁻¹ᵁ U ∧
      x ≫ j = spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y.1 ∧ ∀ a : Γ(Z, U), evQ x h (j.app U a) = ClosureValuationRing.toQ v.P (ψ a) := by
  let y0 : Sp (ClosureValuationRing v.P) ⟶ Z := Spec.map (CommRingCat.ofHom ψ) ≫ hU.fromSpec
  have hy0 : y0 ≫ f = spectrumMap₂ v.toO := by
    have e1 := IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top (Sp (LocalizedIntegers w))) hU (le_top : U ≤ f ⁻¹ᵁ ⊤)
    simp only [y0, Category.assoc]
    rw [← e1, ← Spec.map_comp_assoc, IsAffineOpen.fromSpec_top, isoSpec_inv_spec_eq, ← Spec.map_comp]
    congr 1; ext a; exact hψ a
  have hcomm : (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y0) ≫ f = spectrumMap₂ (algebraMap k Qb) ≫ spectrumMap₂ (LocalizedIntegers.toK w) := by
    rw [Category.assoc, hy0, spectrumMap₂, spectrumMap₂, spectrumMap₂, spectrumMap₂, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, UnitaryShimuraModels.GenericFibreUniqueness.toQ_comp_toO₂]; rfl
  let x := hpb.lift (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y0) (spectrumMap₂ (algebraMap k Qb)) hcomm
  have hxj : x ≫ j = spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y0 := hpb.lift_fst _ _ _
  have hyU : ⊤ ≤ y0 ⁻¹ᵁ U := by
    change ⊤ ≤ (Spec.map (CommRingCat.ofHom ψ)) ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ U)
    rw [hU.fromSpec_preimage_self]; simp
  have h : ⊤ ≤ x ⁻¹ᵁ (j ⁻¹ᵁ U) := by
    intro p _
    change (x ≫ j).base p ∈ U
    rw [hxj]; exact hyU (Set.mem_univ ((spectrumMap₂ (ClosureValuationRing.toQ v.P)).base p))
  refine ⟨⟨y0, hy0⟩, x, h, hyU, hxj, fun a => ?_⟩
  have e2 := Scheme.Hom.comp_appLE x j U ⊤ h
  change (Scheme.ΓSpecIso (.of Qb)).hom (x.appLE _ ⊤ h (j.app U a)) = _
  have e3 : x.appLE (j ⁻¹ᵁ U) ⊤ h (j.app U a) = (x ≫ j).appLE U ⊤ h a := by rw [e2]; rfl
  rw [e3]
  have key : ∀ (m : Sp Qb ⟶ Z) (_ : m = Spec.map (CommRingCat.ofHom ((ClosureValuationRing.toQ v.P).comp ψ)) ≫ hU.fromSpec)
      (e : ⊤ ≤ m ⁻¹ᵁ U), (Scheme.ΓSpecIso (.of Qb)).hom (m.appLE U ⊤ e a) = ClosureValuationRing.toQ v.P (ψ a) := by
    rintro m rfl e; exact ev_spec hU _ e a
  apply key
  rw [hxj]; simp only [y0, spectrumMap₂]; rw [← Spec.map_comp_assoc]; rfl

theorem cover {X : SmallScheme₃} (W : X.Opens) : W ≤ ⨆ i : {V : X.affineOpens // (V : X.Opens) ≤ W}, (i.1 : X.Opens) := by
  intro x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx W.2
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨⟨V, hV⟩, hVW⟩, hxV⟩

theorem inj_all (hinj : ∀ V : Z.Opens, IsAffineOpen V → Function.Injective (j.app V)) (W : Z.Opens) :
    Function.Injective (j.app W) := by
  intro t t' htt
  apply Z.sheaf.eq_of_locally_eq' (fun i : {V : Z.affineOpens // (V : Z.Opens) ≤ W} => (i.1 : Z.Opens)) W
    (fun i => homOfLE i.2) (cover W) t t'
  intro i
  apply hinj _ i.1.2
  change j.app _ (Z.presheaf.map _ t) = j.app _ (Z.presheaf.map _ t')
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.naturality, CommRingCat.comp_apply,
    CommRingCat.comp_apply, htt]

theorem glue (hinj : ∀ V : Z.Opens, IsAffineOpen V → Function.Injective (j.app V)) (U : Z.Opens)
    (s : Γ(Y, j ⁻¹ᵁ U)) (H : ∀ (V : Z.Opens) (hVU : V ≤ U), IsAffineOpen V →
      ∃ s₀ : Γ(Z, V), j.app V s₀ = Y.presheaf.map (homOfLE (j.preimage_mono hVU)).op s) :
    ∃ s₀ : Γ(Z, U), j.app U s₀ = s := by
  have key : ∀ (V V' : Z.Opens) (i : V' ⟶ V) (t : Γ(Z, V)),
      j.app V' (Z.presheaf.map i.op t) = Y.presheaf.map (homOfLE (j.preimage_mono i.le)).op (j.app V t) := by
    intro V V' i t
    rw [← CommRingCat.comp_apply, Scheme.Hom.naturality]; rfl
  choose sf hsf using fun i : {V : Z.affineOpens // (V : Z.Opens) ≤ U} => H i.1 i.2 i.1.2
  have hc : TopCat.Presheaf.IsCompatible Z.sheaf.1
      (fun i : {V : Z.affineOpens // (V : Z.Opens) ≤ U} => (i.1 : Z.Opens)) sf := by
    intro a b
    apply inj_all hinj
    change j.app _ (Z.presheaf.map (TopologicalSpace.Opens.infLELeft _ _).op (sf a)) =
      j.app _ (Z.presheaf.map (TopologicalSpace.Opens.infLERight _ _).op (sf b))
    rw [key, key, hsf, hsf, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp]
    rfl
  obtain ⟨s₀, hs₀, -⟩ := Z.sheaf.existsUnique_gluing' (fun i : {V : Z.affineOpens // (V : Z.Opens) ≤ U} =>
    (i.1 : Z.Opens)) U (fun i => homOfLE i.2) (cover U) sf hc
  refine ⟨s₀, Y.sheaf.eq_of_locally_eq' (fun i : {V : Z.affineOpens // (V : Z.Opens) ≤ U} => j ⁻¹ᵁ (i.1 : Z.Opens))
    (j ⁻¹ᵁ U) (fun i => homOfLE (j.preimage_mono i.2)) ?_ _ _ ?_⟩
  · intro y hy
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (cover U hy)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩
  · intro i
    have e := key U _ (homOfLE i.2) s₀
    have e2 : Z.presheaf.map (homOfLE i.2).op s₀ = sf i := hs₀ i
    change Y.presheaf.map _ (j.app U s₀) = Y.presheaf.map _ s
    rw [← e]
    change j.app _ (Z.presheaf.map (homOfLE i.2).op s₀) = _
    rw [e2, hsf]

end IwahoriModel.PointLiftGluing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped Classical
noncomputable section
namespace IwahoriModel.IntegralBaseValuation
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura DefiniteUnitaryGroup CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Matrix IwahoriModel.IwahoriLevelModel₂
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w} {M : Model T E₀ K ψ} [∀ v : Over k w, EtaleCohomologyTheory.Trait (ClosureValuationRing v.P) Qb]
  {Z : ITower M} {KI : Subgroup (UnitarySimilitudeGroupType B C)} {v : Over k w}
theorem evalAtPoint_app {Y Y' : SmallScheme₃} (x : Sp Qb ⟶ Y) (f : Y ⟶ Y') (U : Y'.Opens) (s : Γ(Y', U)) (h : ⊤ ≤ x ⁻¹ᵁ (f ⁻¹ᵁ U))
    (x' : Sp Qb ⟶ Y') (hx : x ≫ f = x') (h' : ⊤ ≤ x' ⁻¹ᵁ U) : evQ x h (f.app U s) = evQ x' h' s := by
  simp only [evQ]; congr 1; exact appLE_app x f U s h x' hx h'
theorem secEq {k : Fld} [NumberField k] {w : Pl k} (v : Over k w) {Z : SmallScheme₃} (f : Z ⟶ Sp (LocalizedIntegers w)) (hp : IsProj f)
    [IsReduced Z] (hn : IsIntegrallyClosedInGenericFibre f) (U : Z.Opens) (s s' : Γ(Z, U))
    (h : ∀ (y : Pts f v.toO) (hy : ⊤ ≤ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y.1) ⁻¹ᵁ U), evQ _ hy s = evQ _ hy s') : s = s' := by
  let Y : SmallScheme₃ := pullback f (spectrumMap₂ (LocalizedIntegers.toK w))
  let g : Y ⟶ Sp k := pullback.snd f (spectrumMap₂ (LocalizedIntegers.toK w))
  let j : Y ⟶ Z := pullback.fst f (spectrumMap₂ (LocalizedIntegers.toK w))
  have hpb : IsPullback j g f (spectrumMap₂ (LocalizedIntegers.toK w)) := IsPullback.of_hasPullback _ _
  haveI := UnitaryShimuraModels.GenericFibreUniqueness.localRing_dvr w
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (LocalizedIntegers w)
  have hinj : ∀ V : Z.Opens, IsAffineOpen V → Function.Injective (j.app V) := by
    intro V hV
    letI := (j.app V).hom.toAlgebra
    haveI := PointLiftGluing.loc_aff hpb V hV ϖ hϖ
    haveI := hn V hV ϖ hϖ.ne_zero Γ(Y, j ⁻¹ᵁ V)
    exact IsIntegralClosure.algebraMap_injective Γ(Z, V) Γ(Z, V) Γ(Y, j ⁻¹ᵁ V)
  apply PointLiftGluing.inj_all hinj U
  haveI : IsOpenImmersion (spectrumMap₂ (LocalizedIntegers.toK w)) := by
    letI := UnitaryShimuraModels.GenericFibreUniqueness.localRingAlgebra w
    haveI := PointLiftGluing.loc_k w ϖ hϖ
    exact IsOpenImmersion.of_isLocalization (S := k) ϖ
  haveI : IsOpenImmersion j := (inferInstance : IsOpenImmersion (pullback.fst f (spectrumMap₂ (LocalizedIntegers.toK w))))
  haveI : IsReduced Y := isReduced_of_isOpenImmersion j
  haveI : IsProper f := UnitaryShimuraModels.GenericFibreUniqueness.isProper_of_isProj hp
  haveI : LocallyOfFiniteType g := (inferInstance : LocallyOfFiniteType (pullback.snd f (spectrumMap₂ (LocalizedIntegers.toK w))))
  haveI := LocallyOfFiniteType.jacobsonSpace g
  rw [← sub_eq_zero, ← map_sub]
  set t := j.app U (s - s') with ht
  rw [← basicOpen_eq_bot_iff]
  by_contra hne
  have hnon : (SetLike.coe (Y.basicOpen t)).Nonempty := by
    by_contra h'; exact hne ((TopologicalSpace.Opens.not_nonempty_iff_eq_bot _).1 h')
  obtain ⟨y, hyB, hyc⟩ := (dense_iff_closure_eq.2 closure_closedPoints).inter_open_nonempty _
    (Y.basicOpen t).2 hnon
  have hyU : y ∈ j ⁻¹ᵁ U := Scheme.basicOpen_le _ t hyB
  have hyc' : IsClosed {y} := hyc
  have hfin : IsFinite (Y.fromSpecResidueField y ≫ g) := by
    rw [isClosed_singleton_iff_isClosedImmersion] at hyc'
    rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
    infer_instance
  let φ0 := Spec.preimage (Y.fromSpecResidueField y ≫ g)
  have hint : φ0.hom.IsIntegral := by
    rw [← IsIntegralHom.SpecMap_iff, Spec.map_preimage]
    infer_instance
  letI : Algebra k (Y.residueField y) := φ0.hom.toAlgebra
  haveI : Algebra.IsIntegral k (Y.residueField y) := ⟨hint⟩
  let ι : Y.residueField y →ₐ[k] Qb := IsAlgClosed.lift
  let x : Sp Qb ⟶ Y :=
    Spec.map (CommRingCat.ofHom ι.toRingHom) ≫ Y.fromSpecResidueField y
  have hxg : x ≫ g = spectrumMap₂ (algebraMap k Qb) := by
    simp only [x, Category.assoc]
    rw [← Spec.map_preimage (Y.fromSpecResidueField y ≫ g), ← Spec.map_comp]
    congr 1
    ext a
    exact ι.commutes a
  have hx : ∀ z, x z = y := fun z => by
    show Y.fromSpecResidueField y (Spec.map (CommRingCat.ofHom ι.toRingHom) z) = y
    exact Y.fromSpecResidueField_apply y _
  have hxU : ⊤ ≤ x ⁻¹ᵁ (j ⁻¹ᵁ U) := fun z _ => by
    show x z ∈ j ⁻¹ᵁ U
    rw [hx]; exact hyU
  obtain ⟨y', hy', -⟩ := (UnitaryCusps.NormalisationTower.ptV k w v Z _ f g j hp hpb).1 ⟨x, hxg⟩
  have hU' : ⊤ ≤ (spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y'.1) ⁻¹ᵁ U := by
    rw [hy']; exact fun z hz => hxU hz
  have ev : ∀ a : Γ(Z, U), evQ _ hU' a = evQ x hxU (j.app U a) := fun a =>
    (evalAtPoint_app x j U a hxU _ hy'.symm hU').symm
  have e := h y' hU'
  rw [ev, ev] at e
  have e0 : x.appLE (j ⁻¹ᵁ U) ⊤ hxU t = 0 := by
    have e1 : evQ x hxU t = 0 := by
      simp only [ht, map_sub, evQ] at e ⊢
      rw [e, sub_self]
    have := congrArg (Scheme.ΓSpecIso (.of Qb)).inv.hom e1
    simpa [evQ] using this
  have hb := Scheme.basicOpen_appLE x ⊤ (j ⁻¹ᵁ U) hxU t
  rw [e0, Scheme.basicOpen_zero] at hb
  obtain ⟨z0, hz0⟩ : ∃ z0 : Sp Qb, z0 ∈ (⊤ : (Sp Qb).Opens) ⊓ x ⁻¹ᵁ (Y.basicOpen t) :=
    have ⟨z0⟩ : Nonempty (Sp Qb) := ⟨IsLocalRing.closedPoint (CommRingCat.of Qb)⟩
    ⟨z0, trivial, by show x z0 ∈ Y.basicOpen t; rw [hx]; exact hyB⟩
  rw [← hb] at hz0
  exact hz0
theorem translate_factors_through_iwahoriLevel (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (b : IwahoriBase Z KI v) (hL' : IsOpenCompactConjugateInto K b.K') (h3 : ∀ a ∈ b.K', (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ KI)
    (g : UnitarySimilitudeGroupType B C) (hg : ∀ a ∈ KI, g⁻¹ * a * g ∈ K) :
    Z.τ 1 b.K' KI hL' (level_iwahori_of_standard hs) h3 ≫ mpZ hs Z g hg =
      Z.τ g b.K' K hL' (level_self_of_standard hs) (fun a ha => hg a (b.le ha)) ≫ Z.e.hom := by
  have tq : ∀ (g1 g2 : UnitarySimilitudeGroupType B C) h h', g1 = g2 → Z.τ g1 b.K' K hL' (level_self_of_standard hs) h = Z.τ g2 b.K' K hL' (level_self_of_standard hs) h' := by
    rintro g1 g2 h h' rfl; rfl
  simp only [mpZ]
  rw [← Category.assoc, Z.τ_comp 1 g b.K' KI K hL' (level_iwahori_of_standard hs) (level_self_of_standard hs) h3 hg (by simpa using fun a ha => hg a (b.le ha)),
    tq _ g _ (fun a ha => hg a (b.le ha)) (one_mul g)]
theorem θ_int (D : TorsionValuationDeterminantData M) (hs : IsStandardIwahoriSetup E₀ T K KI ψ) (δ : UnitarySimilitudeGroupType B C) (hδ : IsIntegralLocalMatrix₂ (cw ψ δ⁻¹)) (a a' : D.A)
    (v' : Over k w) (q : T.Pt) (ha : ⊤ ≤ ((Z.pt K v' q).1 ≫ Z.e.hom) ⁻¹ᵁ D.U a)
    (ha' : ⊤ ≤ ((Z.pt K v' (T.act q δ)).1 ≫ Z.e.hom) ⁻¹ᵁ D.U a') : D.θ q δ a a' ∈ (ClosureValuationRing.toQ v'.P).range := by
  have gen : ∀ q' (U0 : M.X.Opens), ⊤ ≤ ((Z.pt K v' q').1 ≫ Z.e.hom) ⁻¹ᵁ U0 → ⊤ ≤ ((T.pt K q').1 ≫ M.j) ⁻¹ᵁ U0 := by
    intro q' U0 h
    rw [← Z.j_K hs.1 (level_self_of_standard hs), ← Category.assoc, ← Z.pt_j K hs.1 (level_self_of_standard hs) v' q', Category.assoc]
    exact fun z _ => h trivial
  have red : ∀ q' (U0 : M.X.Opens), ⊤ ≤ ((Z.pt K v' q').1 ≫ Z.e.hom) ⁻¹ᵁ U0 → ⊤ ≤ (M.red v' q').1 ⁻¹ᵁ U0 := by
    intro q' U0 h
    rw [red_eq_pt hs Z v' q']
    exact fun z _ => h trivial
  have hne := D.θ_ne q δ a a' (gen _ _ ha) (gen _ _ ha')
  refine (D.ν_int v' _ hne).1 ?_
  rw [D.θ_val v' q δ a a' hδ (red _ _ ha) (red _ _ ha')]
  exact mul_nonneg (Nat.cast_nonneg _) (finsum_nonneg fun x => finsum_nonneg fun _ => D.val_nn v' q x)
end IwahoriModel.IntegralBaseValuation
end
end
