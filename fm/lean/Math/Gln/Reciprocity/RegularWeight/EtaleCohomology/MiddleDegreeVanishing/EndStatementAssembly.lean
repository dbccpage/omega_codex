import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.ModificationProperties
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.TraitValuationRing
import Gln.Reciprocity.RegularWeight.EtaleCohomology.IwahoriCells.OperatorChains
import Gln.Reciprocity.RegularWeight.EtaleCohomology.IwahoriCells.OperatorLocalisation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.IwahoriCells.CornerCell
import Gln.Reciprocity.RegularWeight.EtaleCohomology.IwahoriCells.ReducedCountTransport
import Gln.Reciprocity.RegularWeight.EtaleCohomology.IwahoriCells.IwahoriModelModification
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.KernelRelation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.GaussValuation
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.RestrictionOfScalars
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.AmplitudeInduction
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.CartesianLocalisations
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.LocalRestriction
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.TowerInjectivity
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.ConstantSheaf
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Specialisation.NoetherianDirectedImages
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Specialisation.ExtremeCell
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.MultiplicativeGroup
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.QuasiFiniteGenericSplitting
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Defs
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Specialisation.ChangeOfCoefficients
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Specialisation.SpecialFibreCorrespondence
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.DirectSystems
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.SchemeTheoreticImages
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.BlowUpClosure
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Modifications.GluingLocalBlowUps
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.NullstellensatzPoint
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.GeometricPointStalks
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.OperatorCalculus
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [CommRing Λ] {l : ℕ}
theorem stA1 (h : NearbyCycleOperatorFacts Λ l) : StA1 Λ l := by
  have a : ModificationRepresentsPieces Λ l := by apply modificationRepresentsPieces_holds; exact h
  have b : FamilyActsOnPieces Λ l := by apply familyActsOnPieces_of_representsPieces <;> first | exact h | exact a | exact vluEx l
  apply stA1_of <;> assumption
theorem uniformAbstractVanishing_of_swapAnnihilationFromCorner {k : ℕ} [Coef Λ l k] (h : NearbyCycleOperatorFacts Λ l) (b1 : SwapAnnihilationFromCorner Λ l) : UniformAbstractVanishing Λ l := by
  have h1 : StA1 Λ l := stA1 Λ h
  have h2 : AnnihilationTransfer Λ l := by apply annihilation_transfer <;> assumption
  have h3 : CollarNilpotence Λ l := by apply stA3 <;> assumption
  have h4 : LimitCellToThickCell Λ l := by apply stA4 <;> assumption
  have h5 : AnnihilationFiltration Λ l := by apply stA5 <;> assumption
  have h6 : CornerAnnihilation Λ l := by apply stA6 <;> assumption
  have h7 : SwapAlgebra Λ := by apply stA7
  have b2 : SwapAnnihilationFirstStep Λ l := by apply stB2 <;> assumption
  have b3 : SwapAnnihilationSecondStep Λ l := by apply stB3 <;> assumption
  have b4 : SwapAnnihilationReturn Λ l := by apply stB4 <;> assumption
  have h9 : UniformVanishingAssembly Λ l := by apply stA9 <;> assumption
  exact h9 h4 h5 h6 (swapAnnihilation_of_steps Λ l b1 b2 b3 b4)
theorem uniformAbstractVanishing_of_nearbyCycleOperatorFacts {k : ℕ} [Coef Λ l k] (h : NearbyCycleOperatorFacts Λ l) : UniformAbstractVanishing Λ l := by
  have h1 : StA1 Λ l := stA1 Λ h
  have h2 : AnnihilationTransfer Λ l := by apply annihilation_transfer <;> assumption
  have h7 : SwapAlgebra Λ := by apply stA7
  have ra := pullbackBijectiveOnPieces_of_operatorFacts Λ l h h1
  have rb := swapRelation_of_operatorFacts Λ l h h1
  refine uniformAbstractVanishing_of_swapAnnihilationFromCorner Λ h ?_
  apply swapAnnihilationFromCorner_of_swapRelation <;> assumption
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
theorem pzV_of_tw (Λ : Type) [CommRing Λ] (l k : ℕ) [hΛ : Coef Λ l k] [Fact l.Prime] (hP : PieceCalculus Λ) (hA : ModelProperties Λ l)
    (hM : ModEx Λ l) (hB : ConstructibleLimitFiniteLevel (ZMod l) l) : PzV Λ l :=
  have := coef_zmod l
  pzV_of_rest Λ l k hP hA hM hB (arrowToNearbyCyclesLocalVanishing_of_chartFamily (ZMod l) l (locKm (ZMod l) l) (homConstructibleDirectSystem_of_stalkwiseColimit (ZMod l) (stkGl (ZMod l))) (vluEx l)) (coefficientChangeAlongSurjection_holds Λ)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
theorem nearbyCycles_cons_dual_mod (Λ : Type) [Field Λ] (l : ℕ) [Coef Λ l 1] : NearbyCyclesConstructible Λ l ∧ NearbyCyclesCommuteDuality Λ l ∧ NearbyCyclesSelfDualOnModel Λ l :=
  ncMod_of Λ l (constructibleLimitFiniteLevel_of_stalk Λ l (twStk Λ l))
theorem pzV_main (Λ : Type) [CommRing Λ] (l k : ℕ) [hΛ : Coef Λ l k] (hP : PieceCalculus Λ) (hA : ModelProperties Λ l) (hM : ModEx Λ l) : PzV Λ l :=
  have : Fact l.Prime := ⟨hΛ.pr⟩
  have := coef_zmod l
  pzV_of_tw Λ l k hP hA hM (constructibleLimitFiniteLevel_of_stalk (ZMod l) l (twStk (ZMod l) l))
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace GaloisCoverSections
variable {X₀ X : SmallScheme₂} {π : X ⟶ X₀} {Ω : Type} [Field Ω] {x : Sp Ω ⟶ X₀}
  {Δ : Type} [Group Δ] {σ : Δ → (X ⟶ X)}

def sec (z : Sp Ω ⟶ X) (hz : z ≫ π = x) : Sp Ω ⟶ pullback π x :=
  pullback.lift z (𝟙 _) (by rw [hz, Category.id_comp])

def sg (hg : UniformisedCompactification.IsGal π σ) {z₀ : Sp Ω ⟶ X} (h₀ : z₀ ≫ π = x) (γ : Δ) : Sp Ω ⟶ pullback π x :=
  sec (z₀ ≫ σ γ) (by rw [Category.assoc, hg.ovr, h₀])

theorem galoisFibreSection_snd (hg : UniformisedCompactification.IsGal π σ) {z₀ : Sp Ω ⟶ X} (h₀ : z₀ ≫ π = x) (γ : Δ) :
    sg hg h₀ γ ≫ pullback.snd π x = 𝟙 _ :=
  pullback.lift_snd _ _ _

theorem galoisFibreSection_fst (hg : UniformisedCompactification.IsGal π σ) {z₀ : Sp Ω ⟶ X} (h₀ : z₀ ≫ π = x) (γ : Δ) :
    sg hg h₀ γ ≫ pullback.fst π x = z₀ ≫ σ γ :=
  pullback.lift_fst _ _ _

def lft (hg : UniformisedCompactification.IsGal π σ) (x : Sp Ω ⟶ X₀) (δ : Δ) : pullback π x ⟶ pullback π x :=
  pullback.lift (pullback.fst π x ≫ σ δ) (pullback.snd π x) (by rw [Category.assoc, hg.ovr, pullback.condition])

theorem galoisFibreAction_fst (hg : UniformisedCompactification.IsGal π σ) (δ : Δ) : lft hg x δ ≫ pullback.fst π x = pullback.fst π x ≫ σ δ :=
  pullback.lift_fst _ _ _

theorem galoisFibreAction_snd (hg : UniformisedCompactification.IsGal π σ) (δ : Δ) : lft hg x δ ≫ pullback.snd π x = pullback.snd π x :=
  pullback.lift_snd _ _ _

theorem sg_comp_lft (hg : UniformisedCompactification.IsGal π σ) {z₀ : Sp Ω ⟶ X} (h₀ : z₀ ≫ π = x) (γ δ : Δ) :
    sg hg h₀ γ ≫ lft hg x δ = sg hg h₀ (δ * γ) := by
  apply pullback.hom_ext
  · rw [Category.assoc, galoisFibreAction_fst, ← Category.assoc, galoisFibreSection_fst, galoisFibreSection_fst, hg.mul, Category.assoc]
  · rw [Category.assoc, galoisFibreAction_snd, galoisFibreSection_snd, galoisFibreSection_snd]

def associatedPoint₂ (hg : UniformisedCompactification.IsGal π σ) {z₀ : Sp Ω ⟶ X} (h₀ : z₀ ≫ π = x) (γ : Δ) : ↥(pullback π x) :=
  sg hg h₀ γ (IsLocalRing.closedPoint Ω)

theorem lft_fpt (hg : UniformisedCompactification.IsGal π σ) {z₀ : Sp Ω ⟶ X} (h₀ : z₀ ≫ π = x) (γ δ : Δ) :
    lft hg x δ (associatedPoint₂ hg h₀ γ) = associatedPoint₂ hg h₀ (δ * γ) := by
  rw [associatedPoint₂, associatedPoint₂, ← sg_comp_lft hg h₀ γ δ]
  rfl

theorem mem_range_galoisFibreSection_iff (hg : UniformisedCompactification.IsGal π σ) {z₀ : Sp Ω ⟶ X} (h₀ : z₀ ≫ π = x) (γ : Δ) (q : ↥(pullback π x)) :
    q ∈ Set.range (sg hg h₀ γ) ↔ associatedPoint₂ hg h₀ γ = q := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [associatedPoint₂, Subsingleton.elim w (IsLocalRing.closedPoint Ω)]
  · intro h
    exact ⟨_, h⟩

end GaloisCoverSections
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace GaloisCoverFunctions
open GaloisCoverSections
variable {X₀ X : SmallScheme₂} {π : X ⟶ X₀} [IsFinite π] {Ω : Type} [Field Ω] [IsAlgClosed Ω] {x : Sp Ω ⟶ X₀}
  {Δ : Type} [Group Δ] {σ : Δ → (X ⟶ X)}

omit [IsFinite π] [IsAlgClosed Ω] in
theorem galoisFibreSection_eq_iff (hg : UniformisedCompactification.IsGal π σ) {z₀ : Sp Ω ⟶ X} (h₀ : z₀ ≫ π = x) (s : Sp Ω ⟶ pullback π x)
    (hs : s ≫ pullback.snd π x = 𝟙 _) (γ : Δ) : sg hg h₀ γ = s ↔ z₀ ≫ σ γ = s ≫ pullback.fst π x := by
  constructor
  · rintro rfl
    exact (galoisFibreSection_fst hg h₀ γ).symm
  · intro h
    apply pullback.hom_ext
    · rw [galoisFibreSection_fst, h]
    · rw [galoisFibreSection_snd, hs]

theorem cover (hg : UniformisedCompactification.IsGal π σ) {z₀ : Sp Ω ⟶ X} (h₀ : z₀ ≫ π = x) (q : ↥(pullback π x)) :
    ∃! γ, q ∈ Set.range (sg hg h₀ γ) := by
  obtain ⟨-, -, hp⟩ := finite_discrete_existsUnique_section (pullback.snd π x)
  obtain ⟨⟨s, hs⟩, hsq, hsu⟩ := hp q
  have hz : (s ≫ pullback.fst π x) ≫ π = z₀ ≫ π := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp, h₀]
  obtain ⟨γ, hγ, hγu⟩ := hg.tors ⟨Ω, z₀⟩ (s ≫ pullback.fst π x) hz
  have hγs : sg hg h₀ γ = s := (galoisFibreSection_eq_iff hg h₀ s hs γ).2 hγ
  refine ⟨γ, ?_, ?_⟩
  · show q ∈ Set.range (sg hg h₀ γ)
    rw [mem_range_galoisFibreSection_iff, associatedPoint₂, hγs]
    exact hsq
  · intro γ' h
    rw [mem_range_galoisFibreSection_iff] at h
    have e : (⟨sg hg h₀ γ', galoisFibreSection_snd hg h₀ γ'⟩ : {y : Sp Ω ⟶ pullback π x // y ≫ pullback.snd π x = 𝟙 _}) =
        ⟨s, hs⟩ := hsu _ h
    have e' : sg hg h₀ γ' = s := congrArg Subtype.val e
    exact hγu γ' ((galoisFibreSection_eq_iff hg h₀ s hs γ').1 e')

variable (Λ : Type) [CommRing Λ]

def fibreClassValues (hg : UniformisedCompactification.IsGal π σ) {z₀ : Sp Ω ⟶ X} (h₀ : z₀ ≫ π = x) :
    EtaleHypercohomology (done Λ (pullback π x)) 0 →ₗ[Λ] (Δ → Λ) where
  toFun c γ := lcEquiv (pullback π x) (ModuleCat.of Λ Λ) c (associatedPoint₂ hg h₀ γ)
  map_add' c d := by
    funext γ
    simp
  map_smul' r c := by
    funext γ
    simp

theorem fibreClassValues_bijective (hg : UniformisedCompactification.IsGal π σ) {z₀ : Sp Ω ⟶ X} (h₀ : z₀ ≫ π = x) :
    Function.Bijective (fibreClassValues Λ hg h₀) := by
  obtain ⟨-, hd, -⟩ := finite_discrete_existsUnique_section (pullback.snd π x)
  have hc := cover hg h₀
  have hpt : ∀ q, associatedPoint₂ hg h₀ (Classical.choose (hc q).exists) = q := fun q =>
    (mem_range_galoisFibreSection_iff hg h₀ _ q).1 (Classical.choose_spec (hc q).exists)
  constructor
  · intro c d h
    apply (lcEquiv (pullback π x) (ModuleCat.of Λ Λ)).injective
    ext q
    have := congrFun h (Classical.choose (hc q).exists)
    simp only [fibreClassValues, LinearMap.coe_mk, AddHom.coe_mk, hpt] at this
    exact this
  · intro f
    let g : LocallyConstant ↥(pullback π x) (ModuleCat.of Λ Λ) :=
      ⟨fun q => f (Classical.choose (hc q).exists), IsLocallyConstant.of_discrete _⟩
    refine ⟨(lcEquiv (pullback π x) (ModuleCat.of Λ Λ)).symm g, ?_⟩
    funext γ
    simp only [fibreClassValues, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
    show f (Classical.choose (hc (associatedPoint₂ hg h₀ γ)).exists) = f γ
    congr 1
    exact (hc _).unique (Classical.choose_spec (hc _).exists) ((mem_range_galoisFibreSection_iff hg h₀ γ _).2 rfl)

end GaloisCoverFunctions
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace CartesianActionLift
open GaloisCoverSections GaloisCoverFunctions
variable {Λ : Type} [CommRing Λ] {X₀ X : SmallScheme₂} {π : X ⟶ X₀} {Ω : Type} [Field Ω] {x : Sp Ω ⟶ X₀}
  {Δ : Type} [Group Δ] {σ : Δ → (X ⟶ X)} {F : Sh Λ X₀}

abbrev chi (x : Sp Ω ⟶ X₀) (F : Sh Λ X₀) : DerivedArrowOver x 0 ((singleTerm₂ Λ _).obj ((pb Λ x).obj F)) ((singleTerm₂ Λ X₀).obj F) :=
  DerivedArrowOver.ofSh (𝟙 ((pb Λ x).obj F))

theorem chi_isCartesianOfDegree (x : Sp Ω ⟶ X₀) (F : Sh Λ X₀) : (chi x F).IsCartesianOfDegree := (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance

theorem chi_nat (x : Sp Ω ⟶ X₀) {G G' : Sh Λ X₀} (a : G ⟶ G') :
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map ((pb Λ x).map a))).comp (chi x G) x 0 =
      (chi x G').comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X₀).map a)) x 0 := by
  rw [ofD_single_map_comp_ofSh, ofSh_comp_ofD_single_map, Category.id_comp, Category.comp_id]

theorem act_lift (hg : UniformisedCompactification.IsGal π σ) (ψ : DerivedArrowOver π 0 (done Λ X) ((singleTerm₂ Λ X₀).obj F)) (δ : Δ) (a : F ⟶ F)
    (ha : ψ.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X₀).map a)) π 0 = (DerivedArrowOver.u (σ δ)).comp ψ π 0 (hg.ovr δ))
    (φ' : DerivedArrowOver (pullback.snd π x) 0 (done Λ _) ((singleTerm₂ Λ _).obj ((pb Λ x).obj F)))
    (hbc : IsBC φ' ψ (DerivedArrowOver.u (pullback.fst π x)) (chi x F))
    (c : EtaleHypercohomology ((singleTerm₂ Λ _).obj ((pb Λ x).obj F)) 0) :
    φ'.act ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map ((pb Λ x).map a))).act c 0) 0 =
      (DerivedArrowOver.u (lft hg x δ)).act (φ'.act c 0) 0 := by
  have hl : lft hg x δ ≫ pullback.snd π x = pullback.snd π x := galoisFibreAction_snd hg δ
  have hcx : pullback.snd π x ≫ x = pullback.fst π x ≫ π := pullback.condition.symm
  have h₁ : pullback.fst π x ≫ σ δ = lft hg x δ ≫ pullback.fst π x := (galoisFibreAction_fst hg δ).symm
  have h₃ : (lft hg x δ ≫ pullback.fst π x) ≫ π = pullback.fst π x ≫ π := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hl]
  rw [DerivedArrowOver.act_act φ' _ c (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0),
    DerivedArrowOver.act_act (DerivedArrowOver.u (lft hg x δ)) φ' c hl (add_zero 0) (add_zero 0) (add_zero 0)]
  congr 1
  apply ((chi_isCartesianOfDegree x F).bij (pullback.snd π x) (pullback.fst π x ≫ π) hcx 0 0 (add_zero 0) _).1
  dsimp only
  have e1 := DerivedArrowOver.comp_assoc φ' (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map ((pb Λ x).map a))) (chi x F) (Category.comp_id _)
    (Category.id_comp x) hcx (add_zero 0) (add_zero 0) (add_zero 0)
  have e3 := DerivedArrowOver.comp_assoc φ' (chi x F) (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X₀).map a)) hcx (Category.comp_id x) (Category.comp_id _)
    (add_zero 0) (add_zero 0) (add_zero 0)
  have e5 := DerivedArrowOver.comp_assoc (DerivedArrowOver.u (Λ := Λ) (pullback.fst π x)) ψ (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X₀).map a)) rfl (Category.comp_id π)
    (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0)
  have e7 := DerivedArrowOver.comp_assoc (DerivedArrowOver.u (Λ := Λ) (pullback.fst π x)) (DerivedArrowOver.u (Λ := Λ) (σ δ)) ψ h₁ (hg.ovr δ) h₃
    (add_zero 0) (add_zero 0) (add_zero 0)
  have e8 : (DerivedArrowOver.u (Λ := Λ) (pullback.fst π x)).comp (DerivedArrowOver.u (Λ := Λ) (σ δ)) (lft hg x δ ≫ pullback.fst π x) 0 h₁ =
      (DerivedArrowOver.u (Λ := Λ) (lft hg x δ)).comp (DerivedArrowOver.u (Λ := Λ) (pullback.fst π x)) (lft hg x δ ≫ pullback.fst π x) 0 rfl :=
    (DerivedArrowOver.cst_comp _ h₁).trans (DerivedArrowOver.cst_comp _ rfl).symm
  have e10 := DerivedArrowOver.comp_assoc (DerivedArrowOver.u (Λ := Λ) (lft hg x δ)) (DerivedArrowOver.u (Λ := Λ) (pullback.fst π x)) ψ rfl rfl h₃
    (add_zero 0) (add_zero 0) (add_zero 0)
  have e11 := DerivedArrowOver.comp_assoc (DerivedArrowOver.u (Λ := Λ) (lft hg x δ)) φ' (chi x F) hl hcx hcx
    (add_zero 0) (add_zero 0) (add_zero 0)
  rw [e1, chi_nat, ← e3, hbc.w, e5, ha, ← e7, e8, e10, ← hbc.w, ← e11]

theorem unit_lift (ψ : DerivedArrowOver π 0 (done Λ X) ((singleTerm₂ Λ X₀).obj F)) (η : one Λ X₀ ⟶ F)
    (hη : ψ.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X₀).map η)) π 0 = DerivedArrowOver.u π)
    (φ' : DerivedArrowOver (pullback.snd π x) 0 (done Λ _) ((singleTerm₂ Λ _).obj ((pb Λ x).obj F)))
    (hbc : IsBC φ' ψ (DerivedArrowOver.u (pullback.fst π x)) (chi x F)) :
    φ'.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map ((pb Λ x).map η))) (pullback.snd π x) 0 =
      (DerivedArrowOver.u (pullback.snd π x)).comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (Sp Ω)).map ((constantSheafPullbackIso Λ x).hom.app (ModuleCat.of Λ Λ))))
        (pullback.snd π x) 0 := by
  have hcx : pullback.snd π x ≫ x = pullback.fst π x ≫ π := pullback.condition.symm
  apply ((chi_isCartesianOfDegree x (one Λ X₀)).bij (pullback.snd π x) (pullback.fst π x ≫ π) hcx 0 0 (add_zero 0) _).1
  dsimp only
  have e1 := DerivedArrowOver.comp_assoc φ' (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ _).map ((pb Λ x).map η))) (chi x (one Λ X₀)) (Category.comp_id _)
    (Category.id_comp x) hcx (add_zero 0) (add_zero 0) (add_zero 0)
  have e3 := DerivedArrowOver.comp_assoc φ' (chi x F) (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X₀).map η)) hcx (Category.comp_id x) (Category.comp_id _)
    (add_zero 0) (add_zero 0) (add_zero 0)
  have e5 := DerivedArrowOver.comp_assoc (DerivedArrowOver.u (Λ := Λ) (pullback.fst π x)) ψ (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X₀).map η)) rfl
    (Category.comp_id π) (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0)
  have e6 : (DerivedArrowOver.u (Λ := Λ) (pullback.fst π x)).comp (DerivedArrowOver.u π) (pullback.fst π x ≫ π) 0 rfl =
      DerivedArrowOver.u (pullback.fst π x ≫ π) := DerivedArrowOver.cst_comp _ rfl
  have e7 := DerivedArrowOver.comp_assoc (DerivedArrowOver.u (Λ := Λ) (pullback.snd π x))
    (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (Sp Ω)).map ((constantSheafPullbackIso Λ x).hom.app (ModuleCat.of Λ Λ)))) (chi x (one Λ X₀))
    (Category.comp_id _) (Category.id_comp x) hcx (add_zero 0) (add_zero 0) (add_zero 0)
  have e8 : (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (Sp Ω)).map ((constantSheafPullbackIso Λ x).hom.app (ModuleCat.of Λ Λ)))).comp (chi x (one Λ X₀)) x 0 =
      DerivedArrowOver.u x := by
    rw [ofD_single_map_comp_ofSh, Category.id_comp]
    rfl
  have e9 : (DerivedArrowOver.u (Λ := Λ) (pullback.snd π x)).comp (DerivedArrowOver.u x) (pullback.fst π x ≫ π) 0 hcx =
      DerivedArrowOver.u (pullback.fst π x ≫ π) := DerivedArrowOver.cst_comp _ hcx
  rw [e1, chi_nat, ← e3, hbc.w, e5, hη, e6, e7, e8, e9]

end CartesianActionLift
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ActionIsoBijective
open GaloisCoverSections GaloisCoverFunctions CartesianActionLift
variable {Λ : Type} [CommRing Λ] {X₀ X : SmallScheme₂} {π : X ⟶ X₀} [IsFinite π] {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  {x : Sp Ω ⟶ X₀} {Δ : Type} [Group Δ] {σ : Δ → (X ⟶ X)} {F : Sh Λ X₀}

omit [IsFinite π] [IsAlgClosed Ω] in
theorem fibreClassValues_act_lft (hg : UniformisedCompactification.IsGal π σ) {z₀ : Sp Ω ⟶ X} (h₀ : z₀ ≫ π = x) (δ : Δ)
    (C : EtaleHypercohomology (done Λ (pullback π x)) 0) (γ : Δ) :
    fibreClassValues Λ hg h₀ ((DerivedArrowOver.u (lft hg x δ)).act C 0) γ = fibreClassValues Λ hg h₀ C (δ * γ) := by
  show lcEquiv _ _ _ (associatedPoint₂ hg h₀ γ) = lcEquiv _ _ _ (associatedPoint₂ hg h₀ (δ * γ))
  rw [lcEquiv_act, lft_fpt]

omit [IsFinite π] [IsAlgClosed Ω] in
theorem act_iso_bij {Y : SmallScheme₂} {G G' : Sh Λ Y} (e : G ≅ G') :
    Function.Bijective fun c : EtaleHypercohomology ((singleTerm₂ Λ Y).obj G) 0 => (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map e.hom)).act c 0 := by
  have key : ∀ {A B : Sh Λ Y} (a : A ⟶ B) (b : B ⟶ A), b ≫ a = 𝟙 B → ∀ c : EtaleHypercohomology ((singleTerm₂ Λ Y).obj B) 0,
      (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map a)).act ((DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map b)).act c 0) 0 = c := by
    intro A B a b h c
    rw [DerivedArrowOver.act_act _ _ c (Category.comp_id (𝟙 Y)) (add_zero 0) (add_zero 0) (add_zero 0), ofD₀_comp₀4h,
      ← Functor.map_comp, h, CategoryTheory.Functor.map_id, DerivedArrowOver.act_id_map _ _ (add_zero 0)]
    exact DerivedArrowOver.id_comp c
  refine ⟨fun c d h => ?_, fun c => ⟨_, key e.hom e.inv e.inv_hom_id c⟩⟩
  rw [← key e.inv e.hom e.hom_inv_id c, ← key e.inv e.hom e.hom_inv_id d]
  exact congrArg (fun y => (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ Y).map e.inv)).act y 0) h

end ActionIsoBijective
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace GaloisStalkAtPoint
open StalkAsGlobalSections GaloisCoverSections GaloisCoverFunctions CartesianActionLift ActionIsoBijective
variable {Λ : Type} [CommRing Λ] {X₀ X : SmallScheme₂} {π : X ⟶ X₀} [IsFinite π] [Surjective π]
  {Δ : Type} [Group Δ] {σ : Δ → (X ⟶ X)} {F : Sh Λ X₀}

theorem exists_base (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ X₀) : ∃ z₀ : Sp Ω ⟶ X, z₀ ≫ π = x := by
  have hs : Surjective (pullback.snd π x) := inferInstance
  obtain ⟨q, -⟩ := hs.surj (IsLocalRing.closedPoint Ω)
  obtain ⟨⟨s, hs⟩, -, -⟩ := (finite_discrete_existsUnique_section (pullback.snd π x)).2.2 q
  exact ⟨s ≫ pullback.fst π x, by rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]⟩

theorem regularStalkData_at_geometricPoint (hg : UniformisedCompactification.IsGal π σ) (ψ : DerivedArrowOver π 0 (done Λ X) ((singleTerm₂ Λ X₀).obj F)) (hψ : ψ.IsPush)
    (ρ : Δ → (F ⟶ F))
    (hρ : ∀ δ, ψ.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X₀).map (ρ δ))) π 0 = (DerivedArrowOver.u (σ δ)).comp ψ π 0 (hg.ovr δ))
    (η : one Λ X₀ ⟶ F) (hη : ψ.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X₀).map η)) π 0 = DerivedArrowOver.u π)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ X₀) : RegularStalkData F ρ η x := by
  obtain ⟨z₀, h₀⟩ := exists_base (π := π) Ω x
  obtain ⟨φ', hbc⟩ := exists_isBC (IsPullback.of_hasPullback π x) ψ (DerivedArrowOver.u (Λ := Λ) (pullback.fst π x)) (chi x F)
    (DerivedArrowOver.cst_isCartesianOfDegree _) (chi_isCartesianOfDegree x F)
  have hpush : φ'.IsPush := baseChangeAlong_integral (Λ := Λ) π x φ' ψ _ _ hbc (bounded_single₂ _) hψ
  let B := LinearEquiv.ofBijective (DerivedArrowOver.actLinearMap φ' 0 0 (add_zero 0)) (hpush.acyc 0 0 (add_zero 0))
  have hB : ∀ y, φ'.act (B.symm y) 0 = y := fun y => B.apply_symm_apply y
  let Lq := LinearEquiv.ofBijective (fibreClassValues Λ hg h₀) (fibreClassValues_bijective Λ hg h₀)
  have hL : ∀ f, fibreClassValues Λ hg h₀ (Lq.symm f) = f := fun f => Lq.apply_symm_apply f
  let ι₁ := DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (Sp Ω)).map ((constantSheafPullbackIso Λ x).app (ModuleCat.of Λ Λ)).hom)
  let A := LinearEquiv.ofBijective (DerivedArrowOver.actLinearMap ι₁ 0 0 (add_zero 0)) (act_iso_bij ((constantSheafPullbackIso Λ x).app (ModuleCat.of Λ Λ)))
  have hA : ∀ y, A y = ι₁.act y 0 := fun y => rfl
  let p₀ : ↥(Sp Ω) := IsLocalRing.closedPoint Ω
  have hu : ∀ a : Λ, a • stalkEquivHZero x (one Λ X₀) (A.symm (DerivedArrowOver.id _)) = stalkEquivHZero x (one Λ X₀) (A.symm (a • DerivedArrowOver.id _)) := by
    intro a
    rw [map_smul, map_smul]
  have hev : ∀ (a : Λ) (p : ↥(Sp Ω)), lcEquiv (Sp Ω) (ModuleCat.of Λ Λ) (a • DerivedArrowOver.id _) p = a := by
    intro a p
    rw [map_smul, LocallyConstant.coe_smul, Pi.smul_apply, lcEquiv_id, smul_eq_mul, mul_one]
  refine ⟨Lq.symm ≪≫ₗ B.symm ≪≫ₗ stalkEquivHZero x F, stalkEquivHZero x (one Λ X₀) (A.symm (DerivedArrowOver.id _)), ?_, ?_, ?_⟩
  · intro δ f
    show (stalk Λ x).map (ρ δ) (stalkEquivHZero x F (B.symm (Lq.symm f))) = stalkEquivHZero x F (B.symm (Lq.symm _))
    rw [stalkEquivHZero_nat]
    congr 1
    apply B.injective
    rw [B.apply_symm_apply]
    show φ'.act _ 0 = _
    apply Lq.injective
    rw [Lq.apply_symm_apply]
    show fibreClassValues Λ hg h₀ _ = _
    funext γ
    rw [act_lift hg ψ δ (ρ δ) (hρ δ) φ' hbc, fibreClassValues_act_lft, hB, hL]
  · constructor
    · intro a b hab
      simp only at hab
      rw [hu, hu] at hab
      have := congrArg (fun y => lcEquiv (Sp Ω) (ModuleCat.of Λ Λ) (A ((stalkEquivHZero x (one Λ X₀)).symm y)) p₀) hab
      simp only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, hev] at this
      exact this
    · intro s
      refine ⟨lcEquiv (Sp Ω) (ModuleCat.of Λ Λ) (A ((stalkEquivHZero x (one Λ X₀)).symm s)) p₀, ?_⟩
      simp only
      rw [hu]
      conv_rhs => rw [← (stalkEquivHZero x (one Λ X₀)).apply_symm_apply s, ← A.symm_apply_apply ((stalkEquivHZero x (one Λ X₀)).symm s)]
      congr 2
      apply (lcEquiv (Sp Ω) (ModuleCat.of Λ Λ)).injective
      ext p
      rw [hev, Subsingleton.elim p p₀]
  · intro a
    rw [hu, stalkEquivHZero_nat]
    show stalkEquivHZero x F _ = stalkEquivHZero x F (B.symm (Lq.symm _))
    congr 1
    apply B.injective
    rw [B.apply_symm_apply]
    show φ'.act _ 0 = _
    apply Lq.injective
    rw [Lq.apply_symm_apply]
    show fibreClassValues Λ hg h₀ _ = _
    funext γ
    rw [DerivedArrowOver.act_act φ' _ _ (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0),
      unit_lift ψ η hη φ' hbc,
      ← DerivedArrowOver.act_act _ _ _ (Category.comp_id _) (add_zero 0) (add_zero 0) (add_zero 0), ← Iso.app_hom, ← hA,
      A.apply_symm_apply]
    show lcEquiv _ _ ((DerivedArrowOver.u (pullback.snd π x)).act (a • DerivedArrowOver.id _) 0) (associatedPoint₂ hg h₀ γ) = a
    rw [lcEquiv_act, hev]

end GaloisStalkAtPoint
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace PushforwardGaloisAction
open GaloisStalkAtPoint
variable {Λ : Type} [CommRing Λ] {X₀ X : SmallScheme₂} {π : X ⟶ X₀} {F : Sh Λ X₀}

theorem exists_rho {Δ : Type} [Group Δ] {σ : Δ → (X ⟶ X)} (hg : UniformisedCompactification.IsGal π σ)
    (ψ : DerivedArrowOver π 0 (done Λ X) ((singleTerm₂ Λ X₀).obj F)) (hψ : ψ.IsPush) (δ : Δ) :
    ∃ a : F ⟶ F, ψ.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X₀).map a)) π 0 = (DerivedArrowOver.u (σ δ)).comp ψ π 0 (hg.ovr δ) := by
  obtain ⟨ξ, hξ⟩ := (hψ 0 0 (add_zero 0) ((singleTerm₂ Λ X₀).obj F)).2 ((DerivedArrowOver.u (σ δ)).comp ψ π 0 (hg.ovr δ))
  obtain ⟨a, rfl⟩ := exists_eq_ofD_single_map ξ
  exact ⟨a, hξ⟩

theorem exists_eta (ψ : DerivedArrowOver π 0 (done Λ X) ((singleTerm₂ Λ X₀).obj F)) (hψ : ψ.IsPush) :
    ∃ η : one Λ X₀ ⟶ F, ψ.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X₀).map η)) π 0 = DerivedArrowOver.u π := by
  obtain ⟨ξ, hξ⟩ := (hψ 0 0 (add_zero 0) (done Λ X₀)).2 (DerivedArrowOver.u π)
  obtain ⟨a, rfl⟩ := exists_eq_ofD_single_map ξ
  exact ⟨a, hξ⟩

theorem inj_comp (ψ : DerivedArrowOver π 0 (done Λ X) ((singleTerm₂ Λ X₀).obj F)) (hψ : ψ.IsPush) {a b : F ⟶ F}
    (h : ψ.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X₀).map a)) π 0 = ψ.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X₀).map b)) π 0) : a = b :=
  ofD_single_map_injective ((hψ 0 0 (add_zero 0) _).1 h)

theorem u_comp_id (ψ : DerivedArrowOver π 0 (done Λ X) ((singleTerm₂ Λ X₀).obj F)) (g : X ⟶ X) (hg : g = 𝟙 X) (h : g ≫ π = π) :
    (DerivedArrowOver.u g).comp ψ π 0 h = ψ := by
  subst hg
  have e : DerivedArrowOver.u (Λ := Λ) (𝟙 X) = DerivedArrowOver.id _ := DerivedArrowOver.cst_id _
  rw [e]
  exact DerivedArrowOver.id_comp ψ

theorem rho_one {Δ : Type} [Group Δ] {σ : Δ → (X ⟶ X)} (hg : UniformisedCompactification.IsGal π σ)
    (ψ : DerivedArrowOver π 0 (done Λ X) ((singleTerm₂ Λ X₀).obj F)) (hψ : ψ.IsPush) (ρ : Δ → (F ⟶ F))
    (hρ : ∀ δ, ψ.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X₀).map (ρ δ))) π 0 = (DerivedArrowOver.u (σ δ)).comp ψ π 0 (hg.ovr δ)) :
    ρ 1 = 𝟙 F := by
  apply inj_comp ψ hψ
  rw [hρ 1, u_comp_id ψ (σ 1) hg.one, CategoryTheory.Functor.map_id]
  exact (DerivedArrowOver.comp_id ψ).symm

theorem rho_mul {Δ : Type} [Group Δ] {σ : Δ → (X ⟶ X)} (hg : UniformisedCompactification.IsGal π σ)
    (ψ : DerivedArrowOver π 0 (done Λ X) ((singleTerm₂ Λ X₀).obj F)) (hψ : ψ.IsPush) (ρ : Δ → (F ⟶ F))
    (hρ : ∀ δ, ψ.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X₀).map (ρ δ))) π 0 = (DerivedArrowOver.u (σ δ)).comp ψ π 0 (hg.ovr δ)) (δ δ' : Δ) :
    ρ (δ * δ') = ρ δ ≫ ρ δ' := by
  apply inj_comp ψ hψ
  have hm : σ δ' ≫ σ δ = σ (δ * δ') := (hg.mul δ δ').symm
  have h₃ : σ (δ * δ') ≫ π = π := hg.ovr _
  have e1 := DerivedArrowOver.comp_assoc ψ (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X₀).map (ρ δ'))) (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X₀).map (ρ δ)))
    (Category.comp_id π) (Category.comp_id (𝟙 X₀)) (Category.comp_id π) (add_zero 0) (add_zero 0) (add_zero 0)
  have e2 := DerivedArrowOver.comp_assoc (DerivedArrowOver.u (Λ := Λ) (σ δ')) ψ (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X₀).map (ρ δ))) (hg.ovr δ')
    (Category.comp_id π) (Category.comp_id π) (add_zero 0) (add_zero 0) (add_zero 0)
  have e3 := DerivedArrowOver.comp_assoc (DerivedArrowOver.u (Λ := Λ) (σ δ')) (DerivedArrowOver.u (σ δ)) ψ hm (hg.ovr δ) h₃
    (add_zero 0) (add_zero 0) (add_zero 0)
  have e4 : (DerivedArrowOver.u (Λ := Λ) (σ δ')).comp (DerivedArrowOver.u (σ δ)) (σ (δ * δ')) 0 hm = DerivedArrowOver.u (σ (δ * δ')) := DerivedArrowOver.cst_comp _ hm
  rw [Functor.map_comp, ← ofD₀_comp₀4h, ← e1, hρ δ', e2, hρ δ, ← e3, e4, hρ (δ * δ')]

end PushforwardGaloisAction

theorem galStk : GaloisPushforwardStalk := by
  intro p k X₀ X π _ _ _ Δ _ _ σ _ _ hg F ψ hψ
  choose ρ hρ using fun δ => PushforwardGaloisAction.exists_rho hg ψ hψ δ
  obtain ⟨η, hη⟩ := PushforwardGaloisAction.exists_eta ψ hψ
  exact ⟨ρ, η, PushforwardGaloisAction.rho_one hg ψ hψ ρ hρ, PushforwardGaloisAction.rho_mul hg ψ hψ ρ hρ,
    fun Ω _ _ x => GaloisStalkAtPoint.regularStalkData_at_geometricPoint hg ψ hψ ρ hρ η hη Ω x⟩

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace LiftedGaloisAction
variable {X₀ X A₀ A : SmallScheme₂} {π : X ⟶ X₀} {a₀ : A₀ ⟶ X₀} {a : A ⟶ X} {πA : A ⟶ A₀}
  {Δ : Type} [Group Δ] {σ : Δ → (X ⟶ X)}

def liftAct (hg : UniformisedCompactification.IsGal π σ) (h : IsPullback a πA π a₀) (δ : Δ) : A ⟶ A :=
  h.lift (a ≫ σ δ) πA (by rw [Category.assoc, hg.ovr δ, h.w])

theorem liftAct_fst (hg : UniformisedCompactification.IsGal π σ) (h : IsPullback a πA π a₀) (δ : Δ) :
    liftAct hg h δ ≫ a = a ≫ σ δ := h.lift_fst _ _ _

theorem liftAct_snd (hg : UniformisedCompactification.IsGal π σ) (h : IsPullback a πA π a₀) (δ : Δ) :
    liftAct hg h δ ≫ πA = πA := h.lift_snd _ _ _

theorem liftAct_isGal (hg : UniformisedCompactification.IsGal π σ) (h : IsPullback a πA π a₀) : UniformisedCompactification.IsGal πA (liftAct hg h) where
  ovr δ := liftAct_snd hg h δ
  one := by
    refine h.hom_ext ?_ ?_
    · rw [liftAct_fst, hg.one, Category.comp_id, Category.id_comp]
    · rw [liftAct_snd, Category.id_comp]
  mul δ δ' := by
    refine h.hom_ext ?_ ?_
    · rw [liftAct_fst, hg.mul, Category.assoc, liftAct_fst, ← Category.assoc (liftAct hg h δ'), liftAct_fst, Category.assoc]
    · rw [liftAct_snd, Category.assoc, liftAct_snd, liftAct_snd]
  tors y y' hy := by
    have hy2 : (y' ≫ a) ≫ π = (⟨y.Ω, y.x ≫ a⟩ : GPt X).x ≫ π := by
      show (y' ≫ a) ≫ π = (y.x ≫ a) ≫ π
      rw [Category.assoc, Category.assoc, h.w, ← Category.assoc, hy, Category.assoc]
    obtain ⟨δ, hδ, hu⟩ := hg.tors ⟨y.Ω, y.x ≫ a⟩ (y' ≫ a) hy2
    refine ⟨δ, ?_, fun δ'' hδ'' => hu δ'' ?_⟩
    · refine h.hom_ext ?_ ?_
      · rw [Category.assoc, liftAct_fst, ← Category.assoc]
        exact hδ
      · rw [Category.assoc, liftAct_snd]
        exact hy.symm
    · show (y.x ≫ a) ≫ σ δ'' = y' ≫ a
      rw [← hδ'', Category.assoc, Category.assoc, liftAct_fst]

end LiftedGaloisAction

theorem exists_isGalois_baseChange {X₀ X A₀ A : SmallScheme₂} {π : X ⟶ X₀} {a₀ : A₀ ⟶ X₀} {a : A ⟶ X} {πA : A ⟶ A₀}
    {Δ : Type} [Group Δ] {σ : Δ → (X ⟶ X)} (hg : UniformisedCompactification.IsGal π σ) (h : IsPullback a πA π a₀) :
    ∃ σA : Δ → (A ⟶ A), UniformisedCompactification.IsGal πA σA ∧ ∀ δ, σA δ ≫ a = a ≫ σ δ :=
  ⟨LiftedGaloisAction.liftAct hg h, LiftedGaloisAction.liftAct_isGal hg h, LiftedGaloisAction.liftAct_fst hg h⟩

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace OpenPreimageRange

theorem range_eq {As As' A : SmallScheme₂} (e : As' ≅ As) (i : As ⟶ A) (Y : A.Opens) :
    (Set.range ((i ⁻¹ᵁ Y).ι ≫ e.inv))ᶜ = (e.hom ≫ i) ⁻¹' (Y : Set A)ᶜ := by
  ext z
  simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_range]
  refine not_congr ⟨?_, fun hz => ?_⟩
  · rintro ⟨w, rfl⟩
    show i (e.hom (e.inv ((i ⁻¹ᵁ Y).ι w))) ∈ Y
    rw [← Scheme.Hom.comp_apply e.inv e.hom, e.inv_hom_id]
    have hmem : (i ⁻¹ᵁ Y).ι w ∈ Set.range (i ⁻¹ᵁ Y).ι := ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι] at hmem
    exact hmem
  · have hz' : e.hom z ∈ Set.range (i ⁻¹ᵁ Y).ι := by rw [Scheme.Opens.range_ι]; exact hz
    obtain ⟨w, hw⟩ := hz'
    refine ⟨w, ?_⟩
    show e.inv ((i ⁻¹ᵁ Y).ι w) = z
    rw [hw, ← Scheme.Hom.comp_apply e.hom e.inv, e.hom_inv_id]
    rfl

end OpenPreimageRange
open OpenPreimageRange

theorem extFin_holds (hD : GaloisPushforwardDevissage) (hR : DerivedCoefficientChange) : ExtFin := by
  intro O K _ _ _ _ n p k Z₀ Z Y₀ U₀ π₀ _ _ πs _ _ _ X₀ X π a₀ a Δ _ _ σ hp hΔ hgal hpb hk _ hQS h₀ _ hV A Y As i fs
    hi g _ hpg hgs m _ hm huniq
  intro As' i' fs' hi' Jx ι hι b hb
  have := hQS
  haveI : IsAlgClosed (ResidueField O) := Trait.cl' (O := O) (K := K)
  let e : As' ≅ As := hi'.isoIsPullback _ _ hi
  have he : e.hom ≫ i = i' := hi'.isoIsPullback_hom_fst _ _ hi
  let V := (i ⁻¹ᵁ Y).toScheme
  let jV : V ⟶ As' := (i ⁻¹ᵁ Y).ι ≫ e.inv
  let g' : As' ⟶ Z := e.hom ≫ g
  have hpg' : UniversalPushforwardBaseChange (ZMod (p ^ k)) g' := (universalPushforwardBaseChange_integral e.hom).comp hpg
  have hjg : jV ≫ g' = (i ⁻¹ᵁ Y).ι ≫ g := by simp [jV, g']
  have hm' : m ≫ π₀ ≫ U₀.ι = jV ≫ g' ≫ πs := by rw [hm]; simp [jV, g']
  have hι' : IsSub (Set.range jV)ᶜ ι := by
    have := range_eq e i Y
    rw [he] at this
    rw [show (Set.range jV)ᶜ = _ from this]; exact hι
  have sqY : IsPullback (pullback.snd (π₀ ≫ U₀.ι) πs) (pullback.fst (π₀ ≫ U₀.ι) πs) πs (π₀ ≫ U₀.ι) :=
    (IsPullback.of_hasPullback _ _).flip
  obtain ⟨σs, hgs', -⟩ := exists_isGalois_baseChange hgal hpb
  obtain ⟨σ', hgq, -⟩ := exists_isGalois_baseChange hgs' sqY
  let q := pullback.fst (π₀ ≫ U₀.ι) πs
  let w := pullback.snd (π₀ ≫ U₀.ι) πs
  have hw : m ≫ π₀ ≫ U₀.ι = (jV ≫ g') ≫ πs := by rw [Category.assoc]; exact hm'
  let c : V ⟶ pullback (π₀ ≫ U₀.ι) πs := pullback.lift m (jV ≫ g') hw
  have hcq : c ≫ q = m := pullback.lift_fst _ _ _
  have hcw : c ≫ w = jV ≫ g' := pullback.lift_snd _ _ _
  have : IsProper (c ≫ q) := by rw [hcq]; infer_instance
  have : IsProper c := IsProper.of_comp c q
  have : LocallyOfFiniteType fs := MorphismProperty.of_isPullback hi inferInstance
  let sV : V ⟶ Sp (ResidueField O) := (i ⁻¹ᵁ Y).ι ≫ fs
  let sY : pullback (π₀ ≫ U₀.ι) πs ⟶ Sp (ResidueField O) := w ≫ πs ≫ h₀
  have hcs : c ≫ sY = sV := by
    show c ≫ w ≫ πs ≫ h₀ = (i ⁻¹ᵁ Y).ι ≫ fs
    rw [← Category.assoc c, hcw]
    simp [jV, g', hgs]
  have h1 : ∀ y : Sp (ResidueField O) ⟶ pullback (π₀ ≫ U₀.ι) πs, y ≫ sY = 𝟙 _ →
      ∃! v : Sp (ResidueField O) ⟶ V, v ≫ c = y := by
    intro y _
    obtain ⟨v, ⟨hv1, hv2⟩, hvu⟩ := huniq (y ≫ q) (y ≫ w) (by
      rw [Category.assoc, pullback.condition, Category.assoc])
    refine ⟨v, ?_, fun v' hv' => hvu v' ⟨?_, ?_⟩⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, hcq, hv1]
      · rw [Category.assoc, hcw, hjg, hv2]
    · rw [← hv', Category.assoc, hcq]
    · rw [← hv', Category.assoc, hcw, hjg]
  have hfin : IsFinite c := ClosedPointFiniteFibre.c_finite c sV sY hcs h1
  have hpush : (DerivedArrowOver.u (Λ := ZMod (p ^ k)) c).IsPush := CartesianFactorisationBijective.u_push c sY h1
  exact RangeInclusionChain.chain hD hR hp hk U₀ π₀ πs hV q σ' hΔ hgq g' hpg' jV m hm' c hcq hpush hι' b hb
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace DevissageStep₂
open StalkwiseShortExact StalkKernelProduct EndomorphismPowerKernel KernelFiltrationMaps NilpotentFiltrationExact InvariantTorsionFunctions TranslationPadicLift
variable {p k : ℕ} {Y : SmallScheme₂} {Δ : Type} [Group Δ] {F : Sh (ZMod (p ^ k)) Y} (ρ : Δ → (F ⟶ F))
def IsEquivariantStalkEquiv {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Sp Ω ⟶ Y)
    (E : (Δ → ZMod (p ^ k)) ≃ₗ[ZMod (p ^ k)] (stalk _ x).obj F) : Prop :=
  ∀ δ f, (stalk _ x).map (ρ δ) (E f) = E fun γ => f (δ * γ)
def KernelStalksInvariantTorsion (H : Subgroup Δ) {I : Type} (e : I → (F ⟶ F)) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Y) E, IsEquivariantStalkEquiv ρ x E →
    ∀ f, (∀ i, (stalk _ x).map (e i) (E f) = 0) ↔ IsInvariantTorsionFunction p H f
variable {ρ}
section stk
variable {Ω : Type} [Field Ω] [IsSepClosed Ω] {x : Sp Ω ⟶ Y} {E : (Δ → ZMod (p ^ k)) ≃ₗ[ZMod (p ^ k)] (stalk _ x).obj F}
theorem stalk_map_action_sub_id (hE : IsEquivariantStalkEquiv ρ x E) (z : Δ) (f : Δ → ZMod (p ^ k)) :
    (stalk _ x).map (ρ z - 𝟙 F) (E f) = E (Dzf z f) := by
  simp only [CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_id, ModuleCat.hom_sub, ModuleCat.hom_id,
    LinearMap.sub_apply, LinearMap.id_apply]
  rw [hE, show Dzf z f = (fun γ => f (z * γ)) - f from rfl, map_sub]
theorem stalk_map_dpow_sub_id (hE : IsEquivariantStalkEquiv ρ x E) (z : Δ) (m : ℕ) (f : Δ → ZMod (p ^ k)) :
    (stalk _ x).map (dpow (ρ z - 𝟙 F) m) (E f) = E ((Dzf z)^[m] f) := by
  induction m with
  | zero => simp [dpow]
  | succ m ih => rw [stalk_map_dpow_succ, ih, stalk_map_action_sub_id hE, Function.iterate_succ_apply']
omit [Group Δ] in
theorem stalk_map_dpow_nsmul_id (m : ℕ) (f : Δ → ZMod (p ^ k)) :
    (stalk _ x).map (dpow (p • 𝟙 F) m) (E f) = E (p ^ m • f) := by
  induction m with
  | zero => simp [dpow]
  | succ m ih =>
    rw [stalk_map_dpow_succ, ih, CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id]
    simp only [ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply]
    rw [← map_nsmul, pow_succ', mul_smul]
end stk
variable (ρ) in
def QdH (Pr : D (ZMod (p ^ k)) Y → Prop) (H : Subgroup Δ) : Prop :=
  ∀ (I : Type) [Finite I] (e : I → (F ⟶ F)), KernelStalksInvariantTorsion ρ H e → Pr ((singleTerm₂ _ Y).obj (kernel (Pi.lift e)))
theorem step [hp : Fact p.Prime] (hZ : InvariantTorsionFunctionLifting) [Finite Δ] (Pr : D (ZMod (p ^ k)) Y → Prop)
    (hiso : ∀ (K L : D (ZMod (p ^ k)) Y) (a : DerivedArrowOver (𝟙 Y) 0 K L), a.IsCartesianOfDegree → Pr L → Pr K)
    (hext : ∀ (K₁ K₂ K₃ : D (ZMod (p ^ k)) Y), Tri K₁ K₂ K₃ → Pr K₁ → Pr K₃ → Pr K₂)
    (hstk : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Y), ∃ E, IsEquivariantStalkEquiv ρ x E)
    {H : Subgroup Δ} {z : Δ} (hzN : z ∈ Subgroup.normalizer (H : Set Δ)) (hzH : z ∉ H) (hzp : z ^ p ∈ H)
    (IH : QdH ρ Pr (H ⊔ Subgroup.zpowers z)) : QdH ρ Pr H := by
  intro I _ e he
  have d1 : dpow (ρ z - 𝟙 F) 1 = ρ z - 𝟙 F := Category.id_comp _
  refine filt (d := ρ z - 𝟙 F) (e := e) Pr hiso hext (n := p) hp.out.one_lt.le ?_ ?_ ?_ ?_
  · intro Ω _ _ x v hv
    obtain ⟨E, hE⟩ := hstk Ω x
    obtain ⟨f, rfl⟩ := E.surjective v
    rw [stalk_map_action_sub_id hE]
    exact (he Ω x E hE _).2 (isInvariantTorsionFunction_Dzf hzN ((he Ω x E hE f).1 hv))
  · intro Ω _ _ x j hj1 hj2 v hv hdv
    obtain ⟨E, hE⟩ := hstk Ω x
    obtain ⟨g, rfl⟩ := E.surjective v
    rw [stalk_map_action_sub_id hE] at hdv
    have hg : IsInvariantTorsionFunction p (H ⊔ Subgroup.zpowers z) g :=
      isInvariantTorsionFunction_sup_zpowers_iff.2 ⟨(he Ω x E hE g).1 hv, E.injective (by rw [hdv, map_zero])⟩
    obtain ⟨f, hf1, hf2, hf3⟩ := hZ p Δ (ZMod (p ^ k)) H z hzN hzH hzp g hg j hj1 hj2
    refine ⟨E f, (he Ω x E hE f).2 hf1, ?_, ?_⟩
    · rw [stalk_map_dpow_sub_id hE, hf2, map_zero]
    · rw [stalk_map_dpow_sub_id hE, hf3]
  · intro Ω _ _ x v hv
    obtain ⟨E, hE⟩ := hstk Ω x
    obtain ⟨f, rfl⟩ := E.surjective v
    rw [stalk_map_dpow_sub_id hE, translationDifference_iterate_prime_eq_zero hzp ((he Ω x E hE f).1 hv), map_zero]
  · refine IH _ _ fun Ω _ _ x E hE f => ?_
    rw [isInvariantTorsionFunction_sup_zpowers_iff, ← (he Ω x E hE f)]
    constructor
    · intro h
      refine ⟨fun i => h (some i), E.injective ?_⟩
      have h0 : (stalk _ x).map (dpow (ρ z - 𝟙 F) 1) (E f) = 0 := h none
      rw [d1, stalk_map_action_sub_id hE] at h0
      rw [h0, map_zero]
    · rintro ⟨h1, h2⟩ o
      cases o with
      | none =>
        show (stalk _ x).map (dpow (ρ z - 𝟙 F) 1) (E f) = 0
        rw [d1, stalk_map_action_sub_id hE, h2, map_zero]
      | some i => exact h1 i
end DevissageStep₂
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace TorsionStalkCardinality
open StalkwiseShortExact StalkKernelProduct EndomorphismPowerKernel KernelFiltrationMaps NilpotentFiltrationExact InvariantTorsionFunctions TranslationPadicLift DevissageStep₂
theorem card_tor {p k : ℕ} [hp : Fact p.Prime] (hk : 0 < k) : Nat.card {b : ZMod (p ^ k) // p • b = 0} = p := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have e : p ^ k = p ^ (k - 1) * p := by rw [← pow_succ]; congr 1; omega
  have hz : ((p : ZMod (p ^ k))) ^ k = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  let g : ZMod p → {b : ZMod (p ^ k) // p • b = 0} := fun c => ⟨((p ^ (k - 1) * c.val : ℕ) : ZMod (p ^ k)), by
    rw [nsmul_eq_mul]; push_cast
    rw [← mul_assoc, ← pow_succ', show k - 1 + 1 = k by omega, hz, zero_mul]⟩
  have hg : Function.Bijective g := by
    constructor
    · intro c₁ c₂ h
      have h' := congrArg Subtype.val h
      simp only [g] at h'
      rw [ZMod.natCast_eq_natCast_iff', e, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
        Nat.mod_eq_of_lt (ZMod.val_lt c₁), Nat.mod_eq_of_lt (ZMod.val_lt c₂)] at h'
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) h')
    · rintro ⟨b, hb⟩
      have h1 : p ^ k ∣ p * b.val := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast; rw [ZMod.natCast_zmod_val]; simpa [nsmul_eq_mul] using hb
      have h2 : p ^ (k - 1) ∣ b.val := by
        have e' : p ^ k = p * p ^ (k - 1) := by rw [e, mul_comm]
        exact Nat.dvd_of_mul_dvd_mul_left hp.out.pos ((dvd_of_eq e'.symm).trans h1)
      obtain ⟨c, hc⟩ := h2
      have hcp : c < p := by
        have := ZMod.val_lt b
        rw [hc, e] at this
        exact Nat.lt_of_mul_lt_mul_left this
      refine ⟨(c : ZMod p), Subtype.ext ?_⟩
      simp only [g]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hcp, ← hc, ZMod.natCast_zmod_val]
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_zmod]
variable {p k : ℕ} {Y : SmallScheme₂} {Δ : Type} [Group Δ] {F : Sh (ZMod (p ^ k)) Y} {ρ : Δ → (F ⟶ F)}
theorem stalk_map_const_smul_id {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Sp Ω ⟶ Y) (w) :
    (stalk _ x).map ((cst _ Y).map (ModuleCat.ofHom (p • LinearMap.id : ZMod (p ^ k) →ₗ[ZMod (p ^ k)] ZMod (p ^ k)))) w
      = p • w := by
  have : ModuleCat.ofHom (p • LinearMap.id : ZMod (p ^ k) →ₗ[ZMod (p ^ k)] ZMod (p ^ k)) = p • 𝟙 _ := by
    ext; simp
  rw [this, CategoryTheory.Functor.map_nsmul, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_nsmul,
    CategoryTheory.Functor.map_id]
  simp only [ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply]
theorem base [hp : Fact p.Prime] (hk : 0 < k) (η : one _ Y ⟶ F)
    (hstk : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Y), RegularStalkData F ρ η x) (Pr : D (ZMod (p ^ k)) Y → Prop)
    (hiso : ∀ (K L : D (ZMod (p ^ k)) Y) (a : DerivedArrowOver (𝟙 Y) 0 K L), a.IsCartesianOfDegree → Pr L → Pr K)
    (hcst : ∀ N : ModuleCat.{0} (ZMod (p ^ k)), Nat.card N = p → Pr ((singleTerm₂ _ Y).obj ((cst _ Y).obj N))) :
    QdH ρ Pr ⊤ := by
  intro I _ e he
  let f0 := ModuleCat.ofHom (p • LinearMap.id : ZMod (p ^ k) →ₗ[ZMod (p ^ k)] ZMod (p ^ k))
  have hN : Nat.card (↑(kernel f0 : ModuleCat.{0} (ZMod (p ^ k)))) = p := by
    exact (Nat.card_congr (((ModuleCat.kernelIsoKer f0).toLinearEquiv.toEquiv).trans
      (Equiv.subtypeEquivRight fun b => by simp [f0, LinearMap.mem_ker]))).trans (card_tor hk)
  have hK0 : Pr ((singleTerm₂ _ Y).obj (kernel ((cst _ Y).map f0))) :=
    hiso _ _ (DerivedArrowOver.ofD₀ ((singleTerm₂ _ Y).map (PreservesKernel.iso (cst _ Y) f0).hom)) ((DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance)
      (hcst _ hN)
  have hK : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Y) (u : (stalk _ x).obj (one _ Y)),
      Function.Bijective (fun a : ZMod (p ^ k) => a • u) → ∀ v, ∃ a : ZMod (p ^ k), p • a = 0 ∧
        (stalk _ x).map (kernel.ι ((cst _ Y).map f0)) v = a • u := by
    intro Ω _ _ x u hu v
    obtain ⟨a, ha⟩ := hu.2 ((stalk _ x).map (kernel.ι ((cst _ Y).map f0)) v)
    refine ⟨a, hu.1 ?_, ha.symm⟩
    simp only
    have h0 := stalk_map_const_smul_id x ((stalk _ x).map (kernel.ι ((cst _ Y).map f0)) v)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, kernel.condition, Functor.map_zero] at h0
    have ha' : a • u = (stalk _ x).map (kernel.ι ((cst _ Y).map f0)) v := ha
    rw [smul_assoc, ha', ← h0, zero_smul]; rfl
  let m : kernel ((cst _ Y).map f0) ⟶ kernel (Pi.lift e) := kernel.lift _ (kernel.ι _ ≫ η)
    (eq_zero_of_stalk_map_eq_zero _ fun Ω _ _ x v => by
      obtain ⟨E, u, hE, hu, hη⟩ := hstk Ω x
      obtain ⟨a, hpa, ha⟩ := hK Ω x u hu v
      simp only [Functor.map_comp, ConcreteCategory.comp_apply]
      rw [ha, hη]
      refine (stalk_map_pi_lift_eq_zero_iff x _ _).2 ((he Ω x E hE _).2 ⟨?_, fun _ _ _ => rfl⟩)
      funext γ; simp [hpa])
  have hm : m ≫ kernel.ι _ = kernel.ι _ ≫ η := kernel.lift_ι _ _ _
  have : IsIso m := isIso_of_bij _ fun Ω _ _ x => by
    obtain ⟨E, u, hE, hu, hη⟩ := hstk Ω x
    have key : ∀ v, (stalk _ x).map (kernel.ι (Pi.lift e)) ((stalk _ x).map m v) =
        (stalk _ x).map η ((stalk _ x).map (kernel.ι ((cst _ Y).map f0)) v) := by
      intro v
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hm, Functor.map_comp, ConcreteCategory.comp_apply]
    constructor
    · intro v₁ v₂ h
      have h' := congrArg ((stalk _ x).map (kernel.ι (Pi.lift e))) h
      obtain ⟨a₁, -, ha₁⟩ := hK Ω x u hu v₁
      obtain ⟨a₂, -, ha₂⟩ := hK Ω x u hu v₂
      rw [key, key, ha₁, ha₂, hη, hη] at h'
      have h3 := congrFun (E.injective h') 1
      apply (stalk_kernel_injective_and_exact x _).1
      rw [ha₁, ha₂, show a₁ = a₂ from h3]
    · intro c
      set w := (stalk _ x).map (kernel.ι (Pi.lift e)) c
      obtain ⟨f, hf⟩ := E.surjective w
      have hP := (he Ω x E hE f).1 (by rw [hf]; exact (mem_range_stalk_kernel_iff e x w).1 ⟨c, rfl⟩)
      have hfc : f = fun _ => f 1 := funext fun γ => by simpa using hP.2 γ trivial 1
      obtain ⟨v, hv⟩ := (stalk_kernel_injective_and_exact x ((cst _ Y).map f0)).2 (f 1 • u) (by
        rw [stalk_map_const_smul_id, ← smul_assoc]
        have := congrFun hP.1 1
        simp only [Pi.smul_apply, Pi.zero_apply] at this
        rw [this, zero_smul])
      refine ⟨v, (stalk_kernel_injective_and_exact x _).1 ?_⟩
      rw [key, hv, hη, ← hfc, hf]
  exact hiso _ _ (DerivedArrowOver.ofD₀ ((singleTerm₂ _ Y).map m)) ((DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance) hK0
end TorsionStalkCardinality
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace DevissageOfLift
open StalkwiseShortExact StalkKernelProduct EndomorphismPowerKernel KernelFiltrationMaps NilpotentFiltrationExact InvariantTorsionFunctions TranslationPadicLift DevissageStep₂ TorsionStalkCardinality
theorem pGroupSheafDevissage_of_zlift (hZ : InvariantTorsionFunctionLifting) : PGroupSheafDevissage := by
  intro p k Y Δ _ _ hp hk hΔ F ρ η _ _ hstk Pr hiso hext hcst
  haveI : Fact p.Prime := ⟨hp⟩
  have hstk' : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Y), ∃ E, IsEquivariantStalkEquiv ρ x E := fun Ω _ _ x => by
    obtain ⟨E, _, hE, _⟩ := hstk Ω x
    exact ⟨E, hE⟩
  haveI : Finite (Subgroup Δ) := Finite.of_injective (fun H : Subgroup Δ => (H : Set Δ)) SetLike.coe_injective
  have hQ : ∀ H : Subgroup Δ, QdH ρ Pr H := by
    intro H
    induction H using WellFoundedGT.induction with
    | _ H IH =>
      by_cases hH : H = ⊤
      · subst hH; exact base hk η hstk Pr hiso hcst
      · obtain ⟨z, hzN, hzH, hzp⟩ := exists_z hΔ hH
        refine step hZ Pr hiso hext hstk' hzN hzH hzp (IH _ (lt_of_le_of_ne le_sup_left fun h => hzH ?_))
        rw [h]; exact Subgroup.mem_sup_right (Subgroup.mem_zpowers z)
  let e0 : Empty → (F ⟶ F) := fun i => i.elim
  have d1 : dpow (p • 𝟙 F) 1 = p • 𝟙 F := Category.id_comp _
  have hK : Pr ((singleTerm₂ _ Y).obj (kernel (Pi.lift e0))) := by
    refine filt (d := p • 𝟙 F) (e := e0) Pr hiso hext (n := k) hk (fun _ _ _ _ _ _ i => i.elim) ?_ ?_ ?_
    · intro Ω _ _ x j _ hj2 v _ hdv
      obtain ⟨E, hE⟩ := hstk' Ω x
      obtain ⟨g, rfl⟩ := E.surjective v
      rw [← d1, stalk_map_dpow_nsmul_id, pow_one] at hdv
      have hpg : p • g = 0 := E.injective (by rw [hdv, map_zero])
      choose f hf using fun γ => padic_lift (g γ) (by simpa using congrFun hpg γ) j hj2
      refine ⟨E f, fun i => i.elim, ?_, ?_⟩
      · rw [stalk_map_dpow_nsmul_id, show p ^ (j + 1) • f = 0 from funext fun γ => (hf γ).1, map_zero]
      · rw [stalk_map_dpow_nsmul_id, show p ^ j • f = g from funext fun γ => (hf γ).2]
    · intro Ω _ _ x v _
      obtain ⟨E, hE⟩ := hstk' Ω x
      obtain ⟨f, rfl⟩ := E.surjective v
      rw [stalk_map_dpow_nsmul_id]
      have : p ^ k • f = 0 := funext fun γ => by
        simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_self,
          zero_mul]
      rw [this, map_zero]
    · refine hQ ⊥ _ _ fun Ω _ _ x E hE f => ?_
      constructor
      · intro h
        have h0 : (stalk _ x).map (dpow (p • 𝟙 F) 1) (E f) = 0 := h none
        rw [stalk_map_dpow_nsmul_id, pow_one] at h0
        exact ⟨E.injective (by rw [h0, map_zero]), fun g hg γ => by
          rw [Subgroup.mem_bot.1 hg, one_mul]⟩
      · rintro ⟨h1, -⟩ o
        cases o with
        | none =>
          show (stalk _ x).map (dpow (p • 𝟙 F) 1) (E f) = 0
          rw [stalk_map_dpow_nsmul_id, pow_one, h1, map_zero]
        | some i => exact i.elim
  have : IsIso (kernel.ι (Pi.lift e0)) := isIso_of_bij _ fun Ω _ _ x =>
    ⟨(stalk_kernel_injective_and_exact x _).1, fun v => (stalk_kernel_injective_and_exact x _).2 v ((stalk_map_pi_lift_eq_zero_iff x _ v).2 fun i => i.elim)⟩
  exact hiso _ _ (DerivedArrowOver.ofD₀ ((singleTerm₂ _ Y).map (kernel.ι (Pi.lift e0)))) ((DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance) hK
end DevissageOfLift
theorem galoisPushforwardDevissage_of_zlift (hG : GaloisPushforwardStalk) (hZ : TranslationPadicLift.InvariantTorsionFunctionLifting) : GaloisPushforwardDevissage :=
  galoisPushforwardDevissage_of_halves hG (DevissageOfLift.pGroupSheafDevissage_of_zlift hZ)
end NearbyCycles
end
end
section
namespace NearbyCycles
theorem galoisPushforwardDevissage_holds : GaloisPushforwardDevissage := galoisPushforwardDevissage_of_zlift galStk TranslationDifferenceLift.zlift
end NearbyCycles
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
open EtaleDuality.LiftPullbackSquare
theorem spreadPhi : SpreadPhi := by
  intro p hp R _ _ ψ hψ X U f hf j _ n _
  have : Fact p.Prime := ⟨hp⟩
  have := EtaleDuality.coef_zmod_prime p
  have hpK : (p : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨R', _, _, ι, ψ', hψ', hcomp, hpR', hζ, ⟨N₀, hN₀, lift⟩, units⟩ := AdjoinedRingGenerators.ext_ring ψ p hp
  obtain ⟨X', aX1, f', sqX'⟩ := exists_scheme_isPullback f (specMapOfRingHom₂ ι)
  obtain ⟨U', aU1, fU', sqU'⟩ := exists_scheme_isPullback (j ≫ f) (specMapOfRingHom₂ ι)
  obtain ⟨j', sqj', wj'⟩ := lift_sq sqU' sqX'
  have : IsOpenImmersion j' := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqj'.flip ‹_›
  have hf' : IsProj f' := hf.bc ι sqX'
  have := hf'.isProper
  have : IsQuasiCompactSeparated X' := IsQuasiCompactSeparated.of_hom f'
  have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian f'
  have : IsNoetherian X' := {}
  have : CompactSpace U' := by
    have h1 : IsCompact (Set.range j') := TopologicalSpace.NoetherianSpace.isCompact _
    exact isCompact_univ_iff.1 (j'.isOpenEmbedding.isCompact_iff.2 (by simpa using h1))
  have hsm := smoothOfRelativeDimension_isStableUnderBaseChange.{0} (n := n)
  have : SmoothOfRelativeDimension n fU' := hsm.of_isPullback sqU' ‹_›
  have : SmoothOfRelativeDimension n (j' ≫ f') := by rw [wj']; infer_instance
  obtain ⟨J, e₀, he, hge, hle⟩ := exists_isExt0 j' (done (ZMod p) U')
  have : J.IsGE 0 := hge 0 inferInstance
  have : J.IsLE 0 := hle 0 inferInstance
  have hJ : EtaleDuality.IsConstructibleComplex J := (EtaleDuality.cd (ZMod p)).ext0 j' e₀ he ((EtaleDuality.cd (ZMod p)).done U')
  obtain ⟨r₁, hr₁, H⟩ := EtaleDuality.localRing_cohomology_eq_generic (ZMod p) p R' (AlgebraicClosure ℚ) ψ' hψ' hpR' hζ f' hf' J hJ
  obtain ⟨N₁, hN₁, hu₁⟩ := units r₁ hr₁
  obtain ⟨r₂, hr₂, S⟩ := EtaleDuality.mainS (ZMod p) p R (AlgebraicClosure ℚ) ψ hψ hpK f hf j n
  refine ⟨((N₀ * N₁ : ℤ) : R) * r₂, ?_, ?_⟩
  · intro h0
    have h1 := congrArg ψ h0
    rw [map_mul, map_intCast, map_zero] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact mul_ne_zero hN₀ hN₁ (Int.cast_eq_zero.1 h2)
    · exact hr₂ (hψ (h2.trans (map_zero ψ).symm))
  intro 𝒪 _ ρ hρ hu A a sqA
  rw [map_mul, map_intCast] at hu
  have hu₀₁ := isUnit_of_mul_isUnit_left hu
  have hu₂ := isUnit_of_mul_isUnit_right hu
  rw [Int.cast_mul] at hu₀₁
  obtain ⟨ρ', hρι, hρ'⟩ := lift 𝒪 ρ hρ (isUnit_of_mul_isUnit_left hu₀₁)
  have hr₁u := hu₁ 𝒪 ρ' hρ' (isUnit_of_mul_isUnit_right hu₀₁)
  have hρK : (algebraMap 𝒪 (AlgebraicClosure ℚ)).comp ρ = ψ := hρ
  have hρK' : (algebraMap 𝒪 (AlgebraicClosure ℚ)).comp ρ' = ψ' := hρ'
  obtain ⟨hlO, hpush, hinj⟩ := S 𝒪 ρ hρK hu₂ a A.f sqA A.g A.fe A.sqe A.i A.fs A.sqs
  have hspm : specMapOfRingHom₂ ρ' ≫ specMapOfRingHom₂ ι = specMapOfRingHom₂ ρ := by rw [spm_comp_spm, hρι]
  have sqA' : IsPullback (sqU'.lift a (A.f ≫ specMapOfRingHom₂ ρ') (by rw [Category.assoc, hspm, sqA.w])) A.f fU' (specMapOfRingHom₂ ρ') :=
    IsPullback.of_right (by rw [sqU'.lift_fst, hspm]; exact sqA) (sqU'.lift_snd _ _ _) sqU'
  have sqA'' : IsPullback (sqU'.lift a (A.f ≫ specMapOfRingHom₂ ρ') (by rw [Category.assoc, hspm, sqA.w])) A.f (j' ≫ f')
      (specMapOfRingHom₂ ρ') := by rw [wj']; exact sqA'
  intro b
  exact BijectiveOverExtension.bij_over (EtaleDuality.fin (ZMod p) p) (EtaleDuality.cd (ZMod p)) hpK f' hf' j' n he hJ 𝒪 ρ' (H 𝒪 ρ' hρK' hr₁u)
    _ A.f sqA'' A.g A.fe A.sqe A.i A.fs A.sqs hlO hpush hinj b
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PullbackIsoBijective
variable {Λ : Type} [CommRing Λ]

theorem pullback_cohomology_bijective_of_iso {X Y : SmallScheme₂} (e : X ≅ Y) (b : ℤ) : Function.Bijective (puL Λ e.hom b) := by
  refine Function.bijective_iff_has_inverse.2 ⟨puL Λ e.inv b, fun x => ?_, fun y => ?_⟩
  · rw [← puL_comp', e.inv_hom_id, puL_id']
  · rw [← puL_comp', e.hom_inv_id, puL_id']

theorem isPullback_iso {As M X S T : SmallScheme₂} {i : As ⟶ M} {fs : As ⟶ T} {f : M ⟶ S} {g : T ⟶ S}
    (h : IsPullback i fs f g) (e : M ≅ X) (f' : X ⟶ S) (he : e.hom ≫ f' = f) :
    IsPullback (i ≫ e.hom) fs f' g :=
  h.of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp [he]) (by simp)

end PullbackIsoBijective

open PullbackIsoBijective MiddleDegreeVanishing IntegralModel₂ in
theorem spcMdl : SpecialisationForSmoothModel := by
  intro O K _ _ _ _ n Λ _ A M e he hA As i fs h b
  have h' : IsPullback (i ≫ e.hom) fs A.f (specMapOfRingHom₂ (residue O)) := isPullback_iso h e A.f he
  let φ : As ≅ A.Xs := h'.isoIsPullback _ _ A.sqs
  have hi : i = φ.hom ≫ A.i ≫ e.inv := by
    rw [← Category.assoc, IsPullback.isoIsPullback_hom_fst, Category.assoc, e.hom_inv_id, Category.comp_id]
  have hc : ⇑(puL Λ i b) = puL Λ φ.hom b ∘ puL Λ A.i b ∘ puL Λ e.inv b := by
    funext x
    rw [hi, Function.comp_apply, Function.comp_apply, puL_comp', puL_comp']
  rw [hc]
  exact (pullback_cohomology_bijective_of_iso φ b).1.comp ((hA b).1.comp (pullback_cohomology_bijective_of_iso e.symm b).1)

end NearbyCycles
end
end
section
noncomputable section
namespace NearbyCycles
theorem spcDeep_holds : SpecialisationAtGaloisLevel := spcDeep galoisPushforwardDevissage_holds cohomologyCoefficientChange_holds
theorem extFin_all : ExtFin := extFin_holds galoisPushforwardDevissage_holds derivedCoefficientChange_holds
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [CommRing Λ] (l : ℕ)
theorem modEx_main {k : ℕ} [Coef Λ l k] (hPc : PieceCalculus Λ) (hMd : ModelProperties Λ l) (hD : OpDef Λ l) (hG : OperatorDiagonal Λ l) : ModEx Λ l :=
  modEx_of Λ l (blowupModificationExistsUniversal_of Λ l (affineBlowupFlatPartUniversal_holds Λ l)) (modificationOverProperties_holds Λ l k hPc hMd hD hG) (fibCl2 Λ l hMd)
theorem modificationLimitVanishing_main {k : ℕ} [Coef Λ l k] (hPc : PieceCalculus Λ) (hMd : ModelProperties Λ l) (hD : OpDef Λ l) (hG : OperatorDiagonal Λ l)
    (hC : ChartV Λ l) (hY : StrictStalkColimitOfCharts Λ l) : ModificationLimitVanishing Λ l :=
  modificationLimitVanishing_of_stalks hPc hMd (modificationOverProperties_holds Λ l k hPc hMd hD hG) (fibCl2 Λ l hMd) (modificationPullbackUnique_holds Λ l k hPc hMd hD hG) (ovTop Λ l) (stkGl Λ)
    (stalkColimitOfSystem_of_charts (stkGl Λ) hPc hMd (modificationOverProperties_holds Λ l k hPc hMd hD hG) hC hY)
    (twEx_of Λ l (blowupModificationExistsUniversal_of Λ l (affineBlowupFlatPartUniversal_holds Λ l)) (modificationOverProperties_holds Λ l k hPc hMd hD hG))
theorem uniformStrictGrowth_holds : UniformStrictGrowth l := uniform_strict_growth_degree l
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
variable (Λ : Type) [CommRing Λ] (l : ℕ) {k : ℕ} [Coef Λ l k]
include k
theorem modExM : ModEx Λ l := modEx_main Λ l (k := k) (pcApi Λ) (mdApi Λ l) (opDefM Λ l) (operatorDiagonal_holds Λ l)
theorem middleDegreeVanishing_holds : PzV Λ l := pzV_main Λ l k (pcApi Λ) (mdApi Λ l) (modExM Λ l (k := k))
theorem uniformAbstractVanishing_of_modificationLimitVanishing (hK : ModificationLimitVanishing Λ l) (hR : LimitOperatorReducedCountVariant Λ l) (hS : ShK Λ l) : UniformAbstractVanishing Λ l :=
  uniformAbstractVanishing_of_nearbyCycleOperatorFacts Λ (k := k) ⟨pcApi Λ, mdApi Λ l, gcExM Λ l, opDefM Λ l, opCompM Λ l, opLinM Λ l, opZeroM Λ l, operatorDiagonal_holds Λ l, opGenM Λ l,
    modExM Λ l (k := k), uniformStrictGrowth_holds l, middleDegreeVanishing_holds Λ l (k := k), hK, hR, hS⟩
omit Λ k in
theorem extRotM : ExtRot l := extRot l fun Λ _ _ _ => mdApi Λ l
omit Λ l k in
theorem coef_zmod_prime_pow₂ (p k : ℕ) (hp : p.Prime) (hk : 0 < k) : Coef (ZMod (p ^ k)) p k := ⟨hp, hk, ⟨RingEquiv.refl _⟩⟩
end NearbyCycles
end
end
