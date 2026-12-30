import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.ProperBaseChange
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.NearbyCyclesUnit
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.IntegralPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.EichlerShimura.RelativeFrobenius
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace EichlerShimuraIwahori
namespace CorrespondenceClosedImmersion
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing ResidueFrobeniusLeg
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A : IntegralModel₂ O K} {s : TruncationPiece A.M} {p : ℕ} (r : ℕ) (hp : p.Prime) (hm : (p : O) ∈ maximalIdeal O) (θ : V.SemilinearAutomorphism A)
theorem cl_leg (hF : θ.Fr p r) :
    IsClosedImmersion (pullback.lift (frobeniusTwistLeg r hp hm θ) (iota A s) (frobeniusTwistLeg_comp_structureMap r hp hm θ hF)) := by
  have : IsClosedImmersion (pullback.lift (frobeniusTwistLeg r hp hm θ) (iota A s) (frobeniusTwistLeg_comp_structureMap r hp hm θ hF) ≫ pullback.snd A.f A.f) := by
    rw [pullback.lift_snd]; infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.snd A.f A.f)
theorem properBaseChange_iota (Λ : Type) [CommRing Λ] : UniversalPushforwardBaseChange Λ (iota A s) := by
  intro X₁ S₁ S' _ _ p₁ a b H g
  have : IsIntegralHom p₁ := MorphismProperty.of_isPullback H inferInstance
  exact baseChangeAlong_integral p₁ g
theorem pre_F (h : s.pre θ.τ = s) : θ.τ.base ⁻¹' s.F = s.F := congrArg TruncationPiece.F h
theorem pre_Y (h : s.pre θ.τ = s) : θ.τ.base ⁻¹' (s.Y : Set A.M) = s.Y := by
  have := congrArg (fun s' : TruncationPiece A.M => (s'.Y : Set A.M)) h
  exact this
theorem pre_T (h : s.pre θ.τ = s) : θ.τ.base ⁻¹' s.t.T = s.t.T := congrArg (fun s' : TruncationPiece A.M => s'.t.T) h
theorem pre_T' (h : s.pre θ.τ = s) : θ.τ.base ⁻¹' s.t.T' = s.t.T' := congrArg (fun s' : TruncationPiece A.M => s'.t.T') h
theorem mem_z (z : cutSubscheme A s) : iota A s z ∈ s.t.T ∪ (s.Y : Set A.M)ᶜ := by
  have h : (cutSubschemeIncl A s).base z ∈ Set.range (cutSubschemeIncl A s).base := ⟨z, rfl⟩
  rw [range_cutSubschemeIncl] at h
  exact h
theorem adF_leg (h : s.pre θ.τ = s) (z : cutSubscheme A s) (hz : iota A s z ∈ s.F) : frobeniusTwistLeg r hp hm θ z ∈ s.F := by
  rw [frobeniusTwistLeg_apply, ← Set.mem_preimage, pre_F θ h]; exact hz
theorem iota_mem_and_frobeniusTwistLeg_mem (h : s.pre θ.τ = s) (z : cutSubscheme A s) (hY : iota A s z ∈ (s.Y : Set A.M)) (hF : frobeniusTwistLeg r hp hm θ z ∉ s.F) :
    iota A s z ∈ s.t.T ∧ frobeniusTwistLeg r hp hm θ z ∈ (s.Y : Set A.M) ∧ frobeniusTwistLeg r hp hm θ z ∈ s.t.T ∧
      (iota A s z ∈ s.t.T' → frobeniusTwistLeg r hp hm θ z ∈ s.t.T') := by
  have hT : iota A s z ∈ s.t.T := (mem_z z).resolve_right (fun h' => h' hY)
  refine ⟨hT, ?_, ?_, fun h' => ?_⟩
  · rw [frobeniusTwistLeg_apply, ← Set.mem_preimage, pre_Y θ h]; exact hY
  · rw [frobeniusTwistLeg_apply, ← Set.mem_preimage, pre_T θ h]; exact hT
  · rw [frobeniusTwistLeg_apply, ← Set.mem_preimage, pre_T' θ h]; exact h'
theorem fin_leg (x : A.SpecialFibrePoints₂) : Finite {a : Sp (ResidueField O) ⟶ cutSubscheme A s // a ≫ iota A s = x.1 ∧
    frobeniusTwistLeg r hp hm θ (a (closedPoint _)) ∈ s.L} := by
  have : Subsingleton {a : Sp (ResidueField O) ⟶ cutSubscheme A s // a ≫ iota A s = x.1 ∧
      frobeniusTwistLeg r hp hm θ (a (closedPoint _)) ∈ s.L} :=
    ⟨fun a b => Subtype.ext ((cancel_mono (iota A s)).1 (a.2.1.trans b.2.1.symm))⟩
  infer_instance
theorem range_iota (hT : IsSmoothLocusPiece A s) (x : A.M) (hx : x ∈ s.t.T ∪ (s.Y : Set A.M)ᶜ) : x ∈ Set.range (iota A s).base := by
  have hsp : x ∈ A.sp := by
    rcases hx with hx | hx
    · exact hT.2.2.1 hx
    · by_contra h; exact hx (hT.2.1 h)
  obtain ⟨y, hy⟩ := GenericPartReduction.structureMap_mem_range_residue A x hsp
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := A.f) (g := specMapOfRingHom₂ (residue O)) x y hy.symm
  have hmem : z ∈ Set.range (cutSubschemeIncl A s).base := by
    rw [range_cutSubschemeIncl, Set.mem_preimage]; show (specialFibreIncl A).base z ∈ s.t.T ∪ (s.Y : Set A.M)ᶜ; rw [hz]; exact hx
  obtain ⟨w, hw⟩ := hmem
  exact ⟨w, by show (specialFibreIncl A) ((cutSubschemeIncl A s) w) = x; rw [hw, hz]⟩
theorem van_off {Λ : Type} [CommRing Λ] (hP : PieceCalculus Λ) (hT : IsSmoothLocusPiece A s) (hK : Bdd (A.Ψ Λ)) :
    VanOn (s.ob (A.Ψ Λ)) (Set.range (iota A s).base)ᶜ := by
  refine PieceBoundedVanishing.van_mono (S := (Set.range (iota A s).base)ᶜ) (CutVanishingPush.vanOn_ob_inter_compl hP s hK) ?_
  intro x (hx : x ∉ Set.range (iota A s).base)
  by_contra (h : ¬ (x ∈ (s.Y : Set A.M) ∩ s.t.Tᶜ))
  apply hx
  apply range_iota hT
  by_cases hY : x ∈ (s.Y : Set A.M)
  · left; by_contra hT'; exact h ⟨hY, hT'⟩
  · right; exact hY
end CorrespondenceClosedImmersion
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace EichlerShimuraIwahori
namespace FrobeniusLegTarget
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing ResidueFrobeniusLeg CorrespondenceClosedImmersion
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A : IntegralModel₂ O K} {s : TruncationPiece A.M}
theorem lift_C (x : A.SpecialFibrePoints₂) (hx : x.pt ∈ s.t.T ∪ (s.Y : Set A.M)ᶜ) : ∃ a : Sp (ResidueField O) ⟶ cutSubscheme A s, a ≫ iota A s = x.1 := by
  let b : Sp (ResidueField O) ⟶ spFib A := pullback.lift x.1 (𝟙 _) (by rw [x.2, Category.id_comp])
  have hb1 : b ≫ specialFibreIncl A = x.1 := pullback.lift_fst _ _ _
  have hb : b (closedPoint _) ∈ (zCut A s : Set (spFib A)) := by
    show (specialFibreIncl A).base (b (closedPoint _)) ∈ s.t.T ∪ (s.Y : Set A.M)ᶜ
    have : (specialFibreIncl A).base (b (closedPoint _)) = x.pt := by
      show (b ≫ specialFibreIncl A) (closedPoint _) = _; rw [hb1]; rfl
    rw [this]; exact hx
  obtain ⟨a, ha⟩ := NearbyCycles.klift (spFib A) (zCut A s) (ResidueField O) b hb
  exact ⟨a, by show a ≫ cutSubschemeIncl A s ≫ specialFibreIncl A = x.1; rw [← Category.assoc, ha, hb1]⟩
variable {p : ℕ} (r : ℕ) (hp : p.Prime) (hm : (p : O) ∈ maximalIdeal O)
theorem frob_residueField_eq_specMap_symm (σ : O ≃+* O) (hF : ∀ a : O, σ a ^ p ^ r - a ∈ maximalIdeal O) :
    frob (Sp (ResidueField O)) p r hp (natCast_residueField_eq_zero hm) = specMapOfRingHom₂ (ResidueField.mapEquiv σ.symm).toRingHom := by
  rw [← Spec.map_preimage (frob (Sp (ResidueField O)) p r hp (natCast_residueField_eq_zero hm))]
  congr 1
  ext y
  obtain ⟨a, rfl⟩ := residue_surjective y
  change (Spec.preimage (frob (Sp (ResidueField O)) p r hp (natCast_residueField_eq_zero hm))).hom (residue O a) =
    ResidueField.mapEquiv σ.symm (residue O a)
  rw [frob_k hp hm, ResidueField.mapEquiv_apply, ResidueField.map_residue, ← map_pow]
  refine ((residue_eq_zero_iff _).2 ?_ |> sub_eq_zero.1)
  have := hF (σ.symm a)
  rw [RingEquiv.apply_symm_apply] at this
  simpa using this
theorem frob_comp_point_eq_comp_cutFrobenius (a : Sp (ResidueField O) ⟶ cutSubscheme A s) :
    frob (Sp (ResidueField O)) p r hp (natCast_residueField_eq_zero hm) ≫ a = a ≫ cutFrobenius r hp hm :=
  frob_sq _ _ _ (p ^ r) (frob_pt _ p r hp _) (frob_pt _ p r hp _) (frob_appLE _ p r hp _) (frob_appLE _ p r hp _)
theorem tgt_leg (θ : V.SemilinearAutomorphism A) (hF : θ.Fr p r) (x : A.SpecialFibrePoints₂) (a : Sp (ResidueField O) ⟶ cutSubscheme A s)
    (ha : a ≫ iota A s = x.1) :
    a ≫ frobeniusTwistLeg r hF.1 hF.2.1 θ = specMapOfRingHom₂ (ResidueField.mapEquiv θ.σ.symm).toRingHom ≫ x.1 ≫ θ.τ := by
  have e := frob_comp_point_eq_comp_cutFrobenius r hF.1 hF.2.1 a
  have e2 : a ≫ frobeniusTwistLeg r hF.1 hF.2.1 θ = (a ≫ cutFrobenius r hF.1 hF.2.1) ≫ iota A s ≫ θ.τ := by
    simp only [frobeniusTwistLeg, Category.assoc]
  rw [e2, ← e, Category.assoc, ← Category.assoc a (iota A s) θ.τ, ha, frob_residueField_eq_specMap_symm (K := K) r hF.1 hF.2.1 θ.σ hF.2.2]
end FrobeniusLegTarget
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace EichlerShimuraIwahori
namespace FrobeniusArrowPoint
open FrobeniusArrowDerived FrobeniusNatTransEtale FrobeniusArrowComposition
variable {Λ : Type} [CommRing Λ]
theorem frobeniusArrow_constant {X : SmallScheme₂} (Fr : X ⟶ X) (β : pb Λ (𝟙 X) ⟶ pb Λ Fr) [IsIso β]
    (hβ : ∀ N, β.app ((cst Λ X).obj N) ≫ (constantSheafPullbackIso Λ Fr).hom.app N = (constantSheafPullbackIso Λ (𝟙 X)).hom.app N) :
    frobeniusArrow Fr β (done Λ X) = DerivedArrowOver.u Fr := by
  have h := relativeFrobenius_single_constantSheaf Fr β hβ (ModuleCat.of Λ Λ)
  have h' : inv ((dNat β).app (done Λ X)) ≫ (derivedPullbackIdIso Λ X).hom.app (done Λ X) =
      ((pb Λ Fr).mapDerivedCategorySingleFunctor 0).hom.app (one Λ X) ≫
        (singleTerm₂ Λ X).map ((constantSheafPullbackIso Λ Fr).hom.app (ModuleCat.of Λ Λ)) := by
    rw [IsIso.inv_comp_eq]; exact h.symm
  show DerivedArrowOver.mk (ShiftedHom.mk₀ 0 rfl _) = DerivedArrowOver.mk (ShiftedHom.mk₀ 0 rfl _)
  rw [h']
theorem schemeFrobeniusArrow_comp_point {X Y : SmallScheme₂} {p : ℕ} (r : ℕ) (hp : p.Prime) (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0)
    (a : Y ⟶ X) (G : Y ⟶ X) (h1 : a ≫ frob X p r hp hX = G) (h2 : frob Y p r hp hY ≫ a = G) {K : D Λ X}
    (e : DerivedArrowOver a 0 (done Λ Y) K) :
    e.comp (schemeFrobeniusArrow Λ r hp hX K) G 0 h1 = (DerivedArrowOver.u (frob Y p r hp hY)).comp e G 0 h2 := by
  have iX : IsIso (pullbackIdToPullbackFrobenius (Λ := Λ) (frob X p r hp hX) (fun V => frob V.left p r hp (natCast_etale_eq_zero hX V)) (frobNat r hp hX) (frobSq r hp hX)) :=
    betaF_iso Λ r hp hX
  have iY : IsIso (pullbackIdToPullbackFrobenius (Λ := Λ) (frob Y p r hp hY) (fun V => frob V.left p r hp (natCast_etale_eq_zero hY V)) (frobNat r hp hY) (frobSq r hp hY)) :=
    betaF_iso Λ r hp hY
  have hgΦ : ∀ V : X.Etale, frob ((bcE a).obj V).left p r hp (natCast_etale_eq_zero hY ((bcE a).obj V)) ≫ etaleBaseChangeFst a V =
      etaleBaseChangeFst a V ≫ frob V.left p r hp (natCast_etale_eq_zero hX V) := fun V =>
    frob_sq _ _ _ (p ^ r) (frob_pt _ p r hp _) (frob_pt _ p r hp _) (frob_appLE _ p r hp _) (frob_appLE _ p r hp _)
  have := comp_frobeniusArrow a (frob X p r hp hX) (frob Y p r hp hY) G h1 h2 _ _ (frobNat r hp hX) (frobSq r hp hX) (frobNat r hp hY)
    (frobSq r hp hY) hgΦ e
  rw [frobeniusArrow_constant (frob Y p r hp hY) (pullbackIdToPullbackFrobenius (Λ := Λ) (frob Y p r hp hY) (fun V => frob V.left p r hp (natCast_etale_eq_zero hY V))
    (frobNat r hp hY) (frobSq r hp hY)) (relativeFrobeniusSheafMap_constant Λ r hp hY)] at this
  exact this
end FrobeniusArrowPoint
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace EichlerShimuraIwahori
namespace FrobeniusCorrespondenceArrows
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing ResidueFrobeniusLeg CorrespondenceClosedImmersion FrobeniusNatTransEtale
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A : IntegralModel₂ O K} (s : TruncationPiece A.M) {p : ℕ} (r : ℕ) (hp : p.Prime) (hm : (p : O) ∈ maximalIdeal O) (θ : V.SemilinearAutomorphism A)
  (Λ : Type) [CommRing Λ]
abbrev nearbyCyclesPiece : D Λ A.M := s.ob (A.Ψ Λ)
abbrev xCut : D Λ (cutSubscheme A s) := (derivedEtalePullback Λ (iota A s)).obj (nearbyCyclesPiece s Λ)
abbrev cWPull : D Λ (cutSubscheme A s) := (derivedEtalePullback Λ (frobeniusTwistLeg r hp hm θ)).obj (nearbyCyclesPiece s Λ)
abbrev pPush : D Λ A.M := chosenDerivedPush (iota A s) (cWPull s r hp hm θ Λ)
def twistPullbackArrow : DerivedArrowOver θ.τ 0 (nearbyCyclesPiece s Λ) (nearbyCyclesPiece s Λ) := TruncationPiece.lo s s (psi Λ θ.τ θ.τG θ.w)
def frobeniusArrowCut : DerivedArrowOver (cutFrobenius r hp hm) 0 (xCut s Λ) (xCut s Λ) := schemeFrobeniusArrow Λ r hp (natCast_cut_eq_zero A s hm) (xCut s Λ)
theorem cutFrobenius_comp_iota_comp_eq : (cutFrobenius r hp hm ≫ iota A s) ≫ θ.τ = frobeniusTwistLeg (s := s) r hp hm θ := by
  rw [Category.assoc]; rfl
def bigL : DerivedArrowOver (frobeniusTwistLeg r hp hm θ) 0 (xCut s Λ) (nearbyCyclesPiece s Λ) :=
  ((frobeniusArrowCut s r hp hm Λ).comp (DerivedArrowOver.cartesianArrow (iota A s) (nearbyCyclesPiece s Λ)) (cutFrobenius r hp hm ≫ iota A s) 0 rfl).comp (twistPullbackArrow s θ Λ)
    (frobeniusTwistLeg r hp hm θ) 0 (cutFrobenius_comp_iota_comp_eq s r hp hm θ)
def cartesianFactorArrow : DerivedArrowOver (𝟙 (cutSubscheme A s)) 0 (xCut s Λ) (cWPull s r hp hm θ Λ) :=
  Classical.epsilon fun r' => r'.comp (DerivedArrowOver.cartesianArrow (frobeniusTwistLeg r hp hm θ) (nearbyCyclesPiece s Λ)) (frobeniusTwistLeg r hp hm θ) 0 = bigL s r hp hm θ Λ
theorem cartesianFactorArrow_comp_cart : (cartesianFactorArrow s r hp hm θ Λ).comp (DerivedArrowOver.cartesianArrow (frobeniusTwistLeg r hp hm θ) (nearbyCyclesPiece s Λ)) (frobeniusTwistLeg r hp hm θ) 0 =
    bigL s r hp hm θ Λ := by
  have := ((DerivedArrowOver.cart_isCartesianOfDegree (frobeniusTwistLeg r hp hm θ) (nearbyCyclesPiece s Λ)).bij (𝟙 _) (frobeniusTwistLeg r hp hm θ) (Category.id_comp _) 0 0
    (by simp) (xCut s Λ)).2 (bigL s r hp hm θ Λ)
  exact Classical.epsilon_spec this
def pushforwardCompArrow : DerivedArrowOver (iota A s) 0 (xCut s Λ) (pPush s r hp hm θ Λ) :=
  (cartesianFactorArrow s r hp hm θ Λ).comp (derivedPushArrow (iota A s) (cWPull s r hp hm θ Λ)) (iota A s) 0
def inclusionFactorArrow : DerivedArrowOver (𝟙 A.M) 0 (nearbyCyclesPiece s Λ) (pPush s r hp hm θ Λ) :=
  Classical.epsilon fun v => (DerivedArrowOver.cartesianArrow (iota A s) (nearbyCyclesPiece s Λ)).comp v (iota A s) 0 = pushforwardCompArrow s r hp hm θ Λ
variable {Λ}
theorem isPush_cart_iota (hP : PieceCalculus Λ) (hT : IsSmoothLocusPiece A s) (hK : Bdd (A.Ψ Λ)) : (DerivedArrowOver.cartesianArrow (iota A s) (nearbyCyclesPiece s Λ)).IsPush :=
  DerivedArrowOver.IsCartesianOfDegree.isPush_closed (DerivedArrowOver.cart_isCartesianOfDegree _ _) (van_off hP hT hK)
theorem cart_comp_inclusionFactorArrow (hP : PieceCalculus Λ) (hT : IsSmoothLocusPiece A s) (hK : Bdd (A.Ψ Λ)) :
    (DerivedArrowOver.cartesianArrow (iota A s) (nearbyCyclesPiece s Λ)).comp (inclusionFactorArrow s r hp hm θ Λ) (iota A s) 0 = pushforwardCompArrow s r hp hm θ Λ := by
  have := ((isPush_cart_iota s hP hT hK).bij (𝟙 A.M) (iota A s) (Category.comp_id _) 0 0 (by simp)
    (pPush s r hp hm θ Λ)).2 (pushforwardCompArrow s r hp hm θ Λ)
  exact Classical.epsilon_spec this
end FrobeniusCorrespondenceArrows
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace EichlerShimuraIwahori
namespace FrameHypotheses
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing ResidueFrobeniusLeg CorrespondenceClosedImmersion FrobeniusCorrespondenceArrows FramePrecomposition
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A : IntegralModel₂ O K} (s : TruncationPiece A.M) (θ : V.SemilinearAutomorphism A)
structure FrHyp (Λ : Type) [CommRing Λ] (A : IntegralModel₂ O K) (s : TruncationPiece A.M) (θ : V.SemilinearAutomorphism A) where
  hP : PieceCalculus Λ
  hK : Bdd (A.Ψ Λ)
  hpush : (A.φΨ Λ).IsPush
  psiCompComm : (A.φΨ Λ).comp (psi Λ θ.τ θ.τG θ.w) (A.g ≫ θ.τ) 0 = (DerivedArrowOver.u θ.τG).comp (A.φΨ Λ) (A.g ≫ θ.τ) 0 θ.w
  Y₀ : A.M.Opens
  sm : Smooth (Y₀.ι ≫ A.f)
  hη : ((DerivedArrowOver.cartesianArrow Y₀.ι (A.Ψ Λ)).comp (A.eta Λ) Y₀.ι 0).IsCartesianOfDegree
  hL0 : s.L ⊆ Y₀
  hpre : s.pre θ.τ = s
variable {s θ}
theorem tau_L (hpre : s.pre θ.τ = s) (z : A.M) (hz : z ∈ s.L) : θ.τ z ∈ s.L := by
  obtain ⟨hY, hT, hT'⟩ := hz
  refine ⟨?_, ?_, ?_⟩
  · rw [← Set.mem_preimage, pre_Y θ hpre]; exact hY
  · rw [← Set.mem_preimage, pre_T θ hpre]; exact hT
  · rw [← Set.mem_preimage, pre_T' θ hpre]; exact hT'
theorem fr_at (H : FrHyp Λ A s θ) (y : Sp (ResidueField O) ⟶ A.M) (hy : y (closedPoint _) ∈ s.L) :
    s.IsFr Λ y (s.fr Λ y) := by
  have := (inferInstance : Trait O K).cl'
  have := H.sm
  exact (LiftedPointFrames.fr_spec H.hP s H.hK H.Y₀ H.hη H.hL0 ⟨ResidueField O, y⟩ hy).1
theorem fr_tau (H : FrHyp Λ A s θ) (y : Sp (ResidueField O) ⟶ A.M) (hy : y (closedPoint _) ∈ s.L) :
    s.fr Λ (y ≫ θ.τ) = (s.fr Λ y).comp (twistPullbackArrow s θ Λ) (y ≫ θ.τ) 0 := by
  have := (inferInstance : Trait O K).cl'
  have hy' : (y ≫ θ.τ) (closedPoint _) ∈ s.L := tau_L H.hpre _ hy
  have hLe : s.TruncationPieceLeOver θ.τ s := fun z => ⟨fun h => by rw [← Set.mem_preimage, pre_F θ H.hpre]; exact h,
    fun hY _ => ⟨by show θ.τ z ∈ (s.Y : Set A.M); rw [← Set.mem_preimage, pre_Y θ H.hpre]; exact hY,
      fun h => by rw [← Set.mem_preimage, pre_T θ H.hpre]; exact h,
      fun h => by rw [← Set.mem_preimage, pre_T' θ H.hpre]; exact h⟩⟩
  have hFe : s.F = θ.τ.base ⁻¹' s.F := (pre_F θ H.hpre).symm
  have hYle : s.Y ≤ θ.τ ⁻¹ᵁ s.Y := fun z hz => by
    show z ∈ θ.τ.base ⁻¹' (s.Y : Set A.M); rw [pre_Y θ H.hpre]; exact hz
  have hfrm := PointLiftFrameNaturality.frm_nat θ.τ θ.τG θ.w H.hpush H.hpush H.psiCompComm H.Y₀ H.hη H.Y₀ H.hη y (H.hL0 hy) (H.hL0 hy')
  have h2 := FrameUniquenessNaturality.fr_nat H.hP θ.τ (psi Λ θ.τ θ.τG θ.w) s s hLe hFe hYle H.hK H.hK y (s.fr Λ y) (fr_at H y hy) hfrm
  exact FrameUniquenessNaturality.fr_uniq s ⟨ResidueField O, y ≫ θ.τ⟩ hy'.2.1 _ _ (fr_at H _ hy') h2
theorem fr_field (H : FrHyp Λ A s θ) (h : Sp (ResidueField O) ⟶ Sp (ResidueField O)) (y : Sp (ResidueField O) ⟶ A.M)
    (hy : y (closedPoint _) ∈ s.L) : s.fr Λ (h ≫ y) = (DerivedArrowOver.u h).comp (s.fr Λ y) (h ≫ y) 0 := by
  have := (inferInstance : Trait O K).cl'
  have hy' : (h ≫ y) (closedPoint _) ∈ s.L := by rw [pt_comp]; exact hy
  exact FrameUniquenessNaturality.fr_uniq s ⟨ResidueField O, h ≫ y⟩ hy'.2.1 _ _ (fr_at H _ hy')
    (isFr_pre H.Y₀ H.hη s h y (H.hL0 hy) _ (fr_at H y hy))
end FrameHypotheses
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace EichlerShimuraIwahori
namespace FrobeniusCorrespondenceOperator
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing ResidueFrobeniusLeg CorrespondenceClosedImmersion FrobeniusNatTransEtale FrobeniusCorrespondenceArrows
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A : IntegralModel₂ O K} (s : TruncationPiece A.M) {p : ℕ} (r : ℕ) (θ : V.SemilinearAutomorphism A) (hF : θ.Fr p r)
  {Λ : Type} [CommRing Λ]
def kappa (hpre : s.pre θ.τ = s) (hB : Bdd (nearbyCyclesPiece s Λ)) : CutCohomologicalCorrespondence Λ A A s s where
  C := cutSubscheme A s
  c₁ := frobeniusTwistLeg r hF.1 hF.2.1 θ
  c₂ := iota A s
  o := frobeniusTwistLeg_comp_structureMap r hF.1 hF.2.1 θ hF
  cl := cl_leg r hF.1 hF.2.1 θ hF
  pbc := properBaseChange_iota Λ
  P := pPush s r hF.1 hF.2.1 θ Λ
  φ := derivedPushArrow _ _
  hφ := derivedPushArrow_push _ ((DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hB)
  u := inclusionFactorArrow s r hF.1 hF.2.1 θ Λ
  adF := adF_leg r hF.1 hF.2.1 θ hpre
  adY := iota_mem_and_frobeniusTwistLeg_mem r hF.1 hF.2.1 θ hpre
  fin := fun x _ => fin_leg r hF.1 hF.2.1 θ x
theorem isOp (hpre : s.pre θ.τ = s) (hB : Bdd (nearbyCyclesPiece s Λ)) (hP : PieceCalculus Λ) (hT : IsSmoothLocusPiece A s) (hK : Bdd (A.Ψ Λ))
    (b : ℤ) (y : HS Λ A s b) : (kappa s r θ hF hpre hB).IsOp b y ((twistPullbackArrow s θ Λ).act y b) := by
  obtain ⟨w, hw⟩ := ((kappa s r θ hF hpre hB).hφ.acyc b b (by simp)).2
    ((DerivedArrowOver.cartesianArrow (frobeniusTwistLeg r hF.1 hF.2.1 θ) (nearbyCyclesPiece s Λ)).act y b)
  refine ⟨w, hw, ?_⟩
  apply ((isPush_cart_iota s hP hT hK).acyc b b (by simp)).1
  simp only
  change (DerivedArrowOver.cartesianArrow (iota A s) (nearbyCyclesPiece s Λ)).act ((inclusionFactorArrow s r hF.1 hF.2.1 θ Λ).act w b) b = _
  change (derivedPushArrow (iota A s) (cWPull s r hF.1 hF.2.1 θ Λ)).act w b = _ at hw
  rw [DerivedArrowOver.act_act (DerivedArrowOver.cartesianArrow (iota A s) (nearbyCyclesPiece s Λ)) (inclusionFactorArrow s r hF.1 hF.2.1 θ Λ) w (Category.comp_id _)
      (a := b) (b := b) (d := 0) (by simp) (by simp) (by simp),
    cart_comp_inclusionFactorArrow s r hF.1 hF.2.1 θ hP hT hK, pushforwardCompArrow,
    ← DerivedArrowOver.act_act (cartesianFactorArrow s r hF.1 hF.2.1 θ Λ) (derivedPushArrow (iota A s) (cWPull s r hF.1 hF.2.1 θ Λ)) w (Category.id_comp _)
      (a := b) (b := b) (d := 0) (by simp) (by simp) (by simp), hw,
    DerivedArrowOver.act_act (cartesianFactorArrow s r hF.1 hF.2.1 θ Λ) (DerivedArrowOver.cartesianArrow (frobeniusTwistLeg r hF.1 hF.2.1 θ) (nearbyCyclesPiece s Λ)) y (Category.id_comp _)
      (a := b) (b := b) (d := 0) (by simp) (by simp) (by simp),
    cartesianFactorArrow_comp_cart, bigL,
    ← DerivedArrowOver.act_act _ (twistPullbackArrow s θ Λ) y (cutFrobenius_comp_iota_comp_eq s r hF.1 hF.2.1 θ) (a := b) (b := b) (d := 0) (by simp) (by simp) (by simp),
    ← DerivedArrowOver.act_act (frobeniusArrowCut s r hF.1 hF.2.1 Λ) (DerivedArrowOver.cartesianArrow (iota A s) (nearbyCyclesPiece s Λ)) _ rfl
      (a := b) (b := b) (d := 0) (by simp) (by simp) (by simp),
    frobeniusArrowCut]
  exact schemeFrobeniusArrow_act Λ r _ _ _ b _
end FrobeniusCorrespondenceOperator
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace EichlerShimuraIwahori
namespace CorrespondenceLegPoint
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing ResidueFrobeniusLeg CorrespondenceClosedImmersion FrobeniusNatTransEtale FrobeniusCorrespondenceArrows FrobeniusLegTarget FrobeniusArrowPoint FrameHypotheses
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A : IntegralModel₂ O K} {s : TruncationPiece A.M} {θ : V.SemilinearAutomorphism A} {p : ℕ} (r : ℕ) (hF : θ.Fr p r)
theorem leg_pt (x : A.SpecialFibrePoints₂) (a : Sp (ResidueField O) ⟶ cutSubscheme A s) (ha : a ≫ iota A s = x.1) :
    a ≫ frobeniusTwistLeg r hF.1 hF.2.1 θ = (frob (Sp (ResidueField O)) p r hF.1 (natCast_residueField_eq_zero hF.2.1) ≫ x.1) ≫ θ.τ := by
  rw [tgt_leg r θ hF x a ha, frob_residueField_eq_specMap_symm (K := K) r hF.1 hF.2.1 θ.σ hF.2.2, Category.assoc]
theorem star (H : FrHyp Λ A s θ) (x : A.SpecialFibrePoints₂) (hx : x.pt ∈ s.L) (a : Sp (ResidueField O) ⟶ cutSubscheme A s)
    (ha : a ≫ iota A s = x.1) (e : DerivedArrowOver a 0 (done Λ _) (xCut s Λ))
    (he : e.comp (DerivedArrowOver.cartesianArrow (iota A s) (nearbyCyclesPiece s Λ)) x.1 0 ha = s.fr Λ x.1) (y : Sp (ResidueField O) ⟶ A.M)
    (hy : a ≫ frobeniusTwistLeg r hF.1 hF.2.1 θ = y) :
    e.comp (bigL s r hF.1 hF.2.1 θ Λ) y 0 hy = s.fr Λ y := by
  have hy2 : (frob (Sp (ResidueField O)) p r hF.1 (natCast_residueField_eq_zero hF.2.1) ≫ x.1) ≫ θ.τ = y := by rw [← hy, leg_pt r hF x a ha]
  subst hy2
  set Fk := frob (Sp (ResidueField O)) p r hF.1 (natCast_residueField_eq_zero hF.2.1)
  have hpt := frob_comp_point_eq_comp_cutFrobenius r hF.1 hF.2.1 a
  have hxF : (a ≫ cutFrobenius r hF.1 hF.2.1) ≫ iota A s = Fk ≫ x.1 := by
    rw [← hpt, Category.assoc, ha]
  rw [bigL, ← DerivedArrowOver.comp_assoc e _ (twistPullbackArrow s θ Λ) (ef := Fk ≫ x.1) (a := 0) (b := 0) (c := 0)
      (by rw [← Category.assoc, hxF]) (cutFrobenius_comp_iota_comp_eq s r hF.1 hF.2.1 θ) rfl (by omega) (by omega) (by omega),
    ← DerivedArrowOver.comp_assoc e (frobeniusArrowCut s r hF.1 hF.2.1 Λ) (DerivedArrowOver.cartesianArrow (iota A s) (nearbyCyclesPiece s Λ)) (ef := a ≫ cutFrobenius r hF.1 hF.2.1) (a := 0)
      (b := 0) (c := 0) rfl rfl hxF (by omega) (by omega) (by omega)]
  have hfp := schemeFrobeniusArrow_comp_point (Λ := Λ) r hF.1 (natCast_cut_eq_zero A s hF.2.1) (natCast_residueField_eq_zero hF.2.1) a (a ≫ cutFrobenius r hF.1 hF.2.1) rfl hpt e
  rw [show frobeniusArrowCut s r hF.1 hF.2.1 Λ = schemeFrobeniusArrow Λ r hF.1 (natCast_cut_eq_zero A s hF.2.1) (xCut s Λ) from rfl]
  erw [hfp]
  rw [DerivedArrowOver.comp_assoc (DerivedArrowOver.u Fk) e (DerivedArrowOver.cartesianArrow (iota A s) (nearbyCyclesPiece s Λ)) (ef := a ≫ cutFrobenius r hF.1 hF.2.1) (fg := x.1)
      (efg := Fk ≫ x.1) (a := 0) (b := 0) (c := 0) hpt ha hxF (by omega) (by omega) (by omega), he,
    ← fr_field H Fk x.1 hx, ← fr_tau H (Fk ≫ x.1) (by rw [FramePrecomposition.pt_comp]; exact hx)]
end CorrespondenceLegPoint
end EichlerShimuraIwahori
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace EichlerShimuraIwahori
namespace FrameCompatibilityAtPoint
open NearbyCycles NearbyCycles.IntegralModel₂ MiddleDegreeVanishing ResidueFrobeniusLeg CorrespondenceClosedImmersion FrobeniusNatTransEtale FrobeniusCorrespondenceArrows FrobeniusCorrespondenceOperator FrobeniusLegTarget FrameHypotheses CorrespondenceLegPoint
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem frC_comp_cart₂ {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} (κ : CutCohomologicalCorrespondence Λ A' A s' s) {Ω : Type} [Field Ω]
    (a : Sp Ω ⟶ κ.C) : (κ.frC a).comp (DerivedArrowOver.cartesianArrow κ.c₁ (s'.ob (A'.Ψ Λ))) (a ≫ κ.c₁) 0 = s'.fr Λ (a ≫ κ.c₁) := by
  have := ((DerivedArrowOver.cart_isCartesianOfDegree κ.c₁ (s'.ob (A'.Ψ Λ))).bij a (a ≫ κ.c₁) rfl 0 0 (by simp) (done Λ (Sp Ω))).2
    (s'.fr Λ (a ≫ κ.c₁))
  exact Classical.epsilon_spec this
theorem frB_comp_eq_frC {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} (κ : CutCohomologicalCorrespondence Λ A' A s' s) {x : A.SpecialFibrePoints₂} {G' : SmallScheme₂}
    {g' : G' ⟶ κ.C} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'}
    (ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))) (hψ : ψ.IsCartesianOfDegree) (a : κ.LiftableFibrePoints x g' p') :
    (κ.frB ψ a).comp ψ a.1 0 a.up_spec.2 = κ.frC a.1 := by
  have := (hψ.bij a.up a.1 a.up_spec.2 0 0 (by simp) (done Λ _)).2 (κ.frC a.1)
  exact Classical.epsilon_spec this
variable {A : IntegralModel₂ O K} {s : TruncationPiece A.M} {θ : V.SemilinearAutomorphism A} {p : ℕ} (r : ℕ) (hF : θ.Fr p r)
theorem key_pt (H : FrHyp Λ A s θ) (hB : Bdd (nearbyCyclesPiece s Λ)) (hT : IsSmoothLocusPiece A s) (x : A.SpecialFibrePoints₂) (hx : x.pt ∈ s.L)
    (a : Sp (ResidueField O) ⟶ cutSubscheme A s) (ha : a ≫ iota A s = x.1) :
    ((kappa s r θ hF H.hpre hB).frC a).comp (kappa s r θ hF H.hpre hB).φ x.1 0 ha =
      (s.fr Λ x.1).comp (kappa s r θ hF H.hpre hB).u x.1 0 (Category.comp_id _) := by
  obtain ⟨e, he⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (iota A s) (nearbyCyclesPiece s Λ)).bij a x.1 ha 0 0 (by simp) (done Λ _)).2 (s.fr Λ x.1)
  simp only at he
  have hfc : (kappa s r θ hF H.hpre hB).frC a = e.comp (cartesianFactorArrow s r hF.1 hF.2.1 θ Λ) a 0 (Category.comp_id a) := by
    apply ((DerivedArrowOver.cart_isCartesianOfDegree (frobeniusTwistLeg r hF.1 hF.2.1 θ) (nearbyCyclesPiece s Λ)).bij a (a ≫ frobeniusTwistLeg r hF.1 hF.2.1 θ) rfl 0 0 (by simp)
      (done Λ _)).1
    simp only
    have h1 : ((kappa s r θ hF H.hpre hB).frC a).comp (DerivedArrowOver.cartesianArrow (frobeniusTwistLeg r hF.1 hF.2.1 θ) (nearbyCyclesPiece s Λ))
        (a ≫ frobeniusTwistLeg r hF.1 hF.2.1 θ) 0 rfl = s.fr Λ (a ≫ frobeniusTwistLeg r hF.1 hF.2.1 θ) := frC_comp_cart₂ (kappa s r θ hF H.hpre hB) a
    erw [h1]
    rw [DerivedArrowOver.comp_assoc e (cartesianFactorArrow s r hF.1 hF.2.1 θ Λ) (DerivedArrowOver.cartesianArrow (frobeniusTwistLeg r hF.1 hF.2.1 θ) (nearbyCyclesPiece s Λ)) (ef := a)
        (fg := frobeniusTwistLeg r hF.1 hF.2.1 θ) (efg := a ≫ frobeniusTwistLeg r hF.1 hF.2.1 θ) (a := 0) (b := 0) (c := 0)
        (Category.comp_id a) (Category.id_comp _) rfl (by omega) (by omega) (by omega),
      cartesianFactorArrow_comp_cart, star r hF H x hx a ha e he (a ≫ frobeniusTwistLeg r hF.1 hF.2.1 θ) rfl]
  have A1 : (e.comp (cartesianFactorArrow s r hF.1 hF.2.1 θ Λ) a 0 (Category.comp_id a)).comp
      (derivedPushArrow (iota A s) (cWPull s r hF.1 hF.2.1 θ Λ)) x.1 0 ha = e.comp (pushforwardCompArrow s r hF.1 hF.2.1 θ Λ) x.1 0 ha :=
    DerivedArrowOver.comp_assoc e (cartesianFactorArrow s r hF.1 hF.2.1 θ Λ) (derivedPushArrow (iota A s) (cWPull s r hF.1 hF.2.1 θ Λ)) (Category.comp_id a)
      (Category.id_comp _) ha (by omega) (by omega) (by omega)
  have A2 : (e.comp (DerivedArrowOver.cartesianArrow (iota A s) (nearbyCyclesPiece s Λ)) x.1 0 ha).comp (inclusionFactorArrow s r hF.1 hF.2.1 θ Λ) x.1 0
      (Category.comp_id _) = e.comp ((DerivedArrowOver.cartesianArrow (iota A s) (nearbyCyclesPiece s Λ)).comp (inclusionFactorArrow s r hF.1 hF.2.1 θ Λ) (iota A s) 0)
        x.1 0 ha :=
    DerivedArrowOver.comp_assoc e (DerivedArrowOver.cartesianArrow (iota A s) (nearbyCyclesPiece s Λ)) (inclusionFactorArrow s r hF.1 hF.2.1 θ Λ) ha (Category.comp_id _)
      (Category.comp_id _) (by omega) (by omega) (by omega)
  show ((kappa s r θ hF H.hpre hB).frC a).comp (derivedPushArrow (iota A s) (cWPull s r hF.1 hF.2.1 θ Λ)) x.1 0 ha =
    (s.fr Λ x.1).comp (inclusionFactorArrow s r hF.1 hF.2.1 θ Λ) x.1 0 (Category.comp_id _)
  rw [hfc]
  erw [A1, ← he, A2, cart_comp_inclusionFactorArrow s r hF.1 hF.2.1 θ H.hP hT H.hK]
end FrameCompatibilityAtPoint
end EichlerShimuraIwahori
end
end
