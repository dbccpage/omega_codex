import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycleOperators.ModelsAndPoints
import Gln.Reciprocity.RegularWeight.EtaleCohomology.MiddleDegreeVanishing.StalkCriterion
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.CartesianBounds
import Gln.Functoriality.SmallRank.EtaleCohomology.PoincareDuality.OffDiagonal
import Gln.Reciprocity.RegularWeight.EtaleCohomology.Correspondences.StrictlyHenselianDomains
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.Sections.ConstantSheaf
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ExtAsArrows
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.MultiplicativeGroup
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false
namespace NearbyCycles
namespace IntegralPointsAffineSections
open IntegralModel₂
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

def openSectionsAlgebra (C : IntegralModel₂ O K) (V : C.M.Opens) : Algebra O Γ(C.M, V) :=
  ((C.f.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom).toAlgebra

def integralPointRingHom {C : IntegralModel₂ O K} {V : C.M.Opens} (z : C.Pt) (h : ⊤ ≤ z.1 ⁻¹ᵁ V) : Γ(C.M, V) →+* O :=
  (Scheme.ΓSpecIso (.of O)).hom.hom.comp (z.1.appLE V ⊤ h).hom

theorem integralPointRingHom_apply {C : IntegralModel₂ O K} {V : C.M.Opens} (z : C.Pt) (h : ⊤ ≤ z.1 ⁻¹ᵁ V) (s : Γ(C.M, V)) :
    integralPointRingHom z h s = z.ev h s := rfl

theorem appLE_eq_of {X Y : Scheme} {f g : X ⟶ Y} (hfg : f = g) (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) :
    f.appLE U V e = g.appLE U V (hfg ▸ e) := by
  subst hfg; rfl

theorem sec_mor {C : IntegralModel₂ O K} {V : C.M.Opens} (z : Sp O ⟶ C.M) (hz : z ≫ C.f = 𝟙 _) (h : ⊤ ≤ z ⁻¹ᵁ V) :
    (Scheme.ΓSpecIso (.of O)).inv ≫ C.f.appLE ⊤ V le_top ≫ z.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of O)).hom = 𝟙 _ := by
  have e1 : C.f.appLE ⊤ V le_top ≫ z.appLE V ⊤ h = (z ≫ C.f).appLE ⊤ ⊤ (le_top : (⊤ : (Sp O).Opens) ≤ (z ≫ C.f) ⁻¹ᵁ ⊤) :=
    Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  have e1' : C.f.appLE ⊤ V le_top ≫ z.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of O)).hom =
      (z ≫ C.f).appLE ⊤ ⊤ (le_top : (⊤ : (Sp O).Opens) ≤ (z ≫ C.f) ⁻¹ᵁ ⊤) ≫ (Scheme.ΓSpecIso (.of O)).hom := by
    rw [← Category.assoc, e1]
  have e2 : (z ≫ C.f).appLE ⊤ ⊤ (le_top : (⊤ : (Sp O).Opens) ≤ (z ≫ C.f) ⁻¹ᵁ ⊤) =
      Scheme.Hom.appLE (𝟙 (Sp O)) ⊤ ⊤ le_top := appLE_eq_of hz _ _ _
  rw [e1', e2]
  simp [Scheme.Hom.appLE]

theorem integralPointRingHom_section {C : IntegralModel₂ O K} {V : C.M.Opens} (z : C.Pt) (h : ⊤ ≤ z.1 ⁻¹ᵁ V) :
    letI := openSectionsAlgebra C V
    (integralPointRingHom z h).comp (algebraMap O Γ(C.M, V)) = RingHom.id O := by
  letI := openSectionsAlgebra C V
  ext c
  have := congrArg (fun φ => φ.hom c) (sec_mor z.1 z.2 h)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id, RingHom.id_apply] at this
  exact this

theorem map_self {X : Scheme} {U : X.Opens} (i : Opposite.op U ⟶ Opposite.op U) : X.presheaf.map i = 𝟙 _ := by
  rw [Subsingleton.elim i (𝟙 _), CategoryTheory.Functor.map_id]

section
variable {C : IntegralModel₂ O K} {V : C.M.Opens} (hV : IsAffineOpen V) (σ : Γ(C.M, V) →+* O)

def ptOf : Sp O ⟶ C.M := Spec.map (CommRingCat.ofHom σ) ≫ hV.fromSpec

theorem ptOf_pre : ⊤ ≤ ptOf hV σ ⁻¹ᵁ V := by
  simp [ptOf]

theorem ptOf_sec (hσ : letI := openSectionsAlgebra C V; σ.comp (algebraMap O Γ(C.M, V)) = RingHom.id O) :
    ptOf hV σ ≫ C.f = 𝟙 _ := by
  rw [ptOf, Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec C.f (isAffineOpen_top _) hV le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext c
  have := congrArg (fun φ => φ c) hσ
  exact this

theorem ptOf_sig (h : ⊤ ≤ (Spec.map (CommRingCat.ofHom σ) ≫ hV.fromSpec) ⁻¹ᵁ V) :
    (Spec.map (CommRingCat.ofHom σ) ≫ hV.fromSpec).appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of O)).hom = CommRingCat.ofHom σ := by
  rw [← Scheme.Hom.appLE_comp_appLE _ _ V ⊤ ⊤ (by simp) le_top]
  simp only [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, Category.assoc]
  erw [← Functor.map_comp_assoc, map_self, map_self]
  simp only [Category.id_comp]
  erw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
theorem ptOf_eq (hσ : letI := openSectionsAlgebra C V; σ.comp (algebraMap O Γ(C.M, V)) = RingHom.id O) :
    integralPointRingHom (V := V) (⟨ptOf hV σ, ptOf_sec hV σ hσ⟩ : C.Pt) (ptOf_pre hV σ) = σ := by
  ext s
  exact congrArg (fun φ => φ.hom s) (ptOf_sig hV σ (ptOf_pre hV σ))
end

theorem fin_V (C : IntegralModel₂ O K) {V : C.M.Opens} (hV : IsAffineOpen V) :
    letI := openSectionsAlgebra C V; Algebra.FiniteType O Γ(C.M, V) := by
  have h1 := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) C.f inferInstance
    ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top
  have h2 : RingHom.FiniteType (Scheme.ΓSpecIso (.of O)).inv.hom :=
    RingHom.FiniteType.of_surjective _ (Scheme.ΓSpecIso (.of O)).commRingCatIsoToRingEquiv.symm.surjective
  exact h1.comp h2

theorem ev_map {C A : IntegralModel₂ O K} {V : C.M.Opens} (c : C.M ⟶ A.M) (o : c ≫ A.f = C.f) {W : A.M.Opens}
    (hW : V ≤ c ⁻¹ᵁ W) (z : C.Pt) (h : ⊤ ≤ z.1 ⁻¹ᵁ V) (h' : ⊤ ≤ (z.map c o).1 ⁻¹ᵁ W) (s : Γ(A.M, W)) :
    (z.map c o).ev h' s = integralPointRingHom z h (c.appLE W V hW s) := by
  change (Scheme.ΓSpecIso (.of O)).hom ((z.1 ≫ c).appLE W ⊤ h' s) =
    (Scheme.ΓSpecIso (.of O)).hom (z.1.appLE V ⊤ h (c.appLE W V hW s))
  rw [← CommRingCat.comp_apply (c.appLE W V hW), Scheme.Hom.appLE_comp_appLE]

theorem cst_map {C A : IntegralModel₂ O K} {V : C.M.Opens} (c : C.M ⟶ A.M) (o : c ≫ A.f = C.f) {W : A.M.Opens}
    (hW : V ≤ c ⁻¹ᵁ W) (t : O) : c.appLE W V hW (A.cst W t) = C.cst V t := by
  change c.appLE W V hW (A.f.appLE ⊤ W le_top _) = C.f.appLE ⊤ V le_top _
  have e1 : A.f.appLE ⊤ W le_top ≫ c.appLE W V hW = (c ≫ A.f).appLE ⊤ V (le_top : V ≤ (c ≫ A.f) ⁻¹ᵁ ⊤) :=
    Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  have e2 : (c ≫ A.f).appLE ⊤ V (le_top : V ≤ (c ≫ A.f) ⁻¹ᵁ ⊤) = C.f.appLE ⊤ V le_top := appLE_eq_of o _ _ _
  exact congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of O)).inv t)) (e1.trans e2)
end IntegralPointsAffineSections
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable (Λ) in
def TruncationPiece.IsFr {A : IntegralModel₂ O K} (s : TruncationPiece A.M) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ A.M)
    (e : DerivedArrowOver x 0 (done Λ (Sp Ω)) (s.ob (A.Ψ Λ))) : Prop :=
  ∃ (v : Sp Ω ⟶ s.Y) (hv : v ≫ s.Y.ι = x) (a : DerivedArrowOver v 0 (done Λ (Sp Ω)) (s.inn (A.Ψ Λ)))
    (c : DerivedArrowOver x 0 (done Λ (Sp Ω)) (lc s.t (A.Ψ Λ)).P),
    a.comp (s.res (A.Ψ Λ)) x 0 hv = e ∧ c.comp (lc s.t (A.Ψ Λ)).ρ x 0 = A.frm Λ x ∧
    a.comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t (A.Ψ Λ))) x 0 hv = c.comp (lc s.t (A.Ψ Λ)).ι x 0
variable (Λ) in
def TruncationPiece.fr {A : IntegralModel₂ O K} (s : TruncationPiece A.M) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ A.M) :
    DerivedArrowOver x 0 (done Λ (Sp Ω)) (s.ob (A.Ψ Λ)) := Classical.epsilon (s.IsFr Λ x)
variable (Λ) in
structure CutCohomologicalCorrespondence (A' A : IntegralModel₂ O K) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) where
  C : SmallScheme₂
  [qs : IsQuasiCompactSeparated C]
  c₁ : C ⟶ A'.M
  c₂ : C ⟶ A.M
  o : c₁ ≫ A'.f = c₂ ≫ A.f
  [cl : IsClosedImmersion (pullback.lift c₁ c₂ o)]
  [pr : IsProper c₂]
  pbc : UniversalPushforwardBaseChange Λ c₂
  P : D Λ A.M
  φ : DerivedArrowOver c₂ 0 ((derivedEtalePullback Λ c₁).obj (s'.ob (A'.Ψ Λ))) P
  hφ : φ.IsPush
  u : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) P
  adF : ∀ z : C, c₂ z ∈ s.F → c₁ z ∈ s'.F
  adY : ∀ z : C, c₂ z ∈ (s.Y : Set A.M) → c₁ z ∉ s'.F → c₂ z ∈ s.t.T ∧ c₁ z ∈ (s'.Y : Set A'.M) ∧ c₁ z ∈ s'.t.T ∧
    (c₂ z ∈ s.t.T' → c₁ z ∈ s'.t.T')
  fin : ∀ x : A.SpecialFibrePoints₂, x.pt ∈ (s.Y : Set A.M) →
    Finite {a : Sp (ResidueField O) ⟶ C // a ≫ c₂ = x.1 ∧ c₁ (a (closedPoint _)) ∈ s'.L}
attribute [instance] CutCohomologicalCorrespondence.qs CutCohomologicalCorrespondence.cl CutCohomologicalCorrespondence.pr
namespace CutCohomologicalCorrespondence
variable {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} (κ : CutCohomologicalCorrespondence Λ A' A s' s)
def IsOp (b : ℤ) (y : HS Λ A' s' b) (z : HS Λ A s b) : Prop :=
  ∃ w : EtaleHypercohomology κ.P b, κ.φ.act w b = (DerivedArrowOver.cartesianArrow κ.c₁ (s'.ob (A'.Ψ Λ))).act y b ∧ κ.u.act w b = z
def tgt (x : A.SpecialFibrePoints₂) (a : Sp (ResidueField O) ⟶ κ.C) (h : a ≫ κ.c₂ = x.1) : A'.SpecialFibrePoints₂ :=
  ⟨a ≫ κ.c₁, by rw [Category.assoc, κ.o, ← Category.assoc, h, x.2]⟩
def frC {Ω : Type} [Field Ω] (a : Sp Ω ⟶ κ.C) : DerivedArrowOver a 0 (done Λ (Sp Ω)) ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))) :=
  Classical.epsilon fun r => r.comp (DerivedArrowOver.cartesianArrow κ.c₁ (s'.ob (A'.Ψ Λ))) (a ≫ κ.c₁) 0 = s'.fr Λ (a ≫ κ.c₁)
def LiftableFibrePoints (x : A.SpecialFibrePoints₂) {G' : SmallScheme₂} (g' : G' ⟶ κ.C) (p' : G' ⟶ Sp (ResidueField O)) : Type :=
  {a : Sp (ResidueField O) ⟶ κ.C // ∃ _ : a ≫ κ.c₂ = x.1, κ.c₁ (a (closedPoint _)) ∈ s'.L ∧
    ∃ a' : Sp (ResidueField O) ⟶ G', a' ≫ p' = 𝟙 _ ∧ a' ≫ g' = a}
def LiftableFibrePoints.tg {x : A.SpecialFibrePoints₂} {G' : SmallScheme₂} {g' : G' ⟶ κ.C} {p' : G' ⟶ Sp (ResidueField O)} (a : κ.LiftableFibrePoints x g' p') : A'.SpecialFibrePoints₂ :=
  κ.tgt x a.1 (Classical.choose a.2)
def LiftableFibrePoints.up {x : A.SpecialFibrePoints₂} {G' : SmallScheme₂} {g' : G' ⟶ κ.C} {p' : G' ⟶ Sp (ResidueField O)} (a : κ.LiftableFibrePoints x g' p') :
    Sp (ResidueField O) ⟶ G' := Classical.choose (Classical.choose_spec a.2).2
theorem LiftableFibrePoints.up_spec {x : A.SpecialFibrePoints₂} {G' : SmallScheme₂} {g' : G' ⟶ κ.C} {p' : G' ⟶ Sp (ResidueField O)} (a : κ.LiftableFibrePoints x g' p') :
    a.up ≫ p' = 𝟙 _ ∧ a.up ≫ g' = a.1 := Classical.choose_spec (Classical.choose_spec a.2).2
def frB {x : A.SpecialFibrePoints₂} {G' : SmallScheme₂} {g' : G' ⟶ κ.C} {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'}
    (ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))) (a : κ.LiftableFibrePoints x g' p') : DerivedArrowOver a.up 0 (done Λ _) J' :=
  Classical.epsilon fun r => r.comp ψ a.1 0 a.up_spec.2 = κ.frC a.1
def IsWt (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) : Prop :=
  (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L →
    (¬ ∃ a : Sp (ResidueField O) ⟶ κ.C, a ≫ κ.c₂ = x.1 ∧ a ≫ κ.c₁ = x'.1) → ρ x x' = 0) ∧
  ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ ⦃G' : SmallScheme₂⦄ ⦃g' : G' ⟶ κ.C⦄ ⦃p' : G' ⟶ Sp (ResidueField O)⦄ ⦃J' : D Λ G'⦄
    ⦃P' : D Λ (Sp (ResidueField O))⦄ (φ' : DerivedArrowOver p' 0 J' P') (ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))))
    (χ : DerivedArrowOver x.1 0 P' κ.P), IsBC φ' κ.φ ψ χ → ∀ τ' : DerivedArrowOver (𝟙 _) 0 (done Λ _) P',
    τ'.comp χ x.1 0 = (s.fr Λ x.1).comp κ.u x.1 0 → ∀ w : EtaleHypercohomology P' 0,
    τ'.act w 0 = ∑ᶠ a : κ.LiftableFibrePoints x g' p', ((ρ x a.tg : ℤ) : Λ) • (κ.frB ψ a).act (φ'.act w 0) 0
end CutCohomologicalCorrespondence
variable (Λ) in
def IsRealisedByCorrespondence (A' A : IntegralModel₂ O K) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (T : ∀ b, HS Λ A' s' b →ₗ[Λ] HS Λ A s b)
    (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) : Prop :=
  IsSmoothLocusPiece A' s' ∧ IsSmoothLocusPiece A s ∧ ∃ κ : CutCohomologicalCorrespondence Λ A' A s' s, (∀ b y, κ.IsOp b y (T b y)) ∧ κ.IsWt ρ
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def RealizesWeightedCorrespondence : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A) s' s ρ, A'.HasProperBaseChange Λ → IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s → γ.Adm s' s → γ.HasFiniteTargets s'.L s.Y →
    (∀ y : A.Pt, y.red.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L → ρ y.red x' = (γ.hk (Finsupp.single y 1)).mapDomain Pt.red x') →
    IsRealisedByCorrespondence Λ A' A s' s (γ.op Λ s' s) ρ
def RealisationComposition : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ (A'' A' A : IntegralModel₂ O K) s'' s' s T' T ρ' ρ, A''.HasProperBaseChange Λ → A'.HasProperBaseChange Λ → IsRealisedByCorrespondence Λ A'' A' s'' s' T' ρ' → IsRealisedByCorrespondence Λ A' A s' s T ρ →
    (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∉ s'.L → ρ x x' = 0) →
    IsRealisedByCorrespondence Λ A'' A s'' s (fun b => T b ∘ₗ T' b) fun x => lin ρ' (ρ x)
def RealizesLinearCombination : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ (A' A : IntegralModel₂ O K) s' s T₁ T₂ ρ₁ ρ₂ (a₁ a₂ : ℤ), A'.HasProperBaseChange Λ → IsRealisedByCorrespondence Λ A' A s' s T₁ ρ₁ → IsRealisedByCorrespondence Λ A' A s' s T₂ ρ₂ →
    IsRealisedByCorrespondence Λ A' A s' s (fun b => a₁ • T₁ b + a₂ • T₂ b) fun x => a₁ • ρ₁ x + a₂ • ρ₂ x
def RealisationZeroWeights : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ (A' A : IntegralModel₂ O K) s' s T ρ, IsRealisedByCorrespondence Λ A' A s' s T ρ →
    (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L → ρ x x' = 0) → ∀ b, T b = 0
def RealizesCoverInverse : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ (B A : IntegralModel₂ O K) (p : Cov B A) (γ : WeightedCorrespondence A B) (s : TruncationPiece A.M) (s' : TruncationPiece B.M) (β : A.SpecialFibrePoints₂ → B.SpecialFibrePoints₂), A.HasProperBaseChange Λ → B.HasProperBaseChange Λ →
    IsSmoothLocusPiece A s → IsSmoothLocusPiece B s' → (∀ y y', γ.Rel y y' ↔ y'.map p.π p.ov = y) →
    (∀ y', γ.hk (Finsupp.single y' 1) = Finsupp.single (y'.map p.π p.ov) 1) → s'.TruncationPieceLeOver p.π s → γ.Adm s s' → s'.F = p.π ⁻¹' s.F →
    s'.Y ≤ p.π ⁻¹ᵁ s.Y → (s'.Y = p.π ⁻¹ᵁ s.Y ∨ p.π ⁻¹' s.Y ∩ closure s'.L ⊆ s'.L) →
    (∀ x' : B.SpecialFibrePoints₂, x'.pt ∈ s'.L → (x'.map p.π p.ov).pt ∈ s.L ∧ β (x'.map p.π p.ov) = x') →
    (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → (β x).pt ∈ s'.L ∧ (β x).map p.π p.ov = x) →
    ∃ T : ∀ b, HS Λ B s' b →ₗ[Λ] HS Λ A s b, (∀ b, T b ∘ₗ γ.op Λ s s' b = LinearMap.id ∧ γ.op Λ s s' b ∘ₗ T b = LinearMap.id) ∧
      IsRealisedByCorrespondence Λ B A s' s T fun x => Finsupp.single (β x) 1
def LimitPieceFrameCartesian : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ (A : IntegralModel₂ O K) (s : TruncationPiece A.M), IsSmoothLocusPiece A s →
    (∀ x : GPt A.M, x.pt ∈ (s.Y : Set A.M) → x.pt ∉ s.L → IsZero ((derivedEtalePullback Λ x.x).obj (s.ob (A.Ψ Λ)))) ∧
    ∀ x : GPt A.M, x.pt ∈ s.L → s.IsFr Λ x.x (s.fr Λ x.x) ∧ (s.fr Λ x.x).IsCartesianOfDegree
def PulledBackPieceSheaf : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ (A' A : IntegralModel₂ O K) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (κ : CutCohomologicalCorrespondence Λ A' A s' s), IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s →
    ((derivedEtalePullback Λ (κ.c₂ ⁻¹ᵁ s.Y).ι).obj ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))).IsGE 0 ∧
    ((derivedEtalePullback Λ (κ.c₂ ⁻¹ᵁ s.Y).ι).obj ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))).IsLE 0 ∧
    (∀ z : GPt κ.C, κ.c₂ z.pt ∈ (s.Y : Set A.M) → κ.c₁ z.pt ∉ s'.L →
      IsZero ((derivedEtalePullback Λ z.x).obj ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))))) ∧
    ∀ z : GPt κ.C, κ.c₁ z.pt ∈ s'.L → (κ.frC z.x).IsCartesianOfDegree
def PushforwardFibreFunctions : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ (A' A : IntegralModel₂ O K) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (κ : CutCohomologicalCorrespondence Λ A' A s' s), IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s →
    ∀ x : A.SpecialFibrePoints₂, x.pt ∈ (s.Y : Set A.M) → ∀ ⦃G' : SmallScheme₂⦄ ⦃g' : G' ⟶ κ.C⦄ ⦃p' : G' ⟶ Sp (ResidueField O)⦄ ⦃J' : D Λ G'⦄
    ⦃P' : D Λ (Sp (ResidueField O))⦄ (φ' : DerivedArrowOver p' 0 J' P') (ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))))
    (χ : DerivedArrowOver x.1 0 P' κ.P), IsBC φ' κ.φ ψ χ → φ'.IsPush ∧ P'.IsGE 0 ∧ P'.IsLE 0 ∧ Finite (κ.LiftableFibrePoints x g' p') ∧
      Function.Bijective fun (w : EtaleHypercohomology P' 0) (a : κ.LiftableFibrePoints x g' p') => (κ.frB ψ a).act (φ'.act w 0) 0
variable {Λ l} in
theorem limitOperatorReducedCountVariant_of (h₁ : RealizesWeightedCorrespondence Λ l) (h₂ : RealisationComposition Λ l) (h₃ : RealizesLinearCombination Λ l) (h₄ : RealisationZeroWeights Λ l) (h₅ : RealizesCoverInverse Λ l) :
    LimitOperatorReducedCountVariant Λ l := by
  intro O K _ _ _ _ _ hl hL
  exact ⟨IsRealisedByCorrespondence Λ, h₁ O K hl hL, h₂ O K hl hL, h₃ O K hl hL, h₄ O K hl hL, h₅ O K hl hL⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CutClosedSubscheme
open IntegralModel₂ MiddleDegreeVanishing
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]
variable {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (s : TruncationPiece A.M)
def cutClosedSet : TopologicalSpace.Closeds γ.C.M :=
  ⟨γ.c₂.base ⁻¹' (s.t.T ∪ (s.Y : Set A.M)ᶜ),
    (s.t.cT.union s.Y.isOpen.isClosed_compl).preimage γ.c₂.base.hom.continuous⟩
abbrev cS : SmallScheme₂ := (Scheme.IdealSheafData.vanishingIdeal (cutClosedSet γ s)).subscheme
abbrev cι : cS γ s ⟶ γ.C.M := (Scheme.IdealSheafData.vanishingIdeal (cutClosedSet γ s)).subschemeι
theorem range_cι : Set.range (cι γ s).base = γ.c₂.base ⁻¹' (s.t.T ∪ (s.Y : Set A.M)ᶜ) := by
  have := Scheme.IdealSheafData.range_subschemeι (Scheme.IdealSheafData.vanishingIdeal (cutClosedSet γ s))
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
  exact this
theorem mem_z (z : cS γ s) : γ.c₂ (cι γ s z) ∈ s.t.T ∪ (s.Y : Set A.M)ᶜ := by
  have h : (cι γ s).base z ∈ Set.range (cι γ s).base := ⟨z, rfl⟩
  rw [range_cι] at h
  exact h
theorem o_cut : (cι γ s ≫ γ.c₁) ≫ A'.f = (cι γ s ≫ γ.c₂) ≫ A.f := by
  rw [Category.assoc, Category.assoc, γ.o₁, γ.o₂]
theorem lift_cut : pullback.lift (cι γ s ≫ γ.c₁) (cι γ s ≫ γ.c₂) (o_cut γ s) =
    cι γ s ≫ pullback.lift γ.c₁ γ.c₂ (γ.o₁.trans γ.o₂.symm) := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst]
  · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
theorem cl_cut : IsClosedImmersion (pullback.lift (cι γ s ≫ γ.c₁) (cι γ s ≫ γ.c₂) (o_cut γ s)) := by
  rw [lift_cut]; infer_instance
instance : IsProper (cι γ s ≫ γ.c₂) := inferInstance
instance : IsQuasiCompactSeparated (cS γ s) := IsQuasiCompactSeparated.of_hom (cι γ s)
theorem properBaseChange_cut (Λ : Type) [CommRing Λ] (hPB : A'.HasProperBaseChange Λ) : UniversalPushforwardBaseChange Λ (cι γ s ≫ γ.c₂) :=
  hPB A.f (cι γ s ≫ γ.c₁) (cι γ s ≫ γ.c₂) (o_cut γ s) (cl_cut γ s) inferInstance
variable {s' : TruncationPiece A'.M}
theorem adF_cut (h : γ.Adm s' s) (z : cS γ s) (hz : (cι γ s ≫ γ.c₂) z ∈ s.F) : (cι γ s ≫ γ.c₁) z ∈ s'.F :=
  (h (cι γ s z)).1 hz
theorem cut_point_mem_conditions (h : γ.Adm s' s) (z : cS γ s) (hY : (cι γ s ≫ γ.c₂) z ∈ (s.Y : Set A.M))
    (hF : (cι γ s ≫ γ.c₁) z ∉ s'.F) : (cι γ s ≫ γ.c₂) z ∈ s.t.T ∧ (cι γ s ≫ γ.c₁) z ∈ (s'.Y : Set A'.M) ∧
      (cι γ s ≫ γ.c₁) z ∈ s'.t.T ∧ ((cι γ s ≫ γ.c₂) z ∈ s.t.T' → (cι γ s ≫ γ.c₁) z ∈ s'.t.T') := by
  have hT : (cι γ s ≫ γ.c₂) z ∈ s.t.T := (mem_z γ s z).resolve_right (fun h' ↦ h' hY)
  obtain ⟨h1, h2, h3⟩ := (h (cι γ s z)).2 hY hF
  exact ⟨hT, h1, h2 hT, h3⟩
theorem cut_point_comp_eq_spm_residue [Trait O K] (a : Sp (ResidueField O) ⟶ cS γ s) (x : A.SpecialFibrePoints₂) (ha : a ≫ (cι γ s ≫ γ.c₂) = x.1) :
    (a ≫ cι γ s) ≫ γ.C.f = specMapOfRingHom₂ (residue O) := by
  have e1 : a ≫ cι γ s ≫ γ.c₂ ≫ A.f = specMapOfRingHom₂ (residue O) := by
    rw [← x.2, ← ha]; simp only [Category.assoc]
  rw [← γ.o₂]; simpa only [Category.assoc] using e1
theorem fin_cut [Trait O K] (hL : LiftP O K) (hQ : γ.HasFiniteTargets s'.L s.Y) (x : A.SpecialFibrePoints₂) (hx : x.pt ∈ (s.Y : Set A.M)) :
    Finite {a : Sp (ResidueField O) ⟶ cS γ s // a ≫ (cι γ s ≫ γ.c₂) = x.1 ∧
      (cι γ s ≫ γ.c₁) (a (closedPoint _)) ∈ s'.L} := by
  have hS := (hQ x hx).to_subtype
  have key : ∀ a : {a : Sp (ResidueField O) ⟶ cS γ s // a ≫ (cι γ s ≫ γ.c₂) = x.1 ∧
      (cι γ s ≫ γ.c₁) (a (closedPoint _)) ∈ s'.L},
      ∃ h : (a.1 ≫ cι γ s ≫ γ.c₁) ≫ A'.f = specMapOfRingHom₂ (residue O),
      (⟨a.1 ≫ cι γ s ≫ γ.c₁, h⟩ : A'.SpecialFibrePoints₂) ∈
        {x' : A'.SpecialFibrePoints₂ | x'.pt ∈ s'.L ∧ ∃ y' y, γ.Rel y' y ∧ y'.red = x' ∧ y.red = x} := by
    intro a
    have hC := cut_point_comp_eq_spm_residue γ s a.1 x a.2.1
    have hA' : (a.1 ≫ cι γ s ≫ γ.c₁) ≫ A'.f = specMapOfRingHom₂ (residue O) := by
      simp only [Category.assoc]; rw [γ.o₁]; simpa only [Category.assoc] using hC
    obtain ⟨z, hz, -⟩ := hL γ.C ⟨a.1 ≫ cι γ s, hC⟩ ⊤ (by simp [dense_univ])
    have hz1 : specMapOfRingHom₂ (residue O) ≫ z.1 = a.1 ≫ cι γ s := congrArg Subtype.val hz
    refine ⟨hA', ?_, z.map γ.c₁ γ.o₁, z.map γ.c₂ γ.o₂, ⟨z, rfl, rfl⟩, ?_, ?_⟩
    · exact a.2.2
    · apply Subtype.ext
      show specMapOfRingHom₂ (residue O) ≫ z.1 ≫ γ.c₁ = a.1 ≫ cι γ s ≫ γ.c₁
      rw [← Category.assoc, hz1, Category.assoc]
    · apply Subtype.ext
      show specMapOfRingHom₂ (residue O) ≫ z.1 ≫ γ.c₂ = x.1
      rw [← Category.assoc, hz1, Category.assoc, a.2.1]
  choose h hm using key
  refine Finite.of_injective (fun a ↦ (⟨⟨a.1 ≫ cι γ s ≫ γ.c₁, h a⟩, hm a⟩ :
    {x' : A'.SpecialFibrePoints₂ | x'.pt ∈ s'.L ∧ ∃ y' y, γ.Rel y' y ∧ y'.red = x' ∧ y.red = x})) ?_
  intro a b hab
  have e : a.1 ≫ cι γ s ≫ γ.c₁ = b.1 ≫ cι γ s ≫ γ.c₁ := congrArg (fun q ↦ q.1.1) hab
  have := cl_cut γ s
  apply Subtype.ext
  apply (cancel_mono (pullback.lift (cι γ s ≫ γ.c₁) (cι γ s ≫ γ.c₂) (o_cut γ s))).1
  apply pullback.hom_ext
  · simpa only [Category.assoc, pullback.lift_fst] using e
  · simp only [Category.assoc, pullback.lift_snd]
    rw [a.2.1, b.2.1]
end CutClosedSubscheme
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CutCorrespondenceConstruction
open IntegralModel₂ MiddleDegreeVanishing CutClosedSubscheme
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M)
variable (Λ : Type) [CommRing Λ]
abbrev cW : D Λ (cS γ s) := (derivedEtalePullback Λ (cι γ s ≫ γ.c₁)).obj (s'.ob (A'.Ψ Λ))
abbrev correspondencePushforward : D Λ A.M := chosenDerivedPush (cι γ s ≫ γ.c₂) (cW γ s' s Λ)
def cutCorrespondenceOf (hPB : A'.HasProperBaseChange Λ) (hL : LiftP O K) (hA : γ.Adm s' s) (hQ : γ.HasFiniteTargets s'.L s.Y) (hB : Bdd (s'.ob (A'.Ψ Λ)))
    (u : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) (correspondencePushforward γ s' s Λ)) : CutCohomologicalCorrespondence Λ A' A s' s where
  C := cS γ s
  c₁ := cι γ s ≫ γ.c₁
  c₂ := cι γ s ≫ γ.c₂
  o := o_cut γ s
  cl := cl_cut γ s
  pbc := properBaseChange_cut γ s Λ hPB
  P := correspondencePushforward γ s' s Λ
  φ := derivedPushArrow _ _
  hφ := derivedPushArrow_push _ ((DerivedArrowOver.cart_isCartesianOfDegree _ _).bdd hB)
  u := u
  adF := adF_cut γ s hA
  adY := cut_point_mem_conditions γ s hA
  fin := fun x hx ↦ fin_cut γ s hL hQ x hx
end CutCorrespondenceConstruction
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
open CutClosedSubscheme CutCorrespondenceConstruction in
def CutCoh : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (hL : LiftP O K) (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A) (s' : TruncationPiece A'.M)
  (s : TruncationPiece A.M) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) (hPB : A'.HasProperBaseChange Λ) (hB : Bdd (s'.ob (A'.Ψ Λ))) (hA : γ.Adm s' s)
  (hQ : γ.HasFiniteTargets s'.L s.Y), IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s →
  (∀ y : A.Pt, y.red.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L → ρ y.red x' = (γ.hk (Finsupp.single y 1)).mapDomain Pt.red x') →
  ∃ u, (∀ b y, (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB u).IsOp b y (γ.op Λ s' s b y)) ∧
    ((∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L → (¬ ∃ a : Sp (ResidueField O) ⟶ cS γ s,
      a ≫ (cι γ s ≫ γ.c₂) = x.1 ∧ a ≫ (cι γ s ≫ γ.c₁) = x'.1) → ρ x x' = 0) →
      (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB u).IsWt ρ)
def FieldPointFactorsThroughClosed : Prop := ∀ (X : SmallScheme₂) (Z : TopologicalSpace.Closeds X) (k : Type) [Field k] (g : Sp k ⟶ X),
  g (closedPoint k) ∈ (Z : Set X) → ∃ a : Sp k ⟶ (Scheme.IdealSheafData.vanishingIdeal Z).subscheme,
    a ≫ (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = g
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CutPointWeightSupport
open IntegralModel₂ MiddleDegreeVanishing CutClosedSubscheme CutCorrespondenceConstruction
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M)
theorem pt_cut (hK : FieldPointFactorsThroughClosed) (y : A.Pt) (hy : y.red.pt ∈ s.L) (x' : A'.SpecialFibrePoints₂) (z : γ.C.Pt)
    (hz : z.map γ.c₂ γ.o₂ = y) (he : (z.map γ.c₁ γ.o₁).red = x') :
    ∃ a : Sp (ResidueField O) ⟶ cS γ s, a ≫ (cι γ s ≫ γ.c₂) = y.red.1 ∧ a ≫ (cι γ s ≫ γ.c₁) = x'.1 := by
  have hg : (specMapOfRingHom₂ (residue O) ≫ z.1) ≫ γ.c₂ = y.red.1 := by
    rw [← hz]; exact Category.assoc _ _ _
  have hmem : (specMapOfRingHom₂ (residue O) ≫ z.1) (closedPoint (ResidueField O)) ∈ ((cutClosedSet γ s : TopologicalSpace.Closeds γ.C.M) :
      Set γ.C.M) := by
    show γ.c₂ ((specMapOfRingHom₂ (residue O) ≫ z.1) (closedPoint (ResidueField O))) ∈ s.t.T ∪ (s.Y : Set A.M)ᶜ
    left
    have h1 : γ.c₂ ((specMapOfRingHom₂ (residue O) ≫ z.1) (closedPoint (ResidueField O))) = y.red.pt := by
      show _ = (y.red.1) (closedPoint _)
      rw [← hg]; rfl
    rw [h1]; exact hy.2.1
  obtain ⟨a, ha⟩ := hK γ.C.M (cutClosedSet γ s) (ResidueField O) (specMapOfRingHom₂ (residue O) ≫ z.1) hmem
  refine ⟨a, ?_, ?_⟩
  · rw [← Category.assoc, ha, hg]
  · rw [← Category.assoc, ha, ← he]; exact Category.assoc _ _ _
theorem wt1 (hK : FieldPointFactorsThroughClosed) (hL : LiftP O K) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ)
    (hρ : ∀ y : A.Pt, y.red.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L →
      ρ y.red x' = (γ.hk (Finsupp.single y 1)).mapDomain Pt.red x') :
    ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L → (¬ ∃ a : Sp (ResidueField O) ⟶ cS γ s,
      a ≫ (cι γ s ≫ γ.c₂) = x.1 ∧ a ≫ (cι γ s ≫ γ.c₁) = x'.1) → ρ x x' = 0 := by
  intro x hx x' hx' hno
  obtain ⟨y, hy, -⟩ := hL A x ⊤ (by simp [dense_univ])
  subst hy
  rw [hρ y hx x' hx']
  have hne : ∀ z : {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y}, (z.1.map γ.c₁ γ.o₁).red ≠ x' := fun z he ↦
    hno (pt_cut γ s hK y hx x' z.1 z.2 he)
  simp only [WeightedCorrespondence.hk, Finsupp.linearCombination_single, one_smul]
  refine finsum_induction (fun v : A'.Pt →₀ ℤ ↦ (v.mapDomain Pt.red) x' = 0) (by simp) ?_ ?_
  · intro v w hv hw
    simp only [Finsupp.mapDomain_add, Finsupp.add_apply, hv, hw, add_zero]
  · intro z
    simp only [Finsupp.mapDomain_single]
    first
      | exact Finsupp.single_eq_of_ne (hne z)
      | exact Finsupp.single_eq_of_ne (Ne.symm (hne z))
theorem pt_eq {k : Type} [Field k] (q : Sp k) : q = closedPoint k := by
  have h1 := q.isPrime
  have h2 := (closedPoint k).isPrime
  exact PrimeSpectrum.ext ((Ideal.eq_bot_of_prime _).trans (Ideal.eq_bot_of_prime _).symm)
end CutPointWeightSupport
open IntegralModel₂ MiddleDegreeVanishing CutClosedSubscheme CutCorrespondenceConstruction CutPointWeightSupport
theorem klift : FieldPointFactorsThroughClosed := by
  intro X Z k _ g hg
  have hZ := Scheme.IdealSheafData.coe_support_vanishingIdeal Z
  have H : (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι.ker ≤ g.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker, Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U f hf
    rw [RingHom.mem_ker, ← basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen]
    refine eq_bot_iff.2 fun q hq ↦ ?_
    exfalso
    have hq' : g q ∈ X.basicOpen f := hq
    have hU : g q ∈ (U.1 : Set X) := X.basicOpen_le f hq'
    have hS : g q ∈ (Scheme.IdealSheafData.vanishingIdeal Z).support := by
      show g q ∈ ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set X)
      rw [hZ, pt_eq q]; exact hg
    have h2 := (Scheme.IdealSheafData.mem_support_iff_of_mem hU).1 hS
    exact (Scheme.mem_zeroLocus_iff _ _ _).1 h2 f hf hq'
  exact ⟨IsClosedImmersion.lift _ g H, IsClosedImmersion.lift_fac _ g H⟩
variable (Λ : Type) [CommRing Λ] (l : ℕ)
theorem rlGcr (hC : CutCoh Λ l) (hMd : ModelProperties Λ l) (hPc : PieceCalculus Λ) : RealizesWeightedCorrespondence Λ l := by
  intro O K _ _ _ _ _ hl hLift A' A γ s' s ρ hPB hT' hT hA hQ hρ
  have hGE : (A'.Ψ Λ).IsGE 0 := ((hMd O K hl hLift).1 A').2.2.1
  have hB : Bdd (s'.ob (A'.Ψ Λ)) := ⟨0, (hPc.bdd s' 0 hGE).1⟩
  obtain ⟨u, hop, hw⟩ := hC O K hl hLift hLift A' A γ s' s ρ hPB hB hA hQ hT' hT hρ
  exact ⟨hT', hT, cutCorrespondenceOf γ s' s Λ hPB hLift hA hQ hB u, hop, hw (wt1 γ s' s klift hLift ρ hρ)⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CutVanishingPush
open IntegralModel₂ MiddleDegreeVanishing CutClosedSubscheme
variable {Λ : Type} [CommRing Λ]
theorem vanOn_ob_inter_compl (hP : PieceCalculus Λ) {X : SmallScheme₂} (s : TruncationPiece X) {K : D Λ X} (hK : Bdd K) :
    VanOn (s.ob K) ((s.Y : Set X) ∩ s.t.Tᶜ) := by
  rintro x ⟨hY, hT⟩
  obtain ⟨x', hx'⟩ := res_factor_open s.Y.ι x (by rw [Scheme.Opens.range_ι]; exact hY)
  have c1 : ((DerivedArrowOver.cartesianArrow x' (s.inn K)).comp (s.res K) (x' ≫ s.Y.ι) 0).IsCartesianOfDegree :=
    DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (hP.res s hK) _ _
  have c2 : ((DerivedArrowOver.cartesianArrow x' (s.inn K)).comp (DerivedArrowOver.cartesianArrow s.Y.ι (LocalisedObject s.t K)) (x' ≫ s.Y.ι) 0).IsCartesianOfDegree :=
    DerivedArrowOver.IsCartesianOfDegree.comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
  have z : IsZero ((derivedEtalePullback Λ (x' ≫ s.Y.ι)).obj (LocalisedObject s.t K)) := by
    rw [hx']; exact PieceBoundedVanishing.localisation_vanishes_on_compl s.t K x hT
  have z' := cpt_isZero_of_isCartesianOfDegree c1 (isZero_of_isCartesianOfDegree_of_isZero_pullback c2 z)
  rw [hx'] at z'
  exact z'
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]
variable {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (s : TruncationPiece A.M)
theorem van_cut (hP : PieceCalculus Λ) {M : D Λ γ.C.M} (hM : Bdd M) :
    VanOn ((s.pre γ.c₂).ob M) (Set.range (cι γ s))ᶜ := by
  refine PieceBoundedVanishing.van_mono (vanOn_ob_inter_compl hP (s.pre γ.c₂) hM) ?_
  intro z hz
  have hz' : z ∉ Set.range (cι γ s).base := hz
  rw [range_cι] at hz'
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hz'
  exact ⟨hz'.2, hz'.1⟩
theorem cart_cut_isPush (hP : PieceCalculus Λ) {M : D Λ γ.C.M} (hM : Bdd M) :
    (DerivedArrowOver.cartesianArrow (cι γ s) ((s.pre γ.c₂).ob M)).IsPush :=
  DerivedArrowOver.IsCartesianOfDegree.isPush_closed (DerivedArrowOver.cart_isCartesianOfDegree _ _) (van_cut γ s hP hM)
end CutVanishingPush
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CutOperatorArrow
open IntegralModel₂ MiddleDegreeVanishing CutClosedSubscheme CutCorrespondenceConstruction CutVanishingPush
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (Λ : Type) [CommRing Λ]
abbrev XcP : D Λ γ.C.M := (s.pre γ.c₂).ob (γ.C.Ψ Λ)
def piecePullbackArrow : DerivedArrowOver γ.c₁ 0 (XcP γ s Λ) (s'.ob (A'.Ψ Λ)) := TruncationPiece.lo (s.pre γ.c₂) s' (psi Λ γ.c₁ γ.d₁ γ.w₁)
def pushforwardArrow : DerivedArrowOver γ.c₂ 0 (XcP γ s Λ) (s.ob (γ.PP Λ)) := TruncationPiece.lo (s.pre γ.c₂) s (derivedPushArrow γ.c₂ (γ.C.Ψ Λ))
def rCut : DerivedArrowOver (𝟙 (cS γ s)) 0 ((derivedEtalePullback Λ (cι γ s)).obj (XcP γ s Λ)) (cW γ s' s Λ) :=
  Classical.epsilon fun r => r.comp (DerivedArrowOver.cartesianArrow (cι γ s ≫ γ.c₁) (s'.ob (A'.Ψ Λ))) (cι γ s ≫ γ.c₁) 0 =
    (DerivedArrowOver.cartesianArrow (cι γ s) (XcP γ s Λ)).comp (piecePullbackArrow γ s' s Λ) (cι γ s ≫ γ.c₁) 0
theorem rCut_spec : (rCut γ s' s Λ).comp (DerivedArrowOver.cartesianArrow (cι γ s ≫ γ.c₁) (s'.ob (A'.Ψ Λ))) (cι γ s ≫ γ.c₁) 0 =
    (DerivedArrowOver.cartesianArrow (cι γ s) (XcP γ s Λ)).comp (piecePullbackArrow γ s' s Λ) (cι γ s ≫ γ.c₁) 0 := by
  have := ((DerivedArrowOver.cart_isCartesianOfDegree (cι γ s ≫ γ.c₁) (s'.ob (A'.Ψ Λ))).bij (𝟙 _) (cι γ s ≫ γ.c₁) (Category.id_comp _) 0 0
    (by simp) ((derivedEtalePullback Λ (cι γ s)).obj (XcP γ s Λ))).2 ((DerivedArrowOver.cartesianArrow (cι γ s) (XcP γ s Λ)).comp (piecePullbackArrow γ s' s Λ) (cι γ s ≫ γ.c₁) 0)
  exact Classical.epsilon_spec this
def bCut : DerivedArrowOver (cι γ s ≫ γ.c₂) 0 ((derivedEtalePullback Λ (cι γ s)).obj (XcP γ s Λ)) (correspondencePushforward γ s' s Λ) :=
  (rCut γ s' s Λ).comp (derivedPushArrow (cι γ s ≫ γ.c₂) (cW γ s' s Λ)) (cι γ s ≫ γ.c₂) 0
def aCut : DerivedArrowOver γ.c₂ 0 (XcP γ s Λ) (correspondencePushforward γ s' s Λ) :=
  Classical.epsilon fun a => (DerivedArrowOver.cartesianArrow (cι γ s) (XcP γ s Λ)).comp a (cι γ s ≫ γ.c₂) 0 = bCut γ s' s Λ
theorem aCut_spec (hP : PieceCalculus Λ) (hΨ : Bdd (γ.C.Ψ Λ)) :
    (DerivedArrowOver.cartesianArrow (cι γ s) (XcP γ s Λ)).comp (aCut γ s' s Λ) (cι γ s ≫ γ.c₂) 0 = bCut γ s' s Λ := by
  have := ((cart_cut_isPush γ s hP hΨ).bij γ.c₂ (cι γ s ≫ γ.c₂) rfl 0 0 (by simp) (correspondencePushforward γ s' s Λ)).2 (bCut γ s' s Λ)
  exact Classical.epsilon_spec this
def nuCut : DerivedArrowOver (𝟙 A.M) 0 (s.ob (γ.PP Λ)) (correspondencePushforward γ s' s Λ) :=
  Classical.epsilon fun v => (pushforwardArrow γ s Λ).comp v γ.c₂ 0 = aCut γ s' s Λ
theorem pushforwardArrow_push (hP : PieceCalculus Λ) (hΨ : Bdd (γ.C.Ψ Λ)) (hc : UniversalPushforwardBaseChange Λ γ.c₂) : (pushforwardArrow γ s Λ).IsPush :=
  hP.push s _ hc hΨ (derivedPushArrow_push _ hΨ)
theorem nuCut_spec (hP : PieceCalculus Λ) (hΨ : Bdd (γ.C.Ψ Λ)) (hc : UniversalPushforwardBaseChange Λ γ.c₂) :
    (pushforwardArrow γ s Λ).comp (nuCut γ s' s Λ) γ.c₂ 0 = aCut γ s' s Λ := by
  have := ((pushforwardArrow_push γ s Λ hP hΨ hc).bij (𝟙 A.M) γ.c₂ (Category.comp_id _) 0 0 (by simp) (correspondencePushforward γ s' s Λ)).2
    (aCut γ s' s Λ)
  exact Classical.epsilon_spec this
def uCut : DerivedArrowOver (𝟙 A.M) 0 (s.ob (A.Ψ Λ)) (correspondencePushforward γ s' s Λ) := (TruncationPiece.lo s s (γ.tr Λ)).comp (nuCut γ s' s Λ) (𝟙 A.M) 0
end CutOperatorArrow
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace CutOperatorIdentity
open IntegralModel₂ MiddleDegreeVanishing CutClosedSubscheme CutCorrespondenceConstruction CutVanishingPush CutOperatorArrow
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (Λ : Type) [CommRing Λ]
theorem pi_nu (hP : PieceCalculus Λ) (hΨ : Bdd (γ.C.Ψ Λ)) (hc : UniversalPushforwardBaseChange Λ γ.c₂) (b : ℤ) (y : HS Λ A' s' b)
    (w : EtaleHypercohomology (correspondencePushforward γ s' s Λ) b)
    (hw : (derivedPushArrow (cι γ s ≫ γ.c₂) (cW γ s' s Λ)).act w b = (DerivedArrowOver.cartesianArrow (cι γ s ≫ γ.c₁) (s'.ob (A'.Ψ Λ))).act y b) :
    (pushforwardArrow γ s Λ).act ((nuCut γ s' s Λ).act w b) b = (piecePullbackArrow γ s' s Λ).act y b := by
  have hinj := ((cart_cut_isPush γ s hP hΨ).acyc b b (by simp)).1
  apply hinj
  simp only
  rw [DerivedArrowOver.act_act (pushforwardArrow γ s Λ) (nuCut γ s' s Λ) w (Category.comp_id _) (a := b) (b := b) (d := 0) (by simp) (by simp) (by simp),
    nuCut_spec γ s' s Λ hP hΨ hc,
    DerivedArrowOver.act_act (DerivedArrowOver.cartesianArrow (cι γ s) (XcP γ s Λ)) (aCut γ s' s Λ) w rfl (a := b) (b := b) (d := 0) (by simp) (by simp) (by simp),
    aCut_spec γ s' s Λ hP hΨ, bCut,
    ← DerivedArrowOver.act_act (rCut γ s' s Λ) (derivedPushArrow (cι γ s ≫ γ.c₂) (cW γ s' s Λ)) w (Category.id_comp _) (a := b) (b := b) (d := 0) (by simp) (by simp) (by simp), hw,
    DerivedArrowOver.act_act (rCut γ s' s Λ) (DerivedArrowOver.cartesianArrow (cι γ s ≫ γ.c₁) (s'.ob (A'.Ψ Λ))) y (Category.id_comp _) (a := b) (b := b) (d := 0) (by simp) (by simp) (by simp),
    rCut_spec,
    ← DerivedArrowOver.act_act (DerivedArrowOver.cartesianArrow (cι γ s) (XcP γ s Λ)) (piecePullbackArrow γ s' s Λ) y rfl (a := b) (b := b) (d := 0) (by simp) (by simp) (by simp)]
theorem isOp (hP : PieceCalculus Λ) (hΨ : Bdd (γ.C.Ψ Λ)) (hc : UniversalPushforwardBaseChange Λ γ.c₂)
    (hOp : ∀ b y z, γ.IsOp Λ s' s b y z ↔ z = γ.op Λ s' s b y)
    (hPB : A'.HasProperBaseChange Λ) (hL : LiftP O K) (hA : γ.Adm s' s) (hQ : γ.HasFiniteTargets s'.L s.Y) (hB : Bdd (s'.ob (A'.Ψ Λ)))
    (b : ℤ) (y : HS Λ A' s' b) :
    (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).IsOp b y (γ.op Λ s' s b y) := by
  obtain ⟨w, hw⟩ := ((cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).hφ.acyc b b (by simp)).2
    ((DerivedArrowOver.cartesianArrow (cι γ s ≫ γ.c₁) (s'.ob (A'.Ψ Λ))).act y b)
  refine ⟨w, hw, ?_⟩
  refine (hOp b y _).1 ⟨(nuCut γ s' s Λ).act w b, pi_nu γ s' s Λ hP hΨ hc b y w hw, ?_⟩
  exact DerivedArrowOver.act_act (TruncationPiece.lo s s (γ.tr Λ)) (nuCut γ s' s Λ) w (Category.comp_id _) (a := b) (b := b) (d := 0) (by simp) (by simp) (by simp)
end CutOperatorIdentity
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing CutClosedSubscheme CutCorrespondenceConstruction CutOperatorArrow
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def CutArrowRealizesOperator : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (hL : LiftP O K) (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A) (s' : TruncationPiece A'.M)
  (s : TruncationPiece A.M) (hPB : A'.HasProperBaseChange Λ) (hB : Bdd (s'.ob (A'.Ψ Λ))) (hA : γ.Adm s' s) (hQ : γ.HasFiniteTargets s'.L s.Y),
  IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s → ∀ b y, (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).IsOp b y (γ.op Λ s' s b y)
def CutArrowWeights : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (hL : LiftP O K) (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A) (s' : TruncationPiece A'.M)
  (s : TruncationPiece A.M) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) (hPB : A'.HasProperBaseChange Λ) (hB : Bdd (s'.ob (A'.Ψ Λ))) (hA : γ.Adm s' s)
  (hQ : γ.HasFiniteTargets s'.L s.Y), IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s →
  (∀ y : A.Pt, y.red.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L → ρ y.red x' = (γ.hk (Finsupp.single y 1)).mapDomain Pt.red x') →
  (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L → (¬ ∃ a : Sp (ResidueField O) ⟶ cS γ s,
      a ≫ (cι γ s ≫ γ.c₂) = x.1 ∧ a ≫ (cι γ s ≫ γ.c₁) = x'.1) → ρ x x' = 0) →
  (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).IsWt ρ
theorem cutCoh_of (hU : CutArrowRealizesOperator Λ l) (hW : CutArrowWeights Λ l) : CutCoh Λ l := by
  intro O K _ _ _ _ _ hl hLift hL A' A γ s' s ρ hPB hB hA hQ hT' hT hρ
  exact ⟨uCut γ s' s Λ, hU O K hl hLift hL A' A γ s' s hPB hB hA hQ hT' hT,
    hW O K hl hLift hL A' A γ s' s ρ hPB hB hA hQ hT' hT hρ⟩
theorem cutArrowRealizesOperator_holds (hOp : OpDef Λ l) (hMd : ModelProperties Λ l) (hPc : PieceCalculus Λ) : CutArrowRealizesOperator Λ l := by
  intro O K _ _ _ _ _ hl hLift hL A' A γ s' s hPB hB hA hQ _ _ b y
  obtain ⟨hpbc, -, -, -, hop⟩ := hOp O K hl hLift A' A γ hPB
  have hΨ : Bdd (γ.C.Ψ Λ) := ⟨0, ((hMd O K hl hLift).1 γ.C).2.2.1⟩
  exact CutOperatorIdentity.isOp γ s' s Λ hPc hΨ hpbc (hop s' s hA) hPB hL hA hQ hB b y
theorem realizesWeightedCorrespondence_of_cutArrowWeights (hW : CutArrowWeights Λ l) (hOp : OpDef Λ l) (hMd : ModelProperties Λ l) (hPc : PieceCalculus Λ) : RealizesWeightedCorrespondence Λ l :=
  rlGcr Λ l (cutCoh_of Λ l (cutArrowRealizesOperator_holds Λ l hOp hMd hPc) hW) hMd hPc
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PointwiseWeightCriterion
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M}
def WtPt (κ : CutCohomologicalCorrespondence Λ A' A s' s) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) : Prop :=
  ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ ⦃G' : SmallScheme₂⦄ ⦃g' : G' ⟶ κ.C⦄ ⦃p' : G' ⟶ Sp (ResidueField O)⦄ ⦃J' : D Λ G'⦄
    ⦃P' : D Λ (Sp (ResidueField O))⦄ (φ' : DerivedArrowOver p' 0 J' P') (ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))))
    (χ : DerivedArrowOver x.1 0 P' κ.P), IsBC φ' κ.φ ψ χ → ∀ τ' : DerivedArrowOver (𝟙 _) 0 (done Λ _) P',
    τ'.comp χ x.1 0 = (s.fr Λ x.1).comp κ.u x.1 0 → ∀ (a : κ.LiftableFibrePoints x g' p') (w : EtaleHypercohomology P' 0),
    (∀ b : κ.LiftableFibrePoints x g' p', b ≠ a → (κ.frB ψ b).act (φ'.act w 0) 0 = 0) →
    τ'.act w 0 = ((ρ x a.tg : ℤ) : Λ) • (κ.frB ψ a).act (φ'.act w 0) 0
theorem isWt_of [CharZero K] {l : ℕ} (hS : PushforwardFibreFunctions Λ l) (hl : IsUnit (l : O)) (hLift : LiftP O K)
    (κ : CutCohomologicalCorrespondence Λ A' A s' s) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) (hT' : IsSmoothLocusPiece A' s') (hT : IsSmoothLocusPiece A s)
    (h1 : ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L →
      (¬ ∃ a : Sp (ResidueField O) ⟶ κ.C, a ≫ κ.c₂ = x.1 ∧ a ≫ κ.c₁ = x'.1) → ρ x x' = 0)
    (h : WtPt κ ρ) : κ.IsWt ρ := by
  refine ⟨h1, ?_⟩
  intro x hx G' g' p' J' P' φ' ψ χ hbc τ' hτ w
  obtain ⟨-, -, -, hfin, hbij⟩ := hS O K hl hLift A' A s' s κ hT' hT x hx.1 φ' ψ χ hbc
  have := Fintype.ofFinite (κ.LiftableFibrePoints x g' p')
  classical
  let Fl : EtaleHypercohomology P' 0 →ₗ[Λ] (κ.LiftableFibrePoints x g' p' → EtaleHypercohomology (done Λ (Sp (ResidueField O))) 0) :=
    LinearMap.pi fun a ↦ ((κ.frB ψ a).actLinearMap 0 0) ∘ₗ (φ'.actLinearMap 0 0)
  have hFl : ∀ u a, Fl u a = (κ.frB ψ a).act (φ'.act u 0) 0 := fun _ _ ↦ rfl
  have hb : Function.Bijective Fl := hbij
  let e := LinearEquiv.ofBijective Fl hb
  have he : ∀ u, e u = Fl u := fun _ ↦ rfl
  let v : κ.LiftableFibrePoints x g' p' → EtaleHypercohomology P' 0 := fun a ↦ e.symm (Pi.single a (Fl w a))
  have hva : ∀ a, Fl (v a) = Pi.single a (Fl w a) := fun a ↦ by
    rw [← he]; exact LinearEquiv.apply_symm_apply e _
  have hw : w = ∑ a, v a := by
    apply hb.1
    rw [map_sum]
    simp only [hva]
    exact (Finset.univ_sum_single (Fl w)).symm
  rw [finsum_eq_sum_of_fintype]
  conv_lhs => rw [hw]
  rw [show τ'.act (∑ a, v a) 0 = ∑ a, τ'.act (v a) 0 from map_sum (τ'.actLinearMap 0 0) v Finset.univ]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have key := h x hx φ' ψ χ hbc τ' hτ a (v a) (fun b hb ↦ by
    rw [← hFl, hva, Pi.single_eq_of_ne hb])
  rw [key, ← hFl, ← hFl, hva, Pi.single_eq_same]
end PointwiseWeightCriterion
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing CutClosedSubscheme CutCorrespondenceConstruction CutOperatorArrow PointwiseWeightCriterion
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def CutArrowPointWeight : Prop := ForallTraits l fun O K _ _ _ _ => ∀ (hL : LiftP O K) (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A) (s' : TruncationPiece A'.M)
  (s : TruncationPiece A.M) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) (hPB : A'.HasProperBaseChange Λ) (hB : Bdd (s'.ob (A'.Ψ Λ))) (hA : γ.Adm s' s)
  (hQ : γ.HasFiniteTargets s'.L s.Y), IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s →
  (∀ y : A.Pt, y.red.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L → ρ y.red x' = (γ.hk (Finsupp.single y 1)).mapDomain Pt.red x') →
  WtPt (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)) ρ
theorem cutArrowWeights_of_pointWeight (hP : CutArrowPointWeight Λ l) (hS : PushforwardFibreFunctions Λ l) : CutArrowWeights Λ l := by
  intro O K _ _ _ _ _ hl hLift hL A' A γ s' s ρ hPB hB hA hQ hT' hT hρ h1
  exact isWt_of hS hl hLift _ ρ hT' hT h1 (hP O K hl hLift hL A' A γ s' s ρ hPB hB hA hQ hT' hT hρ)
theorem rlGcr_of_wtPt (hP : CutArrowPointWeight Λ l) (hS : PushforwardFibreFunctions Λ l) (hOp : OpDef Λ l) (hMd : ModelProperties Λ l) (hPc : PieceCalculus Λ) :
    RealizesWeightedCorrespondence Λ l :=
  realizesWeightedCorrespondence_of_cutArrowWeights Λ l (cutArrowWeights_of_pointWeight Λ l hP hS) hOp hMd hPc
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace OpenCorrespondenceFiniteness
open IntegralModel₂ MiddleDegreeVanishing CutClosedSubscheme
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M)
def gO (V : A.M.Opens) : γ.C.M.Opens :=
  γ.c₂ ⁻¹ᵁ V ⊓ γ.c₁ ⁻¹ᵁ (s'.Y ⊓ ⟨(s'.t.T')ᶜ, s'.t.cT'.isOpen_compl⟩)
variable {γ s' s}
omit [Trait O K] in
theorem tgt_L {V : A.M.Opens} (hA : γ.Adm s' s) (z : γ.C.M) (hz : z ∈ gO γ s' V) (hx : γ.c₂ z ∈ s.L) :
    γ.c₁ z ∈ s'.L := by
  have hY' : γ.c₁ z ∈ (s'.Y : Set A'.M) := hz.2.1
  have hT'' : γ.c₁ z ∉ s'.t.T' := hz.2.2
  have hF : γ.c₁ z ∉ s'.F := fun h ↦ Set.disjoint_left.1 s'.dj h hY'
  obtain ⟨-, h2, -⟩ := (hA z).2 hx.1 hF
  exact ⟨hY', h2 hx.2.1, hT''⟩
omit [Trait O K] in
theorem mem_cut (z : γ.C.M) (hx : γ.c₂ z ∈ s.L) : z ∈ Set.range (cι γ s).base := by
  rw [range_cι]; exact Or.inl hx.2.1
theorem finite_closedPoints_gO (hL : LiftP O K) (hA : γ.Adm s' s) (hQ : γ.HasFiniteTargets s'.L s.Y) (V : A.M.Opens) (x : A.SpecialFibrePoints₂)
    (hx : x.pt ∈ s.L) : {z : γ.C.SpecialFibrePoints₂ | z.pt ∈ gO γ s' V ∧ z.map γ.c₂ γ.o₂ = x}.Finite := by
  have hS := (hQ x hx.1).to_subtype
  have key : ∀ z : {z : γ.C.SpecialFibrePoints₂ | z.pt ∈ gO γ s' V ∧ z.map γ.c₂ γ.o₂ = x},
      z.1.map γ.c₁ γ.o₁ ∈ {x' : A'.SpecialFibrePoints₂ | x'.pt ∈ s'.L ∧ ∃ y' y, γ.Rel y' y ∧ y'.red = x' ∧ y.red = x} := by
    intro z
    have hc : γ.c₂ z.1.pt = x.pt := congrArg SpecialFibrePoints₂.pt z.2.2
    obtain ⟨w, hw, -⟩ := hL γ.C z.1 ⊤ (by simp [dense_univ])
    refine ⟨tgt_L hA z.1.pt z.2.1 (hc ▸ hx), w.map γ.c₁ γ.o₁, w.map γ.c₂ γ.o₂, ⟨w, rfl, rfl⟩, ?_, ?_⟩
    · apply Subtype.ext
      show specMapOfRingHom₂ (residue O) ≫ w.1 ≫ γ.c₁ = z.1.1 ≫ γ.c₁
      rw [← Category.assoc]; exact congrArg (· ≫ γ.c₁) (congrArg Subtype.val hw)
    · apply Subtype.ext
      refine Eq.trans ?_ (congrArg Subtype.val z.2.2)
      show specMapOfRingHom₂ (residue O) ≫ w.1 ≫ γ.c₂ = z.1.1 ≫ γ.c₂
      rw [← Category.assoc]; exact congrArg (· ≫ γ.c₂) (congrArg Subtype.val hw)
  refine Set.finite_coe_iff.1 (Finite.of_injective (fun z ↦ (⟨z.1.map γ.c₁ γ.o₁, key z⟩ :
    {x' : A'.SpecialFibrePoints₂ | x'.pt ∈ s'.L ∧ ∃ y' y, γ.Rel y' y ∧ y'.red = x' ∧ y.red = x})) ?_)
  intro a b hab
  have e1 : a.1.1 ≫ γ.c₁ = b.1.1 ≫ γ.c₁ := congrArg (fun q ↦ q.1.1) hab
  have e2 : a.1.1 ≫ γ.c₂ = b.1.1 ≫ γ.c₂ := by
    have ha := congrArg Subtype.val a.2.2
    have hb := congrArg Subtype.val b.2.2
    exact ha.trans hb.symm
  apply Subtype.ext; apply Subtype.ext
  apply (cancel_mono (pullback.lift γ.c₁ γ.c₂ (γ.o₁.trans γ.o₂.symm))).1
  apply pullback.hom_ext
  · simpa only [Category.assoc, pullback.lift_fst] using e1
  · simpa only [Category.assoc, pullback.lift_snd] using e2
end OpenCorrespondenceFiniteness
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace RationalPointReduction
open IntegralModel₂ MiddleDegreeVanishing
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
variable {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A)
theorem red_map {B B' : IntegralModel₂ O K} (z : B.Pt) (c : B.M ⟶ B'.M) (h : c ≫ B'.f = B.f) :
    (z.map c h).red = z.red.map c h := by
  apply Subtype.ext
  show specMapOfRingHom₂ (residue O) ≫ z.1 ≫ c = (specMapOfRingHom₂ (residue O) ≫ z.1) ≫ c
  rw [Category.assoc]
theorem closedPoint_ext {a b : γ.C.SpecialFibrePoints₂} (h₁ : a.map γ.c₁ γ.o₁ = b.map γ.c₁ γ.o₁) (h₂ : a.map γ.c₂ γ.o₂ = b.map γ.c₂ γ.o₂) :
    a = b := by
  apply Subtype.ext
  apply (cancel_mono (pullback.lift γ.c₁ γ.c₂ (γ.o₁.trans γ.o₂.symm))).1
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst]; exact congrArg Subtype.val h₁
  · simp only [Category.assoc, pullback.lift_snd]; exact congrArg Subtype.val h₂
open Classical in
theorem count_eq (y : A.Pt) (hfin : {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y}.Finite) (a : γ.C.SpecialFibrePoints₂)
    (h₂ : a.map γ.c₂ γ.o₂ = y.red) (x' : A'.SpecialFibrePoints₂) (h₁ : a.map γ.c₁ γ.o₁ = x') :
    (γ.hk (Finsupp.single y 1)).mapDomain Pt.red x' =
      ∑ᶠ z : {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y ∧ z.red = a}, γ.wt z.1 := by
  have e0 : γ.hk (Finsupp.single y 1) =
      ∑ᶠ z : {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y}, Finsupp.single (z.1.map γ.c₁ γ.o₁) (γ.wt z.1) := by
    simp [WeightedCorrespondence.hk, Finsupp.linearCombination_single]
  have hs : (Function.support fun z : {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y} =>
      Finsupp.single (z.1.map γ.c₁ γ.o₁) (γ.wt z.1)).Finite := by
    have : Finite {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y} := hfin.to_subtype
    exact Set.toFinite _
  have e1 : (γ.hk (Finsupp.single y 1)).mapDomain Pt.red x' =
      ∑ᶠ z : {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y}, if (z.1.map γ.c₁ γ.o₁).red = x' then γ.wt z.1 else 0 := by
    rw [e0]
    have := AddMonoidHom.map_finsum ((Finsupp.applyAddHom x').comp (Finsupp.mapDomain.addMonoidHom Pt.red)) hs
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.applyAddHom_apply, Finsupp.mapDomain_single, Finsupp.single_apply] at this
    exact this
  rw [e1]
  have e2 : (∑ᶠ z : {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y}, if (z.1.map γ.c₁ γ.o₁).red = x' then γ.wt z.1 else 0) =
      ∑ᶠ z ∈ {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y}, if (z.map γ.c₁ γ.o₁).red = x' then γ.wt z else 0 :=
    finsum_set_coe_eq_finsum_mem (s := {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y})
      (f := fun z : γ.C.Pt => if (z.map γ.c₁ γ.o₁).red = x' then γ.wt z else 0)
  have e3 : (∑ᶠ z : {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y ∧ z.red = a}, γ.wt z.1) =
      ∑ᶠ z ∈ {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y ∧ z.red = a}, γ.wt z :=
    finsum_set_coe_eq_finsum_mem (s := {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y ∧ z.red = a}) (f := γ.wt)
  rw [e2, e3, finsum_mem_def, finsum_mem_def]
  apply finsum_congr
  intro z
  by_cases hz : z.map γ.c₂ γ.o₂ = y
  · have key : (z.map γ.c₁ γ.o₁).red = x' ↔ z.red = a := by
      rw [red_map]
      constructor
      · intro h
        apply closedPoint_ext γ
        · rw [h, h₁]
        · rw [← red_map, hz, h₂]
      · intro h; rw [h, h₁]
    by_cases hr : z.red = a
    · rw [Set.indicator_of_mem (show z ∈ {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y} from hz),
        Set.indicator_of_mem (show z ∈ {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y ∧ z.red = a} from ⟨hz, hr⟩),
        if_pos (key.2 hr)]
    · rw [Set.indicator_of_mem (show z ∈ {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y} from hz),
        Set.indicator_of_notMem (show z ∉ {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y ∧ z.red = a} from fun h => hr h.2),
        if_neg (fun h => hr (key.1 h))]
  · rw [Set.indicator_of_notMem (show z ∉ {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y} from hz),
      Set.indicator_of_notMem (show z ∉ {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y ∧ z.red = a} from fun h => hz h.1)]
end RationalPointReduction
namespace RationalPointReduction
open IntegralModel₂ MiddleDegreeVanishing
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem exists_pt {A : IntegralModel₂ O K} (x : A.SpecialFibrePoints₂) (hsp : x.pt ∈ A.sp) (hcl : IsClosed ({x.pt} : Set A.M))
    (hinj : Function.Injective (SpecialFibrePoints₂.pt : A.SpecialFibrePoints₂ → A.M))
    (hex : ∀ T : Set A.M, IsLocallyClosed T → T ⊆ A.sp → T.Nonempty → ∃ y : A.Pt, y.red.pt ∈ T) :
    ∃ y : A.Pt, y.red = x := by
  obtain ⟨y, hy⟩ := hex {x.pt} hcl.isLocallyClosed (Set.singleton_subset_iff.2 hsp) (Set.singleton_nonempty _)
  exact ⟨y, hinj hy⟩
variable {A' A : IntegralModel₂ O K} (γ : WeightedCorrespondence A' A)
theorem rho_eq {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ)
    (hρ : ∀ y : A.Pt, y.red.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L →
      ρ y.red x' = (γ.hk (Finsupp.single y 1)).mapDomain Pt.red x')
    (y : A.Pt) (hy : y.red.pt ∈ s.L) (hfin : {z : γ.C.Pt | z.map γ.c₂ γ.o₂ = y}.Finite) (a : γ.C.SpecialFibrePoints₂)
    (h₂ : a.map γ.c₂ γ.o₂ = y.red) (h₁ : (a.map γ.c₁ γ.o₁).pt ∈ s'.L) :
    ρ y.red (a.map γ.c₁ γ.o₁) = ∑ᶠ z : {z : γ.C.Pt // z.map γ.c₂ γ.o₂ = y ∧ z.red = a}, γ.wt z.1 := by
  rw [hρ y hy _ h₁, count_eq γ y hfin a h₂ _ rfl]
end RationalPointReduction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing CutClosedSubscheme CutCorrespondenceConstruction CutOperatorArrow PointwiseWeightCriterion OpenCorrespondenceFiniteness
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def FibreFrameComparison : Prop := PieceCalculus Λ → ModelProperties Λ l → ForallTraits l fun O K _ _ _ _ => ∀ (hL : LiftP O K) (A' A : IntegralModel₂ O K) (γ : WeightedCorrespondence A' A) (s' : TruncationPiece A'.M)
  (s : TruncationPiece A.M) (hPB : A'.HasProperBaseChange Λ) (hB : Bdd (s'.ob (A'.Ψ Λ))) (hA : γ.Adm s' s) (hQ : γ.HasFiniteTargets s'.L s.Y),
  IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s → ∀ (V : A.M.Opens) [Smooth (V.ι ≫ A.f)] ⦃JC : D Λ γ.C.M⦄
  (eC : DerivedArrowOver (gO γ s' V).ι 0 (done Λ (gO γ s' V).toScheme) JC), eC.IsExt0 →
  ∀ (κC : DerivedArrowOver (𝟙 γ.C.M) 0 (done Λ γ.C.M) JC),
  IsKap (gO γ s' V).ι (Category.comp_id _) (DerivedArrowOver.id (done Λ γ.C.M)) eC κC →
  ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → x.pt ∈ V →
  ∀ ⦃G' : SmallScheme₂⦄ ⦃g' : G' ⟶ cS γ s⦄ ⦃p' : G' ⟶ Sp (ResidueField O)⦄ ⦃J' : D Λ G'⦄ ⦃P' : D Λ (Sp (ResidueField O))⦄
    (φ' : DerivedArrowOver p' 0 J' P') (ψ : DerivedArrowOver g' 0 J' (cW γ s' s Λ)) (χ : DerivedArrowOver x.1 0 P' (correspondencePushforward γ s' s Λ)),
    IsBC φ' (derivedPushArrow (cι γ s ≫ γ.c₂) (cW γ s' s Λ)) ψ χ →
  ∃ (G'' : SmallScheme₂) (g'' : G'' ⟶ γ.C.M) (p'' : G'' ⟶ Sp (ResidueField O)) (J'' : D Λ G'')
    (P'' : D Λ (Sp (ResidueField O))) (φ'' : DerivedArrowOver p'' 0 J'' P'') (ψ'' : DerivedArrowOver g'' 0 J'' JC)
    (χ'' : DerivedArrowOver x.1 0 P'' (chosenDerivedPush γ.c₂ JC)) (ζ : DerivedArrowOver (𝟙 _) 0 P'' P'),
    IsBC φ'' (derivedPushArrow γ.c₂ JC) ψ'' χ'' ∧
    (∀ τ'' : DerivedArrowOver (𝟙 _) 0 (done Λ _) P'', τ''.comp χ'' x.1 0 =
      (A.frm Λ x.1).comp ((γ.uC Λ).comp (chosenDerivedPushMap γ.c₂ κC) (𝟙 _) 0) x.1 0 →
      (τ''.comp ζ (𝟙 _) 0).comp χ x.1 0 = (s.fr Λ x.1).comp (uCut γ s' s Λ) x.1 0) ∧
    ∃ e : (cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).LiftableFibrePoints x g' p' ≃
      {a : Sp (ResidueField O) ⟶ (gO γ s' V).toScheme //
        ∃ a' : Sp (ResidueField O) ⟶ G'', a' ≫ p'' = 𝟙 _ ∧ a' ≫ g'' = a ≫ (gO γ s' V).ι},
      (∀ a, (e a).1 ≫ (gO γ s' V).ι = a.1 ≫ cι γ s) ∧
      ∀ a (w : EtaleHypercohomology P' 0), (frS eC ψ'' (e a).1 (Classical.choose (e a).2) (Classical.choose_spec (e a).2).2).act
        (φ''.act (ζ.act w 0) 0) 0 = ((cutCorrespondenceOf γ s' s Λ hPB hL hA hQ hB (uCut γ s' s Λ)).frB ψ a).act (φ'.act w 0) 0
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing CutClosedSubscheme CutCorrespondenceConstruction CutOperatorArrow PointwiseWeightCriterion OpenCorrespondenceFiniteness
variable (Λ : Type) [CommRing Λ] (l : ℕ)
theorem cutArrowPointWeight_of_fibreFrameComparison (hC : FibreFrameComparison Λ l) (hW : WtL Λ l) (hGc : GcEx Λ l) (hPc : PieceCalculus Λ) (hMd : ModelProperties Λ l) :
    CutArrowPointWeight Λ l := by
  intro O K _ _ _ _ _ hl hLift hL A' A γ s' s ρ hPB hB hA hQ hT' hT hρ
  intro x hx G' g' p' J' P' φ' ψ χ hbc τ' hτ a w hw
  obtain ⟨y, rfl, -⟩ := hL A x ⊤ (by simp [dense_univ])
  obtain ⟨Y₀, hsm, hLY⟩ := hT.2.2.2
  have := hsm
  have hxV : y.red.pt ∈ Y₀ := hLY hx
  obtain ⟨JC, eC, heC, -⟩ := exists_isExt0 (gO γ s' Y₀).ι (done Λ (gO γ s' Y₀).toScheme)
  obtain ⟨κC, hκC, -⟩ := existsUnique_isKap (gO γ s' Y₀).ι (Category.comp_id _) (DerivedArrowOver.id_isCartesianOfDegree (done Λ γ.C.M)) heC
  have hfinΓ := finite_closedPoints_gO hLift hA hQ Y₀ y.red hx
  have hWt := hW O K hl hLift A' A γ Y₀ (gO γ s' Y₀) hPB inf_le_left eC heC κC hκC y hxV hfinΓ
  obtain ⟨G'', g'', p'', J'', P'', φ'', ψ'', χ'', ζ, hbc'', hζ, e, he1, he2⟩ :=
    hC hPc hMd O K hl hLift hL A' A γ s' s hPB hB hA hQ hT' hT Y₀ eC heC κC hκC y.red hx hxV φ' ψ χ hbc
  obtain ⟨τ'', hτ''⟩ := (hbc''.c₂.bij (𝟙 _) y.red.1 (Category.id_comp _) 0 0 (add_zero 0) (done Λ _)).2
    ((A.frm Λ y.red.1).comp ((γ.uC Λ).comp (chosenDerivedPushMap γ.c₂ κC) (𝟙 _) 0) y.red.1 0)
  simp only at hτ''
  have hτeq : τ' = τ''.comp ζ (𝟙 _) 0 :=
    (hbc.c₂.bij (𝟙 _) y.red.1 (Category.id_comp _) 0 0 (add_zero 0) (done Λ _)).1 (hτ.trans (hζ τ'' hτ'').symm)
  have hsum := hWt φ'' ψ'' χ'' hbc'' τ'' hτ'' (ζ.act w 0)
  rw [hτeq, show (τ''.comp ζ (𝟙 _) 0).act w 0 = τ''.act (ζ.act w 0) 0 from
    (DerivedArrowOver.act_act τ'' ζ w (Category.id_comp _) (by simp) (by simp) (by simp)).symm, hsum,
    ← finsum_comp_equiv e, finsum_eq_single _ a]
  · rw [he2 a w]
    congr 1
    have ha := Classical.choose a.2
    have hC' : (e a).1 ≫ (gO γ s' Y₀).ι ≫ γ.C.f = specMapOfRingHom₂ (residue O) := by
      rw [← Category.assoc, he1 a]; exact cut_point_comp_eq_spm_residue γ s a.1 y.red ha
    beta_reduce
    rw [dif_pos hC']
    have hfinY := ((hGc O K hl hLift).2.2.2 A' A γ).1 y
    have h₂ : (γ.qt (gO γ s' Y₀) (e a).1 hC').map γ.c₂ γ.o₂ = y.red := by
      apply Subtype.ext
      show ((e a).1 ≫ (gO γ s' Y₀).ι) ≫ γ.c₂ = y.red.1
      rw [he1 a]; exact (Category.assoc _ _ _).trans ha
    have htg : (γ.qt (gO γ s' Y₀) (e a).1 hC').map γ.c₁ γ.o₁ = a.tg := by
      apply Subtype.ext
      show ((e a).1 ≫ (gO γ s' Y₀).ι) ≫ γ.c₁ = a.1 ≫ (cι γ s ≫ γ.c₁)
      rw [he1 a]; exact Category.assoc _ _ _
    have h₁ : ((γ.qt (gO γ s' Y₀) (e a).1 hC').map γ.c₁ γ.o₁).pt ∈ s'.L := by
      rw [htg]; exact (Classical.choose_spec a.2).1
    rw [← RationalPointReduction.rho_eq γ ρ hρ y hx hfinY _ h₂ h₁, htg]
  · intro b hb
    rw [he2 b w, hw b hb, smul_zero]
theorem rlGcr_of_fibreFrameComparison (hC : FibreFrameComparison Λ l) (hW : WtL Λ l) (hGc : GcEx Λ l) (hS : PushforwardFibreFunctions Λ l) (hOp : OpDef Λ l)
    (hMd : ModelProperties Λ l) (hPc : PieceCalculus Λ) : RealizesWeightedCorrespondence Λ l :=
  rlGcr_of_wtPt Λ l (cutArrowPointWeight_of_fibreFrameComparison Λ l hC hW hGc hPc hMd) hS hOp hMd hPc
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace FibreStalkFrames
variable {Λ : Type} [CommRing Λ]
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]

theorem done_ge (X : SmallScheme₂) : (done Λ X).IsGE 0 :=
  inferInstanceAs (((DerivedCategory.singleFunctor (Sh Λ X) 0).obj (one Λ X)).IsGE 0)

theorem done_le (X : SmallScheme₂) : (done Λ X).IsLE 0 :=
  inferInstanceAs (((DerivedCategory.singleFunctor (Sh Λ X) 0).obj (one Λ X)).IsLE 0)

theorem subsingleton_cohomology_point {Ω : Type} [Field Ω] [IsAlgClosed Ω] (n : ℤ) (hn : n ≠ 0) :
    Subsingleton (EtaleHypercohomology (done Λ (Sp Ω)) n) := by
  rcases lt_or_gt_of_ne hn with h | h
  · exact (isGE_iff_hypercohomology (done Λ (Sp Ω)) 0).1 (done_ge _) n h
  · exact (isLE_iff_hypercohomology (done Λ (Sp Ω)) 0).1 (done_le _) n h

theorem finite_fibre_points {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} (κ : CutCohomologicalCorrespondence Λ A' A s' s) (x : A.SpecialFibrePoints₂)
    (hx : x.pt ∈ (s.Y : Set A.M)) {G' : SmallScheme₂} (g' : G' ⟶ κ.C) (p' : G' ⟶ Sp (ResidueField O)) :
    Finite (κ.LiftableFibrePoints x g' p') := by
  have := κ.fin x hx
  exact Finite.of_injective (fun a : κ.LiftableFibrePoints x g' p' => (⟨a.1, a.2.choose, a.2.choose_spec.1⟩ :
    {a : Sp (ResidueField O) ⟶ κ.C // a ≫ κ.c₂ = x.1 ∧ κ.c₁ (a (closedPoint _)) ∈ s'.L}))
    fun a b h => by have := congrArg Subtype.val h; exact Subtype.ext this

theorem frB_isCartesianOfDegree {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} (κ : CutCohomologicalCorrespondence Λ A' A s' s)
    (hfr : ∀ z : GPt κ.C, κ.c₁ z.pt ∈ s'.L → (κ.frC z.x).IsCartesianOfDegree) {x : A.SpecialFibrePoints₂} {G' : SmallScheme₂} {g' : G' ⟶ κ.C}
    {p' : G' ⟶ Sp (ResidueField O)} {J' : D Λ G'} (ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))))
    (hψ : ψ.IsCartesianOfDegree) (a : κ.LiftableFibrePoints x g' p') [IsAlgClosed (ResidueField O)] : (κ.frB ψ a).IsCartesianOfDegree := by
  have hex : ∃ r : DerivedArrowOver a.up 0 (done Λ _) J', r.comp ψ a.1 0 a.up_spec.2 = κ.frC a.1 :=
    (hψ.bij a.up a.1 a.up_spec.2 0 0 (add_zero 0) _).2 _
  have hspec : (κ.frB ψ a).comp ψ a.1 0 a.up_spec.2 = κ.frC a.1 := Classical.epsilon_spec hex
  exact DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hspec]; exact hfr ⟨ResidueField O, a.1⟩ a.2.choose_spec.1) hψ

theorem stalk_description_cut_correspondence (hP : PieceCalculus Λ) {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} (κ : CutCohomologicalCorrespondence Λ A' A s' s)
    (hΨ : (A'.Ψ Λ).IsGE 0)
    (hz : ∀ z : GPt κ.C, κ.c₂ z.pt ∈ (s.Y : Set A.M) → κ.c₁ z.pt ∉ s'.L →
      IsZero ((derivedEtalePullback Λ z.x).obj ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))))
    (hfr : ∀ z : GPt κ.C, κ.c₁ z.pt ∈ s'.L → (κ.frC z.x).IsCartesianOfDegree)
    (x : A.SpecialFibrePoints₂) (hx : x.pt ∈ (s.Y : Set A.M)) {G' : SmallScheme₂} {g' : G' ⟶ κ.C} {p' : G' ⟶ Sp (ResidueField O)}
    {J' : D Λ G'} {P' : D Λ (Sp (ResidueField O))} (φ' : DerivedArrowOver p' 0 J' P')
    (ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ)))) (χ : DerivedArrowOver x.1 0 P' κ.P) (hbc : IsBC φ' κ.φ ψ χ) :
    φ'.IsPush ∧ P'.IsGE 0 ∧ P'.IsLE 0 ∧ Finite (κ.LiftableFibrePoints x g' p') ∧
      Function.Bijective fun (w : EtaleHypercohomology P' 0) (a : κ.LiftableFibrePoints x g' p') => (κ.frB ψ a).act (φ'.act w 0) 0 := by
  have : IsAlgClosed (ResidueField O) := Trait.cl' (K := K)
  have sq := hbc.sq
  have hB : Bdd ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))) := (DerivedArrowOver.cart_isCartesianOfDegree κ.c₁ _).bdd ⟨0, (hP.bdd s' 0 hΨ).1⟩
  have : IsQuasiCompactSeparated (Sp (ResidueField O)) := ⟨inferInstance, inferInstance⟩
  have hpush : φ'.IsPush := κ.pbc κ.c₂ (𝟙 _) (𝟙 _) IsPullback.of_id_fst x.1 φ' κ.φ ψ χ hbc hB κ.hφ
  have : IsProper p' := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) sq inferInstance
  have hfin : Finite (κ.LiftableFibrePoints x g' p') := finite_fibre_points κ x hx g' p'
  have hs : ∀ a : κ.LiftableFibrePoints x g' p', a.up ≫ p' = 𝟙 _ := fun a => a.up_spec.1
  have hinj : Function.Injective fun a : κ.LiftableFibrePoints x g' p' => a.up := fun a b h => by
    have e : a.1 = b.1 := by rw [← a.up_spec.2, ← b.up_spec.2]; exact congrArg (· ≫ g') h
    exact Subtype.ext e
  have hS : VanOn J' (g' ⁻¹' {c | κ.c₂ c ∈ (s.Y : Set A.M) ∧ κ.c₁ c ∉ s'.L}) :=
    res_vanOn_pull hbc.c₁ fun z hz' => hz z hz'.1 hz'.2
  have hzero : ∀ y : Sp (ResidueField O) ⟶ G', y ≫ p' = 𝟙 _ → (∀ a : κ.LiftableFibrePoints x g' p', y ≠ a.up) →
      IsZero ((derivedEtalePullback Λ y).obj J') := by
    intro y hy hne
    have hc : (y ≫ g') ≫ κ.c₂ = x.1 := by rw [Category.assoc, sq.w, ← Category.assoc, hy, Category.id_comp]
    have hL : κ.c₁ ((y ≫ g') (closedPoint _)) ∉ s'.L := by
      intro hL
      let a : κ.LiftableFibrePoints x g' p' := ⟨y ≫ g', hc, hL, y, hy, rfl⟩
      exact hne a (sq.hom_ext (by rw [a.up_spec.2]) (by rw [a.up_spec.1, hy]))
    have e1 : ((y ≫ g') ≫ κ.c₂) (closedPoint _) = κ.c₂ (g' (y (closedPoint _))) := rfl
    rw [hc] at e1
    exact hS ⟨ResidueField O, y⟩ ⟨e1 ▸ hx, hL⟩
  have hv := PointBijectionVanishing.van_off (Λ := Λ) p' (fun a : κ.LiftableFibrePoints x g' p' => a.up) hs J' hzero
  have he : ∀ a : κ.LiftableFibrePoints x g' p', (κ.frB ψ a).IsCartesianOfDegree := fun a => frB_isCartesianOfDegree κ hfr ψ hbc.c₁ a
  have hbij : ∀ n : ℤ, Function.Bijective fun (w : EtaleHypercohomology P' n) (a : κ.LiftableFibrePoints x g' p') =>
      (κ.frB ψ a).act (φ'.act w n) n := by
    intro n
    have h1 : Function.Bijective fun (c : EtaleHypercohomology J' n) (a : κ.LiftableFibrePoints x g' p') => (κ.frB ψ a).act c n :=
      PointBijectionVanishing.bij_pts (Λ := Λ) p' (fun a : κ.LiftableFibrePoints x g' p' => a.up) hs hinj J' hv (fun a => κ.frB ψ a) he n
    have h2 : Function.Bijective fun w : EtaleHypercohomology P' n => φ'.act w n := hpush.acyc n n (zero_add n)
    exact h1.comp h2
  have hsub : ∀ n : ℤ, n ≠ 0 → Subsingleton (EtaleHypercohomology P' n) := fun n hn => by
    have := subsingleton_cohomology_point (Λ := Λ) (Ω := ResidueField O) n hn
    exact (hbij n).1.subsingleton
  exact ⟨hpush, (isGE_iff_hypercohomology P' 0).2 fun n hn => hsub n hn.ne, (isLE_iff_hypercohomology P' 0).2 fun n hn => hsub n hn.ne',
    hfin, hbij 0⟩

end FibreStalkFrames

theorem rlStk (Λ : Type) [CommRing Λ] (l : ℕ) (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (hSh : PulledBackPieceSheaf Λ l) : PushforwardFibreFunctions Λ l := by
  intro O K _ _ _ _ _ hl hL A' A s' s κ h' h x hx G' g' p' J' P' φ' ψ χ hbc
  obtain ⟨-, -, hz, hfr⟩ := hSh O K hl hL A' A s' s κ h' h
  exact FibreStalkFrames.stalk_description_cut_correspondence hP κ ((hM O K hl hL).1 A').2.2.1 hz hfr x hx φ' ψ χ hbc
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def ZeroWeightRestrictionVanishing : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ (A' A : IntegralModel₂ O K) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (κ : CutCohomologicalCorrespondence Λ A' A s' s) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ),
    IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s → κ.IsWt ρ → (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L → ρ x x' = 0) →
    (s.res (A.Ψ Λ)).comp κ.u (s.Y.ι ≫ 𝟙 A.M) 0 = 0
namespace CorrespondenceActionVanishing
variable {Λ}
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem bdd_ob_nearbyCycles (hP : PieceCalculus Λ) {A : IntegralModel₂ O K} (s : TruncationPiece A.M) (h : (A.Ψ Λ).IsGE 0) : Bdd (s.ob (A.Ψ Λ)) :=
  ⟨0, (hP.bdd s 0 h).1⟩
theorem vanOn_push_F (hP : PieceCalculus Λ) {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} (κ : CutCohomologicalCorrespondence Λ A' A s' s)
    (h : (A'.Ψ Λ).IsGE 0) : VanOn κ.P s.F := by
  have hB : Bdd ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))) :=
    (DerivedArrowOver.cart_isCartesianOfDegree κ.c₁ (s'.ob (A'.Ψ Λ))).bdd (bdd_ob_nearbyCycles hP s' h)
  have hv : VanOn ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))) (κ.c₁ ⁻¹' s'.F) :=
    res_vanOn_pull (DerivedArrowOver.cart_isCartesianOfDegree κ.c₁ (s'.ob (A'.Ψ Λ))) (hP.out s' (A'.Ψ Λ)).1
  exact vanOn_push_of_properBaseChange κ.pbc hB κ.hφ hv fun z hz => κ.adF z hz
theorem u_zero (hP : PieceCalculus Λ) {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} (κ : CutCohomologicalCorrespondence Λ A' A s' s)
    (h' : (A'.Ψ Λ).IsGE 0) (h : (A.Ψ Λ).IsGE 0) (hY : (s.res (A.Ψ Λ)).comp κ.u (s.Y.ι ≫ 𝟙 A.M) 0 = 0) : κ.u = 0 := by
  have hv : VanOn ((derivedEtalePullback Λ (𝟙 A.M)).obj κ.P) s.F := by
    have := res_vanOn_pull (DerivedArrowOver.cart_isCartesianOfDegree (𝟙 A.M) κ.P) (vanOn_push_F hP κ h')
    simpa using this
  have hb := hP.adj s (𝟙 A.M) 0 κ.P ⟨0, h⟩ hv
  apply hb.1
  simp only
  rw [hY, DerivedArrowOver.comp_zero]
theorem act_zero_of {X Y : SmallScheme₂} {f : X ⟶ Y} {m n k : ℤ} {K' : D Λ X} {L : D Λ Y} (c : EtaleHypercohomology L n) (h : m + n = k) :
    (0 : DerivedArrowOver f m K' L).act c k = 0 := by
  have := DerivedArrowOver.add_act (0 : DerivedArrowOver f m K' L) 0 c h
  rw [add_zero] at this
  exact left_eq_add.mp this
end CorrespondenceActionVanishing
variable {Λ l} in
theorem realisationZeroWeights_of (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (hY : ZeroWeightRestrictionVanishing Λ l) : RealisationZeroWeights Λ l := by
  intro O K _ _ _ _ _ hl hL A' A s' s T ρ hR hρ b
  obtain ⟨h₁, h₂, κ, hop, hw⟩ := hR
  have hu : κ.u = 0 := CorrespondenceActionVanishing.u_zero hP κ ((hM O K hl hL).1 A').2.2.1 ((hM O K hl hL).1 A).2.2.1
    (hY O K hl hL A' A s' s κ ρ h₁ h₂ hw hρ)
  ext y
  obtain ⟨w, -, hw'⟩ := hop b y
  rw [← hw', hu, CorrespondenceActionVanishing.act_zero_of]
  rfl
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable (Λ : Type) [CommRing Λ] (l : ℕ)
def PtMod : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (P' : D Λ (Sp Ω)), P'.IsGE 0 → P'.IsLE 0 →
  ∀ τ' : DerivedArrowOver (𝟙 (Sp Ω)) 0 (done Λ (Sp Ω)) P', (∀ w : EtaleHypercohomology P' 0, τ'.act w 0 = 0) → τ' = 0
def PointwiseVanishingCriterion : Prop := ForallTraits l fun O K _ _ _ _ =>
  ∀ (A' A : IntegralModel₂ O K) (s' : TruncationPiece A'.M) (s : TruncationPiece A.M) (κ : CutCohomologicalCorrespondence Λ A' A s' s), IsSmoothLocusPiece A' s' → IsSmoothLocusPiece A s →
    (∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → (s.fr Λ x.1).comp κ.u x.1 0 = 0) →
    (s.res (A.Ψ Λ)).comp κ.u (s.Y.ι ≫ 𝟙 A.M) 0 = 0
namespace PointStalkVanishing
variable {Λ}
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
theorem pt_zero (hMod : PtMod Λ)
    {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} (κ : CutCohomologicalCorrespondence Λ A' A s' s) (ρ : A.SpecialFibrePoints₂ → A'.SpecialFibrePoints₂ →₀ ℤ) (hw : κ.IsWt ρ)
    (hρ : ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ x' : A'.SpecialFibrePoints₂, x'.pt ∈ s'.L → ρ x x' = 0)
    (hst : ∀ x : A.SpecialFibrePoints₂, x.pt ∈ s.L → ∀ ⦃G' : SmallScheme₂⦄ ⦃g' : G' ⟶ κ.C⦄ ⦃p' : G' ⟶ Sp (ResidueField O)⦄ ⦃J' : D Λ G'⦄
      ⦃P' : D Λ (Sp (ResidueField O))⦄ (φ' : DerivedArrowOver p' 0 J' P') (ψ : DerivedArrowOver g' 0 J' ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))))
      (χ : DerivedArrowOver x.1 0 P' κ.P), IsBC φ' κ.φ ψ χ → φ'.IsPush ∧ P'.IsGE 0 ∧ P'.IsLE 0)
    (x : A.SpecialFibrePoints₂) (hx : x.pt ∈ s.L) : (s.fr Λ x.1).comp κ.u x.1 0 = 0 := by
  have : IsAlgClosed (ResidueField O) := (inferInstance : Trait O K).cl'
  have sq := IsPullback.of_hasPullback κ.c₂ x.1
  obtain ⟨φ', hbc⟩ := exists_isBC sq κ.φ (DerivedArrowOver.cartesianArrow (pullback.fst κ.c₂ x.1) _) (DerivedArrowOver.cartesianArrow x.1 κ.P)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  obtain ⟨τ', hτ'⟩ := (DerivedArrowOver.cart_isCartesianOfDegree x.1 κ.P).bij (𝟙 _) x.1 (by simp) 0 0 (by omega) (done Λ _)
    |>.2 ((s.fr Λ x.1).comp κ.u x.1 0)
  obtain ⟨-, h0, h1⟩ := hst x hx φ' _ _ hbc
  have hz : τ' = 0 := by
    apply hMod _ _ h0 h1
    intro w
    rw [hw.2 x hx φ' _ _ hbc τ' hτ' w]
    apply finsum_eq_zero_of_forall_eq_zero
    intro a
    have ha : a.tg.pt ∈ s'.L := (Classical.choose_spec a.2).1
    rw [hρ x hx a.tg ha, Int.cast_zero, zero_smul]
  rw [← hτ', hz]
  exact DerivedArrowOver.zero_comp _ _ _
end PointStalkVanishing
variable {Λ l} in
theorem zeroWeightRestrictionVanishing_of_pointwise (hS : PushforwardFibreFunctions Λ l) (hMod : PtMod Λ) (hB : PointwiseVanishingCriterion Λ l) : ZeroWeightRestrictionVanishing Λ l := by
  intro O K _ _ _ _ _ hl hL A' A s' s κ ρ h₁ h₂ hw hρ
  refine hB O K hl hL A' A s' s κ h₁ h₂ fun x hx => PointStalkVanishing.pt_zero hMod κ ρ hw hρ ?_ x hx
  intro x hx G' g' p' J' P' φ' ψ χ hbc
  obtain ⟨hp, h0, h1, -⟩ := hS O K hl hL A' A s' s κ h₁ h₂ x hx.1 φ' ψ χ hbc
  exact ⟨hp, h0, h1⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
variable {Λ : Type} [CommRing Λ]
namespace SigmaArrowVanishing
theorem eq_zero_of_act_degree_zero_eq_zero {Ω : Type} [Field Ω] [IsAlgClosed Ω] {M : ModuleCat.{0} Λ}
    (σ : DerivedArrowOver (𝟙 (Sp Ω)) 0 (done Λ (Sp Ω)) ((singleTerm₂ Λ (Sp Ω)).obj ((cst Λ (Sp Ω)).obj M)))
    (hσ : ∀ c : EtaleHypercohomology ((singleTerm₂ Λ (Sp Ω)).obj ((cst Λ (Sp Ω)).obj M)) 0, σ.act c 0 = 0) : σ = 0 := by
  have := cst_isEquivalence (Λ := Λ) (Ω := Ω)
  obtain ⟨E, rfl⟩ := (extEquiv ((cst Λ (Sp Ω)).obj M) (one Λ (Sp Ω)) 0).surjective σ
  obtain ⟨b, rfl⟩ := (Abelian.Ext.mk₀_bijective (X := (cst Λ (Sp Ω)).obj M) (Y := one Λ (Sp Ω))).2 E
  obtain ⟨g, rfl⟩ := (cst Λ (Sp Ω)).map_surjective b
  rw [extEquiv_mk₀] at hσ ⊢
  have hg : g = 0 := by
    ext m
    have h1 := lcEquiv_map (X := Sp Ω) g ((lcEquiv (Sp Ω) M).symm (LocallyConstant.const _ m))
      (IsLocalRing.closedPoint Ω)
    rw [hσ, map_zero, LinearEquiv.apply_symm_apply] at h1
    have h2 : ConcreteCategory.hom g m = 0 := h1.symm
    simpa using h2
  rw [hg, Functor.map_zero, Functor.map_zero]
  unfold DerivedArrowOver.ofD₀ DerivedArrowOver.ofD DerivedArrowOver.mk
  rw [ShiftedHom.mk₀_zero, ShiftedHom.comp_zero]
  rfl
end SigmaArrowVanishing
variable (Λ) in
theorem ptMod : PtMod Λ := by
  intro Ω _ _ P' h0 h1 τ' hτ
  obtain ⟨F, a, ha⟩ := exists_single_isCartesianOfDegree P' 0
  have := cst_isEquivalence (Λ := Λ) (Ω := Ω)
  obtain ⟨M, ⟨e⟩⟩ : ∃ M, Nonempty ((cst Λ (Sp Ω)).obj M ≅ F) :=
    ⟨_, ⟨(cst Λ (Sp Ω)).objObjPreimageIso F⟩⟩
  have ha₂ : (a.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (Sp Ω)).map e.hom)) (𝟙 _) 0).IsCartesianOfDegree :=
    ha.comp ((DerivedArrowOver.ofD₀_isCartesianOfDegree _).2 inferInstance) _ _
  have hb := ha₂.bij (𝟙 _) (𝟙 _) (by simp) 0 0 (by omega) (done Λ (Sp Ω))
  have key : τ'.comp (a.comp (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ (Sp Ω)).map e.hom)) (𝟙 _) 0) (𝟙 _) 0 = 0 := by
    apply SigmaArrowVanishing.eq_zero_of_act_degree_zero_eq_zero
    intro c
    rw [← DerivedArrowOver.act_act τ' _ c (a := 0) (b := 0) (d := 0) (by simp) rfl rfl rfl]
    exact hτ _
  exact hb.1 (key.trans (DerivedArrowOver.zero_comp _ _ _).symm)
variable {l : ℕ} in
theorem realisationZeroWeights_main (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) (hS : PushforwardFibreFunctions Λ l) (hB : PointwiseVanishingCriterion Λ l) : RealisationZeroWeights Λ l :=
  realisationZeroWeights_of hP hM (zeroWeightRestrictionVanishing_of_pointwise hS (ptMod Λ) hB)
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace PieceObjectVanishing
variable {Λ : Type} [CommRing Λ]
theorem isZero_pullback_of_cartesian {W X : SmallScheme₂} {x : W ⟶ X} {K' : D Λ W} {J : D Λ X} (φ : DerivedArrowOver x 0 K' J) (h : φ.IsCartesianOfDegree)
    (hz : IsZero K') : IsZero ((derivedEtalePullback Λ x).obj J) := by
  have : IsIso (φ.hom : (derivedEtalePullback Λ x).obj J ⟶ K'⟦(0 : ℤ)⟧) := h
  exact hz.of_iso (asIso φ.hom ≪≫ (shiftFunctorZero (D Λ W) ℤ).app K')
theorem vanOn_ob_union_compl {X : SmallScheme₂} (t : ClosedPair X) (K : D Λ X) : VanOn (LocalisedObject t K) (t.T' ∪ t.Tᶜ) := by
  intro x hx
  by_cases h' : x.pt ∈ t.T'
  · exact (lc t K).hι.1 x h'
  · have hT : x.pt ∉ t.T := by
      rcases hx with hx | hx
      · exact absurd hx h'
      · exact hx
    have hP : IsZero ((derivedEtalePullback Λ x.x).obj (lc t K).P) := (lc t K).hρ.1 x hT
    exact isZero_pullback_of_cartesian _ ((lc t K).hι.2 x h') hP
theorem isZero_stalk_piece_of_notMem (hP : PieceCalculus Λ) {X : SmallScheme₂} (s : TruncationPiece X) {K : D Λ X} (hK : Bdd K) (x : GPt X)
    (hx : x.pt ∈ (s.Y : Set X)) (hL : x.pt ∉ s.L) : IsZero ((derivedEtalePullback Λ x.x).obj (s.ob K)) := by
  obtain ⟨y, hy, -⟩ := exists_small (X := s.Y.toScheme) ⟨x.pt, hx⟩
  have hyp : s.Y.ι y.pt = x.pt := by rw [hy]; rfl
  have hv : VanOn (s.inn K) (s.Y.ι ⁻¹' (s.t.T' ∪ s.t.Tᶜ)) :=
    res_vanOn_pull (DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (LocalisedObject s.t K)) (vanOn_ob_union_compl s.t K)
  have hin : y.pt ∈ s.Y.ι ⁻¹' (s.t.T' ∪ s.t.Tᶜ) := by
    simp only [Set.mem_preimage, hyp, Set.mem_union, Set.mem_compl_iff]
    by_contra hc
    rw [not_or, not_not] at hc
    exact hL ⟨hx, hc.2, hc.1⟩
  have hz := hv y hin
  have hc : ((DerivedArrowOver.cartesianArrow y.x (s.inn K)).comp (s.res K) (y.x ≫ s.Y.ι) 0).IsCartesianOfDegree :=
    (DerivedArrowOver.cart_isCartesianOfDegree _ _).comp (hP.res s hK) _ _
  have h1 := isZero_pullback_of_cartesian _ hc hz
  refine isZero_of_pt_eq (s.ob K) (y.map s.Y.ι) x ?_ h1
  rw [← hyp]
  rfl
end PieceObjectVanishing
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
namespace LiftedPointFrames
variable {Λ : Type} [CommRing Λ]
theorem lift_pt {X : SmallScheme₂} (U : X.Opens) {Ω : Type} [Field Ω] (x : Sp Ω ⟶ X) (hx : x (closedPoint Ω) ∈ U) :
    ∃ v : Sp Ω ⟶ U.toScheme, v ≫ U.ι = x := by
  refine ⟨IsOpenImmersion.lift U.ι x ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨p, rfl⟩
  have : p = closedPoint Ω := Subsingleton.elim _ _
  subst this
  rw [Scheme.Opens.range_ι]
  exact hx
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
omit [Trait O K] in
theorem eta_spec {A : IntegralModel₂ O K} (h : (A.φΨ Λ).IsPush) : (A.φΨ Λ).comp (A.eta Λ) A.g 0 = DerivedArrowOver.u A.g := by
  obtain ⟨η, hη⟩ := (h 0 0 (by omega) (done Λ A.M)).2 (DerivedArrowOver.u A.g)
  exact Classical.epsilon_spec (p := fun η => (A.φΨ Λ).comp η A.g 0 = DerivedArrowOver.u A.g) ⟨η, by simpa using hη⟩
omit [Trait O K] in
theorem frm_spec {A : IntegralModel₂ O K} (Y₀ : A.M.Opens) [Smooth (Y₀.ι ≫ A.f)]
    (hη : ((DerivedArrowOver.cartesianArrow Y₀.ι (A.Ψ Λ)).comp (A.eta Λ) Y₀.ι 0).IsCartesianOfDegree)
    {Ω : Type} [Field Ω] (x : Sp Ω ⟶ A.M) (hx : x (closedPoint Ω) ∈ Y₀) :
    (A.frm Λ x).comp (A.eta Λ) x 0 = DerivedArrowOver.u x ∧ (A.frm Λ x).IsCartesianOfDegree := by
  obtain ⟨w, hw⟩ := lift_pt Y₀ x hx
  have hspec : (A.frm Λ x).comp (A.eta Λ) x 0 = DerivedArrowOver.u x := by
    obtain ⟨β, hβ⟩ := (hη.bij w x hw 0 0 (by omega) (done Λ (Sp Ω))).2 (DerivedArrowOver.u x)
    refine Classical.epsilon_spec (p := fun e : DerivedArrowOver x 0 (done Λ (Sp Ω)) (A.Ψ Λ) => e.comp (A.eta Λ) x 0 = DerivedArrowOver.u x)
      ⟨β.comp (DerivedArrowOver.cartesianArrow Y₀.ι (A.Ψ Λ)) x 0 hw, ?_⟩
    rw [DerivedArrowOver.comp_assoc β (DerivedArrowOver.cartesianArrow Y₀.ι (A.Ψ Λ)) (A.eta Λ) (ef := x) (fg := Y₀.ι) (efg := x) (a := 0) (b := 0) (c := 0) hw (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega)]
    exact hβ
  refine ⟨hspec, ?_⟩
  obtain ⟨β, hβ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree Y₀.ι (A.Ψ Λ)).bij w x hw 0 0 (by omega) (done Λ (Sp Ω))).2 (A.frm Λ x)
  have h2 : (β.comp ((DerivedArrowOver.cartesianArrow Y₀.ι (A.Ψ Λ)).comp (A.eta Λ) Y₀.ι 0) x 0 (by simp [hw])).IsCartesianOfDegree := by
    rw [← DerivedArrowOver.comp_assoc β (DerivedArrowOver.cartesianArrow Y₀.ι (A.Ψ Λ)) (A.eta Λ) (ef := x) (fg := Y₀.ι) (efg := x) (a := 0) (b := 0) (c := 0) hw (Category.comp_id _) (Category.comp_id _) (by omega) (by omega) (by omega)]
    simp only at hβ
    rw [hβ, hspec]
    exact DerivedArrowOver.cst_isCartesianOfDegree _
  rw [← hβ]
  exact (DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ h2 hη).comp (DerivedArrowOver.cart_isCartesianOfDegree _ _) _ _
omit [Trait O K] in
theorem fr_spec (hP : PieceCalculus Λ) {A : IntegralModel₂ O K} (s : TruncationPiece A.M) (hK : Bdd (A.Ψ Λ)) (Y₀ : A.M.Opens)
    [Smooth (Y₀.ι ≫ A.f)] (hη : ((DerivedArrowOver.cartesianArrow Y₀.ι (A.Ψ Λ)).comp (A.eta Λ) Y₀.ι 0).IsCartesianOfDegree) (hL0 : s.L ⊆ Y₀)
    (x : GPt A.M) (hx : x.pt ∈ s.L) : s.IsFr Λ x.x (s.fr Λ x.x) ∧ (s.fr Λ x.x).IsCartesianOfDegree := by
  obtain ⟨-, hfc⟩ := frm_spec Y₀ hη x.x (hL0 hx)
  have hρx : ((DerivedArrowOver.cartesianArrow x.x (lc s.t (A.Ψ Λ)).P).comp (lc s.t (A.Ψ Λ)).ρ x.x 0).IsCartesianOfDegree := (lc s.t (A.Ψ Λ)).hρ.2 x hx.2.1
  have hιx : ((DerivedArrowOver.cartesianArrow x.x (lc s.t (A.Ψ Λ)).P).comp (lc s.t (A.Ψ Λ)).ι x.x 0).IsCartesianOfDegree := (lc s.t (A.Ψ Λ)).hι.2 x hx.2.2
  obtain ⟨v, hv⟩ := lift_pt s.Y x.x hx.1
  obtain ⟨α₀, hα₀⟩ := (hρx.bij (𝟙 _) x.x (by simp) 0 0 (by omega) (done Λ _)).2 (A.frm Λ x.x)
  simp only at hα₀
  have hc : (α₀.comp (DerivedArrowOver.cartesianArrow x.x (lc s.t (A.Ψ Λ)).P) x.x 0).comp (lc s.t (A.Ψ Λ)).ρ x.x 0 = A.frm Λ x.x := by
    rw [DerivedArrowOver.comp_assoc α₀ (DerivedArrowOver.cartesianArrow x.x (lc s.t (A.Ψ Λ)).P) (lc s.t (A.Ψ Λ)).ρ (ef := x.x) (fg := x.x) (efg := x.x)
      (a := 0) (b := 0) (c := 0) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)]
    exact hα₀
  obtain ⟨a, ha⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree s.Y.ι (LocalisedObject s.t (A.Ψ Λ))).bij v x.x hv 0 0 (by omega) (done Λ _)).2
    ((α₀.comp (DerivedArrowOver.cartesianArrow x.x (lc s.t (A.Ψ Λ)).P) x.x 0).comp (lc s.t (A.Ψ Λ)).ι x.x 0)
  have hex : s.IsFr Λ x.x (a.comp (s.res (A.Ψ Λ)) x.x 0 hv) := ⟨v, hv, a, _, rfl, hc, ha⟩
  have hspec : s.IsFr Λ x.x (s.fr Λ x.x) := Classical.epsilon_spec (p := s.IsFr Λ x.x) ⟨_, hex⟩
  refine ⟨hspec, ?_⟩
  obtain ⟨v', hv', a', c', he', hc', ha'⟩ := hspec
  obtain ⟨α₁, hα₁⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x.x (lc s.t (A.Ψ Λ)).P).bij (𝟙 _) x.x (by simp) 0 0 (by omega) (done Λ _)).2 c'
  simp only at hα₁
  have e1 := DerivedArrowOver.comp_assoc α₁ (DerivedArrowOver.cartesianArrow x.x (lc s.t (A.Ψ Λ)).P) (lc s.t (A.Ψ Λ)).ρ (ef := x.x) (fg := x.x) (efg := x.x)
      (a := 0) (b := 0) (c := 0) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)
  have e2 := DerivedArrowOver.comp_assoc α₁ (DerivedArrowOver.cartesianArrow x.x (lc s.t (A.Ψ Λ)).P) (lc s.t (A.Ψ Λ)).ι (ef := x.x) (fg := x.x) (efg := x.x)
      (a := 0) (b := 0) (c := 0) (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)
  rw [hα₁, hc'] at e1
  rw [hα₁] at e2
  have hα : α₁.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (e1 ▸ hfc) hρx
  have hcι : (c'.comp (lc s.t (A.Ψ Λ)).ι x.x 0).IsCartesianOfDegree := e2 ▸ hα.comp hιx _ _
  have ha'c : a'.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (ha' ▸ hcι) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  rw [← he']
  exact ha'c.comp (hP.res s hK) _ _
end LiftedPointFrames
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {l : ℕ}
theorem limitPieceFrameCartesian_of_modelProperties (hP : PieceCalculus Λ) (hM : ModelProperties Λ l) : LimitPieceFrameCartesian Λ l := by
  intro O K _ _ _ _ _ hl hL A s hs
  obtain ⟨h1, -, -, -, h5⟩ := hM O K hl hL
  have hK : Bdd (A.Ψ Λ) := ⟨0, (h1 A).2.2.1⟩
  obtain ⟨-, -, -, Y₀, hsm, hY₀⟩ := hs
  have : Smooth (Y₀.ι ≫ A.f) := hsm
  have hη : ((DerivedArrowOver.cartesianArrow Y₀.ι (A.Ψ Λ)).comp (A.eta Λ) Y₀.ι 0).IsCartesianOfDegree :=
    h5 A Y₀.ι (A.eta Λ) (LiftedPointFrames.eta_spec (h1 A).2.2.2.1)
  exact ⟨fun x hx hxL => PieceObjectVanishing.isZero_stalk_piece_of_notMem hP s hK x hx hxL,
    fun x hx => LiftedPointFrames.fr_spec hP s hK Y₀ hη hY₀ x hx⟩
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace PushRestrictionToPiece
open IntegralModel₂ MiddleDegreeVanishing
variable {Λ : Type} [CommRing Λ] {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K]
  {A' A : IntegralModel₂ O K} {s' : TruncationPiece A'.M} {s : TruncationPiece A.M} (κ : CutCohomologicalCorrespondence Λ A' A s' s) {Z : SmallScheme₂} (z₁ : Z ⟶ A'.M) (z₂ : Z ⟶ A.M)
  (ι : κ.C ⟶ Z) (h₁ : ι ≫ z₁ = κ.c₁) (h₂ : ι ≫ z₂ = κ.c₂)
theorem actAct {W X Y : SmallScheme₂} {e : W ⟶ X} {f : X ⟶ Y} {J : D Λ W} {K' : D Λ X} {L : D Λ Y} (α : DerivedArrowOver e 0 J K')
    (φ : DerivedArrowOver f 0 K' L) {n : ℤ} (c : EtaleHypercohomology L n) {ef : W ⟶ Y} (h : e ≫ f = ef) :
    α.act (φ.act c n) n = (α.comp φ ef 0 h).act c n :=
  DerivedArrowOver.act_act (a := n) (b := n) (d := 0) α φ c h (by simp) (by simp) (by simp)
theorem exists_ePiece : ∃ e : DerivedArrowOver ι 0 ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))) ((derivedEtalePullback Λ z₁).obj (s'.ob (A'.Ψ Λ))),
    e.comp (DerivedArrowOver.cartesianArrow z₁ _) κ.c₁ 0 h₁ = DerivedArrowOver.cartesianArrow κ.c₁ _ :=
  (DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cart_isCartesianOfDegree z₁ (s'.ob (A'.Ψ Λ))) ι κ.c₁ h₁ 0 0 (by simp) _).2 (DerivedArrowOver.cartesianArrow κ.c₁ _)
def ePiece : DerivedArrowOver ι 0 ((derivedEtalePullback Λ κ.c₁).obj (s'.ob (A'.Ψ Λ))) ((derivedEtalePullback Λ z₁).obj (s'.ob (A'.Ψ Λ))) :=
  Classical.choose (exists_ePiece κ z₁ ι h₁)
theorem ePiece_comp_cart : (ePiece κ z₁ ι h₁).comp (DerivedArrowOver.cartesianArrow z₁ _) κ.c₁ 0 h₁ = DerivedArrowOver.cartesianArrow κ.c₁ _ :=
  Classical.choose_spec (exists_ePiece κ z₁ ι h₁)
theorem ePiece_isCartesianOfDegree : (ePiece κ z₁ ι h₁).IsCartesianOfDegree := by
  have h := ePiece_comp_cart κ z₁ ι h₁
  exact DerivedArrowOver.IsCartesianOfDegree.of_comp h₁ (by simp) (h ▸ DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
variable {P : D Λ A.M} (φ : DerivedArrowOver z₂ 0 ((derivedEtalePullback Λ z₁).obj (s'.ob (A'.Ψ Λ))) P)
theorem exists_rPiece : ∃ r : DerivedArrowOver (𝟙 A.M) 0 κ.P P,
    κ.φ.comp r κ.c₂ 0 (Category.comp_id _) = (ePiece κ z₁ ι h₁).comp φ κ.c₂ 0 h₂ :=
  (κ.hφ.bij (𝟙 A.M) κ.c₂ (Category.comp_id _) 0 0 (by simp) P).2 _
def rPiece : DerivedArrowOver (𝟙 A.M) 0 κ.P P := Classical.choose (exists_rPiece κ z₁ z₂ ι h₁ h₂ φ)
theorem comp_rPiece : κ.φ.comp (rPiece κ z₁ z₂ ι h₁ h₂ φ) κ.c₂ 0 (Category.comp_id _) = (ePiece κ z₁ ι h₁).comp φ κ.c₂ 0 h₂ :=
  Classical.choose_spec (exists_rPiece κ z₁ z₂ ι h₁ h₂ φ)
theorem act_rPiece_act (b : ℤ) (y : HS Λ A' s' b) (w : EtaleHypercohomology P b) (hw : φ.act w b = (DerivedArrowOver.cartesianArrow z₁ _).act y b) :
    κ.φ.act ((rPiece κ z₁ z₂ ι h₁ h₂ φ).act w b) b = (DerivedArrowOver.cartesianArrow κ.c₁ _).act y b := by
  rw [actAct κ.φ (rPiece κ z₁ z₂ ι h₁ h₂ φ) w (Category.comp_id κ.c₂), comp_rPiece, ← actAct (ePiece κ z₁ ι h₁) φ w h₂, hw,
    actAct (ePiece κ z₁ ι h₁) (DerivedArrowOver.cartesianArrow z₁ _) y h₁, ePiece_comp_cart]
theorem u_act_rPiece_act_of_isOp (b : ℤ) (y : HS Λ A' s' b) (z : HS Λ A s b) (hop : κ.IsOp b y z) (w : EtaleHypercohomology P b)
    (hw : φ.act w b = (DerivedArrowOver.cartesianArrow z₁ _).act y b) : κ.u.act ((rPiece κ z₁ z₂ ι h₁ h₂ φ).act w b) b = z := by
  obtain ⟨w₀, h₀, h₀'⟩ := hop
  have e : (rPiece κ z₁ z₂ ι h₁ h₂ φ).act w b = w₀ :=
    (κ.hφ.acyc b b (by simp)).1 (show κ.φ.act _ b = κ.φ.act w₀ b by rw [act_rPiece_act κ z₁ z₂ ι h₁ h₂ φ b y w hw, h₀])
  rw [e, h₀']
end PushRestrictionToPiece
end NearbyCycles
end
end
