import Gln.Reciprocity.RegularWeight.Schemes.NormalisationTower.IntermediateStatements
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.GaloisCovers
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.FrobeniusLattice
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂

structure Act {X Y : SmallScheme₃} (h : Y ⟶ X) (G : Type) [Group G] (σ : G → (Y ⟶ Y)) : Prop where
  ovr : ∀ a, σ a ≫ h = h
  one : σ 1 = 𝟙 Y
  mul : ∀ a b, σ (a * b) = σ a ≫ σ b
  fin : (Set.range σ).Finite

structure IsQuotientOnSections {Y Q : SmallScheme₃} (q : Y ⟶ Q) {G : Type} (σ : G → (Y ⟶ Y)) : Prop where
  inv : ∀ a, σ a ≫ q = q
  inj : ∀ V : Q.Opens, Function.Injective (q.app V)
  desc : ∀ (V : Q.Opens) (s : Γ(Y, q ⁻¹ᵁ V)),
    (∀ a, (σ a).appLE (q ⁻¹ᵁ V) (q ⁻¹ᵁ V) (by rw [← Scheme.Hom.comp_preimage, inv a]) s = s) → ∃ t, q.app V t = s

def QuotEx : Prop := ∀ (X Y : SmallScheme₃) (h : Y ⟶ X) (G : Type) [Group G] (σ : G → (Y ⟶ Y)), Act h G σ → IsAffineHom h →
  ∃ (Q : SmallScheme₃) (q : Y ⟶ Q) (p : Q ⟶ X), IsAffineHom p ∧ q ≫ p = h ∧ IsQuotientOnSections q σ

def QuotCat : Prop := ∀ (Y Q : SmallScheme₃) (q : Y ⟶ Q) (G : Type) (σ : G → (Y ⟶ Y)), IsQuotientOnSections q σ → IsIntegralHom q → Surjective q →
  (∀ y y' : Y, q.base y = q.base y' → ∃ a, (σ a).base y = y') →
  ∀ (T : SmallScheme₃) (f₁ : Y ⟶ T), (∀ a, σ a ≫ f₁ = f₁) → ∃! d : Q ⟶ T, q ≫ d = f₁

def QuotFin : Prop := ∀ (X Y Q : SmallScheme₃) (h : Y ⟶ X) (q : Y ⟶ Q) (p : Q ⟶ X) (G : Type) [Group G] (σ : G → (Y ⟶ Y)),
  Act h G σ → IsAffineHom p → q ≫ p = h → IsQuotientOnSections q σ → IsFinite h → IsLocallyNoetherian X →
  IsFinite p ∧ IsIntegralHom q ∧ Surjective q

def QuotOrb : Prop := ∀ (X Y Q : SmallScheme₃) (h : Y ⟶ X) (q : Y ⟶ Q) (p : Q ⟶ X) (G : Type) [Group G] (σ : G → (Y ⟶ Y)),
  Act h G σ → IsAffineHom p → q ≫ p = h → IsQuotientOnSections q σ → IsIntegralHom h → ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω],
  (∀ y y' : Sp Ω ⟶ Y, y ≫ q = y' ≫ q → ∃ a, y' = y ≫ σ a) ∧ (∀ z : Sp Ω ⟶ Q, ∃ y : Sp Ω ⟶ Y, y ≫ q = z) ∧
  ∀ y y' : Y, q.base y = q.base y' → ∃ a, (σ a).base y = y'

def QuotFlat : Prop := ∀ (k : Fld) [NumberField k] (w : Pl k) (X Y Q : SmallScheme₃) (f : X ⟶ Sp (LocalizedIntegers w)) (h : Y ⟶ X)
  (q : Y ⟶ Q) (p : Q ⟶ X) (G : Type) [Group G] (σ : G → (Y ⟶ Y)), Act h G σ → IsAffineHom p → q ≫ p = h →
  IsQuotientOnSections q σ → IsAffineHom h → Flat (h ≫ f) → IsReduced Y → IsIntegrallyClosedInGenericFibre (h ≫ f) →
  Flat (p ≫ f) ∧ IsReduced Q ∧ IsIntegrallyClosedInGenericFibre (p ≫ f)

def QStage : Prop := ∀ (Y Y₁ Y₂ : SmallScheme₃) (q₁ : Y ⟶ Y₁) (q₂ : Y₁ ⟶ Y₂) (G : Type) [Group G] (H : Subgroup G)
  (σ : G → (Y ⟶ Y)) (σ₁ : G → (Y₁ ⟶ Y₁)), IsQuotientOnSections q₁ (fun a : H => σ a) → (∀ a, σ a ≫ q₁ = q₁ ≫ σ₁ a) →
  IsQuotientOnSections q₂ σ₁ → IsQuotientOnSections (q₁ ≫ q₂) σ

def NormInv : Prop := ∀ (X S S' : SmallScheme₃) (b : S ⟶ X) (t : S' ⟶ S) [QuasiCompact b] [QuasiSeparated b]
  [QuasiCompact (t ≫ b)] [QuasiSeparated (t ≫ b)] (G : Type) (σ : G → (S' ⟶ S'))
  (ν : G → ((t ≫ b).normalization ⟶ (t ≫ b).normalization)) (n : (t ≫ b).normalization ⟶ b.normalization),
  IsQuotientOnSections t σ → (∀ a, (t ≫ b).toNormalization ≫ ν a = σ a ≫ (t ≫ b).toNormalization) →
  (∀ a, ν a ≫ (t ≫ b).fromNormalization = (t ≫ b).fromNormalization) →
  (t ≫ b).toNormalization ≫ n = t ≫ b.toNormalization → n ≫ b.fromNormalization = (t ≫ b).fromNormalization →
  IsQuotientOnSections n ν

def GalGen : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] (N : ℕ) [NeZero N] (C : AdConj k) (I : Inf k B N) (T : Tower C I)
  (J' J : Subgroup (UnitarySimilitudeGroupType B C)) (s' : T.sm J') (s : T.sm J) (le : J' ≤ J) (nm : ∀ a ∈ J, ∀ b ∈ J', a * b * a⁻¹ ∈ J'),
  IsQuotientOnSections (T.t 1 J' J s' s (fun a ha => by simpa using le ha))
    (fun a : J => T.t a J' J' s' s' (fun b hb => by simpa using nm a⁻¹ (J.inv_mem a.2) b hb))

end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.NormalisationTower
namespace FixedSectionDescent

section Alg
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

def fixedSubringOfFamily {ι : Type} (φ : ι → A →+* A) : Subring A := ⨅ i, (φ i).eqLocus (RingHom.id A)

lemma mem_fixedSubringOfFamily {ι : Type} (φ : ι → A →+* A) (x : A) : x ∈ fixedSubringOfFamily φ ↔ ∀ i, φ i x = x := by
  simp [fixedSubringOfFamily, Subring.mem_iInf, RingHom.mem_eqLocus]

theorem fix_away {ι : Type} [Finite ι] (φ : ι → A →+* A) (ψ : ι → B →+* B) (f : A)
    [IsLocalization.Away f B] (hc : ∀ i a, ψ i (algebraMap A B a) = algebraMap A B (φ i a))
    (hf : f ∈ fixedSubringOfFamily φ) [Algebra (fixedSubringOfFamily φ) (fixedSubringOfFamily ψ)]
    (halg : ∀ x : fixedSubringOfFamily φ, ((algebraMap (fixedSubringOfFamily φ) (fixedSubringOfFamily ψ) x : B)) = algebraMap A B x) :
    IsLocalization.Away (⟨f, hf⟩ : fixedSubringOfFamily φ) (fixedSubringOfFamily ψ) := by
  have hf' : ∀ i, φ i f = f := (mem_fixedSubringOfFamily φ f).1 hf
  obtain ⟨u, hu⟩ : IsUnit (algebraMap A B f) := IsLocalization.Away.algebraMap_isUnit f
  have hinv : ((u⁻¹ : Bˣ) : B) ∈ fixedSubringOfFamily ψ := by
    rw [mem_fixedSubringOfFamily]; intro i
    have h1 : ψ i (u : B) = u := by rw [hu, hc, hf']
    have h2 : ψ i ((u⁻¹ : Bˣ) : B) * u = 1 := by
      rw [← h1, ← map_mul]; simp
    calc ψ i ((u⁻¹ : Bˣ) : B) = ψ i ((u⁻¹ : Bˣ) : B) * ((u : B) * ((u⁻¹ : Bˣ) : B)) := by simp
      _ = _ := by rw [← mul_assoc, h2, one_mul]
  have hU : IsUnit (algebraMap (fixedSubringOfFamily φ) (fixedSubringOfFamily ψ) ⟨f, hf⟩) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
    simp only [Subring.coe_mul, halg, Subring.coe_one, ← hu]
    simp
  refine IsLocalization.Away.mk _ hU ?_ ?_
  · intro z
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f (z : B)
    have hz : ∀ i, ψ i (z : B) = z := (mem_fixedSubringOfFamily ψ _).1 z.2
    have key : ∀ i, ∃ m : ℕ, f ^ m * (φ i a - a) = 0 := by
      intro i
      have : algebraMap A B (φ i a - a) = 0 := by
        rw [map_sub, ← hc, ← ha, map_mul, map_pow, hc, hf', hz, sub_self]
      obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) B _).1 this
      exact ⟨m, hm⟩
    choose m hm using key
    have := Fintype.ofFinite ι
    set M := ∑ i, m i
    have hfix : f ^ M * a ∈ fixedSubringOfFamily φ := by
      rw [mem_fixedSubringOfFamily]; intro i
      have hle : m i ≤ M := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have e : f ^ M = f ^ (M - m i) * f ^ m i := by rw [← pow_add, Nat.sub_add_cancel hle]
      have h3 : f ^ M * (φ i a - a) = 0 := by rw [e, mul_assoc, hm i, mul_zero]
      rw [map_mul, map_pow, hf']
      linear_combination h3
    refine ⟨n + M, ⟨_, hfix⟩, Subtype.ext ?_⟩
    simp only [Subring.coe_mul, Subring.coe_pow, halg, map_pow, map_mul]
    rw [pow_add, ← mul_assoc, ha]; ring
  · intro x y hxy
    have : algebraMap A B x = algebraMap A B y := by
      have := congrArg Subtype.val hxy; rwa [halg, halg] at this
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers f) this
    exact ⟨k, Subtype.ext (by simpa using hk)⟩
end Alg

section Sch
variable {X Y : Scheme.{0}} (h : Y ⟶ X) {ι : Type} (τ : ι → (Y ⟶ Y)) (ov : ∀ i, τ i ≫ h = h)

lemma appLE_congr {f g : Y ⟶ X} (e : f = g) (U : X.Opens) (V : Y.Opens) (h1 : V ≤ f ⁻¹ᵁ U)
    (h2 : V ≤ g ⁻¹ᵁ U) : f.appLE U V h1 = g.appLE U V h2 := by subst e; rfl

include ov in
lemma pre_eq (i : ι) (U : X.Opens) : τ i ⁻¹ᵁ (h ⁻¹ᵁ U) = h ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, ov i]

def act (i : ι) (U : X.Opens) : Γ(Y, h ⁻¹ᵁ U) →+* Γ(Y, h ⁻¹ᵁ U) :=
  ((τ i).appLE (h ⁻¹ᵁ U) (h ⁻¹ᵁ U) (pre_eq h τ ov i U).ge).hom

def invR (U : X.Opens) : Subring Γ(Y, h ⁻¹ᵁ U) := fixedSubringOfFamily (fun i => act h τ ov i U)

lemma act_res (i : ι) {U V : X.Opens} (e : U ≤ V) (x : Γ(Y, h ⁻¹ᵁ V)) :
    act h τ ov i U (Y.presheaf.map (homOfLE (h.preimage_mono e)).op x) =
      Y.presheaf.map (homOfLE (h.preimage_mono e)).op (act h τ ov i V x) := by
  have e1 := Scheme.Hom.map_appLE (τ i) (pre_eq h τ ov i U).ge (homOfLE (h.preimage_mono e)).op
  have e2 := Scheme.Hom.appLE_map (τ i) (pre_eq h τ ov i V).ge (homOfLE (h.preimage_mono e)).op
  simp only [act]
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, e1, e2]

lemma app_mem (U : X.Opens) (x : Γ(X, U)) : h.app U x ∈ invR h τ ov U := by
  rw [invR, mem_fixedSubringOfFamily]; intro i
  simp only [act]
  have e3 : h.app U ≫ (τ i).appLE (h ⁻¹ᵁ U) (h ⁻¹ᵁ U) (pre_eq h τ ov i U).ge = h.app U :=
    (Scheme.Hom.comp_appLE (τ i) h U (h ⁻¹ᵁ U) (pre_eq h τ ov i U).ge).symm.trans
      ((appLE_congr (ov i) _ _ _ (le_refl _)).trans (Scheme.Hom.appLE_eq_app h))
  rw [← CommRingCat.comp_apply, e3]

def invariantsPresheaf : X.Opensᵒᵖ ⥤ CommRingCat where
  obj U := .of (invR h τ ov U.unop)
  map {V U} i := CommRingCat.ofHom ((Y.presheaf.map (homOfLE (h.preimage_mono i.unop.le)).op).hom.restrict
      _ _ fun x hx => by
        rw [invR, mem_fixedSubringOfFamily] at hx ⊢; intro j
        rw [act_res (e := i.unop.le), hx j])
  map_id U := by ext x; simp [RingHom.restrict]
  map_comp i j := by
    ext x
    change _ = (Y.presheaf.map _ ≫ Y.presheaf.map _) x.1
    rw [← Functor.map_comp]; rfl

def toInvariantsPresheaf : X.presheaf ⟶ invariantsPresheaf h τ ov where
  app U := CommRingCat.ofHom ((h.app U.unop).hom.codRestrict _ (app_mem h τ ov U.unop))
  naturality {U V} i := by ext x; exact Subtype.ext congr($(h.naturality i) x)

end Sch

section Coeq
variable {X Y : Scheme.{0}} (h : Y ⟶ X) {ι : Type} (τ : ι → (Y ⟶ Y)) (ov : ∀ i, τ i ≫ h = h)
open Scheme.AffineZariskiSite

set_option backward.isDefEq.respectTransparency false in
theorem coeq [IsAffineHom h] [Finite ι] :
    ((toOpensFunctor X).op.whiskerLeft (toInvariantsPresheaf h τ ov)).Coequifibered := by
  refine coequifibered_iff_forall_isLocalizationAway.mpr fun U r ↦ ?_
  let inst : Algebra Γ(Y, h ⁻¹ᵁ U.1) Γ(Y, h ⁻¹ᵁ X.basicOpen r) :=
    (Y.presheaf.map (homOfLE (h.preimage_mono (X.basicOpen_le r))).op).hom.toAlgebra
  have : IsLocalization.Away (h.app U.1 r) Γ(Y, h ⁻¹ᵁ X.basicOpen r) := by
    let : Algebra Γ(Y, h ⁻¹ᵁ U.1) Γ(Y, Y.basicOpen (h.app _ r)) :=
      (Y.presheaf.map (homOfLE (Y.basicOpen_le _)).op).hom.toAlgebra
    dsimp +instances [inst]
    rw! (castMode := .all) [h.preimage_basicOpen r]
    exact (U.2.preimage h).isLocalization_basicOpen _
  let : Algebra (fixedSubringOfFamily fun i => act h τ ov i U.1) (fixedSubringOfFamily fun i => act h τ ov i (X.basicOpen r)) :=
    ((invariantsPresheaf h τ ov).map (homOfLE (X.basicOpen_le r)).op).hom.toAlgebra
  exact fix_away (fun i => act h τ ov i U.1) (fun i => act h τ ov i (X.basicOpen r)) (h.app U.1 r)
    (fun i a => act_res h τ ov i (X.basicOpen_le r) a) (app_mem h τ ov U.1 r) (fun x => rfl)

end Coeq

end FixedSectionDescent
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.NormalisationTower
namespace FixedSectionDescent
open Scheme.AffineZariskiSite

section Glue
variable {X Y : Scheme.{0}} (h : Y ⟶ X) {ι : Type} (τ : ι → (Y ⟶ Y)) (ov : ∀ i, τ i ≫ h = h)
  [IsAffineHom h] [Finite ι]

def gD := relativeGluingData (coeq h τ ov)

instance : ((gD h τ ov).functor ⋙ Scheme.forget).IsLocallyDirected :=
  Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..

def GluedQuotientScheme : Scheme.{0} := (gD h τ ov).glued

def pM : GluedQuotientScheme h τ ov ⟶ X := (gD h τ ov).toBase

abbrev cv : (GluedQuotientScheme h τ ov).OpenCover := (gD h τ ov).cover

instance (U : X.AffineZariskiSite) : IsAffine ((cv h τ ov).X U) := by
  change IsAffine (Spec _); infer_instance

set_option backward.isDefEq.respectTransparency.types false in
lemma pM_preimage_eq_opensRange (U : X.AffineZariskiSite) : pM h τ ov ⁻¹ᵁ U.1 = ((cv h τ ov).f U).opensRange := by
  simpa using! (gD h τ ov).toBase_preimage_eq_opensRange_ι U

lemma isAffineHom_pM : IsAffineHom (pM h τ ov) := by
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun x => ?_
  obtain ⟨V, hV, hx, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (TopologicalSpace.Opens.mem_top x)
  refine ⟨V, hx, hV, ?_⟩
  have := pM_preimage_eq_opensRange h τ ov ⟨V, hV⟩
  simp only at this
  have : IsAffine ((cv h τ ov).X ⟨V, hV⟩) := inferInstanceAs (IsAffine (Spec _))
  rw [pM_preimage_eq_opensRange h τ ov ⟨V, hV⟩]; exact isAffineOpen_opensRange (H := (cv h τ ov).map_prop _) _

@[reassoc]
lemma cover_comp_quotient_structure_map (U : X.AffineZariskiSite) :
    (cv h τ ov).f U ≫ pM h τ ov = Spec.map ((toInvariantsPresheaf h τ ov).app (.op U.1)) ≫ U.2.fromSpec :=
  colimit.ι_desc _ _

end Glue

section Q
variable {X Y : Scheme.{0}} (h : Y ⟶ X) {ι : Type} (τ : ι → (Y ⟶ Y)) (ov : ∀ i, τ i ≫ h = h)
  [IsAffineHom h] [Finite ι]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
def qM : Y ⟶ GluedQuotientScheme h τ ov :=
  Scheme.OpenCover.glueMorphismsOfLocallyDirected
    ((directedCover X).pullback₁ h)
    (fun U ↦ (pullbackRestrictIsoRestrict h _).hom ≫
      (h ⁻¹ᵁ U.1).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (invR h τ ov U.1).subtype) ≫
        (cv h τ ov).f U) fun {U V : X.AffineZariskiSite} i ↦ by
  have : (pullbackRestrictIsoRestrict h U.1).inv ≫
      Scheme.Cover.trans ((directedCover X).pullback₁ h) i ≫
      (pullbackRestrictIsoRestrict h V.1).hom = Y.homOfLE
        (h.preimage_mono (toOpens_mono i.1.1)) := by
    rw [← cancel_mono (Scheme.Opens.ι _)]
    simp +instances [Scheme.Cover.trans, Scheme.Cover.locallyDirectedPullbackCover]
  rw [← Iso.inv_comp_eq, reassoc_of% this, ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc,
    ← Spec.map_comp_assoc]
  dsimp [cv]
  rw [← colimit.w (gD h τ ov).functor i]
  dsimp [gD, relativeGluingData]
  rw [← Spec.map_comp_assoc]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
@[reassoc]
lemma open_inclusion_comp_quotient_map (U : X.affineOpens) :
    (h ⁻¹ᵁ U.1).ι ≫ qM h τ ov = (h ⁻¹ᵁ U.1).toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (invR h τ ov U.1).subtype) ≫ (cv h τ ov).f U := by
  rw [← cancel_epi (pullbackRestrictIsoRestrict h U.1).hom, ← Category.assoc]
  trans ((directedCover X).pullback₁ h).f U ≫ qM h τ ov
  · congr 1; simp
  delta qM
  generalize_proofs _ _ _ _ H
  exact Scheme.OpenCover.map_glueMorphismsOfLocallyDirected _ _ H _

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma qM_comp_pM : qM h τ ov ≫ pM h τ ov = h := by
  refine Scheme.Cover.hom_ext (Y.openCoverOfIsOpenCover _
    (.comap (iSup_affineOpens_eq_top X) h.base.1)) _ _ fun U ↦ ?_
  refine (open_inclusion_comp_quotient_map_assoc h τ ov _ _).trans ?_
  rw [cover_comp_quotient_structure_map, ← Spec.map_comp_assoc]
  change (h ⁻¹ᵁ U.1).toSpecΓ ≫ Spec.map (h.app _) ≫ U.2.fromSpec = (h ⁻¹ᵁ U.1).ι ≫ _
  simp

end Q

section Sec
variable {X Y : Scheme.{0}} (h : Y ⟶ X) {ι : Type} (τ : ι → (Y ⟶ Y)) (ov : ∀ i, τ i ≫ h = h)
  [IsAffineHom h] [Finite ι]

lemma action_comp_qM (i : ι) : τ i ≫ qM h τ ov = qM h τ ov := by
  refine Scheme.Cover.hom_ext (Y.openCoverOfIsOpenCover _
    (.comap (iSup_affineOpens_eq_top X) h.base.1)) _ _ fun (U : X.affineOpens) ↦ ?_
  have e := pre_eq h τ ov i U.1
  suffices (h ⁻¹ᵁ U.1).ι ≫ τ i ≫ qM h τ ov = (h ⁻¹ᵁ U.1).ι ≫ qM h τ ov from this
  rw [← Category.assoc, ← (τ i).resLE_comp_ι e.ge, Category.assoc, open_inclusion_comp_quotient_map,
    ← Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc]
  have hs : Spec.map ((τ i).appLE (h ⁻¹ᵁ U.1) (h ⁻¹ᵁ U.1) e.ge) ≫
      Spec.map (CommRingCat.ofHom (invR h τ ov U.1).subtype) =
      Spec.map (CommRingCat.ofHom (invR h τ ov U.1).subtype) := by
    rw [← Spec.map_comp]; congr 1; ext x; exact (mem_fixedSubringOfFamily _ _).1 x.2 i
  exact congrArg ((h ⁻¹ᵁ U.1).toSpecΓ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (cv h τ ov).f U) hs))

set_option backward.isDefEq.respectTransparency.types false in
def objIso (U : X.affineOpens) : Γ(GluedQuotientScheme h τ ov, pM h τ ov ⁻¹ᵁ U.1) ≅ .of (invR h τ ov U.1) :=
  (GluedQuotientScheme h τ ov).presheaf.mapIso (eqToIso (by simpa using! (pM_preimage_eq_opensRange h τ ov U).symm)).op ≪≫
  ((cv h τ ov).f U).appIso ⊤ ≪≫ Scheme.ΓSpecIso _

set_option backward.isDefEq.respectTransparency false in
lemma qM_app_preimage (U : X.affineOpens) :
    (qM h τ ov).app (pM h τ ov ⁻¹ᵁ ↑U) =
      (objIso h τ ov U).hom ≫ CommRingCat.ofHom (invR h τ ov U.1).subtype ≫
      Y.presheaf.map (eqToHom (by simp [← Scheme.Hom.comp_preimage])).op := by
  dsimp [objIso]
  change _ = (GluedQuotientScheme h τ ov).presheaf.map (eqToHom (by simp [pM_preimage_eq_opensRange])).op ≫
      (((cv h τ ov).f U).appIso _).hom ≫
      (Scheme.ΓSpecIso _).hom ≫
      CommRingCat.ofHom (invR h τ ov U.1).subtype ≫
      Y.presheaf.map (eqToHom (by simp [← Scheme.Hom.comp_preimage])).op
  have H : qM h τ ov ⁻¹ᵁ pM h τ ov ⁻¹ᵁ U =
      (h ⁻¹ᵁ U).ι ''ᵁ (((h ⁻¹ᵁ U).ι ≫ qM h τ ov) ⁻¹ᵁ pM h τ ov ⁻¹ᵁ U) := by
    simp [← Scheme.Hom.comp_preimage]
  convert! congr($(Scheme.Hom.congr_app (open_inclusion_comp_quotient_map h τ ov U) (pM h τ ov ⁻¹ᵁ U)) ≫
    Y.presheaf.map (eqToHom H).op) using 1
  · simp [Scheme.Hom.app_eq_appLE]
  dsimp
  simp only [eqToHom_op, Scheme.Hom.appIso_hom, Category.assoc, Scheme.Hom.naturality_assoc, eqToHom_unop,
    ← Functor.map_comp_assoc, eqToHom_map (TopologicalSpace.Opens.map _), eqToHom_trans]
  congr 1
  rw [← IsIso.eq_inv_comp, ← Functor.map_inv, inv_eqToHom]
  simp [← Functor.map_comp, Scheme.Opens.toSpecΓ_appTop,
    Scheme.ΓSpecIso_naturality_assoc (CommRingCat.ofHom _)]
  rfl

lemma objIso_hom_val (U : X.affineOpens) :
    (objIso h τ ov U).hom ≫ CommRingCat.ofHom (invR h τ ov U.1).subtype =
    (qM h τ ov).appLE _ _ (by simp [← Scheme.Hom.comp_preimage]) := by
  rw [Scheme.Hom.appLE, qM_app_preimage h τ ov U, Category.assoc]
  simp [← Functor.map_comp]
  rfl

end Sec

end FixedSectionDescent
end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryCusps.NormalisationTower
namespace FixedSectionDescent

theorem loc_fix {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra A B] (j : R →+* A) (t : R) [IsLocalization.Away t S]
    [IsLocalization.Away (j t) B] (J : S →+* B) (hJ : ∀ r, J (algebraMap R S r) = algebraMap A B (j r))
    {ι : Type} [Finite ι] (φ : ι → A →+* A) (ψ : ι → B →+* B)
    (hc : ∀ i a, ψ i (algebraMap A B a) = algebraMap A B (φ i a)) (hj : Function.Injective j)
    (hr : ∀ a, (∀ i, φ i a = a) → ∃ r, j r = a) (hfix : ∀ r i, φ i (j r) = j r) :
    Function.Injective J ∧ ∀ b, (∀ i, ψ i b = b) → ∃ s, J s = b := by
  refine ⟨(injective_iff_map_eq_zero J).2 fun s hs => ?_, fun b hb => ?_⟩
  · obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, e⟩ := IsLocalization.surj (Submonoid.powers t) s
    have h1 : algebraMap A B (j r) = 0 := by
      rw [← hJ, ← e, map_mul, hs, zero_mul]
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (j t)) B _).1 h1
    have h2 : t ^ m * r = 0 := hj (by simpa using hm)
    have h3 : algebraMap R S r = 0 :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers t) S _).2 ⟨⟨_, m, rfl⟩, h2⟩
    have hu : IsUnit (algebraMap R S (t ^ n)) := IsLocalization.map_units S ⟨t ^ n, Submonoid.mem_powers_iff _ _ |>.2 ⟨n, rfl⟩⟩
    rw [h3] at e
    exact (hu.mul_left_eq_zero).1 e
  · obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (j t) b
    have key : ∀ i, ∃ m : ℕ, j t ^ m * (φ i a - a) = 0 := by
      intro i
      have : algebraMap A B (φ i a - a) = 0 := by
        rw [map_sub, ← hc, ← ha, map_mul, map_pow, hc, hfix, hb, sub_self]
      obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (j t)) B _).1 this
      exact ⟨m, hm⟩
    choose m hm using key
    have := Fintype.ofFinite ι
    set M := ∑ i, m i
    obtain ⟨r, hr'⟩ := hr (j t ^ M * a) (by
      intro i
      have hle : m i ≤ M := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have e : j t ^ M = j t ^ (M - m i) * j t ^ m i := by rw [← pow_add, Nat.sub_add_cancel hle]
      have h3 : j t ^ M * (φ i a - a) = 0 := by rw [e, mul_assoc, hm i, mul_zero]
      rw [map_mul, map_pow, hfix]
      linear_combination h3)
    refine ⟨IsLocalization.mk' S r (⟨t ^ (n + M), Submonoid.mem_powers_iff _ _ |>.2 ⟨n + M, rfl⟩⟩ : Submonoid.powers t), ?_⟩
    have hu : IsUnit (algebraMap A B (j t) ^ (n + M)) :=
      (IsLocalization.Away.algebraMap_isUnit (j t)).pow _
    refine hu.mul_left_injective ?_
    have e := congrArg J (IsLocalization.mk'_spec S r (⟨t ^ (n + M), Submonoid.mem_powers_iff _ _ |>.2 ⟨n + M, rfl⟩⟩ : Submonoid.powers t))
    rw [map_mul, hJ, hJ] at e
    simp only [map_pow] at e
    show J _ * _ = b * _
    rw [e, hr', map_mul, map_pow, pow_add, ← ha]; ring

section Good
variable {X Y : Scheme.{0}} (h : Y ⟶ X) {ι : Type} (τ : ι → (Y ⟶ Y)) (ov : ∀ i, τ i ≫ h = h)
  [IsAffineHom h] [Finite ι]

lemma stab {V : (GluedQuotientScheme h τ ov).Opens} {W : Y.Opens} (hW : qM h τ ov ⁻¹ᵁ V = W) (i : ι) :
    W ≤ τ i ⁻¹ᵁ W := by
  subst hW; rw [← Scheme.Hom.comp_preimage, action_comp_qM]

def Good (V : (GluedQuotientScheme h τ ov).Opens) (W : Y.Opens) (hW : qM h τ ov ⁻¹ᵁ V = W) : Prop :=
  Function.Injective ((qM h τ ov).appLE V W hW.ge) ∧ ∀ s : Γ(Y, W),
    (∀ i, (τ i).appLE W W (stab h τ ov hW i) s = s) → ∃ t, (qM h τ ov).appLE V W hW.ge t = s

lemma good_congr {V : (GluedQuotientScheme h τ ov).Opens} {W W' : Y.Opens} (hW : qM h τ ov ⁻¹ᵁ V = W)
    (hW' : qM h τ ov ⁻¹ᵁ V = W') (g : Good h τ ov V W hW) : Good h τ ov V W' hW' := by
  subst hW; subst hW'; exact g

lemma quotient_map_preimage_preimage (U : X.Opens) : qM h τ ov ⁻¹ᵁ (pM h τ ov ⁻¹ᵁ U) = h ⁻¹ᵁ U := by
  rw [← Scheme.Hom.comp_preimage, qM_comp_pM]

lemma good_piece (U : X.affineOpens) :
    Good h τ ov (pM h τ ov ⁻¹ᵁ U.1) (h ⁻¹ᵁ U.1) (quotient_map_preimage_preimage h τ ov U.1) := by
  have e := objIso_hom_val h τ ov U
  constructor
  · intro a b hab
    rw [← e] at hab
    have h1 : (objIso h τ ov U).hom a = (objIso h τ ov U).hom b := Subtype.ext hab
    have h2 := congrArg (objIso h τ ov U).inv h1
    simpa using h2
  · intro s hs
    have hsm : s ∈ invR h τ ov U.1 := by rw [invR, mem_fixedSubringOfFamily]; intro i; exact hs i
    refine ⟨(objIso h τ ov U).inv ⟨s, hsm⟩, ?_⟩
    rw [← e]
    simp

end Good

section Basic
variable {X Y : Scheme.{0}} (h : Y ⟶ X) {ι : Type} (τ : ι → (Y ⟶ Y)) (ov : ∀ i, τ i ≫ h = h)
  [IsAffineHom h] [Finite ι]

lemma fix_app (V : (GluedQuotientScheme h τ ov).Opens) (i : ι) (r : Γ(GluedQuotientScheme h τ ov, V)) :
    (τ i).appLE (qM h τ ov ⁻¹ᵁ V) (qM h τ ov ⁻¹ᵁ V) (stab h τ ov rfl i) ((qM h τ ov).app V r) =
      (qM h τ ov).app V r := by
  have e3 : (qM h τ ov).app V ≫ (τ i).appLE (qM h τ ov ⁻¹ᵁ V) (qM h τ ov ⁻¹ᵁ V) (stab h τ ov rfl i) =
      (qM h τ ov).app V :=
    (Scheme.Hom.comp_appLE (τ i) (qM h τ ov) V _ (stab h τ ov rfl i)).symm.trans
      ((appLE_congr (action_comp_qM h τ ov i) _ _ _ (le_refl _)).trans (Scheme.Hom.appLE_eq_app _))
  rw [← CommRingCat.comp_apply, e3]

lemma good_basic (U : X.affineOpens) (t : Γ(GluedQuotientScheme h τ ov, pM h τ ov ⁻¹ᵁ U.1)) :
    Good h τ ov ((GluedQuotientScheme h τ ov).basicOpen t) (Y.basicOpen ((qM h τ ov).app _ t))
      (Scheme.Hom.preimage_basicOpen _ t) := by
  have g0 : Good h τ ov (pM h τ ov ⁻¹ᵁ U.1) (qM h τ ov ⁻¹ᵁ (pM h τ ov ⁻¹ᵁ U.1)) rfl := good_congr h τ ov _ _ (good_piece h τ ov U)
  have : IsAffineHom (pM h τ ov) := isAffineHom_pM h τ ov
  have hP : IsAffineOpen (pM h τ ov ⁻¹ᵁ U.1) := U.2.preimage _
  have hWz : IsAffineOpen (qM h τ ov ⁻¹ᵁ (pM h τ ov ⁻¹ᵁ U.1)) := by
    rw [quotient_map_preimage_preimage]; exact U.2.preimage h
  let : Algebra Γ(GluedQuotientScheme h τ ov, (pM h τ ov ⁻¹ᵁ U.1)) Γ(GluedQuotientScheme h τ ov, (GluedQuotientScheme h τ ov).basicOpen t) :=
    ((GluedQuotientScheme h τ ov).presheaf.map (homOfLE ((GluedQuotientScheme h τ ov).basicOpen_le t)).op).hom.toAlgebra
  have : IsLocalization.Away t Γ(GluedQuotientScheme h τ ov, (GluedQuotientScheme h τ ov).basicOpen t) := hP.isLocalization_basicOpen t
  let : Algebra Γ(Y, (qM h τ ov ⁻¹ᵁ (pM h τ ov ⁻¹ᵁ U.1))) Γ(Y, Y.basicOpen ((qM h τ ov).app (pM h τ ov ⁻¹ᵁ U.1) t)) :=
    (Y.presheaf.map (homOfLE (Y.basicOpen_le _)).op).hom.toAlgebra
  have : IsLocalization.Away ((qM h τ ov).app (pM h τ ov ⁻¹ᵁ U.1) t) Γ(Y, Y.basicOpen ((qM h τ ov).app (pM h τ ov ⁻¹ᵁ U.1) t)) :=
    hWz.isLocalization_basicOpen _
  unfold Good
  have hj1 : (qM h τ ov).app (pM h τ ov ⁻¹ᵁ U.1) = (qM h τ ov).appLE (pM h τ ov ⁻¹ᵁ U.1) (qM h τ ov ⁻¹ᵁ (pM h τ ov ⁻¹ᵁ U.1)) le_rfl := Scheme.Hom.app_eq_appLE _
  refine loc_fix ((qM h τ ov).app (pM h τ ov ⁻¹ᵁ U.1)).hom t
    ((qM h τ ov).appLE _ _ (Scheme.Hom.preimage_basicOpen _ t).ge).hom ?_
    (fun i => ((τ i).appLE (qM h τ ov ⁻¹ᵁ (pM h τ ov ⁻¹ᵁ U.1)) (qM h τ ov ⁻¹ᵁ (pM h τ ov ⁻¹ᵁ U.1)) (stab h τ ov rfl i)).hom)
    (fun i => ((τ i).appLE _ _ (stab h τ ov (Scheme.Hom.preimage_basicOpen _ t) i)).hom) ?_ ?_ ?_ ?_
  · intro r
    change ((GluedQuotientScheme h τ ov).presheaf.map _ ≫ (qM h τ ov).appLE _ _ _) r =
      ((qM h τ ov).app (pM h τ ov ⁻¹ᵁ U.1) ≫ Y.presheaf.map _) r
    rw [Scheme.Hom.map_appLE]; rfl
  · intro i a
    change (Y.presheaf.map _ ≫ (τ i).appLE _ _ _) a = ((τ i).appLE _ _ _ ≫ Y.presheaf.map _) a
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  · rw [hj1]; exact g0.1
  · intro a ha; rw [hj1]; exact g0.2 a ha
  · intro r i; exact fix_app h τ ov (pM h τ ov ⁻¹ᵁ U.1) i r

end Basic

section Gen
variable {X Y : Scheme.{0}} (h : Y ⟶ X) {ι : Type} (τ : ι → (Y ⟶ Y)) (ov : ∀ i, τ i ≫ h = h)
  [IsAffineHom h] [Finite ι]

lemma basis_pt (V : (GluedQuotientScheme h τ ov).Opens) (x : GluedQuotientScheme h τ ov) (hx : x ∈ V) :
    ∃ (U : X.affineOpens) (t : Γ(GluedQuotientScheme h τ ov, pM h τ ov ⁻¹ᵁ U.1)),
      (GluedQuotientScheme h τ ov).basicOpen t ≤ V ∧ x ∈ (GluedQuotientScheme h τ ov).basicOpen t := by
  obtain ⟨U, hU, hxU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (TopologicalSpace.Opens.mem_top (pM h τ ov x))
  have : IsAffineHom (pM h τ ov) := isAffineHom_pM h τ ov
  obtain ⟨t, ht, hxt⟩ := (hU.preimage (pM h τ ov)).exists_basicOpen_le ⟨x, hx⟩ hxU
  exact ⟨⟨U, hU⟩, t, ht, hxt⟩

lemma good_basic' (U : X.affineOpens) (t : Γ(GluedQuotientScheme h τ ov, pM h τ ov ⁻¹ᵁ U.1)) :
    Good h τ ov ((GluedQuotientScheme h τ ov).basicOpen t) (qM h τ ov ⁻¹ᵁ (GluedQuotientScheme h τ ov).basicOpen t) rfl :=
  good_congr h τ ov _ _ (good_basic h τ ov U t)

lemma inj_gen (V : (GluedQuotientScheme h τ ov).Opens) : Function.Injective ((qM h τ ov).app V) := by
  intro a b hab
  choose Uf tf hle hmem using fun x : V => basis_pt h τ ov V x.1 x.2
  refine (GluedQuotientScheme h τ ov).sheaf.eq_of_locally_eq' (fun x => (GluedQuotientScheme h τ ov).basicOpen (tf x)) V
    (fun x => homOfLE (hle x)) (fun x hx => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨x, hx⟩, hmem _⟩)
    a b fun x => ?_
  apply (good_basic' h τ ov (Uf x) (tf x)).1
  change ((GluedQuotientScheme h τ ov).presheaf.map _ ≫ (qM h τ ov).appLE _ _ _) a =
    ((GluedQuotientScheme h τ ov).presheaf.map _ ≫ (qM h τ ov).appLE _ _ _) b
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE, CommRingCat.comp_apply, CommRingCat.comp_apply, hab]

lemma desc_gen (V : (GluedQuotientScheme h τ ov).Opens) (s : Γ(Y, qM h τ ov ⁻¹ᵁ V))
    (hs : ∀ i, (τ i).appLE _ _ (stab h τ ov rfl i) s = s) : ∃ t, (qM h τ ov).app V t = s := by
  choose Uf tf hle hmem using fun x : V => basis_pt h τ ov V x.1 x.2
  have loc : ∀ x, ∃ t : Γ(GluedQuotientScheme h τ ov, (GluedQuotientScheme h τ ov).basicOpen (tf x)),
      (qM h τ ov).app _ t = Y.presheaf.map (homOfLE ((qM h τ ov).preimage_mono (hle x))).op s := by
    intro x
    obtain ⟨t, ht⟩ := (good_basic' h τ ov (Uf x) (tf x)).2
      (Y.presheaf.map (homOfLE ((qM h τ ov).preimage_mono (hle x))).op s) (fun i => by
        conv_rhs => rw [← hs i]
        rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
          Scheme.Hom.appLE_map])
    exact ⟨t, by rw [Scheme.Hom.app_eq_appLE]; exact ht⟩
  choose tl htl using loc
  have key : ∀ (x : V) (W : (GluedQuotientScheme h τ ov).Opens) (e : W ≤ (GluedQuotientScheme h τ ov).basicOpen (tf x)),
      (qM h τ ov).app W ((GluedQuotientScheme h τ ov).presheaf.map (homOfLE e).op (tl x)) =
        Y.presheaf.map (homOfLE ((qM h τ ov).preimage_mono (e.trans (hle x)))).op s := by
    intro x W e
    rw [← CommRingCat.comp_apply, Scheme.Hom.naturality, CommRingCat.comp_apply, htl x,
      ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  obtain ⟨t0, ht0, -⟩ := (GluedQuotientScheme h τ ov).sheaf.existsUnique_gluing' (fun x => (GluedQuotientScheme h τ ov).basicOpen (tf x)) V
    (fun x => homOfLE (hle x)) (fun x hx => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨x, hx⟩, hmem _⟩) tl
    (fun x y => inj_gen h τ ov _ ((key x _ inf_le_left).trans (key y _ inf_le_right).symm))
  let t : Γ(GluedQuotientScheme h τ ov, V) := t0
  have ht : ∀ x, (GluedQuotientScheme h τ ov).presheaf.map (homOfLE (hle x)).op t = tl x := ht0
  refine ⟨t, Y.sheaf.eq_of_locally_eq' (fun x => qM h τ ov ⁻¹ᵁ (GluedQuotientScheme h τ ov).basicOpen (tf x))
    (qM h τ ov ⁻¹ᵁ V) (fun x => homOfLE ((qM h τ ov).preimage_mono (hle x)))
    (fun y hy => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨qM h τ ov y, hy⟩, hmem _⟩) _ _ fun x => ?_⟩
  have e2 : (qM h τ ov).app _ ((GluedQuotientScheme h τ ov).presheaf.map (homOfLE (hle x)).op t) =
      Y.presheaf.map (homOfLE ((qM h τ ov).preimage_mono (hle x))).op ((qM h τ ov).app V t) := by
    rw [← CommRingCat.comp_apply, Scheme.Hom.naturality, CommRingCat.comp_apply]; rfl
  refine e2.symm.trans ?_
  rw [ht x]
  exact htl x

end Gen

end FixedSectionDescent

open FixedSectionDescent in
theorem quotEx : QuotEx := by
  intro X Y h G _ σ hA hh
  have : Finite (Set.range σ) := hA.fin.to_subtype
  have ov : ∀ i : Set.range σ, (i : Y ⟶ Y) ≫ h = h := by rintro ⟨_, a, rfl⟩; exact hA.ovr a
  refine ⟨GluedQuotientScheme h Subtype.val ov, qM h Subtype.val ov, pM h Subtype.val ov, isAffineHom_pM h _ ov,
    qM_comp_pM h _ ov, ⟨fun a => action_comp_qM h Subtype.val ov ⟨σ a, a, rfl⟩, fun V => inj_gen h _ ov V,
    fun V s hs => desc_gen h _ ov V s ?_⟩⟩
  rintro ⟨_, a, rfl⟩; exact hs a

end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂

namespace LevelGroupAction
variable {k Ω₀ : Type} [Field k] [CharZero k] [Field Ω₀] [IsAlgClosed Ω₀] (ι : k →+* Ω₀)

theorem noPts {X : SmallScheme₃} (f : X ⟶ Sp k) [LocallyOfFiniteType f] [IsReduced X] (U : X.Opens)
    (h : ∀ z : Sp Ω₀ ⟶ X, z ≫ f = spectrumMap₂ ι → ∀ x, z.base x ∉ U) : U = ⊥ := by
  have hiso : IsIso (Scheme.emptyTo (U : SmallScheme₃)) := by
    refine (UnitaryShimuraModels.glue_holds₂ k Ω₀ ι U ∅ (U.ι ≫ f) (Scheme.emptyTo _ ≫ U.ι ≫ f)).2.2 (Scheme.emptyTo _) rfl
      inferInstance inferInstance ?_
    intro x hx
    refine (h (x ≫ U.ι) (by simpa using hx) (Classical.arbitrary _) ?_).elim
    exact (x.base (Classical.arbitrary _)).2
  have he : IsEmpty (U : SmallScheme₃) := ⟨fun x => isEmptyElim ((inv (Scheme.emptyTo (U : SmallScheme₃))).base x)⟩
  ext x
  simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
  intro hx
  exact isEmptyElim (α := (U : SmallScheme₃)) ⟨x, hx⟩


section Gal
variable {S' S : SmallScheme₃} (f' : S' ⟶ Sp k) (f : S ⟶ Sp k) (t : S' ⟶ S) {Δ : Type} [Group Δ] (σ : Δ → (S' ⟶ S'))

structure SimplyTransitiveOnFibres : Prop where
  ovr : t ≫ f = f'
  inv : ∀ δ, σ δ ≫ t = t
  one : σ 1 = 𝟙 S'
  mul : ∀ a b, σ (a * b) = σ a ≫ σ b
  tr : ∀ z z' : Sp Ω₀ ⟶ S', z ≫ f' = spectrumMap₂ ι → z' ≫ f' = spectrumMap₂ ι → z ≫ t = z' ≫ t → ∃ δ, z ≫ σ δ = z'
  fr : ∀ z : Sp Ω₀ ⟶ S', z ≫ f' = spectrumMap₂ ι → ∀ δ, z ≫ σ δ = z → δ = 1
  su : ∀ x : Sp Ω₀ ⟶ S, x ≫ f = spectrumMap₂ ι → ∃ z : Sp Ω₀ ⟶ S', z ≫ t = x

variable {f' f t σ}

theorem eq_of_range_lift_subset_diagonal [Etale t] {W : SmallScheme₃} (u v : W ⟶ S') (h : u ≫ t = v ≫ t)
    (hr : Set.range (pullback.lift u v h).base ⊆ Set.range (pullback.diagonal t).base) : u = v := by
  have e := IsOpenImmersion.lift_fac (pullback.diagonal t) (pullback.lift u v h) hr
  have e1 := congrArg (· ≫ pullback.fst t t) e
  have e2 := congrArg (· ≫ pullback.snd t t) e
  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
    pullback.lift_fst, pullback.lift_snd] at e1 e2
  rw [← e1, e2]

theorem range_specField_subset {Ω : Type} [Field Ω] {W : SmallScheme₃} (q : Sp Ω ⟶ W) (V : Set W) (p : Sp Ω) (hp : q.base p ∈ V) :
    Set.range q.base ⊆ V := by
  rintro _ ⟨p', rfl⟩
  rwa [Subsingleton.elim p' p]

theorem surj (H : SimplyTransitiveOnFibres ι f' f t σ) [IsFinite t] [LocallyOfFiniteType f] [IsReduced S] : Surjective t := by
  let U : S.Opens := ⟨(Set.range t.base)ᶜ, t.isClosedMap.isClosed_range.isOpen_compl⟩
  have hU : U = ⊥ := noPts ι f U fun x hx p hp => by
    obtain ⟨z, rfl⟩ := H.su x hx
    exact hp ⟨z.base p, rfl⟩
  refine ⟨fun s => ?_⟩
  by_contra hs
  have : s ∈ U := hs
  rw [hU] at this
  exact this


theorem exist (H : SimplyTransitiveOnFibres ι f' f t σ) [Finite Δ] [IsFinite t] [Etale t] [Smooth f']
    {Ω : Type} [Field Ω] (y y' : Sp Ω ⟶ S') (h : y ≫ t = y' ≫ t) : ∃ δ, y ≫ σ δ = y' := by
  let e : Δ → (pullback t t ⟶ pullback t t) := fun δ =>
    pullback.map t t t t (𝟙 _) (σ δ) (𝟙 _) (by simp) (by simp [H.inv])
  have hD : IsClosed (Set.range (pullback.diagonal t).base) :=
    (pullback.diagonal t).isClosedEmbedding.isClosed_range
  let C : (pullback t t).Opens := ⟨(⋃ δ, (e δ).base ⁻¹' Set.range (pullback.diagonal t).base)ᶜ,
    (isClosed_iUnion_of_finite fun δ => hD.preimage (e δ).base.hom.continuous).isOpen_compl⟩
  have : IsReduced (pullback t t) := DerivedPatching.FrobeniusClosedPointReduction.red_smooth (pullback.fst t t ≫ f') inferInstance
  have key : ∀ {Ω : Type} [Field Ω] (z : Sp Ω ⟶ pullback t t) (δ : Δ),
      z ≫ pullback.snd t t ≫ σ δ = z ≫ pullback.fst t t → ∀ p, (e δ).base (z.base p) ∈ Set.range (pullback.diagonal t).base := by
    intro Ω _ z δ hz p
    have k1 : z ≫ e δ = (z ≫ pullback.fst t t) ≫ pullback.diagonal t := by
      apply pullback.hom_ext <;> simp only [e, pullback.map, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.assoc, Category.comp_id, hz, pullback.diagonal_fst, pullback.diagonal_snd]
    refine ⟨(z ≫ pullback.fst t t).base p, ?_⟩
    have := congrArg (fun m => m.base p) k1
    simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at this
    exact this.symm
  have hC : C = ⊥ := noPts ι (pullback.fst t t ≫ f') C fun z hz p hp => by
    have hu : (z ≫ pullback.fst t t) ≫ f' = spectrumMap₂ ι := by simpa using hz
    have hv : (z ≫ pullback.snd t t) ≫ f' = spectrumMap₂ ι := by
      rw [← H.ovr] at hu ⊢; rw [← hu]; simp only [Category.assoc]; rw [← pullback.condition_assoc]
    obtain ⟨δ, hδ⟩ := H.tr _ _ hu hv (by simp only [Category.assoc, pullback.condition])
    apply hp
    refine Set.mem_iUnion.2 ⟨δ⁻¹, key z δ⁻¹ ?_ p⟩
    rw [← Category.assoc, ← hδ]; simp only [Category.assoc, ← H.mul, mul_inv_cancel, H.one, Category.comp_id]
  let q := pullback.lift y y' h
  obtain ⟨p0⟩ : Nonempty (Sp Ω) := inferInstance
  have hq : q.base p0 ∈ (⋃ δ, (e δ).base ⁻¹' Set.range (pullback.diagonal t).base) := by
    by_contra hn
    have : q.base p0 ∈ C := hn
    rw [hC] at this
    exact this
  obtain ⟨ε, hε⟩ := Set.mem_iUnion.1 hq
  have k2 : q ≫ e ε = pullback.lift y (y' ≫ σ ε) (by rw [Category.assoc, H.inv, h]) := by
    apply pullback.hom_ext <;> simp only [e, q, pullback.map, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.assoc, Category.comp_id]
  have hy := eq_of_range_lift_subset_diagonal y (y' ≫ σ ε) (by rw [Category.assoc, H.inv, h]) (range_specField_subset _ _ p0 (by
    rw [← k2]
    simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply]
    exact hε))
  refine ⟨ε⁻¹, ?_⟩
  rw [hy, Category.assoc, ← H.mul, mul_inv_cancel, H.one, Category.comp_id]

theorem uniq (H : SimplyTransitiveOnFibres ι f' f t σ) [Etale t] [Smooth f']
    {Ω : Type} [Field Ω] (y : Sp Ω ⟶ S') (a b : Δ) (h : y ≫ σ a = y ≫ σ b) : a = b := by
  have hε : y ≫ σ (a * b⁻¹) = y := by
    rw [H.mul, ← Category.assoc, h, Category.assoc, ← H.mul, mul_inv_cancel, H.one, Category.comp_id]
  suffices hab : a * b⁻¹ = 1 from mul_inv_eq_one.1 hab
  by_contra hne
  let Γ : S' ⟶ pullback t t := pullback.lift (𝟙 S') (σ (a * b⁻¹)) (by rw [Category.id_comp, H.inv])
  have : IsReduced S' := DerivedPatching.FrobeniusClosedPointReduction.red_smooth f' inferInstance
  have kΓ : ∀ {W : SmallScheme₃} (z : W ⟶ S') (hz : z ≫ t = (z ≫ σ (a * b⁻¹)) ≫ t),
      pullback.lift z (z ≫ σ (a * b⁻¹)) hz = z ≫ Γ := by
    intro W z hz
    apply pullback.hom_ext <;> simp only [Γ, pullback.lift_fst, pullback.lift_snd, Category.assoc,
      Category.comp_id]
  have hO : Γ ⁻¹ᵁ (pullback.diagonal t).opensRange = ⊥ := noPts ι f' _ fun z hz p hp => by
    apply hne
    apply H.fr z hz
    have hzt : z ≫ t = (z ≫ σ (a * b⁻¹)) ≫ t := by rw [Category.assoc, H.inv]
    refine (eq_of_range_lift_subset_diagonal z (z ≫ σ (a * b⁻¹)) hzt (range_specField_subset _ _ p ?_)).symm
    rw [kΓ z hzt]
    simpa [Scheme.Hom.comp_base] using hp
  obtain ⟨p0⟩ : Nonempty (Sp Ω) := inferInstance
  have hy : y ≫ Γ = y ≫ pullback.diagonal t := by
    apply pullback.hom_ext <;> simp only [Γ, pullback.lift_fst, pullback.lift_snd, Category.assoc,
      Category.comp_id, pullback.diagonal_fst, pullback.diagonal_snd, hε]
  have hm : y.base p0 ∈ Γ ⁻¹ᵁ (pullback.diagonal t).opensRange := by
    have := congrArg (fun m => m.base p0) hy
    simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at this
    show Γ.base (y.base p0) ∈ Set.range (pullback.diagonal t).base
    rw [this]
    exact ⟨_, rfl⟩
  rw [hO] at hm
  exact hm

theorem isGal (H : SimplyTransitiveOnFibres ι f' f t σ) [Finite Δ] [IsFinite t] [Etale t] [Smooth f'] :
    UniformisedCompactification.IsGal t (fun δ : Δᵐᵒᵖ => σ δ.unop) where
  ovr δ := H.inv _
  one := H.one
  mul δ δ' := H.mul _ _
  tors y y' h := by
    obtain ⟨δ, hδ⟩ := exist ι H y.x y' h.symm
    exact ⟨MulOpposite.op δ, hδ, fun δ' h' => MulOpposite.unop_injective (uniq ι H y.x _ _ (h'.trans hδ.symm))⟩

theorem isQuotientOnSections_of_simplyTransitive (H : SimplyTransitiveOnFibres ι f' f t σ) [Finite Δ] [IsFinite t] [Etale t] [Smooth f'] [Smooth f] [EtaleCohomologyTheory.IsQuasiCompactSeparated S] :
    IsQuotientOnSections t σ := by
  have : IsReduced S := DerivedPatching.FrobeniusClosedPointReduction.red_smooth f inferInstance
  have : Surjective t := surj ι H
  have hG := isGal ι H
  have : Finite Δᵐᵒᵖ := Finite.of_equiv Δ MulOpposite.opEquiv
  exact ⟨H.inv, fun V => (UniformisedCompactification.galois_cover_sections_invariants_finite S S' t Δᵐᵒᵖ _ hG V).1,
    fun V s hs => (UniformisedCompactification.galois_cover_sections_invariants_finite S S' t Δᵐᵒᵖ _ hG V).2.1 s fun δ => hs δ.unop⟩

theorem finite_group_of_point (H : SimplyTransitiveOnFibres ι f' f t σ) [IsFinite t] [Etale t] [Smooth f'] [CompactSpace S]
    (z0 : Sp Ω₀ ⟶ S') : Finite Δ := by
  let e : Δ → (pullback t t ⟶ pullback t t) := fun δ =>
    pullback.map t t t t (𝟙 _) (σ δ) (𝟙 _) (by simp) (by simp [H.inv])
  let U : Δ → (pullback t t).Opens := fun δ => e δ ⁻¹ᵁ (pullback.diagonal t).opensRange
  have : IsReduced (pullback t t) := DerivedPatching.FrobeniusClosedPointReduction.red_smooth (pullback.fst t t ≫ f') inferInstance
  have : CompactSpace S' := QuasiCompact.compactSpace_of_compactSpace t
  have : IsLocallyNoetherian (pullback t t) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst t t ≫ f')
  have : IsNoetherian (pullback t t) := {}
  have mem : ∀ {Ω : Type} [Field Ω] (z : Sp Ω ⟶ pullback t t) (δ : Δ) (p : Sp Ω),
      z.base p ∈ U δ → z ≫ pullback.snd t t ≫ σ δ = z ≫ pullback.fst t t := by
    intro Ω _ z δ p hp
    have hc : (z ≫ pullback.fst t t) ≫ t = (z ≫ pullback.snd t t ≫ σ δ) ≫ t := by
      simp only [Category.assoc, H.inv, pullback.condition]
    have k1 : z ≫ e δ = pullback.lift (z ≫ pullback.fst t t) (z ≫ pullback.snd t t ≫ σ δ) hc := by
      apply pullback.hom_ext <;> simp only [e, pullback.map, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_snd_assoc, Category.assoc, Category.comp_id]
    have hp' : (e δ).base (z.base p) ∈ Set.range (pullback.diagonal t).base := hp
    refine (eq_of_range_lift_subset_diagonal _ _ hc (range_specField_subset _ _ p ?_)).symm
    rw [← k1]
    simpa [Scheme.Hom.comp_base] using hp'
  have disj : ∀ δ δ' x, x ∈ U δ → x ∈ U δ' → δ = δ' := by
    intro δ δ' x h1 h2
    by_contra hne
    have h0 : U δ ⊓ U δ' = ⊥ := noPts ι (pullback.fst t t ≫ f') _ fun z hz p hp =>
      hne (uniq ι H (z ≫ pullback.snd t t) δ δ' (by
        simp only [Category.assoc]; rw [mem z δ p hp.1, mem z δ' p hp.2]))
    have : x ∈ U δ ⊓ U δ' := ⟨h1, h2⟩
    rw [h0] at this
    exact this
  obtain ⟨p0⟩ : Nonempty (Sp Ω₀) := inferInstance
  have pts : ∀ δ, (pullback.lift z0 (z0 ≫ σ δ⁻¹) (by rw [Category.assoc, H.inv])).base p0 ∈ U δ := by
    intro δ
    have k2 : pullback.lift z0 (z0 ≫ σ δ⁻¹) (by rw [Category.assoc, H.inv]) ≫ e δ =
        z0 ≫ pullback.diagonal t := by
      apply pullback.hom_ext <;> simp only [e, pullback.map, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.assoc, Category.comp_id,
        pullback.diagonal_fst, pullback.diagonal_snd, ← H.mul, inv_mul_cancel, H.one]
    have := congrArg (fun m => m.base p0) k2
    simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply] at this
    show (e δ).base _ ∈ Set.range (pullback.diagonal t).base
    rw [this]
    exact ⟨_, rfl⟩
  have hc : IsCompact (⋃ δ, ((U δ : (pullback t t).Opens) : Set (pullback t t : SmallScheme₃))) := TopologicalSpace.NoetherianSpace.isCompact _
  obtain ⟨F, hF⟩ := hc.elim_finite_subcover (fun δ => ((U δ : (pullback t t).Opens) : Set (pullback t t : SmallScheme₃))) (fun δ => (U δ).2) subset_rfl
  have hall : ∀ δ, δ ∈ F := by
    intro δ
    obtain ⟨δ', hδ', hx⟩ := Set.mem_iUnion₂.1 (hF (Set.mem_iUnion.2 ⟨δ, pts δ⟩))
    rwa [disj δ δ' _ (pts δ) hx]
  exact Finite.of_injective (fun δ => (⟨δ, hall δ⟩ : F)) (fun a b h => by simpa using h)

theorem invQAll (H : SimplyTransitiveOnFibres ι f' f t σ) [IsFinite t] [Etale t] [Smooth f'] [Smooth f] [EtaleCohomologyTheory.IsQuasiCompactSeparated S] :
    IsQuotientOnSections t σ := by
  by_cases hz : ∃ z0 : Sp Ω₀ ⟶ S', z0 ≫ f' = spectrumMap₂ ι
  · obtain ⟨z0, hz0⟩ := hz
    have := finite_group_of_point ι H z0
    exact isQuotientOnSections_of_simplyTransitive ι H
  · have : IsReduced S' := DerivedPatching.FrobeniusClosedPointReduction.red_smooth f' inferInstance
    have : IsReduced S := DerivedPatching.FrobeniusClosedPointReduction.red_smooth f inferInstance
    have h1 : (⊤ : S'.Opens) = ⊥ := noPts ι f' ⊤ fun z hz' _ _ => hz ⟨z, hz'⟩
    have h2 : (⊤ : S.Opens) = ⊥ := noPts ι f ⊤ fun x hx _ _ => by
      obtain ⟨z, rfl⟩ := H.su x hx
      exact hz ⟨z, by rw [← H.ovr, ← Category.assoc]; exact hx⟩
    have z1 : ∀ (W : S'.Opens) (a : Γ(S', W)), a = 0 := fun W a =>
      eq_zero_of_basicOpen_eq_bot a (le_bot_iff.1 ((S'.basicOpen_le a).trans (le_top.trans h1.le)))
    have z2 : ∀ (W : S.Opens) (a : Γ(S, W)), a = 0 := fun W a =>
      eq_zero_of_basicOpen_eq_bot a (le_bot_iff.1 ((S.basicOpen_le a).trans (le_top.trans h2.le)))
    exact ⟨H.inv, fun V a b _ => by rw [z2 _ a, z2 _ b], fun V a _ => ⟨0, by rw [z1 _ a, z1 _ (t.app V 0)]⟩⟩

end Gal

section Tw
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} (T : Tower C I)

theorem tCongr {g g' : UnitarySimilitudeGroupType B C} {K' K : Subgroup (UnitarySimilitudeGroupType B C)} (a₁ : T.sm K') (a₂ : T.sm K) (e : g = g') (h₃ h₃') :
    T.t g K' K a₁ a₂ h₃ = T.t g' K' K a₁ a₂ h₃' := by
  subst e; rfl

theorem conjMem {K : Subgroup (UnitarySimilitudeGroupType B C)} {g : UnitarySimilitudeGroupType B C} (hg : g ∈ K) : ∀ a ∈ K, g⁻¹ * a * g ∈ K :=
  fun a ha => K.mul_mem (K.mul_mem (K.inv_mem hg) ha) hg

theorem tMem' {K' K : Subgroup (UnitarySimilitudeGroupType B C)} (a₁ : T.sm K') (a₂ : T.sm K) (g : UnitarySimilitudeGroupType B C) (hg : g ∈ K) (h₁ h₂) :
    T.t g K' K a₁ a₂ h₁ = T.t 1 K' K a₁ a₂ h₂ := by
  have h1 := T.t_comp 1 g K' K K a₁ a₂ a₂ h₂ (conjMem hg) (by simpa using h₁)
  rw [T.t_mem g K a₂ (conjMem hg) hg, Category.comp_id, tCongr T a₁ a₂ (one_mul g) _ h₁] at h1
  exact h1.symm

theorem actEq {J' : Subgroup (UnitarySimilitudeGroupType B C)} (s' : T.sm J') (a b : UnitarySimilitudeGroupType B C) (hab : a⁻¹ * b ∈ J') (ha hb) :
    T.t a J' J' s' s' ha = T.t b J' J' s' s' hb := by
  have h1 := T.t_comp a (a⁻¹ * b) J' J' J' s' s' s' ha (conjMem hab) (by simpa using hb)
  rw [T.t_mem _ J' s' (conjMem hab) hab, Category.comp_id, tCongr T s' s' (mul_inv_cancel_left a b) _ hb] at h1
  exact h1

end Tw

end LevelGroupAction

open LevelGroupAction in
theorem galGen : GalGen := by
  intro k _ _ B _ _ _ _ N _ C I T J' J s' s le nm
  let Nn := J'.subgroupOf J
  haveI hN : Nn.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢; simpa using nm g g.2 n hn⟩
  let σ : (J ⧸ Nn) → (T.S J' ⟶ T.S J') := Quotient.lift (s := QuotientGroup.leftRel Nn)
    (fun a : J => T.t a J' J' s' s' (fun b hb => by simpa using nm a⁻¹ (J.inv_mem a.2) b hb))
    (fun a b hab => actEq T s' _ _ (by
      have := Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hab)
      simpa using this) _ _)
  have hle : ∀ a ∈ J', (1 : UnitarySimilitudeGroupType B C)⁻¹ * a * 1 ∈ J := fun a ha => by simpa using le ha
  have : IsFinite (T.t 1 J' J s' s hle) := (T.transition_finiteEtale₂ _ _ _ _ _ _).1
  have : Etale (T.t 1 J' J s' s hle) := (T.transition_finiteEtale₂ _ _ _ _ _ _).2
  have : Smooth (T.f J') := by haveI := (T.sp J' s').1; exact SmoothOfRelativeDimension.smooth (N - 1) _
  have : Smooth (T.f J) := by haveI := (T.sp J s).1; exact SmoothOfRelativeDimension.smooth (N - 1) _
  have : IsProper (T.f J) := EtaleCohomologyTheory.IsProj.isProper' (T.sp J s).2
  have : EtaleCohomologyTheory.IsQuasiCompactSeparated (T.S J) := EtaleCohomologyTheory.IsQuasiCompactSeparated.of_hom (T.f J)
  have H : SimplyTransitiveOnFibres (algebraMap k Qb) (T.f J') (T.f J) (T.t 1 J' J s' s hle) σ := by
    refine ⟨T.t_over _ _ _ _ _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro δ
      induction δ using QuotientGroup.induction_on with | H a => ?_
      have h5 : ∀ x ∈ J', ((a : UnitarySimilitudeGroupType B C) * 1)⁻¹ * x * (a * 1) ∈ J := fun x hx => by
        simpa using conjMem a.2 x (le hx)
      show T.t a J' J' s' s' _ ≫ T.t 1 J' J s' s hle = _
      rw [T.t_comp _ _ _ _ _ _ _ _ _ _ h5, tMem' T s' s _ (by simpa using a.2) h5 hle]
    · show T.t ((1 : J) : UnitarySimilitudeGroupType B C) J' J' s' s' _ = 𝟙 _
      exact T.t_mem _ J' s' _ (by simp)
    · intro a b
      induction a using QuotientGroup.induction_on with | H a => ?_
      induction b using QuotientGroup.induction_on with | H b => ?_
      show T.t ((a * b : J) : UnitarySimilitudeGroupType B C) J' J' s' s' _ = T.t (a : UnitarySimilitudeGroupType B C) J' J' s' s' _ ≫ T.t (b : UnitarySimilitudeGroupType B C) J' J' s' s' _
      rw [T.t_comp _ _ _ _ _ _ _ _ _ _ (fun x hx => by simpa only [inv_inv] using nm ((a : UnitarySimilitudeGroupType B C) * b)⁻¹ (J.inv_mem (J.mul_mem a.2 b.2)) x hx)]
      exact tCongr T s' s' (by simp) _ _
    · intro z z' hz hz' hzz
      obtain ⟨p, hp⟩ := T.pt_surj J' s' ⟨z, hz⟩
      obtain ⟨p', hp'⟩ := T.pt_surj J' s' ⟨z', hz'⟩
      have e1 : ∀ q, (T.pt J q).1 = (T.pt J' q).1 ≫ T.t 1 J' J s' s hle := fun q => by
        rw [T.pt_t, T.act_one]
      have e2 : T.pt J p = T.pt J p' := Subtype.ext (by rw [e1, e1, hp, hp']; exact hzz)
      obtain ⟨a, haJ, rfl⟩ := (T.pt_eq J p p' s).1 e2
      refine ⟨((⟨a, haJ⟩ : J) : J ⧸ Nn), ?_⟩
      show z ≫ T.t a J' J' s' s' _ = z'
      have := T.pt_t a J' J' s' s' (fun b hb => by simpa using nm a⁻¹ (J.inv_mem haJ) b hb) p
      rw [hp, hp'] at this
      exact this
    · intro z hz δ hδ
      induction δ using QuotientGroup.induction_on with | H a => ?_
      obtain ⟨p, hp⟩ := T.pt_surj J' s' ⟨z, hz⟩
      have h1 := T.pt_t a J' J' s' s' (fun b hb => by simpa using nm a⁻¹ (J.inv_mem a.2) b hb) p
      rw [hp] at h1
      have h2 : T.pt J' (T.act p a) = T.pt J' p := by
        apply Subtype.ext; rw [← h1, hp]; exact hδ
      obtain ⟨b, hbJ, hb⟩ := (T.pt_eq J' _ _ s').1 h2
      rw [← T.act_mul] at hb
      have hab := T.pt_free J p _ s (J.mul_mem a.2 (le hbJ)) hb.symm
      rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, eq_inv_of_mul_eq_one_left hab]
      exact J'.inv_mem hbJ
    · intro x hx
      obtain ⟨p, hp⟩ := T.pt_surj J s ⟨x, hx⟩
      exact ⟨(T.pt J' p).1, by rw [T.pt_t, T.act_one, hp]⟩
  have HQ := invQAll (algebraMap k Qb) H
  exact ⟨fun a => HQ.inv (a : J ⧸ Nn), HQ.inj,
    fun V x hx => HQ.desc V x fun δ => QuotientGroup.induction_on δ fun a => hx a⟩

end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
open UnitarySimilitudeShimura IwahoriModel.IwahoriLevelModel₂
namespace NormalisationDescent

theorem appLE_of_eq {X Y : SmallScheme₃} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' := by
  subst h; rfl

end NormalisationDescent

theorem qStage : QStage := by
  intro Y Y₁ Y₂ q₁ q₂ G _ H σ σ₁ h₁ hc h₂
  refine ⟨fun a => ?_, fun V => ?_, fun V s hs => ?_⟩
  · rw [reassoc_of% (hc a), h₂.inv a]
  · rw [Scheme.Hom.comp_app]
    intro x y hxy
    exact h₂.inj V (h₁.inj _ hxy)
  · obtain ⟨t, ht⟩ := h₁.desc (q₂ ⁻¹ᵁ V) s (fun a => hs a)
    have hti : ∀ a, (σ₁ a).appLE (q₂ ⁻¹ᵁ V) (q₂ ⁻¹ᵁ V)
        (by rw [← Scheme.Hom.comp_preimage, h₂.inv a]) t = t := by
      intro a
      apply h₁.inj
      rw [Scheme.Hom.app_eq_appLE q₁, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
        NormalisationDescent.appLE_of_eq (hc a).symm _ _ _ (by rw [hc a]; change _ ≤ q₁ ⁻¹ᵁ ((σ₁ a ≫ q₂) ⁻¹ᵁ V); rw [h₂.inv a]), Scheme.Hom.comp_appLE,
        CommRingCat.comp_apply, ← Scheme.Hom.app_eq_appLE, ht]
      exact hs a
    obtain ⟨u, hu⟩ := h₂.desc V t hti
    exact ⟨u, by rw [Scheme.Hom.comp_app]; exact (congrArg _ hu).trans ht⟩

namespace NormalisationDescent

theorem toNorm_inj {X Y : SmallScheme₃} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (W : f.normalization.Opens) : Function.Injective (f.toNormalization.app W) := by
  have : IsSchemeTheoreticallyDominant f.toNormalization := ⟨f.ker_toNormalization⟩
  exact f.toNormalization.app_injective W

theorem appLE_inj {X Y : SmallScheme₃} (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U)
    (h : V = f ⁻¹ᵁ U) (hi : Function.Injective (f.app U)) : Function.Injective (f.appLE U V e) := by
  subst h; rwa [Scheme.Hom.appLE_eq_app]

theorem desc' {Y Q : SmallScheme₃} {q : Y ⟶ Q} {G : Type} {σ : G → (Y ⟶ Y)} (hq : IsQuotientOnSections q σ) (V : Q.Opens)
    (W : Y.Opens) (hW : W = q ⁻¹ᵁ V) (s : Γ(Y, W))
    (hs : ∀ a, (σ a).appLE W W (by rw [hW, ← Scheme.Hom.comp_preimage, hq.inv a]) s = s) :
    ∃ t, q.appLE V W hW.le t = s := by
  subst hW
  obtain ⟨t, ht⟩ := hq.desc V s hs
  exact ⟨t, by rw [Scheme.Hom.appLE_eq_app]; exact ht⟩

theorem intElem_map {R A B : Type} [CommRing R] [CommRing A] [CommRing B] (f : R →+* A)
    (g : A →+* B) (x : A) (h : f.IsIntegralElem x) : (g.comp f).IsIntegralElem (g x) := by
  obtain ⟨p, hp, hx⟩ := h
  exact ⟨p, hp, by rw [← Polynomial.hom_eval₂, hx, map_zero]⟩

theorem intElem_of_inj {R A B : Type} [CommRing R] [CommRing A] [CommRing B] (f : R →+* A)
    (g : A →+* B) (x : A) (hg : Function.Injective g) (h : (g.comp f).IsIntegralElem (g x)) :
    f.IsIntegralElem x := by
  obtain ⟨p, hp, hx⟩ := h
  exact ⟨p, hp, hg (by rw [Polynomial.hom_eval₂, hx, map_zero])⟩

theorem isIso_fromNormalization_toNormalization {X S : SmallScheme₃} (b : S ⟶ X) [QuasiCompact b] [QuasiSeparated b] :
    IsIso b.toNormalization.fromNormalization := by
  have H : b = b.toNormalization.toNormalization ≫
      (b.toNormalization.fromNormalization ≫ b.fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization_assoc,
      Scheme.Hom.toNormalization_fromNormalization]
  let d := b.normalizationDesc b.toNormalization.toNormalization
    (b.toNormalization.fromNormalization ≫ b.fromNormalization) H
  have h1 : d ≫ b.toNormalization.fromNormalization = 𝟙 _ :=
    Scheme.Hom.normalization.hom_ext b _ _ b.fromNormalization (by simp [d]) (by simp [d]) (by simp)
  have h2 : b.toNormalization.fromNormalization ≫ d = 𝟙 _ :=
    Scheme.Hom.normalization.hom_ext b.toNormalization _ _ b.toNormalization.fromNormalization
      (by simp [d]) (by rw [Category.assoc, h1, Category.comp_id]) (by simp)
  exact ⟨⟨d, h2, h1⟩⟩

theorem affDesc {X S : SmallScheme₃} (b : S ⟶ X) [QuasiCompact b] [QuasiSeparated b]
    (W : b.normalization.Opens) (hW : IsAffineOpen W) (u : Γ(S, b.toNormalization ⁻¹ᵁ W))
    (hu : (b.toNormalization.app W).hom.IsIntegralElem u) : ∃ v, b.toNormalization.app W v = u := by
  have := isIso_fromNormalization_toNormalization b
  let := (b.toNormalization.app W).hom.toAlgebra
  let w := (b.toNormalization.normalizationObjIso hW).inv ⟨u, hu⟩
  have hw : b.toNormalization.toNormalization.appLE _ _
      (by simp [← Scheme.Hom.comp_preimage]) w = u := by
    rw [← b.toNormalization.normalizationObjIso_hom_val hW]
    simp [w]
  obtain ⟨v, hv⟩ := (ConcreteCategory.bijective_of_isIso
    (b.toNormalization.fromNormalization.app W)).2 w
  refine ⟨v, ?_⟩
  rw [Scheme.Hom.app_eq_appLE, NormalisationDescent.appLE_of_eq
    (Scheme.Hom.toNormalization_fromNormalization b.toNormalization).symm _ _ _
    (by rw [Scheme.Hom.toNormalization_fromNormalization]), Scheme.Hom.comp_appLE,
    CommRingCat.comp_apply, hv, ← hw]

theorem glue {S N : SmallScheme₃} (c : S ⟶ N) (hc : ∀ W, Function.Injective (c.app W)) (V : N.Opens)
    (u : Γ(S, c ⁻¹ᵁ V))
    (hl : ∀ W : N.Opens, IsAffineOpen W → ∀ hWV : W ≤ V,
      ∃ v, c.app W v = S.presheaf.map (homOfLE (c.preimage_mono hWV)).op u) :
    ∃ v, c.app V v = u := by
  let ι := {W : N.Opens // IsAffineOpen W ∧ W ≤ V}
  choose v hv using fun i : ι => hl i.1 i.2.1 i.2.2
  have hcov : V ≤ iSup (fun i : ι => i.1) := by
    intro x hx
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
      N.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨W, hW, hWV⟩, hxW⟩
  obtain ⟨g, hg, -⟩ : ∃! g : Γ(N, V), ∀ i : ι, N.presheaf.map (homOfLE i.2.2).op g = v i :=
    TopCat.Sheaf.existsUnique_gluing' N.sheaf (fun i : ι => i.1) V
    (fun i => homOfLE i.2.2) hcov v (by
      intro i j
      apply hc
      change c.app _ (N.presheaf.map _ (v i)) = c.app _ (N.presheaf.map _ (v j))
      rw [← CommRingCat.comp_apply, Scheme.Hom.naturality, CommRingCat.comp_apply, hv,
        ← CommRingCat.comp_apply, ← Functor.map_comp, ← CommRingCat.comp_apply,
        Scheme.Hom.naturality, CommRingCat.comp_apply, hv, ← CommRingCat.comp_apply,
        ← Functor.map_comp]
      rfl)
  refine ⟨g, TopCat.Sheaf.eq_of_locally_eq' S.sheaf (fun i : ι => c ⁻¹ᵁ i.1) (c ⁻¹ᵁ V)
    (fun i => homOfLE (c.preimage_mono i.2.2)) ?_ _ _ fun i => ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hcov hx)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩
  · change S.presheaf.map _ (c.app V g) = S.presheaf.map _ u
    rw [← CommRingCat.comp_apply, show c.app V ≫ S.presheaf.map (homOfLE (c.preimage_mono i.2.2)).op =
      N.presheaf.map (homOfLE i.2.2).op ≫ c.app i.1 from (c.naturality _).symm, CommRingCat.comp_apply]
    rw [hg i, hv]

theorem normDesc {X S S' : SmallScheme₃} (b : S ⟶ X) (t : S' ⟶ S) [QuasiCompact b] [QuasiSeparated b]
    [QuasiCompact (t ≫ b)] [QuasiSeparated (t ≫ b)] (hti : ∀ W, Function.Injective (t.app W))
    (n : (t ≫ b).normalization ⟶ b.normalization)
    (hn : (t ≫ b).toNormalization ≫ n = t ≫ b.toNormalization)
    (hnX : n ≫ b.fromNormalization = (t ≫ b).fromNormalization)
    (V : b.normalization.Opens) (s : Γ((t ≫ b).normalization, n ⁻¹ᵁ V))
    (u : Γ(S, b.toNormalization ⁻¹ᵁ V))
    (e : (t ≫ b).toNormalization ⁻¹ᵁ n ⁻¹ᵁ V ≤ t ⁻¹ᵁ b.toNormalization ⁻¹ᵁ V)
    (h : t.appLE _ _ e u = (t ≫ b).toNormalization.app (n ⁻¹ᵁ V) s) :
    ∃ v, b.toNormalization.app V v = u := by
  have hnI : IsIntegralHom n := by
    have : IsIntegralHom (n ≫ b.fromNormalization) := by rw [hnX]; infer_instance
    exact IsIntegralHom.of_comp n b.fromNormalization
  apply glue b.toNormalization (toNorm_inj b) V u
  intro W hW hWV
  apply affDesc b W hW
  have hWe : (t ≫ b).toNormalization ⁻¹ᵁ n ⁻¹ᵁ W = t ⁻¹ᵁ b.toNormalization ⁻¹ᵁ W := by
    rw [← Scheme.Hom.comp_preimage, hn]; rfl
  have hinj : Function.Injective (t.appLE _ _ hWe.le) := appLE_inj t _ _ hWe.le hWe (hti _)
  have hWW : (t ≫ b).toNormalization ⁻¹ᵁ n ⁻¹ᵁ W ≤ (t ≫ b).toNormalization ⁻¹ᵁ n ⁻¹ᵁ V :=
    (t ≫ b).toNormalization.preimage_mono (n.preimage_mono hWV)
  have h2 : t.appLE _ _ hWe.le (S.presheaf.map (homOfLE (b.toNormalization.preimage_mono hWV)).op u) =
      (t ≫ b).toNormalization.app (n ⁻¹ᵁ W)
        (((t ≫ b).normalization).presheaf.map (homOfLE (n.preimage_mono hWV)).op s) := by
    rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.app_eq_appLE,
      ← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
      ← Scheme.Hom.appLE_map t e (homOfLE hWW).op, CommRingCat.comp_apply, h,
      Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  have h3 := n.isIntegral_app W hW (((t ≫ b).normalization).presheaf.map (homOfLE (n.preimage_mono hWV)).op s)
  have h4 := intElem_map _ ((t ≫ b).toNormalization.app (n ⁻¹ᵁ W)).hom _ h3
  have hcomp : ((t ≫ b).toNormalization.app (n ⁻¹ᵁ W)).hom.comp (n.app W).hom =
      (t.appLE _ _ hWe.le).hom.comp (b.toNormalization.app W).hom := by
    rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
    congr 1
    rw [← Scheme.Hom.comp_app]
    exact (Scheme.Hom.app_eq_appLE _).trans ((appLE_of_eq hn _ _ _ hWe.le).trans
      (Scheme.Hom.comp_appLE _ _ _ _ _))
  rw [hcomp, ← h2] at h4
  exact intElem_of_inj _ _ _ hinj h4

end NormalisationDescent

theorem normInv : NormInv := by
  intro X S S' b t _ _ _ _ G σ ν n ht hν hνX hn hnX
  have hV : ∀ V : b.normalization.Opens,
      (t ≫ b).toNormalization ⁻¹ᵁ n ⁻¹ᵁ V = t ⁻¹ᵁ b.toNormalization ⁻¹ᵁ V := fun V => by
    rw [← Scheme.Hom.comp_preimage, hn]; rfl
  have key : ∀ (V : b.normalization.Opens) x, (t ≫ b).toNormalization.app (n ⁻¹ᵁ V) (n.app V x) =
      t.appLE _ _ (hV V).le (b.toNormalization.app V x) := by
    intro V x
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_app,
      Scheme.Hom.app_eq_appLE, NormalisationDescent.appLE_of_eq hn _ _ _ (by rw [← hn]),
      Scheme.Hom.comp_appLE]
    rfl
  have hinv : ∀ a, ν a ≫ n = n := fun a =>
    Scheme.Hom.normalization.hom_ext (t ≫ b) (ν a ≫ n) n b.fromNormalization
      (by rw [reassoc_of% (hν a), hn, ← Category.assoc, ht.inv a])
      (by rw [Category.assoc, hnX, hνX]) hnX
  refine ⟨fun a => ?_, fun V => ?_, fun V s hs => ?_⟩
  · exact hinv a
  · intro x y hxy
    apply NormalisationDescent.toNorm_inj b V
    apply NormalisationDescent.appLE_inj t _ _ (hV V).le (hV V) (ht.inj _)
    rw [← key, ← key, hxy]
  · have hs' : ∀ a, (σ a).appLE ((t ≫ b).toNormalization ⁻¹ᵁ n ⁻¹ᵁ V)
        ((t ≫ b).toNormalization ⁻¹ᵁ n ⁻¹ᵁ V)
        (by rw [hV V]; change _ ≤ (σ a ≫ t) ⁻¹ᵁ b.toNormalization ⁻¹ᵁ V; rw [ht.inv a]) ((t ≫ b).toNormalization.app (n ⁻¹ᵁ V) s) =
        (t ≫ b).toNormalization.app (n ⁻¹ᵁ V) s := by
      intro a
      rw [Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
        NormalisationDescent.appLE_of_eq (hν a).symm _ _ _
          (by rw [Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage (ν a), hinv a]),
        ← Scheme.Hom.appLE_comp_appLE _ _ _ (n ⁻¹ᵁ V) _
          (by rw [← Scheme.Hom.comp_preimage, hinv a]) le_rfl,
        CommRingCat.comp_apply, hs a]
    obtain ⟨u, hu⟩ := NormalisationDescent.desc' ht (b.toNormalization ⁻¹ᵁ V) _ (hV V) _ hs'
    obtain ⟨v, hv⟩ := NormalisationDescent.normDesc b t ht.inj n hn hnX V s u (hV V).le
      (by rw [hu, Scheme.Hom.app_eq_appLE])
    refine ⟨v, NormalisationDescent.toNorm_inj (t ≫ b) (n ⁻¹ᵁ V) ?_⟩
    rw [key, hv]
    exact hu.trans (by rw [Scheme.Hom.app_eq_appLE])

end UnitaryCusps.NormalisationTower
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
namespace EpimorphismLocalDescent

lemma cancelEpi {A B C : Scheme} (r : A ⟶ B) (hs : Function.Surjective r.base)
    (hi : ∀ V : B.Opens, Function.Injective (r.app V)) (e e' : B ⟶ C) (h : r ≫ e = r ≫ e') :
    e = e' := by
  have hb : e.base = e'.base := by
    ext x
    obtain ⟨y, rfl⟩ := hs x
    have := congrArg (fun m : A ⟶ C => m.base y) h
    simpa using this
  refine Scheme.Hom.ext hb fun U => ?_
  have hc : ∀ (m m' : A ⟶ C), m = m' → ∀ (V W) (p p'), m.appLE V W p = m'.appLE V W p' := by
    rintro m _ rfl V W p p'; rfl
  have key : (e.app U ≫ B.presheaf.map (eqToHom congr((TopologicalSpace.Opens.map $hb.symm).obj U)).op) ≫
      r.app (e' ⁻¹ᵁ U) = e'.app U ≫ r.app (e' ⁻¹ᵁ U) := by
    rw [Category.assoc, r.app_eq_appLE, Scheme.Hom.map_appLE, e.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
      e'.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact hc _ _ h _ _ _ _
  ext x
  apply hi (e' ⁻¹ᵁ U)
  have := ConcreteCategory.congr_hom key x
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at this
  exact this

lemma restrictEpi {Y Q T : Scheme} (q : Y ⟶ Q) [Surjective q]
    (hi : ∀ V : Q.Opens, Function.Injective (q.app V)) (V : Q.Opens) (e e' : (V : Scheme) ⟶ T)
    (h : q ∣_ V ≫ e = q ∣_ V ≫ e') : e = e' := by
  refine cancelEpi (q ∣_ V) ?_ ?_ e e' h
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := q.surjective x
    refine ⟨⟨y, hx⟩, ?_⟩
    exact Subtype.ext (morphismRestrict_base_coe q V ⟨y, hx⟩)
  · have aux : ∀ (A B : Y.Opens) (p : A = B), Function.Injective (Y.presheaf.map (eqToHom p).op) := by
      rintro A _ rfl
      simpa using Function.injective_id
    intro W x y hxy
    rw [morphismRestrict_app] at hxy
    simp only at hxy
    exact hi _ (aux _ _ _ hxy)

lemma localEx {Y Q T : Scheme} (q : Y ⟶ Q) {G : Type} (σ : G → (Y ⟶ Y)) (hq : IsQuotientOnSections q σ) (f₁ : Y ⟶ T)
    (hf : ∀ a, σ a ≫ f₁ = f₁) (V : Q.Opens) (U : T.Opens) (hU : IsAffineOpen U) (hle : q ⁻¹ᵁ V ≤ f₁ ⁻¹ᵁ U) :
    ∃ e : (V : Scheme) ⟶ T, q ∣_ V ≫ e = (q ⁻¹ᵁ V).ι ≫ f₁ := by
  have hc : ∀ (m m' : Y ⟶ T), m = m' → ∀ (A B) (p p'), m.appLE A B p = m'.appLE A B p' := by
    rintro m _ rfl A B p p'; rfl
  have hrange : ∀ s, ∃ t, (q.app V) t = (f₁.appLE U (q ⁻¹ᵁ V) hle) s := by
    intro s
    apply hq.desc V
    intro a
    rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE, hc _ _ (hf a)]
  choose φ hφ using hrange
  let φr : Γ(T, U) →+* Γ(Q, V) :=
    { toFun := φ
      map_one' := hq.inj V (by rw [hφ, map_one, map_one])
      map_mul' := fun x y => hq.inj V (by rw [map_mul, hφ, hφ, hφ, map_mul])
      map_zero' := hq.inj V (by rw [hφ, map_zero, map_zero])
      map_add' := fun x y => hq.inj V (by rw [map_add, hφ, hφ, hφ, map_add]) }
  have hcomp : CommRingCat.ofHom φr ≫ q.app V = f₁.appLE U (q ⁻¹ᵁ V) hle := by
    ext s; exact hφ s
  refine ⟨V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φr) ≫ hU.fromSpec, ?_⟩
  rw [← Scheme.Opens.toSpecΓ_naturality_assoc, ← Spec.map_comp_assoc, hcomp]
  simp

lemma coverEx {Y Q T : Scheme} (q : Y ⟶ Q) [IsIntegralHom q] [Surjective q] {G : Type} (σ : G → (Y ⟶ Y))
    (horb : ∀ y y' : Y, q.base y = q.base y' → ∃ a, (σ a).base y = y') (f₁ : Y ⟶ T)
    (hf : ∀ a, σ a ≫ f₁ = f₁) (x : Q) :
    ∃ V : Q.Opens, x ∈ V ∧ ∃ U : T.Opens, IsAffineOpen U ∧ q ⁻¹ᵁ V ≤ f₁ ⁻¹ᵁ U := by
  obtain ⟨y, rfl⟩ := q.surjective x
  obtain ⟨U, hU, hyU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
    (TopologicalSpace.Opens.mem_top (f₁ y))
  have hcl : IsClosed (q.base '' ((f₁ ⁻¹ᵁ U : Y.Opens) : Set Y)ᶜ) :=
    q.isClosedMap _ (f₁ ⁻¹ᵁ U).isOpen.isClosed_compl
  have key : ∀ z : Y, z ∈ f₁ ⁻¹ᵁ U → q z ∉ q.base '' ((f₁ ⁻¹ᵁ U : Y.Opens) : Set Y)ᶜ := by
    rintro z hz ⟨z', hz', hzz⟩
    obtain ⟨a, ha⟩ := horb z' z hzz
    apply hz'
    have : f₁ z = f₁ z' := by
      rw [← ha, ← Scheme.Hom.comp_apply, hf a]
    show f₁ z' ∈ U
    rw [← this]; exact hz
  refine ⟨⟨_, hcl.isOpen_compl⟩, key y hyU, U, hU, ?_⟩
  intro z hz
  by_contra hz'
  exact hz ⟨z, hz', rfl⟩

end EpimorphismLocalDescent

open EpimorphismLocalDescent in
theorem quotCat : QuotCat := by
  intro Y Q q G σ hq hint hsurj horb T f₁ hf
  have hi := hq.inj
  let good : Set Q.Opens := {V | ∃ U : T.Opens, IsAffineOpen U ∧ q ⁻¹ᵁ V ≤ f₁ ⁻¹ᵁ U}
  have hmono : ∀ V W : Q.Opens, V ≤ W → W ∈ good → V ∈ good := by
    rintro V W hVW ⟨U, hU, hle⟩
    exact ⟨U, hU, le_trans (fun z hz => hVW hz) hle⟩
  have hcov : ∀ x : Q, ∃ V ∈ good, x ∈ V := by
    intro x
    obtain ⟨V, hx, hV⟩ := coverEx q σ horb f₁ hf x
    exact ⟨V, hV, hx⟩
  have hoc : TopologicalSpace.IsOpenCover (fun V : good => V.1) := TopologicalSpace.IsOpenCover.mk (eq_top_iff.mpr fun x _ => by
    obtain ⟨V, hV, hx⟩ := hcov x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hx⟩)
  choose e he using fun V : good => localEx q σ hq f₁ hf V.1 _ V.2.choose_spec.1 V.2.choose_spec.2
  let 𝒰 := Q.openCoverOfIsOpenCover (fun V : good => V.1) hoc
  let _ : Preorder 𝒰.I₀ := inferInstanceAs (Preorder good)
  let _ : 𝒰.LocallyDirected := .ofIsBasisOpensRange (fun {i j} => by
      simp [𝒰, Scheme.openCoverOfIsOpenCover]; rfl) (by
    rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro O x hx
    obtain ⟨V, hV, hxV⟩ := hcov x
    refine ⟨V ⊓ O, ⟨⟨V ⊓ O, hmono _ V inf_le_left hV⟩, ?_⟩, ⟨hxV, hx⟩, inf_le_right⟩
    simp [𝒰, Scheme.openCoverOfIsOpenCover])
  have compat : ∀ {i j : 𝒰.I₀} (hij : i ⟶ j), 𝒰.trans hij ≫ e j = e i := by
    intro i j hij
    apply restrictEpi q hi i.1
    have hle : q ⁻¹ᵁ i.1 ≤ q ⁻¹ᵁ j.1 := q.preimage_mono (leOfHom hij)
    have h1 : q ∣_ i.1 ≫ 𝒰.trans hij = Y.homOfLE hle ≫ q ∣_ j.1 := by
      refine (cancel_mono (𝒰.f j)).1 ?_
      erw [Category.assoc, 𝒰.trans_map hij]
      show q ∣_ i.1 ≫ i.1.ι = (Y.homOfLE hle ≫ q ∣_ j.1) ≫ j.1.ι
      simp [morphismRestrict_ι]
    have h2 := congrArg (fun m => m ≫ e j) h1
    simp only [Category.assoc] at h2
    erw [h2, he j, he i]
    simp
  let d := 𝒰.glueMorphismsOfLocallyDirected e compat
  have hd : q ≫ d = f₁ := by
    refine Scheme.Cover.hom_ext (Y.openCoverOfIsOpenCover _ (hoc.comap q.base.hom)) _ _ fun i => ?_
    change (q ⁻¹ᵁ i.1).ι ≫ q ≫ d = (q ⁻¹ᵁ i.1).ι ≫ f₁
    rw [← morphismRestrict_ι_assoc, ← he i]
    congr 1
    exact 𝒰.map_glueMorphismsOfLocallyDirected e compat i
  refine ⟨d, hd, fun d' hd' => ?_⟩
  exact cancelEpi q hsurj.surj hi d' d (by rw [hd', hd])

end UnitaryCusps.NormalisationTower
end
end
section
open scoped Classical
noncomputable section
namespace UnitaryCusps.NormalisationTower
namespace RootOrbitSections

section alg
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {H : Type*} [Group H] [Finite H]
  [MulSemiringAction H B] [SMulCommClass H A B] [Algebra.IsInvariant A B H]

omit [SMulCommClass H A B] in
theorem rootOrb {Ω : Type*} [Field Ω] (χ χ' : B →+* Ω)
    (e : χ.comp (algebraMap A B) = χ'.comp (algebraMap A B)) (b : B) : ∃ k : H, χ b = χ' (k • b) := by
  cases nonempty_fintype H
  obtain ⟨M, hM⟩ := Polynomial.mem_lifts _ |>.mp (Algebra.IsInvariant.charpoly_mem_lifts A B H b)
  have h1 : (M.map (χ.comp (algebraMap A B))).eval (χ b) = 0 := by
    rw [← Polynomial.map_map, hM, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rw [MulSemiringAction.eval_charpoly, map_zero]
  rw [e, ← Polynomial.map_map, hM, MulSemiringAction.charpoly_eq] at h1
  simpa [Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero] using h1

theorem ringEquivOfRange {R Ω : Type*} [CommRing R] [CommRing Ω] (ι₁ ι₂ : R →+* Ω)
    (h₁ : Function.Injective ι₁) (h₂ : Function.Injective ι₂) (hr : ι₁.range = ι₂.range) :
    ∃ τ : R ≃+* R, ∀ x, ι₂ (τ x) = ι₁ x := by
  let e₁ : R ≃+* ι₁.range := RingEquiv.ofBijective ι₁.rangeRestrict ⟨fun x y h => h₁ (congrArg Subtype.val h),
    ι₁.rangeRestrict_surjective⟩
  let e₂ : R ≃+* ι₂.range := RingEquiv.ofBijective ι₂.rangeRestrict ⟨fun x y h => h₂ (congrArg Subtype.val h),
    ι₂.rangeRestrict_surjective⟩
  refine ⟨(e₁.trans (RingEquiv.subringCongr hr)).trans e₂.symm, fun x => ?_⟩
  have : (e₂ (e₂.symm ((RingEquiv.subringCongr hr) (e₁ x)))).1 = ι₂ (e₂.symm ((RingEquiv.subringCongr hr) (e₁ x))) := rfl
  rw [RingEquiv.apply_symm_apply] at this
  exact this.symm.trans rfl

theorem homOrb {Ω : Type*} [Field Ω] (φ φ' : B →+* Ω)
    (e : φ.comp (algebraMap A B) = φ'.comp (algebraMap A B)) : ∃ g : H, ∀ b, φ' b = φ (g • b) := by
  set P := RingHom.ker φ
  set P' := RingHom.ker φ'
  have : P.IsPrime := RingHom.ker_isPrime φ
  have : P'.IsPrime := RingHom.ker_isPrime φ'
  have hu : P.under A = P'.under A := by
    ext a
    simp only [Ideal.mem_under, P, P', RingHom.mem_ker]
    rw [← RingHom.comp_apply, e, RingHom.comp_apply]
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B H P P' hu
  let ψ : B →+* Ω := φ.comp (MulSemiringAction.toRingHom H B g⁻¹)
  have hψ : ∀ b, ψ b = φ (g⁻¹ • b) := fun b => rfl
  have kψ : RingHom.ker ψ = P' := by
    ext b
    rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem, RingHom.mem_ker, hψ]
    rfl
  have eψ : ψ.comp (algebraMap A B) = φ'.comp (algebraMap A B) := by
    rw [← e]; ext a; simp [hψ, smul_algebraMap]
  let ι₁ : B ⧸ P' →+* Ω := Ideal.Quotient.lift P' ψ (fun b hb => by rw [← kψ] at hb; exact hb)
  let ι₂ : B ⧸ P' →+* Ω := Ideal.Quotient.lift P' φ' (fun b hb => hb)
  have i₁ : Function.Injective ι₁ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, ← kψ]
    exact hx
  have i₂ : Function.Injective ι₂ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  have hr : ι₁.range = ι₂.range := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨k, hk⟩ := rootOrb (H := H) ψ φ' eψ b
      exact ⟨Ideal.Quotient.mk P' (k • b), hk.symm⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨k, hk⟩ := rootOrb (H := H) φ' ψ eψ.symm b
      exact ⟨Ideal.Quotient.mk P' (k • b), hk.symm⟩
  obtain ⟨τ, hτ⟩ := ringEquivOfRange ι₁ ι₂ i₁ i₂ hr
  have : P'.LiesOver (P'.under A) := ⟨rfl⟩
  have hc : ∀ x : A ⧸ P'.under A, τ (algebraMap (A ⧸ P'.under A) (B ⧸ P') x) = algebraMap _ (B ⧸ P') x := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply i₂
    rw [hτ]
    show ψ (algebraMap A B a) = φ' (algebraMap A B a)
    rw [← RingHom.comp_apply, eψ, RingHom.comp_apply]
  obtain ⟨k, hk⟩ := Ideal.Quotient.stabilizerHom_surjective H (P'.under A) P' (AlgEquiv.ofRingEquiv (f := τ) hc)
  refine ⟨g⁻¹ * k⁻¹.1, fun b => ?_⟩
  have h3 := congrArg ι₂ (congrArg (fun f => f (Ideal.Quotient.mk P' (k⁻¹.1 • b))) hk)
  simp only [Ideal.Quotient.stabilizerHom_apply, AlgEquiv.ofRingEquiv_apply] at h3
  rw [hτ] at h3
  change φ' (k.1 • k⁻¹.1 • b) = ψ (k⁻¹.1 • b) at h3
  rw [smul_smul, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, one_smul, hψ, smul_smul] at h3
  exact h3

end alg

theorem homLift {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    (hinj : Function.Injective (algebraMap A B)) {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (χ : A →+* Ω) :
    ∃ φ : B →+* Ω, φ.comp (algebraMap A B) = χ := by
  set p := RingHom.ker χ
  have : p.IsPrime := RingHom.ker_isPrime χ
  obtain ⟨P', -, hP', hc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal B) (by
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_bot, ← map_zero (algebraMap A B)] at ha
    rw [hinj ha]; exact p.zero_mem)
  have : P'.LiesOver p := ⟨hc.symm⟩
  let χ' : A ⧸ p →+* Ω := Ideal.Quotient.lift p χ (fun a ha => ha)
  let _ : Algebra (A ⧸ p) Ω := χ'.toAlgebra
  have hi : Function.Injective χ' := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  have t1 : Module.IsTorsionFree (A ⧸ p) Ω := (Module.isTorsionFree_iff_algebraMap_injective).mpr hi
  have t2 : Module.IsTorsionFree (A ⧸ p) (B ⧸ P') := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hc, Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  have : Algebra.IsAlgebraic (A ⧸ p) (B ⧸ P') := Algebra.IsIntegral.isAlgebraic
  let L := IsAlgClosed.lift (R := A ⧸ p) (S := B ⧸ P') (M := Ω)
  refine ⟨L.toRingHom.comp (Ideal.Quotient.mk P'), ?_⟩
  ext a
  have := L.commutes (Ideal.Quotient.mk p a)
  exact this
end RootOrbitSections
end UnitaryCusps.NormalisationTower
end
end
