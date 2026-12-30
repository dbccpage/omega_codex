import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.PullbackExists
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.IsoOfPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.IffIsoOverLocalRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.MemBaseChange

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace GoodnessInvariance

theorem nsmul_eq_one_iff {S S' : Type} [CommRing S] [CommRing S'] {A A' T : Scheme.{0}} {f : A ⟶ Spec (.of S)} {f' : A' ⟶ Spec (.of S')}
    (L : RelativeGroupLaw S f) (L' : RelativeGroupLaw S' f') (t : T ⟶ Spec (.of S)) (t' : T ⟶ Spec (.of S'))
    (F : SchemeHomOver t' f' → SchemeHomOver t f) (hF : ∀ x y, F (L'.mul t' x y) = L.mul t (F x) (F y)) (hi : Function.Injective F)
    (d : ℕ) (y : SchemeHomOver t' f') : L'.nsmul t' d y = L'.one t' ↔ L.nsmul t d (F y) = L.one t := by
  have h1 : F (L'.one t') = L.one t := by
    have h := hF (L'.one t') (L'.one t')
    rw [L'.one_mul] at h
    have h2 := L.inv_mul_cancel t (F (L'.one t'))
    have h3 := L.mul_assoc t (L.inv t (F (L'.one t'))) (F (L'.one t')) (F (L'.one t'))
    rw [← h, h2, L.one_mul] at h3
    exact h3
  have hn : F (L'.nsmul t' d y) = L.nsmul t d (F y) := by
    induction d with
    | zero => rw [L'.nsmul_zero, L.nsmul_zero, h1]
    | succ n ih => rw [L'.nsmul_succ, L.nsmul_succ, hF, ih]
  rw [← hn, ← h1, hi.eq_iff]

variable {g N : ℕ} {S T k : Type} [CommRing S] [CommRing T] [Field k]

theorem goodAt_iff (d : ℕ) (X : Framed g N S) (φ : S →+* k) (t : Spec (.of k) ⟶ Spec (.of S)) (ht : t = sp φ) :
    GoodAt d X φ ↔ ∀ y : SchemeHomOver t X.f, Polarisation.MemKernel X.f X.L X.pol t y → X.L.nsmul t d y = X.L.one t := by
  subst ht
  exact Iff.rfl

theorem goodAt_pullback (d : ℕ) (X : Framed g N S) (h : S →+* T) (Y : Framed g N T) (φ : T →+* k)
    (hp : FramedPolarisedAbelianScheme.IsPullback h X Y) : GoodAt d Y φ ↔ GoodAt d X (φ.comp h) := by
  obtain ⟨gA, hg, hmul, -, ⟨e⟩, -⟩ := hp
  rw [goodAt_iff d X (φ.comp h) (sp φ ≫ sp h) (by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp])]
  let F : SchemeHomOver (sp φ) Y.f → SchemeHomOver (sp φ ≫ sp h) X.f :=
    fun y => ⟨y.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, y.2]⟩
  have hi : Function.Injective F := fun x y hxy =>
    Subtype.ext (hg.hom_ext (congrArg Subtype.val hxy) (x.2.trans y.2.symm))
  have hs : Function.Surjective F := fun z =>
    ⟨⟨hg.lift z.1 (sp φ) z.2, hg.lift_snd _ _ _⟩, Subtype.ext (hg.lift_fst _ _ _)⟩
  rw [hs.forall]
  refine forall_congr' fun y => imp_congr ?_ ?_
  · exact Polarisation.memKernel_iff_memKernel_comp_of_isPullback h hg X.L Y.L hmul X.pol X.pol_isInvertible Y.pol e (sp φ) y
  · exact nsmul_eq_one_iff X.L Y.L _ _ F (fun x y => Subtype.ext (hmul _ x y)) hi d y

theorem isPullback_of_iso [IsLocalRing T] (X : Framed g N S) (h : S →+* T) (Y Y' : Framed g N T)
    (hp : FramedPolarisedAbelianScheme.IsPullback h X Y) (hi : Y'.Iso Y) : FramedPolarisedAbelianScheme.IsPullback h X Y' := by
  obtain ⟨gA, hg, hmul, hP, ⟨i⟩, hfr⟩ := hp
  obtain ⟨e, he, hfr', hmul', hP', polarization_condition⟩ := hi
  obtain ⟨j⟩ := (Polarisation.locIsoOnBase_iff_nonempty_iso_of_isLocalRing Y'.f _ _).1 polarization_condition
  have hg' : IsPullback (e.hom ≫ gA) Y'.f X.f (sp h) :=
    hg.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp [← he]) (by simp) (by simp)
  refine ⟨e.hom ≫ gA, hg', ?_, ?_, ⟨?_⟩, ?_⟩
  · intro W t x y
    rw [← Category.assoc, hmul', hmul]
    simp only [Category.assoc]
  · intro n
    rw [← Category.assoc, hP', hP]
  · exact ((Scheme.Modules.pullbackComp e.hom gA).app X.pol).symm ≪≫ (Scheme.Modules.pullback e.hom).mapIso i ≪≫ j
  · rw [← hfr', Category.assoc, hfr, Category.assoc]

end GoodnessInvariance

open GoodnessInvariance in
theorem invariant : LInvariant := by
  intro g N d S _ X
  refine ⟨fun T k _ _ h Y φ hp => goodAt_pullback d X h Y φ hp, fun k _ X' φ hi hX => ?_,
    fun T _ _ h Y Y' hp hi => isPullback_of_iso X h Y Y' hp hi⟩
  obtain ⟨Y, hY⟩ := FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback φ X
  obtain ⟨Y', hY'⟩ := FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback φ X'
  have h₁ := isPullback_of_iso X' φ Y' Y hY'
    (FramedPolarisedAbelianScheme.iso_of_iso_of_isPullback_of_isPullback φ X X' Y Y' hi hY hY')
  exact (goodAt_pullback d X' φ Y (RingHom.id k) h₁).1 ((goodAt_pullback d X φ Y (RingHom.id k) hY).2 hX)

end AbelianMotives.ClassicalResults₂.VersalFamily
