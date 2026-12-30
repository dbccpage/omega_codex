import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ReductionInjective
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.PolarisationKernel
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.KernelCardinality
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.Existence
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.HomogeneousCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.FibreLine
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Pullback
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Sections

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix NeronModelInfra GoodReductionJacobian
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar Same HaveSameReduction)
open VersalFamily (Framed sp PP IsCoords Univ Data toAbelianScheme Fibre)
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange specAlongRingHom law homAsPoint)
open MainClauses.AbelianCuspForms.PointSpecialisation (pointsAlong)
open SiegelFamily (Frames Pts Link)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ThetaGroupTranslations
open AppellHumbert₂ (pb CPt)

theorem exists_matrix {O A M κ : Type} [CommRing O] [CommRing A] [AddCommGroup M] [Module A M] [Fintype κ] [DecidableEq κ] (k : O →+* A)
    (σ τ : κ → M) (hσ : Function.Bijective fun c : κ → O => ∑ i, k (c i) • σ i) (hτ : Function.Surjective fun c : κ → O => ∑ i, k (c i) • τ i) :
    ∃ U : Matrix κ κ O, IsUnit U ∧ ∀ i, τ i = ∑ j, k (U i j) • σ j := by
  choose U hU using fun i => hσ.2 (τ i)
  choose V hV using fun i => hτ (σ i)
  refine ⟨.of U, (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse (B := .of V) (funext fun i => hσ.1 ?_)),
    fun i => (hU i).symm⟩
  have h : ∑ j, k ((1 : Matrix κ κ O) i j) • σ j = σ i := by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.one_apply_ne' hj, map_zero, zero_smul]) (by simp), Matrix.one_apply_eq,
      map_one, one_smul]
  refine Eq.trans ?_ ((hV i).trans h.symm)
  simp only [← hU, Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem val_const {O : Type} [CommRing O] {Z : Scheme.{0}} (f : Z ⟶ Spec (.of O)) (h : O →+* ℂ) (y : CPt Z) (hy : y ≫ f = sp h) (c : O) :
    AppellHumbert₂.val y ⊤ ((f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of O)).inv.hom c)) = h c := by
  have hx : AppellHumbert₂.In y ⊤ := le_top
  have h0 (u : Spec (.of ℂ) ⟶ Spec (.of O)) (hu : u = sp h) (e) : u.appLE ⊤ ⊤ e = (sp h).appTop := by
    subst hu
    exact Scheme.Hom.appLE_eq_app _
  have h1 : f.appLE ⊤ ⊤ le_top ≫ y.appLE ⊤ ⊤ hx = (sp h).appTop :=
    (Scheme.Hom.appLE_comp_appLE y f ⊤ ⊤ ⊤ le_top hx).trans (h0 _ hy _)
  have h2 : (Scheme.ΓSpecIso (.of O)).inv ≫ (f.appLE ⊤ ⊤ le_top ≫ y.appLE ⊤ ⊤ hx) ≫ (Scheme.ΓSpecIso (.of ℂ)).hom = CommRingCat.ofHom h := by
    rw [h1, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rw [AppellHumbert₂.val, dite_eq_left hx]
  exact congrArg (fun φ : CommRingCat.of O ⟶ CommRingCat.of ℂ => φ.hom c) h2

variable {g N : ℕ} {R O : Type} [CommRing R] [CommRing O]

theorem two_frames (X : Framed g N R) (ψ : R →+* O) {Z : Scheme.{0}} (f : Z ⟶ Spec (.of O)) (p p' : Z ⟶ X.A) (hp : IsPullback p f X.f (sp ψ))
    (hp' : IsPullback p' f X.f (sp ψ)) (c : pb p' X.pol ≅ pb p X.pol) : ∃ U : Matrix (Fin (N + 1)) (Fin (N + 1)) O, IsUnit U ∧
      ∀ (h : O →+* ℂ) (y : CPt Z), y ≫ f = sp h → ∃ P, IsCoords ((y ≫ p) ≫ X.frame.toProj) P ∧
        IsCoords ((y ≫ p') ≫ X.frame.toProj) (U.map h *ᵥ P) := by
  have hb := (AbelianSchemePropertyBundle.sections_finite_projective_basis_pullback_universe_zero X.L X.bundle X.pol
    X.pol_isInvertible X.pol_veryAmple).2.2.1 X.frame.σ X.frame_basis O ψ Z f
  let σ : Fin (N + 1) → Γ(pb p X.pol, ⊤) := fun i => Scheme.Modules.pullbackLocalSection p (X.frame.σ i)
  let σ' : Fin (N + 1) → Γ(pb p' X.pol, ⊤) := fun i => Scheme.Modules.pullbackLocalSection p' (X.frame.σ i)
  let k : O →+* Γ(Z, ⊤) := (f.appLE ⊤ ⊤ le_top).hom.comp (Scheme.ΓSpecIso (.of O)).inv.hom
  have hσ : Function.Bijective fun a : Fin (N + 1) → O => ∑ i, k (a i) • σ i := hb p hp
  have hσ' : Function.Bijective fun a : Fin (N + 1) → O => ∑ i, k (a i) • σ' i := hb p' hp'
  obtain ⟨U, hU, hτ⟩ := exists_matrix k σ (fun i => c.hom.app ⊤ (σ' i)) hσ fun s => by
    obtain ⟨a, ha⟩ := hσ'.2 (c.inv.app ⊤ s)
    have h1 : c.hom.app ⊤ (c.inv.app ⊤ s) = s := congrArg (fun j : pb p X.pol ⟶ pb p X.pol => j.app ⊤ s) c.inv_hom_id
    refine ⟨a, Eq.trans ?_ ((congrArg (c.hom.app ⊤) ha).trans h1)⟩
    simp only [map_sum, Scheme.Modules.Hom.app_smul]
  refine ⟨U, hU, fun h y hy => ?_⟩
  obtain ⟨V, s, hs, hV⟩ := AppellHumbert₂.line.exists_frame y (X.pol_isInvertible.pullback p)
  obtain ⟨ε, hε, -⟩ := AppellHumbert₂.line.exists_ev hs hV
  refine ⟨fun i => ε ⊤ (σ i), AppellHumbert₂.Lift.isCoords AppellHumbert₂.line X.frame ((AppellHumbert₂.pull AppellHumbert₂.line).push p X.pol_isInvertible hε).1, ?_⟩
  have h2 : (U.map h *ᵥ fun i => ε ⊤ (σ i)) = fun i => ε ⊤ (c.hom.app ⊤ (σ' i)) := funext fun i => by
    rw [hτ, AppellHumbert₂.Sections.ev_sum hε]
    change ∑ j, h (U i j) * ε ⊤ (σ j) = _
    exact Finset.sum_congr rfl fun j _ => ((hε.smul ⊤ (k (U i j)) (σ j)).trans (congrArg (· * _) (val_const f h y hy (U i j)))).symm
  rw [h2]
  exact AppellHumbert₂.Lift.isCoords AppellHumbert₂.line X.frame ((AppellHumbert₂.pull AppellHumbert₂.line).push p' X.pol_isInvertible (AppellHumbert₂.line.iso c hε)).1

theorem exists_translate {X : Over (Spec (.of R))} [GrpObj X] {Y : Over (Spec (.of O))} [GrpObj Y] {ψ : R →+* O} {p : Y.left ⟶ X.left}
    (hp : IsBaseChange ψ X Y p) (b : specAlongRingHom ψ ⟶ X) : ∃ p' : Y.left ⟶ X.left, IsPullback p' Y.hom X.hom (sp ψ) ∧
      ∀ (T : Over (Spec (.of R))) (u : T.left ⟶ Y.left) (a a' : T ⟶ X), a.left = u ≫ p → a'.left = u ≫ Y.hom ≫ b.left →
        u ≫ p' = (a * a').left := by
  obtain ⟨β, hβ⟩ := hp.exists_up Y (Y.hom ≫ b.left) ((Category.assoc _ _ _).trans (congrArg (Y.hom ≫ ·) (Over.w b)))
  have h1 (u : Y ⟶ Y) : u ≫ β = β := hp.hom_ext (by rw [Over.comp_left, Category.assoc, hβ, ← Category.assoc, Over.w])
  have h2 : CategoryTheory.IsIso (𝟙 Y * β) := ⟨𝟙 Y * β⁻¹, by rw [MonObj.comp_mul, GrpObj.comp_inv, h1, Category.comp_id, mul_inv_cancel_right],
    by rw [MonObj.comp_mul, h1, Category.comp_id, inv_mul_cancel_right]⟩
  have h3 : CategoryTheory.IsIso (𝟙 Y * β).left := Functor.map_isIso (Over.forget _) (𝟙 Y * β)
  refine ⟨(𝟙 Y * β).left ≫ p, ?_, fun T u a a' ha ha' => ?_⟩
  · have := (IsPullback.of_horiz_isIso (fst := (𝟙 Y * β).left) (snd := Y.hom) (f := Y.hom) (g := 𝟙 _)
      ⟨(Over.w _).trans (Category.comp_id _).symm⟩).paste_horiz hp.isPullback
    rwa [Category.id_comp] at this
  · let y : Over.mk (u ≫ Y.hom) ⟶ Y := Over.homMk u rfl
    have h4 := hp.mul_left (Over.mk (u ≫ Y.hom)) T (𝟙 _) (by
      refine (Category.id_comp _).trans ((Over.w a).symm.trans ?_)
      rw [ha, Category.assoc, hp.isPullback.w]
      exact (Category.assoc _ _ _).symm) y (y ≫ β) a a' ((Category.id_comp _).trans ha)
      ((Category.id_comp _).trans (ha'.trans ((congrArg (u ≫ ·) hβ.symm).trans (Category.assoc _ _ _).symm)))
    have h5 : y * (y ≫ β) = y ≫ (𝟙 Y * β) := by rw [MonObj.comp_mul, Category.comp_id]
    rw [h5] at h4
    exact (Category.assoc _ _ _).symm.trans (h4.symm.trans (Category.id_comp _))

theorem card (X : Framed g N R) {k : Type} [Field k] [IsAlgClosed k] (φ : R →+* k) (n : ℕ) (hn : (n : k) ≠ 0) :
    Nat.card {y : specAlongRingHom φ ⟶ (toAbelianScheme X).X // y ^ n = 1} = n ^ (2 * g) := by
  obtain ⟨⟨F⟩, hF⟩ := (VersalFamily.abelianScheme_fibre_properties g N R X).2.2 k φ
  obtain ⟨e, -⟩ := VersalFamily.LSpecialAux.points F
  rw [← MainClauses.AbelianCuspForms.count k k (algebraMap k k) F.B g n (hF F).1 hn]
  exact (Nat.card_congr (e.toEquiv.subtypeEquiv fun y => by
    rw [← e.map_eq_one_iff, map_pow]; rfl)).symm

theorem exists_lin [IsLocalRing O] {d : ℕ} (X : Framed g N R) (hN : N + 1 = d ^ g) (hX : VersalFamily.Good d X) (hd : d ≠ 0) (ψ : R →+* O)
    (h : O →+* ℂ) (hh : Function.Injective h) (b : specAlongRingHom ψ ⟶ (toAbelianScheme X).X) (hb : pointsAlong _ ψ h _ rfl b ^ d = 1) :
    ∃ U : Matrix (Fin (N + 1)) (Fin (N + 1)) O, IsUnit U ∧ ∀ y : specAlongRingHom (h.comp ψ) ⟶ (toAbelianScheme X).X, ∃ P,
      IsCoords (y.left ≫ X.frame.toProj) P ∧ IsCoords ((y * pointsAlong _ ψ h _ rfl b).left ≫ X.frame.toProj) (U.map h *ᵥ P) := by
  obtain ⟨𝒜, p, hp⟩ := MainClauses.AbelianCuspForms.PModel.exists_baseChange ψ (toAbelianScheme X)
  obtain ⟨p', hp', hm⟩ := exists_translate hp b
  obtain ⟨⟨F⟩, -⟩ := (VersalFamily.abelianScheme_fibre_properties g N R X).2.2 ℂ (h.comp ψ)
  have hT := ((VersalFamily.type VersalFamily.abelianScheme_fibre_properties VersalFamily.kernelCard g N d R ℂ X _ hN (Nat.cast_ne_zero.2 hd)).2.1 F).1 (hX.2 ℂ _)
  obtain ⟨e, he⟩ := VersalFamily.LSpecialAux.points F
  obtain ⟨x, hx⟩ := e.surjective (pointsAlong _ ψ h _ rfl b)
  obtain ⟨β⟩ := (hT.kernel x).2 (by rw [← e.map_eq_one_iff, map_pow, hx, hb])
  have hF := F.isBase.isPullback
  rw [show Spec.map (CommRingCat.ofHom (h.comp ψ)) = sp h ≫ sp ψ from (SiegelFamily.AdditionGraphClosed.sp_comp ψ h).symm] at hF
  let q := hp.isPullback.lift F.pr (F.B.X.hom ≫ sp h) (hF.w.trans (Category.assoc _ _ _).symm)
  have q₁ : q ≫ p = F.pr := hp.isPullback.lift_fst _ _ _
  have q₂ : q ≫ 𝒜.X.hom = F.B.X.hom ≫ sp h := hp.isPullback.lift_snd _ _ _
  have hq : IsPullback q F.B.X.hom 𝒜.X.hom (sp h) := IsPullback.of_right (by rw [q₁]; exact hF) q₂ hp.isPullback
  have hx' : x.left ≫ F.pr = sp h ≫ b.left := (he x).symm.trans (congrArg (fun z : specAlongRingHom _ ⟶ (toAbelianScheme X).X => z.left) hx)
  have q₃ : q ≫ p' = RiemannForm.translation F.B.X.hom (law F.B.X) (homAsPoint x) ≫ F.pr := by
    rw [MainClauses.AbelianCuspForms.WeilPairingPoints.translation_eq]
    refine Eq.trans (hm (Over.mk (F.B.X.hom ≫ sp (h.comp ψ))) q (F.isBase.down (𝟙 _)) (F.isBase.down (MainClauses.AbelianCuspForms.WeilPairingPoints.str F.B ≫ x))
      ((Category.id_comp _).trans q₁.symm) ?_) (F.isBase.mul F.B.X _ _ (F.isBase.down _) (F.isBase.down _) rfl rfl)
    change (F.B.X.hom ≫ x.left) ≫ F.pr = _
    exact ((Category.assoc _ _ _).trans (congrArg (F.B.X.hom ≫ ·) hx')).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.left) q₂.symm).trans (Category.assoc _ _ _)))
  obtain ⟨c⟩ : Nonempty (pb p' X.pol ≅ pb p X.pol) :=
    (Polarisation.locIsoOnBase_iff_nonempty_iso_of_isLocalRing 𝒜.X.hom _ _).1
      (Polarisation.LocIsoOnBase.of_pullback_of_isPullback_of_injective h hh (law 𝒜.X) (MainClauses.AbelianCuspForms.bundle_of 𝒜.X) _ _
        (X.pol_isInvertible.pullback p') (X.pol_isInvertible.pullback p) q hq
        ((Polarisation.locIsoOnBase_iff_nonempty_iso_of_isLocalRing F.B.X.hom _ _).2
          ⟨VersalFamily.WeilPairingExistence.sq q₃ X.pol ≪≫ β ≪≫ (Scheme.Modules.pullbackCongr q₁.symm).app X.pol ≪≫
            ((Scheme.Modules.pullbackComp q p).app X.pol).symm⟩))
  obtain ⟨U, hU, H⟩ := two_frames X ψ 𝒜.X.hom p p' hp.isPullback hp' c
  refine ⟨U, hU, fun y => ?_⟩
  obtain ⟨u, hu⟩ := hp.exists_up (specAlongRingHom h) y.left ((Over.w y).trans (SiegelFamily.AdditionGraphClosed.sp_comp ψ h).symm)
  obtain ⟨P, h₁, h₂⟩ := H h u.left (Over.w u)
  have h₃ := hm _ u.left y (pointsAlong _ ψ h _ rfl b) hu.symm ((congrArg (· ≫ b.left) (Over.w u).symm).trans (Category.assoc _ _ _))
  exact ⟨P, (congrArg (fun t => IsCoords (t ≫ X.frame.toProj) P) hu).mp h₁,
    (congrArg (fun t => IsCoords (t ≫ X.frame.toProj) (U.map h *ᵥ P)) h₃).mp h₂⟩

end ThetaGroupTranslations

open TorsionReductionInjective ThetaGroupTranslations in
theorem sLin : SiegelFamilyLinearity := by
  intro ℓ _ g d U ζ ε D Φ _ L O x e z a hz hx
  have hd : d ≠ 0 := by have := Φ.two; omega
  obtain ⟨ψ, hψ⟩ := base L O x e z hz hx
  obtain ⟨π, ha, hc, ht⟩ := hom L z _ hψ
  have hcomm := (VersalFamily.abelianScheme_fibre_properties g U.N U.R U.𝒜).1
  obtain ⟨t, -, h₁⟩ := MainClauses.AbelianCuspForms.GoodReductionLemmas.torsion_surjective (fun a b => mul_comm a b)
    (pointsAlong (toAbelianScheme U.𝒜).X (O.subtype.comp ψ) e _ rfl) d _ (pow_ne_zero _ hd) (fun y _ h => injective _ _ e (h.trans (map_one _).symm))
    (card U.𝒜 _ d (Nat.cast_ne_zero.2 hd)) (card U.𝒜 _ d (Nat.cast_ne_zero.2 hd)) _ (ht d a hd).1
  obtain ⟨b, rfl⟩ := (MainClauses.AbelianCuspForms.PointSpecialisation.pointsAlong_bijective O (toAbelianScheme U.𝒜).X ψ _ rfl).2 t
  have h₂ : pointsAlong (toAbelianScheme U.𝒜).X ψ (e.comp O.subtype) _ rfl b = π (rat (Φ.fr z).Ω fun i => a i / d) :=
    Eq.trans (Over.OverMorphism.ext ((congrArg (· ≫ b.left) (SiegelFamily.AdditionGraphClosed.sp_comp O.subtype e).symm).trans (Category.assoc _ _ _))) h₁
  obtain ⟨M, hM, H⟩ := exists_lin U.𝒜 U.hN U.good hd ψ (e.comp O.subtype) (e.injective.comp Subtype.val_injective) b
    ((congrArg (· ^ d) h₂).trans (ht d a hd).1)
  refine ⟨M, hM, fun w => ?_⟩
  obtain ⟨P, h₃, h₄⟩ := H (π w)
  have h₅ : π w * pointsAlong (toAbelianScheme U.𝒜).X ψ (e.comp O.subtype) _ rfl b = π (w + rat (Φ.fr z).Ω fun i => a i / d) :=
    (congrArg (π w * ·) h₂).trans (ha _ _).symm
  obtain ⟨-, c, rfl⟩ := SiegelFamily.AdditionGraphClosed.same_of_coords VersalFamily.coords h₃ (hc w)
  obtain ⟨h₆, c', h₇⟩ := SiegelFamily.AdditionGraphClosed.same_of_coords VersalFamily.coords (hc (w + rat (Φ.fr z).Ω fun i => a i / d))
    ((congrArg (fun t : specAlongRingHom _ ⟶ (toAbelianScheme U.𝒜).X => IsCoords (t.left ≫ U.𝒜.frame.toProj) _) h₅).mp h₄)
  exact ⟨h₆, c' * c, h₇.trans ((congrArg (c' • ·) (Matrix.mulVec_smul _ c _)).trans (smul_smul c' c _))⟩

end AbelianMotives.ClassicalResults₂.CanonicalThetaHeight
