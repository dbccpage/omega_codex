import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.Points
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.MultiplicationPullbackTranslationInvariant
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.DescentAlongInjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.IffIsoOverLocalRing
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheaf.EndomorphismIsScalar
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GlobalFunctions.JacobianGlobalFunctionsOfPullback

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange law homAsPoint specAlongRingHom)

namespace WeilPairingExistence

abbrev base (O : Type) [CommRing O] : Over (Spec (.of O)) := Over.mk (𝟙 _)

section
variable {O : Type} [CommRing O] (X : Over (Spec (.of O)))

def str : X ⟶ base O := Over.homMk X.hom (Category.comp_id _)

variable [GrpObj X]

theorem translate_eq (a : base O ⟶ X) : (law X).translate (homAsPoint a) = (𝟙 X * (str X ≫ a)).left :=
  (congrArg Subtype.val (MainClauses.AbelianCuspForms.toPt_mul (𝟙 X) (str X ≫ a))).symm

theorem schemeNsmul_eq (n : ℕ) : (law X).schemeNsmul n = (𝟙 X ^ n).left :=
  (congrArg Subtype.val (MainClauses.AbelianCuspForms.toPt_pow (𝟙 X) n)).symm

theorem translate_comp [IsCommMonObj X] (n : ℕ) (a : base O ⟶ X) (ha : a ^ n = 1) :
    (law X).translate (homAsPoint a) ≫ (law X).schemeNsmul n = (law X).schemeNsmul n := by
  rw [translate_eq, schemeNsmul_eq, ← Over.comp_left, MonObj.comp_pow, Category.comp_id, mul_pow, ← MonObj.comp_pow, ha, MonObj.comp_one,
    _root_.mul_one]
end

theorem pow_left {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} {X : Over (Spec (.of R))} [GrpObj X] {Y : Over (Spec (.of S))} [GrpObj Y]
    {pr : Y.left ⟶ X.left} (h : IsBaseChange f X Y pr) (T : Over (Spec (.of S))) (T' : Over (Spec (.of R))) (u : T.left ⟶ T'.left)
    (hu : u ≫ T'.hom = T.hom ≫ Spec.map (CommRingCat.ofHom f)) (x : T ⟶ Y) (x' : T' ⟶ X) (hx : u ≫ x'.left = x.left ≫ pr) (n : ℕ) :
    u ≫ (x' ^ n).left = (x ^ n).left ≫ pr := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact h.one_left T T' u hu
  | succ n ih => rw [pow_succ, pow_succ]; exact h.mul_left T T' u hu _ _ _ _ ih hx

def sq {X Y Y' Z : Scheme.{0}} {u : X ⟶ Y} {v : Y ⟶ Z} {u' : X ⟶ Y'} {v' : Y' ⟶ Z} (h : u ≫ v = u' ≫ v') (M : Z.Modules) :
    (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback v).obj M) ≅ (Scheme.Modules.pullback u').obj ((Scheme.Modules.pullback v').obj M) :=
  (Scheme.Modules.pullbackComp u v).app M ≪≫ (Scheme.Modules.pullbackCongr h).app M ≪≫ ((Scheme.Modules.pullbackComp u' v').app M).symm

theorem nonempty_iso {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] (𝒳 : AbelianScheme O) (𝓛 : 𝒳.X.left.Modules)
    (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (n : ℕ) (b : base O ⟶ 𝒳.X) (hb : b ^ n = 1) :
    Nonempty ((Scheme.Modules.pullback ((law 𝒳.X).schemeNsmul n)).obj ((Scheme.Modules.pullback ((law 𝒳.X).translate (homAsPoint b))).obj 𝓛) ≅
      (Scheme.Modules.pullback ((law 𝒳.X).schemeNsmul n)).obj 𝓛) := by
  obtain ⟨K, _, _, φ, hφ⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (φ : O →+* K), Function.Injective φ :=
    ⟨AlgebraicClosure (FractionRing O), inferInstance, inferInstance, (algebraMap (FractionRing O) _).comp (algebraMap O _),
      (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O))).injective.comp (IsFractionRing.injective O (FractionRing O))⟩
  obtain ⟨B, pr, h, -⟩ := MainClauses.AbelianCuspForms.base_change.1 O K φ 𝒳.X
  have hu : sp φ ≫ 𝟙 _ = sp (algebraMap K K) ≫ sp φ :=
    ((Category.comp_id _).trans (Category.id_comp _).symm).trans (congrArg (· ≫ sp φ) RiemannForm.specMap_algebraMap_self.symm)
  obtain ⟨y, hy⟩ : ∃ y : B.Pt, y.left ≫ pr = sp φ ≫ b.left :=
    h.exists_up (MainClauses.AbelianCuspForms.specAlong (algebraMap K K)) (sp φ ≫ b.left) ((Category.assoc _ _ _).trans ((congrArg (sp φ ≫ ·) (Over.w b)).trans hu))
  have hyn : y ^ n = 1 := by
    have e := pow_left h (MainClauses.AbelianCuspForms.specAlong (algebraMap K K)) (base O) (sp φ) hu y b hy.symm n
    rw [hb] at e
    exact h.hom_ext (e.symm.trans (h.one_left (MainClauses.AbelianCuspForms.specAlong (algebraMap K K)) (base O) (sp φ) hu))
  have h1 : pr ≫ (𝟙 𝒳.X : 𝒳.X ⟶ 𝒳.X).left = (𝟙 B.X : B.X ⟶ B.X).left ≫ pr := (Category.comp_id _).trans (Category.id_comp _).symm
  have hN : pr ≫ (law 𝒳.X).schemeNsmul n = (law B.X).schemeNsmul n ≫ pr := by
    rw [schemeNsmul_eq, schemeNsmul_eq]
    exact pow_left h B.X 𝒳.X pr h.isPullback.w _ _ h1 n
  have hT : pr ≫ (law 𝒳.X).translate (homAsPoint b) = RiemannForm.translation B.X.hom (law B.X) (homAsPoint y) ≫ pr := by
    rw [translate_eq, MainClauses.AbelianCuspForms.WeilPairingPoints.translation_eq]
    refine h.mul_left B.X 𝒳.X pr h.isPullback.w _ _ _ _ h1 ?_
    change pr ≫ 𝒳.X.hom ≫ b.left = (B.X.hom ≫ y.left) ≫ pr
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ b.left) h.isPullback.w)).trans
      (((Category.assoc _ _ _).trans (congrArg (B.X.hom ≫ ·) hy.symm)).trans (Category.assoc _ _ _).symm)
  obtain ⟨hB, hc, -⟩ := MainClauses.AbelianCuspForms.to_bundle.1 K B
  obtain ⟨β⟩ := RiemannForm.nonempty_pullback_schemeNsmul_pullback_translation_iso K B.X.hom (law B.X) hc hB _ (h𝓛.pullback pr) n
    (MainClauses.AbelianCuspForms.WeilPairingPoints.pt hc y) ((MainClauses.AbelianCuspForms.WeilPairingPoints.nsmul_pt hc y n).2 hyn)
  refine (Polarisation.locIsoOnBase_iff_nonempty_iso_of_isLocalRing 𝒳.X.hom _ _).1
    (Polarisation.LocIsoOnBase.of_pullback_of_isPullback_of_injective φ hφ (law 𝒳.X) (MainClauses.AbelianCuspForms.bundle_of 𝒳.X) _ _
      ((h𝓛.pullback _).pullback _) (h𝓛.pullback _) pr h.isPullback
      ((Polarisation.locIsoOnBase_iff_nonempty_iso_of_isLocalRing B.X.hom _ _).2 ⟨?_⟩))
  exact sq hN _ ≪≫ (Scheme.Modules.pullback _).mapIso (sq hT 𝓛) ≪≫ β ≪≫ (sq hN 𝓛).symm

theorem exists_scalar {O : Type} [CommRing O] (𝒳 : AbelianScheme O) (M : 𝒳.X.left.Modules) (hM : Scheme.Modules.IsInvertible M) (σ : M ⟶ M) :
    ∃ c : O, ∀ (V : 𝒳.X.left.Opens) (s : Γ(M, V)), σ.app V s =
      (𝒳.X.left.presheaf.map (homOfLE (le_top (a := V))).op (𝒳.X.hom.appTop ((Scheme.ΓSpecIso (.of O)).inv c))) • s := by
  obtain ⟨u, hu⟩ := hM.exists_forall_app_eq_smul σ
  have hp : IsPullback (𝟙 𝒳.X.left) 𝒳.X.hom 𝒳.X.hom (Spec.map (CommRingCat.ofHom (RingHom.id O))) := by
    have e : Spec.map (CommRingCat.ofHom (RingHom.id O)) = 𝟙 _ := Spec.map_id _
    rw [e]
    exact IsPullback.id_horiz _
  obtain ⟨c, rfl⟩ := ((MainClauses.AbelianCuspForms.bundle_of 𝒳.X).bijective_specIso_inv_comp_appTop_of_isPullback (RingHom.id O) 𝒳.X.hom _ hp).2 u
  exact ⟨c, hu⟩

end WeilPairingExistence

open WeilPairingExistence in
theorem pairExists : LPairExists := by
  intro O _ _ _ 𝒳 𝓛 n x y hc h𝓛 hx hy
  obtain ⟨a, rfl⟩ := MainClauses.AbelianCuspForms.toPt_surjective (T := base O) x
  obtain ⟨b, rfl⟩ := MainClauses.AbelianCuspForms.toPt_surjective (T := base O) y
  have ha : a ^ n = 1 := MainClauses.AbelianCuspForms.toPt_injective ((MainClauses.AbelianCuspForms.toPt_pow a n).trans hx)
  have hb : b ^ n = 1 := MainClauses.AbelianCuspForms.toPt_injective ((MainClauses.AbelianCuspForms.toPt_pow b n).trans hy)
  have h := translate_comp 𝒳.X n a ha
  obtain ⟨β⟩ := nonempty_iso 𝒳 𝓛 h𝓛 n b hb
  obtain ⟨c, e⟩ := exists_scalar 𝒳 _ (h𝓛.pullback ((law 𝒳.X).schemeNsmul n))
    (β.symm ≪≫ (RiemannForm.transportIso h ((Scheme.Modules.pullback ((law 𝒳.X).translate (homAsPoint b))).obj 𝓛)).symm ≪≫
      (Scheme.Modules.pullback ((law 𝒳.X).translate (homAsPoint a))).mapIso β ≪≫ RiemannForm.transportIso h 𝓛).hom
  exact ⟨c, h, β, e⟩

end AbelianMotives.ClassicalResults₂.VersalFamily
