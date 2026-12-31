import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.WeilPairingPullback

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj NeronModelInfra GoodReductionJacobian
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange law homAsPoint toPt_mul toPt_pow)

namespace WeilPairingBaseChange

theorem appTop_const {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) {A A' : Scheme.{0}} {f : A ⟶ Spec (.of S)} {f' : A' ⟶ Spec (.of R)}
    {x : A ⟶ A'} (hx : x ≫ f' = f ≫ sp h) (c : R) :
    x.appTop (f'.appTop ((Scheme.ΓSpecIso (.of R)).inv c)) = f.appTop ((Scheme.ΓSpecIso (.of S)).inv (h c)) := by
  have e1 : f'.appTop ≫ x.appTop = (sp h).appTop ≫ f.appTop := by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hx]
  have e2 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom h)
  have e3 : (Scheme.ΓSpecIso (.of R)).inv ≫ f'.appTop ≫ x.appTop =
      CommRingCat.ofHom h ≫ (Scheme.ΓSpecIso (.of S)).inv ≫ f.appTop := by
    rw [e1, ← Category.assoc, ← Category.assoc, e2]
  exact congrArg (fun g : CommRingCat.of R ⟶ Γ(A, ⊤) => g c) e3

section
variable {R : Type} [CommRing R] (X : Over (Spec (.of R))) [GrpObj X]

theorem schemeNsmul_eq (n : ℕ) : (law X).schemeNsmul n = (𝟙 X ^ n).left := (congrArg Subtype.val (toPt_pow (𝟙 X) n)).symm

def const (x : SchemeHomOver (𝟙 (Spec (.of R))) X.hom) : X ⟶ X :=
  Over.homMk (X.hom ≫ x.1) ((Category.assoc _ _ _).trans ((congrArg (X.hom ≫ ·) x.2).trans (Category.comp_id _)))

theorem translate_eq (x : SchemeHomOver (𝟙 (Spec (.of R))) X.hom) : (law X).translate x = (𝟙 X * const X x).left :=
  (congrArg Subtype.val (toPt_mul (𝟙 X) (const X x))).symm
end

section
variable {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S} {X : Over (Spec (.of R))} [GrpObj X] {Y : Over (Spec (.of S))} [GrpObj Y]
  {pr : Y.left ⟶ X.left} (h : IsBaseChange φ X Y pr)
include h

theorem one (T : Over (Spec (.of S))) : (1 : Over.mk (T.hom ≫ sp φ) ⟶ X).left = (1 : T ⟶ Y).left ≫ pr := by
  have w : (1 : T ⟶ Y).left ≫ Y.hom = T.hom := Over.w _
  let a : Over.mk (T.hom ≫ sp φ) ⟶ X := Over.homMk ((1 : T ⟶ Y).left ≫ pr)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.isPullback.w).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ sp φ) w))))
  have ha : a * a = a := Over.OverMorphism.ext (by
    have := h.mul T 1 1 a a rfl rfl
    rw [_root_.mul_one] at this
    exact this)
  rw [← mul_eq_left.1 ha]
  rfl

theorem pow (T : Over (Spec (.of S))) (a : T ⟶ Y) (a' : Over.mk (T.hom ≫ sp φ) ⟶ X) (ha : a'.left = a.left ≫ pr) (n : ℕ) :
    (a' ^ n).left = (a ^ n).left ≫ pr := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one h T
  | succ n ih => rw [pow_succ, pow_succ]; exact h.mul T _ _ _ _ ih ha

theorem comp_schemeNsmul (n : ℕ) : pr ≫ (law X).schemeNsmul n = (law Y).schemeNsmul n ≫ pr := by
  let g : Over.mk (Y.hom ≫ sp φ) ⟶ X := Over.homMk pr h.isPullback.w
  have e : g ≫ (𝟙 X ^ n) = g ^ n := by rw [MonObj.comp_pow, Category.comp_id]
  rw [schemeNsmul_eq, schemeNsmul_eq]
  exact (congrArg (fun z : Over.mk (Y.hom ≫ sp φ) ⟶ X => z.left) e).trans (pow h Y (𝟙 Y) g (Category.id_comp pr).symm n)

theorem comp_translate (x : SchemeHomOver (𝟙 (Spec (.of R))) X.hom) (y : SchemeHomOver (𝟙 (Spec (.of S))) Y.hom) (hy : y.1 ≫ pr = sp φ ≫ x.1) :
    pr ≫ (law X).translate x = (law Y).translate y ≫ pr := by
  let g : Over.mk (Y.hom ≫ sp φ) ⟶ X := Over.homMk pr h.isPullback.w
  have e : g ≫ (𝟙 X * const X x) = g * (g ≫ const X x) := by rw [MonObj.comp_mul, Category.comp_id]
  have e' : pr ≫ X.hom ≫ x.1 = (Y.hom ≫ y.1) ≫ pr :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.1) h.isPullback.w)).trans
      ((Category.assoc _ _ _).trans ((congrArg (Y.hom ≫ ·) hy.symm).trans (Category.assoc _ _ _).symm))
  rw [translate_eq, translate_eq]
  exact (congrArg (fun z : Over.mk (Y.hom ≫ sp φ) ⟶ X => z.left) e).trans
    (h.mul Y (𝟙 Y) (const Y y) g (g ≫ const X x) (Category.id_comp pr).symm e')

theorem translate_comp (n : ℕ) (x : SchemeHomOver (𝟙 (Spec (.of R))) X.hom) (y : SchemeHomOver (𝟙 (Spec (.of S))) Y.hom) (hy : y.1 ≫ pr = sp φ ≫ x.1)
    (hx : (law X).translate x ≫ (law X).schemeNsmul n = (law X).schemeNsmul n) :
    (law Y).translate y ≫ (law Y).schemeNsmul n = (law Y).schemeNsmul n := by
  refine h.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, ← comp_schemeNsmul h n, ← Category.assoc, ← comp_translate h x y hy, Category.assoc, hx]
  · have w : (law Y).schemeNsmul n ≫ Y.hom = Y.hom := by rw [schemeNsmul_eq]; exact Over.w _
    exact (Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) w).trans ((law Y).translate_over y)).trans w.symm)
end

end WeilPairingBaseChange
open WeilPairingBaseChange

theorem pairBase : LPairBase := by
  intro O k _ _ 𝒳 𝓛 n x y c h F x' y' _ hp hx hy
  obtain ⟨hT', β', hβ'⟩ := hp
  have hT : RiemannForm.translation F.B.X.hom (law F.B.X) (homAsPoint x') ≫ (law F.B.X).schemeNsmul n = (law F.B.X).schemeNsmul n :=
    translate_comp F.isBase n x (RiemannForm.toUnitPt _ (homAsPoint x')) hx hT'
  have E : F.pr ≫ (law 𝒳.X).translate x = RiemannForm.translation F.B.X.hom (law F.B.X) (homAsPoint x') ≫ F.pr :=
    comp_translate F.isBase x (RiemannForm.toUnitPt _ (homAsPoint x')) hx
  have G : F.pr ≫ (law 𝒳.X).translate y = RiemannForm.translation F.B.X.hom (law F.B.X) (homAsPoint y') ≫ F.pr :=
    comp_translate F.isBase y (RiemannForm.toUnitPt _ (homAsPoint y')) hy
  obtain ⟨β, e, he⟩ := Rosati.commutator_pullback hT hT' E (comp_schemeNsmul F.isBase n) G 𝓛 β'
  refine ⟨hT, β, (congrArg (RiemannForm.IsConstScalar F.B.X.hom · (h c)) he).mpr (MainClauses.AbelianCuspForms.WeilPairingPoints.const_conj F.B.X.hom e fun U s => ?_)⟩
  rw [← appTop_const h F.isBase.isPullback.w c]
  exact Scheme.Modules.pullback_map_app_eq_smul_of_forall_app_eq_smul F.pr _ _ _ hβ' U s

end AbelianMotives.ClassicalResults₂.VersalFamily
