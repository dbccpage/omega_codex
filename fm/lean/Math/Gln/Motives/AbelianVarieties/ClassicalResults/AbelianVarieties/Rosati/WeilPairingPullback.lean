import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.WeilPairingDefs
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.Pullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.ScalarEndomorphism

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Rosati
open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms MainClauses.AbelianCuspForms.WeilPairingPoints

theorem commutator_conj {C C' : Type*} [Category C] [Category C'] {N T : C ⥤ C} {N' T' : C' ⥤ C'} {X : C' ⥤ C}
    (τ : N ⋙ T ≅ N) (τ' : N' ⋙ T' ≅ N') (σ : N' ⋙ X ≅ X ⋙ N) (t : T' ⋙ X ≅ X ⋙ T)
    (key : ∀ M, t.hom.app (N'.obj M) ≫ T.map (σ.hom.app M) ≫ τ.hom.app (X.obj M) = X.map (τ'.hom.app M) ≫ σ.hom.app M)
    {L M₁ : C'} {M₂ : C} (u : M₂ ≅ X.obj M₁) (β' : N'.obj M₁ ≅ N'.obj L) :
    ∃ (β : N.obj M₂ ≅ N.obj (X.obj L)) (e : X.obj (N'.obj L) ≅ N.obj (X.obj L)),
      β.inv ≫ τ.inv.app M₂ ≫ T.map β.hom ≫ τ.hom.app (X.obj L) =
      e.inv ≫ X.map (β'.inv ≫ τ'.inv.app M₁ ≫ T'.map β'.hom ≫ τ'.hom.app L) ≫ e.hom := by
  refine ⟨N.mapIso u ≪≫ (σ.app M₁).symm ≪≫ X.mapIso β' ≪≫ σ.app L, σ.app L, ?_⟩
  have h1 : τ.inv.app M₂ ≫ T.map (N.map u.hom) = N.map u.hom ≫ τ.inv.app (X.obj M₁) := (τ.inv.naturality u.hom).symm
  have h2 : T.map (σ.hom.app L) ≫ τ.hom.app (X.obj L) = t.inv.app (N'.obj L) ≫ X.map (τ'.hom.app L) ≫ σ.hom.app L := by
    rw [← key L, Iso.inv_hom_id_app_assoc]
  have h3 : T.map (X.map β'.hom) ≫ t.inv.app (N'.obj L) = t.inv.app (N'.obj M₁) ≫ X.map (T'.map β'.hom) :=
    t.inv.naturality β'.hom
  have h4 : σ.hom.app M₁ ≫ τ.inv.app (X.obj M₁) ≫ T.map (σ.inv.app M₁) ≫ t.inv.app (N'.obj M₁) =
      X.map (τ'.inv.app M₁) := by
    have a : IsIso (X.map (τ'.hom.app M₁)) := inferInstance
    rw [← cancel_epi (X.map (τ'.hom.app M₁)), ← reassoc_of% key M₁, ← X.map_comp, Iso.hom_inv_id_app, X.map_id,
      Iso.hom_inv_id_app_assoc, ← T.map_comp_assoc, Iso.hom_inv_id_app]
    erw [T.map_id, Category.id_comp, Iso.hom_inv_id_app]
    rfl
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
    Iso.app_hom, Iso.app_inv, Functor.map_comp, Category.assoc]
  erw [h2, reassoc_of% h1, reassoc_of% h3, ← N.map_comp_assoc, u.inv_hom_id, N.map_id, Category.id_comp, reassoc_of% h4]

open Scheme.Modules in
theorem commutator_pullback {A A' : Scheme.{0}} {T N U : A ⟶ A} {T' N' U' : A' ⟶ A'} {x : A ⟶ A'} (hT : T ≫ N = N)
    (hT' : T' ≫ N' = N') (E : x ≫ T' = T ≫ x) (F : x ≫ N' = N ≫ x) (G : x ≫ U' = U ≫ x)
    (L : A'.Modules) (β' : (pullback N').obj ((pullback U').obj L) ≅ (pullback N').obj L) :
    ∃ (β : (pullback N).obj ((pullback U).obj ((pullback x).obj L)) ≅ (pullback N).obj ((pullback x).obj L))
      (e : (pullback x).obj ((pullback N').obj L) ≅ (pullback N).obj ((pullback x).obj L)),
      (β.symm ≪≫ ((pullbackComp T N).app ((pullback U).obj ((pullback x).obj L)) ≪≫
          (pullbackCongr hT).app ((pullback U).obj ((pullback x).obj L))).symm ≪≫ (pullback T).mapIso β ≪≫
        ((pullbackComp T N).app ((pullback x).obj L) ≪≫ (pullbackCongr hT).app ((pullback x).obj L))).hom =
      e.inv ≫ (pullback x).map (β'.symm ≪≫ ((pullbackComp T' N').app ((pullback U').obj L) ≪≫
          (pullbackCongr hT').app ((pullback U').obj L)).symm ≪≫ (pullback T').mapIso β' ≪≫
        ((pullbackComp T' N').app L ≪≫ (pullbackCongr hT').app L)).hom ≫ e.hom := by
  obtain ⟨β, e, he⟩ := commutator_conj (N := pullback N) (N' := pullback N') (X := pullback x) (T := pullback T)
    (T' := pullback T') _ _ _ _
    (fun M => pullbackComp_pullbackCongr_pasteSquares_app T' N' N' hT' x x x T N N hT E F F M)
    (M₂ := (pullback U).obj ((pullback x).obj L))
    ((pullbackComp x U' ≪≫ pullbackCongr G ≪≫ (pullbackComp U x).symm).app L).symm β'
  refine ⟨β, e, ?_⟩
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
    NatTrans.comp_app] at he ⊢
  exact he

variable {k : Type} [Field k]

theorem const_pullback_map (τ : k →+* k) {A A' : Scheme.{0}} {f : A ⟶ Spec (.of k)} {f' : A' ⟶ Spec (.of k)}
    {x : A ⟶ A'} (hx : x ≫ f' = f ≫ spec τ) {M : A'.Modules} {σ : M ⟶ M} {c : k}
    (h : RiemannForm.IsConstScalar f' σ c) :
    RiemannForm.IsConstScalar f ((Scheme.Modules.pullback x).map σ) (τ c) := by
  intro U s
  have h1 : x.appTop (f'.appTop ((Scheme.ΓSpecIso (.of k)).inv c)) =
      f.appTop ((Scheme.ΓSpecIso (.of k)).inv (τ c)) := by
    have e1 : f'.appTop ≫ x.appTop = (spec τ).appTop ≫ f.appTop := by
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hx]
    have e2 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom τ)
    have e3 : (Scheme.ΓSpecIso (.of k)).inv ≫ f'.appTop ≫ x.appTop =
        CommRingCat.ofHom τ ≫ (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop := by
      rw [e1, ← Category.assoc, ← Category.assoc, e2]
    exact congrArg (fun g : CommRingCat.of k ⟶ Γ(A, ⊤) => g c) e3
  rw [Scheme.Modules.pullback_map_app_eq_smul_of_forall_app_eq_smul x M _ σ h U s, h1]

namespace IsSemilinear
variable {τ : k ≃+* k} {A A' : AbelianVariety k} {x : A.X.left ⟶ A'.X.left} (h : IsSemilinear τ A A' x)
include h

theorem one {T : Scheme.{0}} (t s : T ⟶ Spec (.of k)) (hs : s = t ≫ spec (τ : k →+* k)) :
    (1 : Over.mk s ⟶ A'.X).left = (1 : Over.mk t ⟶ A.X).left ≫ x := by
  have w : (1 : Over.mk t ⟶ A.X).left ≫ A.X.hom = t := Over.w _
  let a : Over.mk s ⟶ A'.X := Over.homMk ((1 : Over.mk t ⟶ A.X).left ≫ x) (by
    change ((1 : Over.mk t ⟶ A.X).left ≫ x) ≫ A'.X.hom = s
    rw [Category.assoc, h.comm, ← Category.assoc, w, hs])
  have ha : a * a = a := Over.OverMorphism.ext (by
    have := h.mul T t s 1 1 a a rfl rfl
    rw [_root_.mul_one] at this
    exact this)
  rw [← mul_eq_left.1 ha]
  rfl

theorem pow {T : Scheme.{0}} (t s : T ⟶ Spec (.of k)) (hs : s = t ≫ spec (τ : k →+* k)) (a : Over.mk t ⟶ A.X)
    (a' : Over.mk s ⟶ A'.X) (ha : a'.left = a.left ≫ x) (n : ℕ) : (a' ^ n).left = (a ^ n).left ≫ x := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact h.one t s hs
  | succ n ih => rw [pow_succ, pow_succ]; exact h.mul T t s _ _ _ _ ih ha

theorem comp_schemeNsmul (n : ℕ) : x ≫ (law A'.X).schemeNsmul n = (law A.X).schemeNsmul n ≫ x := by
  let g : Over.mk (x ≫ A'.X.hom) ⟶ A'.X := Over.homMk x rfl
  have e : g ≫ (𝟙 A'.X ^ n) = g ^ n := by rw [MonObj.comp_pow, Category.comp_id]
  rw [schemeNsmul_eq, schemeNsmul_eq]
  exact (congrArg (fun z : Over.mk (x ≫ A'.X.hom) ⟶ A'.X => z.left) e).trans
    (h.pow A.X.hom _ h.comm (𝟙 A.X) g (Category.id_comp x).symm n)

theorem comp_translation {y : A.Pt} {y' : A'.Pt} (hy : y.left ≫ x = spec (τ : k →+* k) ≫ y'.left) :
    x ≫ RiemannForm.translation A'.X.hom (law A'.X) (homAsPoint y') =
      RiemannForm.translation A.X.hom (law A.X) (homAsPoint y) ≫ x := by
  let g : Over.mk (x ≫ A'.X.hom) ⟶ A'.X := Over.homMk x rfl
  have e : g ≫ (𝟙 A'.X * (str A' ≫ y')) = g * (g ≫ str A' ≫ y') := by rw [MonObj.comp_mul, Category.comp_id]
  have e' : x ≫ A'.X.hom ≫ y'.left = (A.X.hom ≫ y.left) ≫ x :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ y'.left) h.comm)).trans
      ((Category.assoc _ _ _).trans ((congrArg (A.X.hom ≫ ·) hy.symm).trans (Category.assoc _ _ _).symm))
  rw [translation_eq, translation_eq]
  exact (congrArg (fun z : Over.mk (x ≫ A'.X.hom) ⟶ A'.X => z.left) e).trans
    (h.mul _ A.X.hom _ (𝟙 A.X) (str A ≫ y) g (g ≫ str A' ≫ y') (Category.id_comp x).symm e')

end IsSemilinear

theorem pull : StPull := by
  intro k _ _ τ A A' x 𝓛 n y z y' z' c hx hn hy hz h
  obtain ⟨-, hc, -, -⟩ := to_bundle.1 k A
  have hT : RiemannForm.translation A.X.hom (law A.X) (homAsPoint y) ≫ (law A.X).schemeNsmul n = (law A.X).schemeNsmul n :=
    RiemannForm.translation_comp_schemeNsmul_of_nsmul_eq_zero k A.X.hom (law A.X) hc (pt hc y) n
      ((nsmul_pt hc y n).2 hn)
  obtain ⟨hT', β', hβ'⟩ := h
  obtain ⟨β, e, he⟩ := commutator_pullback hT hT' (hx.comp_translation hy) (hx.comp_schemeNsmul n)
    (hx.comp_translation hz) 𝓛 β'
  exact ⟨hT, β, (congrArg (RiemannForm.IsConstScalar A.X.hom · (τ c)) he).mpr
    (const_conj A.X.hom e (const_pullback_map (τ : k →+* k) hx.comm hβ'))⟩

end AbelianMotives.ClassicalResults₂.Rosati
