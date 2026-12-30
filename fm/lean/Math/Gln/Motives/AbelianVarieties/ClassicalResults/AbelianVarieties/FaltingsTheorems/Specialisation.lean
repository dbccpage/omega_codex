import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.WeilFiniteField
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.NeronModel
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.TorsionPointsShort
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NoetherianApproximation.DescendMorphism
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.RingTheory.Jacobson.Ring

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.FaltingsTheorems
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj MonoidalCategory CartesianMonoidalCategory
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange law homAsPoint)
open VersalFamily (Fibre sp AV)
open VersalFamily.WeilFiniteFieldFibre (cancel)

namespace Spread

theorem sp_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (h : S →+* T) : sp (h.comp f) = sp h ≫ sp f :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom h)

theorem specMap_id₁₁ (R : Type) [CommRing R] : sp (RingHom.id R) = 𝟙 (Spec (.of R)) := Spec.map_id _

theorem ext_of_dominant {S : Scheme.{0}} {X Y : Over S} [IsSeparated Y.hom] (f g : X ⟶ Y) {W : Scheme.{0}} (u : W ⟶ X.left)
    [IsSchemeTheoreticallyDominant u] (e : u ≫ f.left = u ≫ g.left) : f = g := by
  let u' : Over.mk (u ≫ X.hom) ⟶ X := Over.homMk u rfl
  have e' : u' ≫ f = u' ≫ g := Over.OverMorphism.ext e
  have h₁ : (equalizer.lift u' e').left ≫ (equalizer.ι f g).left = u := congrArg (·.left) (equalizer.lift_ι u' e')
  have h₂ : (equalizer.ι f g).left.ker = ⊥ := by
    have := Scheme.Hom.le_ker_comp (equalizer.lift u' e').left (equalizer.ι f g).left
    exact le_bot_iff.1 (this.trans ((congrArg Scheme.Hom.ker h₁).trans u.ker_eq_bot).le)
  have := IsClosedImmersion.isIso_iff_ker_eq_bot.2 h₂
  exact Over.OverMorphism.ext ((cancel_epi (equalizer.ι f g).left).1 (congrArg (·.left) (equalizer.condition f g)))

theorem dominant {O C : Type} [CommRing O] [IsDomain O] [CommRing C] (j : O →+* C) (hj : Function.Injective j) :
    IsSchemeTheoreticallyDominant (sp j) := by
  have : IsDominant (sp j) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical j).2
    (((RingHom.injective_iff_ker_eq_bot j).1 hj).le.trans bot_le)⟩
  exact .of_isDominant _

section
variable {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} {X X' : Over (Spec (.of R))} [GrpObj X] [GrpObj X']
  {Y Y' : Over (Spec (.of S))} [GrpObj Y] [GrpObj Y'] {pr : Y.left ⟶ X.left} {pr' : Y'.left ⟶ X'.left}

theorem isMonHom_down [IsDomain R] [Flat X.hom] [IsSeparated X'.hom] (hf : Function.Injective f) (h : IsBaseChange f X Y pr)
    (h' : IsBaseChange f X' Y' pr') (Ψ : X ⟶ X') (Φ : Y ⟶ Y') (e : Φ.left ≫ pr' = pr ≫ Ψ.left) [IsMonHom Φ] : IsMonHom Ψ := by
  have key : ∀ (T : Over (Spec (.of R))) [Flat T.hom] (x y : T ⟶ X), (x * y) ≫ Ψ = (x ≫ Ψ) * (y ≫ Ψ) := fun T _ x y => by
    have := dominant f hf
    obtain ⟨W, u, hu, _⟩ : ∃ (W : Over (Spec (.of S))) (u : W.left ⟶ T.left), u ≫ T.hom = W.hom ≫ sp f ∧ IsSchemeTheoreticallyDominant u :=
      ⟨Over.mk (pullback.snd T.hom (sp f)), pullback.fst T.hom (sp f), pullback.condition,
        IsSchemeTheoreticallyDominant.pullbackFst T.hom (sp f)⟩
    refine ext_of_dominant _ _ u ?_
    obtain ⟨a, ha⟩ := h.exists_up W (u ≫ x.left) (by rw [Category.assoc, Over.w, hu])
    obtain ⟨b, hb⟩ := h.exists_up W (u ≫ y.left) (by rw [Category.assoc, Over.w, hu])
    have k : ∀ (z : T ⟶ X) (c : W ⟶ Y), u ≫ z.left = c.left ≫ pr → u ≫ (z ≫ Ψ).left = (c ≫ Φ).left ≫ pr' := fun z c hc => by
      rw [Over.comp_left, Over.comp_left, Category.assoc, e, ← Category.assoc, hc, Category.assoc]
    rw [k _ _ (h.mul_left W T u hu a b x y ha.symm hb.symm), MonObj.mul_comp]
    exact (h'.mul_left W T u hu _ _ _ _ (k x a ha.symm) (k y b hb.symm)).symm
  refine MainClauses.AbelianCuspForms.isMonHom_of_mul Ψ fun T x y => ?_
  have : Flat (X ⊗ X).hom := inferInstanceAs (Flat (pullback.fst X.hom X.hom ≫ X.hom))
  have := congrArg (lift x y ≫ ·) (key (X ⊗ X) (fst X X) (snd X X))
  simpa only [← Category.assoc, MonObj.comp_mul, lift_fst, lift_snd] using this

theorem exists_torsion (h : IsBaseChange f X Y pr) (T : Over (Spec (.of S))) (T' : Over (Spec (.of R))) (u : T.left ⟶ T'.left)
    (hu : u ≫ T'.hom = T.hom ≫ sp f) (x' : T' ⟶ X) (n : ℕ) (hx : x' ^ n = 1) : ∃ x : T ⟶ Y, x.left ≫ pr = u ≫ x'.left ∧ x ^ n = 1 := by
  obtain ⟨e, he⟩ := h.points T _ rfl
  let w : Over.mk (T.hom ≫ sp f) ⟶ T' := Over.homMk u hu
  refine ⟨e.symm (w ≫ x'), (he _).symm.trans (congrArg (·.left) (e.apply_symm_apply _)), ?_⟩
  rw [← map_pow, ← MonObj.comp_pow, hx, MonObj.comp_one, map_one]

theorem down_pow (h : IsBaseChange f X Y pr) {T : Over (Spec (.of S))} (x : T ⟶ Y) (n : ℕ) (hx : x ^ n = 1) : h.down x ^ n = 1 := by
  obtain ⟨e, he⟩ := h.points T _ rfl
  have : h.down x = e x := Over.OverMorphism.ext (he x).symm
  rw [this, ← map_pow, hx, map_one]

theorem isBaseChange_id (X : Over (Spec (.of R))) [GrpObj X] : IsBaseChange (RingHom.id R) X X (𝟙 _) := by
  refine ⟨?_, fun T x y x' y' hx hy => ?_⟩
  · change IsPullback _ _ _ (sp (RingHom.id R))
    rw [specMap_id₁₁]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  · let w : Over.mk (T.hom ≫ sp (RingHom.id R)) ⟶ T := Over.homMk (𝟙 T.left) (by
      change 𝟙 T.left ≫ T.hom = T.hom ≫ _
      rw [specMap_id₁₁, Category.id_comp, Category.comp_id])
    have k : ∀ z : T ⟶ X, (w ≫ z).left = z.left ≫ 𝟙 _ := fun z => (Category.id_comp _).trans (Category.comp_id _).symm
    obtain rfl : x' = w ≫ x := Over.OverMorphism.ext (hx.trans (k x).symm)
    obtain rfl : y' = w ≫ y := Over.OverMorphism.ext (hy.trans (k y).symm)
    rw [← MonObj.comp_mul]
    exact k _
end

theorem section_eq {X A S K Z W : Scheme.{0}} {p : X ⟶ A} {f : X ⟶ S} {g : A ⟶ K} {t : S ⟶ K} (h : IsPullback p f g t) {y : S ⟶ X} (hy : y ≫ f = 𝟙 S)
    {z : W ⟶ Z} {c : Z ⟶ W} (hz : z ≫ c = 𝟙 W) {a : W ⟶ S} {q : Z ⟶ X} (hq : q ≫ f = c ≫ a) (e : a ≫ y ≫ p = z ≫ q ≫ p) : a ≫ y = z ≫ q :=
  h.hom_ext (by rw [Category.assoc, Category.assoc, e]) (by
    rw [Category.assoc, Category.assoc, hy, hq, ← Category.assoc, hz, Category.id_comp, Category.comp_id])

theorem pt_hom {k : Type} [Field k] {B : AV k} (z : B.Pt) : z.left ≫ B.X.hom = 𝟙 (Spec (.of k)) := (Over.w z).trans (Spec.map_id _)

theorem rigid {O k : Type} [CommRing O] [IsLocalRing O] [IsDomain O] [Field k] (𝒴 : AbelianScheme O) (h : O →+* k) (n : ℕ) (hn : IsUnit (n : O))
    (x y : Over.mk (𝟙 (Spec (.of O))) ⟶ 𝒴.X) (hx : x ^ n = 1) (hy : y ^ n = 1) (e : sp h ≫ x.left = sp h ≫ y.left) : x = y :=
  MainClauses.AbelianCuspForms.toPt_injective ((law 𝒴.X).eq_of_isTorsionPoint_of_comp_eq ((MainClauses.AbelianCuspForms.law_spec O 𝒴.X).2.1 (MainClauses.AbelianCuspForms.PModel.isCommMonObj 𝒴)) n hn
    (T := Spec (.of O)) (𝟙 _) (homAsPoint x) (homAsPoint y) ((MainClauses.AbelianCuspForms.torsion_iff x n).2 hx) ((MainClauses.AbelianCuspForms.torsion_iff y n).2 hy) (Z := Spec (.of k)) (sp h) e)

theorem exists_hom {R C : Type} [CommRing R] [CommRing C] [Algebra R C] (X Y : Over (Spec (.of R))) [QuasiCompact X.hom] [QuasiSeparated X.hom]
    [LocallyOfFinitePresentation Y.hom] {X' Y' : Over (Spec (.of C))} {pr : X'.left ⟶ X.left} {pr' : Y'.left ⟶ Y.left}
    (h : IsPullback pr X'.hom X.hom (sp (algebraMap R C))) (h' : IsPullback pr' Y'.hom Y.hom (sp (algebraMap R C))) (Φ : X' ⟶ Y') :
    ∃ T : Subalgebra R C, T.FG ∧ ∃ g : pullback X.hom (sp (algebraMap R T)) ⟶ Y.left, g ≫ Y.hom = pullback.snd _ _ ≫ sp (algebraMap R T) ∧
      ∀ a : X'.left ⟶ pullback X.hom (sp (algebraMap R T)), a ≫ pullback.fst _ _ = pr → a ≫ pullback.snd _ _ = X'.hom ≫ sp T.val.toRingHom →
        a ≫ g = Φ.left ≫ pr' := by
  obtain ⟨T, hT, -, g, hg, H⟩ := exists_fg_subalgebra_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation X.hom Y.hom
    (h.isoPullback.inv ≫ Φ.left ≫ h'.isoPullback.hom)
    (by rw [Category.assoc, Category.assoc, IsPullback.isoPullback_hom_snd, Over.w, IsPullback.isoPullback_inv_snd]) ∅
  refine ⟨T, hT, g ≫ pullback.fst _ _, by rw [Category.assoc, pullback.condition, ← Category.assoc, hg], fun a a₁ a₂ => ?_⟩
  have hs : sp (algebraMap R C) = sp T.val.toRingHom ≫ sp (algebraMap R T) := sp_comp (algebraMap R T) T.val.toRingHom
  have := H (h.isoPullback.inv ≫ a) (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ sp T.val.toRingHom)
      (by rw [Category.assoc, ← hs, pullback.condition]))
    (by rw [Category.assoc, a₁, IsPullback.isoPullback_inv_fst]) (by rw [Category.assoc, a₂, IsPullback.isoPullback_inv_snd_assoc])
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  rw [Category.assoc, Category.assoc, cancel_epi] at this
  rw [← Category.assoc, this, Category.assoc, Category.assoc, pullback.lift_fst, IsPullback.isoPullback_hom_fst]

theorem exists_local {k T C : Type} [Field k] [IsAlgClosed k] [CommRing T] [Field C] (θ : k →+* T) (hθ : θ.FiniteType) (v : T →+* C)
    (hv : Function.Injective v) : ∃ (O : Type) (_ : CommRing O) (_ : IsLocalRing O) (_ : IsDomain O) (i : T →+* O) (j : O →+* C) (h : O →+* k),
      Function.Injective j ∧ j.comp i = v ∧ h.comp (i.comp θ) = RingHom.id k := by
  let _ := θ.toAlgebra
  have : Algebra.FiniteType k T := hθ
  have : IsDomain T := hv.isDomain v
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  let _ := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (T ⧸ m)
  let l : (T ⧸ m) →ₐ[k] k := IsAlgClosed.lift
  let e : T →+* k := (l : T ⧸ m →+* k).comp (Ideal.Quotient.mk m)
  have h₁ : ∀ y : m.primeCompl, IsUnit (v y) := fun y => Ne.isUnit fun h => y.2 (by
    rw [(map_eq_zero_iff v hv).1 h]; exact m.zero_mem)
  have h₂ : ∀ y : m.primeCompl, IsUnit (e y) := fun y => Ne.isUnit fun h =>
    y.2 (Ideal.Quotient.eq_zero_iff_mem.1 ((map_eq_zero_iff _ (l : T ⧸ m →+* k).injective).1 h))
  refine ⟨Localization.AtPrime m, inferInstance, inferInstance, inferInstance, algebraMap _ _, IsLocalization.lift h₁, IsLocalization.lift h₂,
    (IsLocalization.lift_injective_iff h₁).2 fun x y => ⟨fun h => ?_, fun h => congrArg _ (hv h)⟩, IsLocalization.lift_comp h₁, ?_⟩
  · rw [← IsLocalization.lift_eq (S := Localization.AtPrime m) h₁, h, IsLocalization.lift_eq]
  · rw [← RingHom.comp_assoc, IsLocalization.lift_comp]
    exact RingHom.ext fun a => l.commutes a

theorem exists_model {k R : Type} [Field k] [IsAlgClosed k] [CommRing R] (κ : k →+* ℂ) (A : AV k) (B : AV ℂ) (pr : B.X.left ⟶ A.X.left)
    (𝒳 : AbelianScheme R) (φ : R →+* ℂ) (s : Finset ℂ) (F : Fibre 𝒳 φ) (Φ : B.X ⟶ F.B.X) (hB : IsBaseChange κ A.X B.X pr)
    (hφ : ∀ r, φ r ∈ Subring.closure (Set.range κ ∪ s)) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsLocalRing O) (_ : IsDomain O) (θ : k →+* O) (χ : R →+* O) (j : O →+* ℂ) (h : O →+* k)
      (X : Over (Spec (.of O))) (_ : GrpObj X) (𝒴 : AbelianScheme O) (p : X.left ⟶ A.X.left) (p' : 𝒴.X.left ⟶ 𝒳.X.left)
      (q : B.X.left ⟶ X.left) (q' : F.B.X.left ⟶ 𝒴.X.left) (Ψ : X ⟶ 𝒴.X), Function.Injective j ∧ j.comp θ = κ ∧ j.comp χ = φ ∧
      h.comp θ = RingHom.id k ∧ IsBaseChange θ A.X X p ∧ IsBaseChange χ 𝒳.X 𝒴.X p' ∧ IsBaseChange j X B.X q ∧ IsBaseChange j 𝒴.X F.B.X q' ∧
      q ≫ p = pr ∧ q' ≫ p' = F.pr ∧ Φ.left ≫ q' = q ≫ Ψ.left := by
  obtain ⟨R₀, _, _, θ₀, φ₀, hθ₀, e₁, e₂⟩ : ∃ (R₀ : Type) (_ : CommRing R₀) (_ : Algebra R₀ ℂ) (θ₀ : k →+* R₀) (φ₀ : R →+* R₀), θ₀.FiniteType ∧
      (algebraMap R₀ ℂ).comp θ₀ = κ ∧ (algebraMap R₀ ℂ).comp φ₀ = φ := by
    let _ := κ.toAlgebra
    refine ⟨Algebra.adjoin k (s : Set ℂ), inferInstance, inferInstance, algebraMap _ _, φ.codRestrict _ fun r => Algebra.mem_adjoin_iff.2 (hφ r),
      RingHom.finiteType_algebraMap.2 ((Subalgebra.fg_iff_finiteType _).1 ⟨s, rfl⟩), RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl⟩
  have bc : ∀ {U V : Type} [CommRing U] [CommRing V] (f : U →+* V) (X : Over (Spec (.of U))) [GrpObj X],
      ∃ (Y : Over (Spec (.of V))) (_ : GrpObj Y) (p : Y.left ⟶ X.left), IsBaseChange f X Y p := fun f X _ =>
    let ⟨g, hg⟩ := MainClauses.AbelianCuspForms.exists_baseChange f X
    ⟨_, g, _, hg⟩
  obtain ⟨X₀, _, p₀, b₀⟩ := bc θ₀ A.X
  obtain ⟨𝒴₀, p₀', b₀'⟩ := MainClauses.AbelianCuspForms.PModel.exists_baseChange φ₀ 𝒳
  obtain ⟨q₀, a₀, c₀⟩ := cancel b₀ (e₁.symm ▸ hB)
  obtain ⟨q₀', a₀', c₀'⟩ := cancel (h := algebraMap R₀ ℂ) (Z := F.B.X) (qr := F.pr) b₀' (by rw [e₂]; exact F.isBase)
  have : IsProper X₀.hom := MorphismProperty.of_isPullback (P := @IsProper) b₀.isPullback inferInstance
  obtain ⟨T, hT, g, hg, H⟩ := exists_hom X₀ 𝒴₀.X c₀.isPullback c₀'.isPullback Φ
  obtain ⟨O, _, _, _, i, j, h, hj, hv, hh⟩ := exists_local ((algebraMap R₀ T).comp θ₀)
    ((RingHom.finiteType_algebraMap.2 ((Subalgebra.fg_iff_finiteType _).1 hT)).comp hθ₀) T.val.toRingHom Subtype.val_injective
  have e₃ : j.comp (i.comp (algebraMap R₀ T)) = algebraMap R₀ ℂ := by
    rw [← RingHom.comp_assoc, hv]
    exact RingHom.ext fun _ => rfl
  obtain ⟨X, _, p₁, b₁⟩ := bc (i.comp (algebraMap R₀ T)) X₀
  obtain ⟨𝒴, p₁', b₁'⟩ := MainClauses.AbelianCuspForms.PModel.exists_baseChange (i.comp (algebraMap R₀ T)) 𝒴₀
  obtain ⟨q, a, c⟩ := cancel (h := j) (Z := B.X) (qr := q₀) b₁ (by rw [e₃]; exact c₀)
  obtain ⟨q', a', c'⟩ := cancel (h := j) (Z := F.B.X) (qr := q₀') b₁' (by rw [e₃]; exact c₀')
  have w : p₁ ≫ X₀.hom = (X.hom ≫ sp i) ≫ sp (algebraMap R₀ T) := by rw [Category.assoc, ← sp_comp, b₁.isPullback.w]
  obtain ⟨Ψ, hΨ⟩ := b₁'.exists_up X (pullback.lift p₁ _ w ≫ g) (by rw [Category.assoc, hg, pullback.lift_snd_assoc, Category.assoc, ← sp_comp])
  refine ⟨O, _, ‹_›, ‹_›, (i.comp (algebraMap R₀ T)).comp θ₀, (i.comp (algebraMap R₀ T)).comp φ₀, j, h, X, ‹_›, 𝒴, p₁ ≫ p₀, p₁' ≫ p₀', q, q', Ψ, hj,
    by rw [← RingHom.comp_assoc, e₃, e₁], by rw [← RingHom.comp_assoc, e₃, e₂], hh, MainClauses.AbelianCuspForms.base_change.2 _ _ _ _ _ _ _ _ _ _ b₀ b₁,
    MainClauses.AbelianCuspForms.base_change.2 _ _ _ _ _ _ _ _ _ _ b₀' b₁', c, c', by rw [← Category.assoc, a, a₀], by rw [← Category.assoc, a', a₀'],
    b₁'.isPullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, Category.assoc, a', hΨ, ← Category.assoc]
    exact (H _ (by rw [Category.assoc, pullback.lift_fst, a])
      (by rw [Category.assoc, pullback.lift_snd, ← Category.assoc, c.isPullback.w, Category.assoc, ← sp_comp, hv])).symm
  · rw [Category.assoc, Category.assoc, c'.isPullback.w, Over.w, Over.w_assoc, c.isPullback.w]

end Spread
open Spread

theorem spread : PeriodTheorem.SSpread := by
  intro k R _ _ _ κ A B pr 𝒳 φ s F Φ hB _ hφ hΦ
  obtain ⟨O, _, _, _, θ, χ, j, h, X, _, 𝒴, p, p', q, q', Ψ, hj, e₁, e₂, e₃, b, b', c, c', a, a', e⟩ := exists_model κ A B pr 𝒳 φ s F Φ hB hφ
  have : Flat X.hom := MorphismProperty.of_isPullback (P := @Flat) b.isPullback inferInstance
  have : IsMonHom Ψ := isMonHom_down hj c c' Ψ Φ e
  refine ⟨h.comp χ, fun r x hr => ?_, fun F₀ => ?_⟩
  · have : χ r = θ x := hj ((RingHom.congr_fun e₂ r).trans (hr.trans (RingHom.congr_fun e₁ x).symm))
    exact (congrArg h this).trans (RingHom.congr_fun e₃ x)
  obtain ⟨r, d, f⟩ := cancel (h := h) (Z := A.X) (qr := 𝟙 _) b (by rw [e₃]; exact isBaseChange_id A.X)
  obtain ⟨r', d', f'⟩ := cancel b' F₀.isBase
  obtain ⟨Φ₀, e₀⟩ := f'.exists_up A.X (r ≫ Ψ.left) (by rw [Category.assoc, Over.w, f.isPullback.w])
  have m₀ : IsMonHom Φ₀ := f.isMonHom f' Ψ Φ₀ e₀
  refine ⟨Φ₀, m₀, fun P P' N hN hP hP' => ?_⟩
  have s₁ : sp j ≫ sp θ = sp κ := by rw [← sp_comp, e₁]
  have s₃ : sp h ≫ sp θ = 𝟙 _ := by rw [← sp_comp, e₃, specMap_id₁₁]
  have sk : ∀ {K : Type} [Field K] {W : Scheme.{0}} (t : W ⟶ Spec (.of K)), t ≫ sp (algebraMap K K) = t := fun t =>
    (congrArg (t ≫ ·) (specMap_id₁₁ _)).trans (Category.comp_id _)
  have ks : ∀ {K : Type} [Field K] {W : Scheme.{0}} (t : Spec (.of K) ⟶ W), sp (algebraMap K K) ≫ t = t := fun t =>
    (congrArg (· ≫ t) (specMap_id₁₁ _)).trans (Category.id_comp _)
  have hu : IsUnit (N : O) := by
    have : (N : k) ≠ 0 := fun h₀ => (Nat.cast_ne_zero.2 hN.ne' : (N : ℂ) ≠ 0) (by rw [← map_natCast κ, h₀, map_zero])
    simpa using this.isUnit.map θ
  obtain ⟨y, y₁, y₂⟩ := exists_torsion b (Over.mk (𝟙 _)) (MainClauses.AbelianCuspForms.specAlong (algebraMap k k)) (sp θ) ((sk _).trans (Category.id_comp _).symm) P N hP
  have z₂ : (y ≫ Ψ) ^ N = 1 := by rw [← MonObj.pow_comp, y₂, MonObj.one_comp]
  have t₀ : sp h ≫ y.left = P.left ≫ r := section_eq b.isPullback (Over.w y) (pt_hom P) f.isPullback.w
    (((congrArg (sp h ≫ ·) y₁).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.left) s₃).trans (Category.id_comp _)))).trans
      ((congrArg (P.left ≫ ·) d).trans (Category.comp_id _)).symm)
  have t₁ : sp j ≫ y.left = P'.left ≫ q := section_eq b.isPullback (Over.w y) (pt_hom P') c.isPullback.w
    (((congrArg (sp j ≫ ·) y₁).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ P.left) s₁))).trans
      ((congrArg (P'.left ≫ ·) a).trans hP').symm)
  have u₀ : sp h ≫ (y ≫ Ψ).left = (P ≫ Φ₀).left ≫ r' := ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Ψ.left) t₀)).trans (by
    rw [Over.comp_left, Category.assoc, Category.assoc, e₀])
  have u₁ : sp j ≫ (y ≫ Ψ).left = (P' ≫ Φ).left ≫ q' := ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Ψ.left) t₁)).trans (by
    rw [Over.comp_left, Category.assoc, Category.assoc, e])
  have hQ : (P ≫ Φ₀) ^ N = 1 := by rw [← MonObj.pow_comp, hP, MonObj.one_comp]
  generalize y ≫ Ψ = z at z₂ u₀ u₁
  generalize P ≫ Φ₀ = Q at u₀ hQ ⊢
  generalize P' ≫ Φ = Q' at u₁ ⊢
  refine ⟨?_, fun hc => ?_⟩
  · rintro rfl
    obtain rfl : z = 1 := rigid 𝒴 h N hu z 1 z₂ (one_pow N)
      (u₀.trans (f'.one_left (MainClauses.AbelianCuspForms.specAlong (algebraMap k k)) (Over.mk (𝟙 _)) (sp h) ((Category.comp_id _).trans (ks _).symm)).symm)
    exact c'.hom_ext (u₁.symm.trans (c'.one_left (MainClauses.AbelianCuspForms.specAlong (algebraMap ℂ ℂ)) (Over.mk (𝟙 _)) (sp j) ((Category.comp_id _).trans (ks _).symm)))
  · have e₄ : θ.comp (h.comp χ) = χ := RingHom.ext fun x => hj
      ((RingHom.congr_fun e₁ _).trans ((RingHom.congr_fun hc x).symm.trans (RingHom.congr_fun e₂ x).symm))
    have s₄ : sp θ ≫ sp (algebraMap k k) ≫ sp (h.comp χ) = 𝟙 _ ≫ sp χ := by rw [ks, ← sp_comp, e₄, Category.id_comp]
    obtain ⟨x, x₁, x₂⟩ := exists_torsion b' (Over.mk (𝟙 _)) (Over.mk (sp (algebraMap k k) ≫ sp (h.comp χ))) (sp θ) s₄
      (F₀.isBase.down Q) N (down_pow _ Q N hQ)
    have x₁ : x.left ≫ p' = sp θ ≫ F₀.pt Q := x₁
    have t : sp h ≫ x.left = Q.left ≫ r' := section_eq b'.isPullback (Over.w x) (pt_hom Q) f'.isPullback.w
      (((congrArg (sp h ≫ ·) x₁).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F₀.pt Q) s₃).trans (Category.id_comp _)))).trans
        (congrArg (Q.left ≫ ·) d').symm)
    obtain rfl : z = x := rigid 𝒴 h N hu z x z₂ x₂ (u₀.trans t.symm)
    exact (((congrArg (Q'.left ≫ ·) a').symm.trans (Category.assoc _ _ _).symm).trans (congrArg (· ≫ p') u₁.symm)).trans
      ((Category.assoc _ _ _).trans ((congrArg (sp j ≫ ·) x₁).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ F₀.pt Q) s₁))))

end AbelianMotives.ClassicalResults₂.FaltingsTheorems
