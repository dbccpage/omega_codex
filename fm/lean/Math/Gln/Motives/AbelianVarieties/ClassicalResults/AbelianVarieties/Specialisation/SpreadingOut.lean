import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Specialisation.SpreadingOutLemmas
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.NeronModel
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange)
open VersalFamily (AV sp)
open Spread MonoidalCategory CartesianMonoidalCategory

namespace Spread

theorem ext_of_dominant {B W : Scheme.{0}} {X Y : Over B} [IsSeparated Y.hom] {f g : X ⟶ Y} (u : W ⟶ X.left)
    [IsSchemeTheoreticallyDominant u] (h : u ≫ f.left = u ≫ g.left) : f = g := by
  let u' : Over.mk (u ≫ X.hom) ⟶ X := Over.homMk u
  have e : (equalizer.lift u' (Over.OverMorphism.ext h : u' ≫ f = u' ≫ g)).left ≫ (equalizer.ι f g).left = u := by
    rw [← Over.comp_left, equalizer.lift_ι]; rfl
  have : IsIso (equalizer.ι f g).left := by
    rw [IsClosedImmersion.isIso_iff_ker_eq_bot, eq_bot_iff, ← u.ker_eq_bot, ← e]
    exact Scheme.Hom.le_ker_comp _ _
  apply Over.OverMorphism.ext
  rw [← cancel_epi (equalizer.ι f g).left, ← Over.comp_left, ← Over.comp_left, equalizer.condition]

variable {R S U : Type} [CommRing R] [CommRing S] [CommRing U] {f : R →+* S} {X : Over (Spec (.of R))} [GrpObj X]
  {Y : Over (Spec (.of S))} [GrpObj Y] {p : Y.left ⟶ X.left}

theorem isMonHom_of [IsReduced (Spec (.of R))] [Flat X.hom] [IsSeparated X.hom] (hf : Function.Injective f) (h : IsBaseChange f X Y p) (φ : X ⟶ X)
    (φ' : Y ⟶ Y) [IsMonHom φ'] (e : φ'.left ≫ p = p ≫ φ.left) : IsMonHom φ := by
  have : IsDominant (sp f) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).2 (((RingHom.injective_iff_ker_eq_bot f).1 hf).le.trans bot_le)⟩
  have : IsSchemeTheoreticallyDominant (sp f) := .of_isDominant _
  have key (W : Over (Spec (.of R))) (_ : Flat W.hom) (x y : W ⟶ X) : (x * y) ≫ φ = (x ≫ φ) * (y ≫ φ) := by
    let T : Over (Spec (.of S)) := Over.mk (pullback.snd W.hom (sp f))
    let u : T.left ⟶ W.left := pullback.fst W.hom (sp f)
    have hu : u ≫ W.hom = T.hom ≫ sp f := pullback.condition
    have : IsSchemeTheoreticallyDominant u := IsSchemeTheoreticallyDominant.pullbackFst _ _
    obtain ⟨a, ha⟩ := h.exists_up T (u ≫ x.left) (by rw [Category.assoc, Over.w, hu])
    obtain ⟨b, hb⟩ := h.exists_up T (u ≫ y.left) (by rw [Category.assoc, Over.w, hu])
    have k (z : W ⟶ X) (c : T ⟶ Y) (hc : u ≫ z.left = c.left ≫ p) : u ≫ (z ≫ φ).left = (c ≫ φ').left ≫ p := by
      rw [Over.comp_left, Over.comp_left, Category.assoc, e, ← Category.assoc, hc, Category.assoc]
    refine ext_of_dominant u ?_
    rw [k _ _ (h.mul_left T W u hu a b x y ha.symm hb.symm), h.mul_left T W u hu _ _ _ _ (k _ _ ha.symm) (k _ _ hb.symm), MonObj.mul_comp]
  have hW : Flat (X ⊗ X).hom := by
    rw [Over.tensorObj_hom]; infer_instance
  refine MainClauses.AbelianCuspForms.isMonHom_of_mul φ fun T x y => ?_
  have := congrArg (lift x y ≫ ·) (key _ hW (fst X X) (snd X X))
  simpa only [← Category.assoc, MonObj.comp_mul, lift_fst, lift_snd] using this

theorem cancel {k : S →+* U} {Z : Over (Spec (.of U))} [GrpObj Z] {q : Z.left ⟶ X.left} {r : Z.left ⟶ Y.left} (hp : IsBaseChange f X Y p)
    (hq : IsBaseChange (k.comp f) X Z q) (r1 : r ≫ p = q) (r2 : r ≫ Y.hom = Z.hom ≫ sp k) : IsBaseChange k Y Z r := by
  refine ⟨IsPullback.of_right (by rw [r1, sp_comp]; exact hq.isPullback) r2 hp.isPullback, fun T x y x' y' hx hy => ?_⟩
  refine hp.isPullback.hom_ext ?_ ((Over.w (x' * y')).trans (by rw [Category.assoc, r2, Over.w_assoc]; rfl))
  have key (z : T ⟶ Z) (z' : Over.mk (T.hom ≫ sp k) ⟶ Y) (e : z'.left = z.left ≫ r) : 𝟙 T.left ≫ (hq.down z).left = z'.left ≫ p := by
    rw [e]
    change 𝟙 T.left ≫ z.left ≫ q = (z.left ≫ r) ≫ p
    rw [Category.id_comp, Category.assoc, r1]
  have e1 := hp.mul_left (Over.mk (T.hom ≫ sp k)) (Over.mk (T.hom ≫ sp (k.comp f))) (𝟙 T.left) (by
    change 𝟙 T.left ≫ T.hom ≫ _ = (T.hom ≫ _) ≫ _
    rw [Category.id_comp, Category.assoc, sp_comp]) x' y' _ _ (key x x' hx) (key y y' hy)
  refine e1.symm.trans ((Category.id_comp _).trans ((hq.mul T x y _ _ rfl rfl).trans ?_))
  rw [Category.assoc, r1]

end Spread

theorem stModel : StModel := by
  intro Y Λ _ φ hφ
  obtain ⟨T₀, 𝒳, π, hT₀, hπ⟩ := MainClauses.AbelianCuspForms.PModel.exists_spread Y
  obtain ⟨T, q, g, hT, q1, q2, hg⟩ := exists_hom hπ.isPullback 𝒳.X.hom (fun i => (φ i).left ≫ π) fun i => by
    rw [Category.assoc, hπ.isPullback.w, Over.w_assoc]
  obtain ⟨𝒜, p, hp⟩ := MainClauses.AbelianCuspForms.PModel.exists_baseChange (algebraMap T₀ T) 𝒳
  have r1 : (q ≫ hp.isPullback.isoPullback.inv) ≫ p = π := by rw [Category.assoc, hp.isPullback.isoPullback_inv_fst, q1]
  have hr : IsBaseChange T.val.toRingHom 𝒜.X Y.X (q ≫ hp.isPullback.isoPullback.inv) :=
    cancel hp hπ r1 (by rw [Category.assoc, hp.isPullback.isoPullback_inv_snd, q2])
  have h0 : Gen (algebraMap ℤ ℂ) := ⟨∅, fun σ _ x => by simp⟩
  choose Φ hΦ using fun i => hp.exists_up 𝒜.X (hp.isPullback.isoPullback.hom ≫ g i) (by
    rw [Category.assoc, (hg i).1, ← Category.assoc, hp.isPullback.isoPullback_hom_snd])
  have : Algebra.FiniteType ℤ T₀ := (Subalgebra.fg_iff_finiteType _).1 hT₀
  have : Algebra.FiniteType T₀ T := (Subalgebra.fg_iff_finiteType _).1 hT
  refine ⟨⟨T, T.val.toRingHom, 𝒜, MainClauses.AbelianCuspForms.PModel.isCommMonObj 𝒜, _, hr, Gen.fg (S := T₀) (h0.fg T₀ hT₀) T hT⟩, Φ,
    Algebra.FiniteType.trans (S := T₀) (A := T) inferInstance inferInstance, fun i => ?_⟩
  have e : (φ i).left ≫ q ≫ hp.isPullback.isoPullback.inv = (q ≫ hp.isPullback.isoPullback.inv) ≫ (Φ i).left := by
    apply hp.isPullback.hom_ext
    · rw [Category.assoc, r1, Category.assoc, hΦ, Category.assoc, Iso.inv_hom_id_assoc, (hg i).2]
    · rw [Category.assoc, Category.assoc _ (Φ i).left, Over.w, hr.isPullback.w, Over.w_assoc]
  have := hφ i
  exact ⟨isMonHom_of Subtype.val_injective hr (Φ i) (φ i) e, e⟩

end AbelianMotives.ClassicalResults₂.HalfTwist₂
