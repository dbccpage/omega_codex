import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ThetaTail
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.AlmostRegularComplex
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.DirectImage

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Finset Robustness.Ranks
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh)
open FormsAsCovers.Tests.Mods (row res)
open FormsAsCovers.Tests.Cox (IsomorphismClass ob ob_eq_ob_iff_nonempty_iso outIso)
open Transport.Frame (irreg)
open Robustness.Hodge (IsPlain scale)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] {y : Axes.Form 𝒜} {X Y : 𝔸.Mod R} {M M' V V' : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)} {c h : G} {η δ : ℝ} {W W' : Set G}

variable (y X) in
abbrev cut : 𝔸.Mod R := (tw 𝔸 R (-y.g)).obj (res y X)

theorem obj_cut_eq_cone : Tests.Cox.ob (cut y X) = (Tests.Cox.ob X).cone y := (Tests.Cox.cone_isoClass.trans Tests.Cox.twist_isoClass).symm

theorem row_cut : row (cut y X) c = lossAt (c - y.g) c y.x X := by rw [← rowOf_obj, obj_cut_eq_cone, ← lossAt_eq]; exact (isSize_lossAt ..).iso (Tests.Cox.outIso X)

theorem exists_toCut (y) (X : 𝔸.Mod R) : ∃ p : coh 0 X ⟶ coh 0 (cut y X), ∀ c, (coh 0 X).act (c - y.g) c y.x ≫ p.app c = 0 ∧
    len ((coh 0 X).obj c) ≤ len ((coh 0 X).obj (c - y.g)) + rank (p.app c) := by
  let E := (tw 𝔸 R (-y.g)).obj X
  have t : IsTri (sec y.cen y.g E) (ObjectProperty.homMk (Y := res y E) (Descent.toCone _)) := FinPart.isTri_iff.2 (Descent.tri_cone _)
  have i : (tw 𝔸 R y.g).obj E ≅ X := Shear.twAdd (neg_add_cancel _) X ≪≫ Shear.twZero rfl X
  obtain ⟨j⟩ : Nonempty (res y E ≅ cut y X) := ob_eq_ob_iff_nonempty_iso.1 <| by
    have := congr(IsomorphismClass.twist y.g $((obj_cut_eq_cone (y := y) (X := E)).trans ((congrArg _ Tests.Cox.twist_isoClass.symm).trans (IsomorphismClass.cone_twist ..))))
    rwa [cut, ← Tests.Cox.twist_isoClass, IsomorphismClass.twist_twist, IsomorphismClass.twist_twist, add_neg_cancel, twist_zero, twist_zero, ← obj_cut_eq_cone] at this
  have k : Grand.GradedComplexes.Kills y (Descent.toCone (E.obj.times y.cen y.g)) := by
    have : ((𝔸.twist R y.g).obj E.obj).times y.cen y.g = (𝔸.twist R y.g).map (E.obj.times y.cen y.g) :=
      (cancel_mono ((𝔸.twistAdd R y.g y.g _ rfl).hom.app E.obj)).1 ((toTwist_twist ..).trans (twist_map_toTwist ..).symm)
    rw [Grand.GradedComplexes.Kills, comp_times, this, ← Functor.map_comp, (Descent.tri_cone _).zero, Functor.map_zero]
  obtain ⟨p, e⟩ : ∃ p, p = i.inv ≫ ObjectProperty.homMk (Y := res y E) (Descent.toCone _) ≫ j.hom := ⟨_, rfl⟩
  replace k : p ≫ sec y.cen y.g _ = 0 := e ▸ ObjectProperty.hom_ext _ ((k.right j.hom.hom).left i.inv.hom)
  refine ⟨cohMap p, fun c => ⟨?_, ?_⟩⟩
  · obtain ⟨ι, act⟩ := exists_twist (cut y X) (sub_add_cancel c y.g)
    rw [(cohMap p).comm, ← show _ = (coh 0 (cut y X)).act _ _ y.x from act y.cen, ← Category.assoc, ← GrMod.comp_app, ← cohMap_comp, k]; simp
  have : rank ((At 𝔸 R c).map p) = rank ((At 𝔸 R c).map (ObjectProperty.homMk (X := (tw 𝔸 R y.g).obj E) (Y := res y E) (Descent.toCone _))) := by
    rw [e, Functor.map_comp, Functor.map_comp]
    exact (rank_epi_comp ((At 𝔸 R c).mapIso i).inv _).trans (rank_comp_mono _ ((At 𝔸 R c).mapIso j).hom)
  grw [← len_congr ((At 𝔸 R c).mapIso i), len_tri t c, rank_le_src, len_congr (exists_twist X (sub_eq_add_neg c y.g).symm).choose]
  exact add_le_add le_rfl this.ge

def IsNearIsoOn (W : Set G) (M V : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)) (η : ℝ) : Prop := ∃ f : ∀ c : W, M.obj c ⟶ V.obj c,
  (∀ (a b : W) ⦃s⦄, s ∈ 𝒜 (b - a) → M.act a b s ≫ f b = f a ≫ V.act a b s) ∧ ∀ c, isoError (f c) ≤ η

theorem IsNearIsoOn.iso (e : V ≅ V') : IsNearIsoOn W M V η → IsNearIsoOn W M V' η := fun ⟨f, k, l⟩ => ⟨fun c => f c ≫ ((GrMod.eval 𝒜 _ c.1).mapIso e).hom,
  fun a b _ m => by rw [reassoc_of% k a b m, Category.assoc]; exact _ ≫= e.hom.comm .., fun c => by grw [isoError_comp_le, isoError_of_isIso (Iso.hom _), l, add_zero]⟩

variable (y) in
def IsQuot (M M' : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)) : Prop := ∃ p : M ⟶ M', ∀ c, ∃ z : M.act (c - y.g) c y.x ≫ p.app c = 0, Epi (p.app c) ∧ (ShortComplex.mk _ _ z).Exact ∧
  len (M.obj c) = rank (M.act (c - y.g) c y.x) + len (M'.obj c)

def Rounds (W : Set G) (M : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)) (X : 𝔸.Mod R) (η : ℝ) : Prop := IsNearIsoOn W M (coh 0 X) η ∧ ∀ c ∈ W, irreg X c ≤ η

theorem Rounds.cut (k : Rounds W M X η) (q : IsQuot y M M') (l : ∀ c ∈ W', c ∈ W ∧ c - y.g ∈ W ∧ len (M'.obj c) + len (M.obj (c - y.g)) ≤ len (M.obj c) + η) :
    Rounds W' M' (cut y X) (11 * η) := by
  obtain ⟨⟨⟨f, comm, near⟩, reg⟩, ⟨q, quot⟩, p, cut⟩ := And.intro k (And.intro q (exists_toCut y X))
  have key (c : W') : ∃ g : M'.obj c ⟶ _, q.app c ≫ g = f ⟨c, (l c c.2).1⟩ ≫ p.app c ∧ isoError g ≤ 11 * η ∧ irreg (Finer.cut y X) c ≤ 11 * η := by
    obtain ⟨c, m⟩ := c
    obtain ⟨⟨b, a, inj⟩, zero, _, exact, sum⟩ := And.intro (l c m) (quot c)
    have e := comm ⟨_, a⟩ ⟨_, b⟩ (s := y.x) (by simpa using y.mem)
    obtain ⟨g, eq⟩ := exact.desc' (f ⟨c, b⟩ ≫ p.app c) (by
      exact ((reassoc_of% e) _).trans ((_ ≫= (cut c).1).trans comp_zero))
    have h₁ := le_hasSum (((hasSum_row X (c - y.g)).add (hasSum_row X c)).sub (hasSum_lossAt (c - y.g) c y.x X)) 0 fun j _ => by simp [isoError_eq, rank_nonneg]
    have h₂ := rank_sylvester (f ⟨c, b⟩) (p.app c); have h₃ := rank_sylvester (M.act (c - y.g) c y.x) (f ⟨c, b⟩)
    have h₄ := near ⟨_, a⟩; have h₅ := near ⟨_, b⟩; have h₆ := reg _ a; have h₇ := reg _ b
    have h₈ := (congrArg rank e).trans_le (rank_comp_le_right ..); have h₉ := (rank_epi_comp (q.app c) g).symm.trans (congrArg rank eq)
    have := rank_le_src (f ⟨c, b⟩); have := rank_le_tgt (f ⟨c, b⟩); have := rank_le_src (f ⟨_, a⟩); have := rank_le_tgt (f ⟨_, a⟩); have := rank_le_tgt g
    have := Frame.irreg_nonneg (Finer.cut y X) c
    refine ⟨g, eq, ?_, ?_⟩ <;> simp only [isoError_eq, irreg, row_cut] at * <;> linarith [(cut c).2]
  choose g eq near using key
  refine ⟨⟨g, fun a b s m => ?_, (near · |>.1)⟩, (near ⟨·, ·⟩ |>.2)⟩
  have := (quot a).choose_spec.1
  rw [← cancel_epi (q.app a), ← q.comm_assoc, eq, reassoc_of% eq a, ← p.comm]
  exact (reassoc_of% comm ⟨a, (l a a.2).1⟩ ⟨b, (l b b.2).1⟩ m) _

theorem IsNearIsoOn.twist (inv : ∀ c, IsIso (V.act c (c + y.g) y.x)) (l : ∀ c ∈ W', c + y.g ∈ W) : IsNearIsoOn W M V η → IsNearIsoOn W' ((GrMod.twistF 𝒜 _ y.g).obj M) V η := by
  refine fun ⟨f, comm, near⟩ => ⟨fun c => f ⟨_, l c c.2⟩ ≫ CategoryTheory.inv (V.act c (c + y.g) y.x), fun a b s m => ?_, fun c =>
    (isoError_comp_le ..).trans (by simpa [isoError_of_isIso] using near ⟨_, l c c.2⟩)⟩
  refine ((reassoc_of% comm ⟨_, l a a.2⟩ ⟨_, l b b.2⟩ (s := s) (by simpa)) _).trans (.trans (congrArg _ ?_) (Category.assoc ..).symm)
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  exact (V.act_comp' (by simpa) _ _).trans (.trans (congrArg _ (y.central s).symm) (V.act_comp m _ _).symm)

section
variable (O : Over 𝒜) {X : (O.axes 𝔸).Mod R} {M : GrMod O.deg (GenericFibreTheory.Rational.Spaces R)}

open Robustness in
theorem coh_image (E : (O.axes 𝔸).Mod R) (j) : Nonempty (coh j ((Period.Local.image (O.map 𝔸)).obj E) ≅ (coh j E).restrict (O.map 𝔸).deg O.hom (O.map 𝔸).mem) := by
  have : Transport.Same (O.axes 𝔸) (O.axes 𝔸) := by constructor <;> exact fun i => ⟨1, (pow_one ((O.axes 𝔸).x i)).symm ▸ Ideal.subset_span ⟨i, rfl⟩⟩
  obtain ⟨K, i, u, v⟩ := Transport.Same.exists_model (O.axes 𝔸) E.obj
  have e₁ := Functor.mapIso _ (((O.map 𝔸).model R).on i) ≪≫ (rowsIso (fun _ => (O.map 𝔸).saturated_res_iff.2 (v _)) j).symm
  have e₂ := (K.sc j).mapHomologyIso ((O.map 𝔸).res R)
  have e₃ := rowsIso u j ≪≫ Functor.mapIso _ i.symm
  refine ⟨Axes.Hom.isoMk' (fun a => ObjectProperty.isoMk _ ((GrMod.eval 𝒜 _ a).mapIso e₁ ≪≫ (GenericFibreTheory.Rational.toQuot R).mapIso ((GrMod.eval 𝒜 _ a).mapIso e₂) ≪≫
    (GrMod.eval O.deg _ a).mapIso e₃)) fun a b x m => ObjectProperty.hom_ext _ ?_⟩
  have c := e₂.hom.comm a b x
  erw [GrMod.restrict_act _ _ (O.map 𝔸).mem _ m] at c ⊢
  replace c := (GenericFibreTheory.Rational.toQuot R).congr_map c
  rw [Functor.map_comp, Functor.map_comp] at c
  first
  | exact (CommSq.vert_comp ⟨e₁.hom.comm a b x⟩ (.vert_comp ⟨c⟩ ⟨e₃.hom.comm ..⟩)).w
  | exact (CommSq.horiz_comp ⟨(e₁.hom.comm a b x).symm⟩ (.horiz_comp ⟨c.symm⟩ ⟨(e₃.hom.comm ..).symm⟩)).w

theorem coh_low (X : (O.axes 𝔸).Mod R) (j) : Nonempty (coh j (low (O.map 𝔸) (ob X)).out ≅ (coh j X).restrict (O.map 𝔸).deg O.hom (O.map 𝔸).mem) :=
  (coh_image O X j).map ((GenericFibreTheory.Rational.Ordinary.spaces 𝔸 R [] j).mapIso (low_obj_eq_obj_image (O.map 𝔸) X ▸ outIso _) ≪≫ ·)

theorem act_low (X : (O.axes 𝔸).Mod R) (j) {a b s} (m : s ∈ 𝒜 (b - a)) :
    isoError ((coh j (low (O.map 𝔸) (ob X)).out).act a b s) = isoError ((coh j X).act a b (O.hom s)) := by
  obtain ⟨e⟩ := coh_low O X j
  have i (a) : IsIso (e.hom.app a) := ((GrMod.eval 𝒜 _ a).mapIso e).isIso_hom
  have := congrArg rank (e.hom.comm a b s)
  rw [rank_comp_mono, rank_epi_comp, GrMod.restrict_act _ _ _ _ m] at this
  rw [isoError_eq, isoError_eq, this, len_congr (asIso (e.hom.app a)), len_congr (asIso (e.hom.app b))]; rfl

theorem len_low (X : (O.axes 𝔸).Mod R) (j a) : len ((coh j (low (O.map 𝔸) (ob X)).out).obj a) = len ((coh j X).obj a) :=
  len_congr ((GrMod.eval 𝒜 _ a).mapIso (coh_low O X j).some)

theorem row_low (X : (O.axes 𝔸).Mod R) (a) : row (low (O.map 𝔸) (ob X)).out a = row X a := (hasSum_row ..).unique (by simpa only [len_low] using hasSum_row X a)

theorem IsNearIsoOn.low : IsNearIsoOn W M (coh 0 X) η → IsNearIsoOn W (M.restrict (O.map 𝔸).deg O.hom (O.map 𝔸).mem) (coh 0 (low (O.map 𝔸) (ob X)).out) η := fun ⟨f, comm, near⟩ =>
  .iso (coh_low O X 0).some.symm ⟨f, fun a b _ m => by rw [GrMod.restrict_act _ _ _ _ m, GrMod.restrict_act _ _ _ _ m]; exact comm a b (O.mem m), near⟩

end

end FormsAsCovers.Summit.Fibres.Finer
