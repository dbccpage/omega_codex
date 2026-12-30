import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LargeConstants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.TwoSidedThickModel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.FormulaCopies

noncomputable section

namespace FormsAsCovers.Summit.Products
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Model Model.Over
open Transport (mapRank)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}

local notation "𝐡" => Tests.Space.polar H

theorem exists_taut (E : Y.Sheaf H) : ∃ (N : Y.Mod H) (f : E.M ⟶ N), Extends f ∧ (∀ a : Deg H, IsConvex a.1 → IsIso (f.app a)) ∧ IsTaut N := by
  obtain ⟨M, f, ext, i, old, thick⟩ : ∃ (N : Y.Mod H) (f : E.M ⟶ N), Extends f ∧ (∀ a : Deg H, IsConvex a.1 → IsIso (f.app a)) ∧ (∀ a, elen (N.obj a) ≠ ⊤) ∧
      IsSlight N := by
    have i := (Y.all.axes H).isoMod_toCech ((HomologicalComplex.single _ (.up ℤ) 0).obj E.M)
    have s := (Y.all.axes H).saturated_cech ((HomologicalComplex.single _ (.up ℤ) 0).obj E.M)
    generalize ((Y.all.axes H).toCech Y.Cᵐᵒᵖ).app _ = u at i
    have : IsIso (((Y.all.axes H).Q _).map u) := (Axes.isIso_Q_iff _).2 fun j => (i j).imp Axes.negligible_of_torsion Axes.negligible_of_torsion
    have e : E.cx.obj ≅ _ := @asIso _ _ _ _ _ this
    have fin := (E.isThickCx.areThick e s 0 (⊤ : Filter Unit)).1
    refine ⟨_, _, extends_saturation u i s, fun a c => ?_, fin, fun a => (E.isThickCx a 0).congr fun _ => by
      rw [loss_eq (fin _) (fin _), ← isoError_model e (.refl _) (s _) (s _), add_sub_add_right_eq_sub]⟩
    have : IsIso ((GrMod.eval _ _ a).map (HomologicalComplex.homologyMap u 0)) := (NatIso.isIso_map_iff (ShortComplex.homologyFunctorIso (GrMod.eval _ _ a))
      ((HomologicalComplex.shortComplexFunctor _ _ 0).map u)).1 ((GradedComplexes.saturated_iff_of_isoMod i (s a)).1 (E.regular a c) 0)
    exact IsIso.comp_isIso' ((GrMod.eval _ _ a).mapIso (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 E.M)).isIso_inv this
  have reg := E.regular.of_iso f i
  obtain ⟨Q, g, zero, all, onto, j⟩ := reg.exists_reduced fun a c => (E.plain.isOver a).of_iso f (i a c)
  have fin a := (all a).finite
  have emb : Embeds Q := (reg.of_iso g j).embeds fun a => (onto a).forall.2 fun v z => zero a v fun b c x =>
    ((ConcreteCategory.isIso_iff_bijective _).1 (j b c)).1 (congr($(g.comm a b x) v).trans ((z b c x).trans (map_zero _).symm))
  obtain ⟨N, k, same, space, lies, null⟩ := exists_hull fin
  have plain : IsPlain N := ⟨space, fun a => lies a (all a)⟩
  have two (a : Deg H) (c : IsConvex a.1) : IsIso ((f ≫ g).app a) := IsIso.comp_isIso' (i a c) (j a c)
  have last (a : Deg H) (c : IsConvex a.1) : IsIso ((g ≫ k).app a) := IsIso.comp_isIso' (j a c) <| by
    have := two a c
    have := E.plain.space a
    have : IsLat Y.C (Q.obj a) := .of_equiv (asIso ((f ≫ g).app a)).toLinearEquiv.symm
    exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨LinearMap.ker_eq_bot.1 (le_bot_iff.1 (QuaternionForms.saturated_bot (null a).1)),
      LinearMap.range_eq_top.1 (top_unique (saturated_iff_fg.2 (Submodule.fg_range _) (null a).2))⟩
  have iso (a : Deg H) (c : IsConvex a.1) : IsIso ((f ≫ g ≫ k).app a) := IsIso.comp_isIso' (i a c) (last a c)
  refine ⟨N, _, Extends.comp ext (extends_hull g k emb last fun a => (congrArg _ (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (onto a)))).trans (null a).2),
    iso, plain, fun a => ?_⟩
  obtain ⟨n, c⟩ := (Tests.Space.eventually_convex (a - 𝐡)).exists
  refine squeeze_zero' (.of_forall fun _ => by unfold loss; positivity) (hasBasis_slight.eventually_iff.2 ⟨1, one_pos, fun ⟨p, q, s⟩ ⟨(x : Slight 1 p), (y : Slight 1 q), _⟩ => ?_⟩)
    (by simpa using (thick a).add ((thick (n • 𝐡 + a)).const_mul (d + 1 : ℝ)))
  replace x : IsConvex (n • 𝐡 + (p + a)).1 := (show n • 𝐡 + (a - 𝐡) + ((1 : ℝ) • 𝐡 + p) = n • 𝐡 + (p + a) by module) ▸ c.add x.1
  replace y : IsConvex (n • 𝐡 + (q + a)).1 := (show n • 𝐡 + (a - 𝐡) + ((1 : ℝ) • 𝐡 + q) = n • 𝐡 + (q + a) by module) ▸ c.add y.1
  dsimp only
  rw [add_left_comm p, add_left_comm q]; generalize p + a = p, q + a = q at x y
  have ker := emb.ker_le (v := q - p) fin x s
  rw [add_assoc, add_sub_cancel, dim_of_iso g (j _ x), reach_of_iso g (j _ x) (j _ y)] at ker
  have coker : Rk ⊤ (mul Q p q s).hom.range ≤ Rk ⊤ (mul M p q s).hom.range :=
    (Rk.comap_eq (f := (g.app q).hom) (onto q) ..).ge.trans (Rk.mono le_top (by rintro _ ⟨v, rfl⟩; exact ⟨_, (map_mul_apply g v).symm⟩))
  replace coker := ENNReal.toReal_mono (Rk_row_ne_top (old q) _ _) coker
  rw [coker_eq (fin q), coker_eq (old q)] at coker
  simp only [loss_eq (plain.isOver _).finite (plain.isOver _).finite, loss_eq (old _) (old _), same.dim, same.reach]
  nlinarith [reach_le_left (b := q) (s := s) (old p), reach_le_right (a := n • 𝐡 + p) (s := s) (old (n • 𝐡 + q)), d.cast_nonneg (α := ℝ)]

theorem Lat.Stage.exists_taut [NeZero d] {F : Lat.Frame ι X H} (E : Lat.Stage F) :
    ∃ (M : _) (tame : _), Nonempty (Lat.Copy E ⟨E.Y, E.unit, M, E.pos, tame⟩) ∧ ∀ n, IsTaut (M n) := by
  choose M f ext iso taut using fun n => Products.exists_taut (Near.Second.sheafAt E n)
  choose C _ using fun n => Extends.exists_copy (n₀ := F.n₀) (ext n) (iso n)
  have same n g : dim (M n) (F.deg g n) = dim (E.M n) (F.deg g n) := dim_of_iso _ (iso n _ (F.convex_deg g n))
  have kernels n {a : Deg H} (c : IsConvex a.1) {θ r : ℝ} (p : 0 < θ) (k : Over.Kernels (E.M n) a (θ • a) r) : Over.Kernels (M n) a (θ • a) r :=
    k.of_iso (f n) (iso n _ c) (iso n (a + θ • a) (Divisors.add_mem c (Divisors.smul_mem p.le c)))
  refine ⟨M, ⟨(taut · |>.1), fun n => (E.isTame.regular n).of_iso (f n) (iso n), fun n ε p => (E.isTame.thick n ε p).imp fun _ h => ⟨h.1, kernels n (a := (convex P).polar H) H.2 h.1 h.2⟩,
    by simpa only [same] using E.isTame.bounded, ?_, by simpa only [same] using E.isTame.linear⟩, ⟨?_⟩, taut⟩
  · obtain ⟨m, κ, p, h⟩ := E.isTame.tame
    exact ⟨m, κ, p, h.mono fun n h θ i => kernels n (F.convex_deg 1 n) i.1 (h θ i)⟩
  exact {
    lim n a b := .mk' (fun u => ((C n).map a b (ModuleCat.ofHom u)).hom) fun u v => congr($(((C n).map a b).map_add (ModuleCat.ofHom u) (ModuleCat.ofHom v)).hom)
    comp {n _ _ c} p q u v := congr($((C n).comp (c := c) p q (ModuleCat.ofHom u) (ModuleCat.ofHom v)).hom)
    rank {n} _ _ _ _ _ _ u p q := congrArg (· / _) ((C n).rank p q u)
    scalar {n a b _} p _ l := congr($(((C n).comp p p (𝟙 _) _).trans (congrArg (_ ≫ ·) ((C n).scalar p l))).hom)
    hom {n _} u := .ofHom ((C n).hom u.toHom)
    app {n _} u _ p _ := congr($(((congrArg (_ ≫ ·) ((M n).act_one _)).trans (Category.comp_id _)).trans ((C n).app u.toHom p)).hom) }

end FormsAsCovers.Summit.Products

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit Model Model.Over

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {L : Lin} [World L] [Arith L]

structure Settled (i : Op (Grand.Far.Const L) →ₒ X.k) (κ : Cardinal.{0}) (E : Products.Lat.Stage F) where
  K : Type
  [field : OpField K]
  [algebra : Algebra ℚ K]
  e : X.k →ₒ K
  large : Yoneda.IsLarge (e.comp i)
  swaps : Lift.Swaps κ (.id K)
  Z : ι → Upon X e
  M (n) : (Z n).base.flat.Mod H
  tame : F.IsTame E.unit M
  taut (n) : IsTaut (M n)
  copy : Products.Lat.Copy E ⟨_, _, M, E.pos, tame⟩

attribute [instance] Settled.field Settled.algebra

abbrev Settled.stage {i : Op (Grand.Far.Const L) →ₒ X.k} {κ} {E : Products.Lat.Stage F} (S : Settled i κ E) : Products.Lat.Stage F := ⟨_, _, S.M, E.pos, S.tame⟩

theorem nonempty_settled (final : IsFinal X.k) (above : ∀ n, ∃ δ > (0 : ℝ), δ • H.1 ≤ F.deg 1 n) (i : Op (Grand.Far.Const L) →ₒ X.k) (κ) (E : Products.Lat.Stage F) :
    Nonempty (Settled i κ E) := by
  obtain ⟨R, _, e, h⟩ := exists_common final above fun _ : Unit => E
  obtain ⟨K, _, j, large, swaps⟩ := exists_roomy (e.comp i) κ
  let _ := algebraAlong ℚ (j.comp e)
  obtain ⟨Z, M, tame, ⟨c⟩⟩ := h j ()
  obtain ⟨N, t, ⟨c'⟩, taut⟩ := Products.Lat.Stage.exists_taut ⟨_, _, M, E.pos, tame⟩
  exact ⟨⟨K, j.comp e, large, swaps, Z, N, t, taut, c.trans c'⟩⟩

end FormsAsCovers.Summit.Prime
