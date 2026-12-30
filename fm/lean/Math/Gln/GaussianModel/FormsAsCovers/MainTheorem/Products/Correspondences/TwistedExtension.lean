import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Correspondences.Defs

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Products

open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Model Model.Over
open Transport (mapRank)

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {M N Q : GrMod 𝒜 (ModuleCat.{0} R)}

def Extends (f : M ⟶ N) : Prop := ∀ {t} (g : M ⟶ M.twist t), ∃ g' : N ⟶ N.twist t, f ≫ g' = g ≫ (GrMod.twistF 𝒜 _ t).map f

theorem Extends.comp {f : M ⟶ N} {f' : N ⟶ Q} (h : Extends f) (k : Extends f') : Extends (f ≫ f') := fun g =>
  let ⟨u, a⟩ := h g; (k u).imp fun v b => by rw [Category.assoc, b, reassoc_of% a]; rfl

attribute [local instance] HasDerivedCategory.standard in
open HomologicalComplex in
theorem extends_saturation {K : GradedComplex 𝒜 R} (u : (single _ (.up ℤ) 0).obj M ⟶ K) (i : Serre.IsoMod (𝔸.torsion R) u) (s : ∀ a, 𝔸.Saturated K a) :
    Extends ((singleObjHomologySelfIso (.up ℤ) 0 M).inv ≫ homologyMap u 0) := fun {t} g => by
  let T := GrMod.twistF 𝒜 (ModuleCat.{0} R) t
  let e := singleObjHomologySelfIso (.up ℤ) 0 M
  let m := ((singleMapHomologicalComplex T (.up ℤ) 0).app M).symm
  let τ : T.mapHomologicalComplex (.up ℤ) ⋙ homologyFunctor _ _ 0 ≅ homologyFunctor _ _ 0 ⋙ T :=
    Functor.isoWhiskerLeft (shortComplexFunctor _ _ 0) (ShortComplex.homologyFunctorIso T)
  let α := (singleObjHomologySelfIso (.up ℤ) 0 (T.obj M)).symm ≪≫ (homologyFunctor _ _ 0).mapIso m ≪≫ τ.app _
  let v := (single _ (.up ℤ) 0).map (g ≫ T.map e.inv ≫ α.inv) ≫ m.hom ≫ (T.mapHomologicalComplex _).map u
  obtain ⟨k, h⟩ := (𝔸.isLocal_of_trW ((Serre.trW_Q u).2 i) _ (Axes.loc_of_saturated fun a => (Axes.saturated_twist (g := t)).2 (s _))).2 (DerivedCategory.Q.map v)
  let F := DerivedCategory.homologyFunctorFactors (GrMod 𝒜 (ModuleCat.{0} R)) 0
  obtain ⟨w, h⟩ : ∃ w, homologyMap u 0 ≫ w = homologyMap v 0 := ⟨F.inv.app _ ≫ (DerivedCategory.homologyFunctor _ 0).map k ≫ F.hom.app _,
    (F.inv.naturality_assoc u _).trans (by dsimp at h ⊢; rw [← Functor.map_comp_assoc, h]; exact NatIso.naturality_1 F v)⟩
  refine ⟨w ≫ τ.hom.app K, ?_⟩
  rw [Category.assoc, reassoc_of% h, homologyMap_comp, homologyMap_comp, Category.assoc, singleObjHomologySelfIso_inv_naturality_assoc, Category.assoc (homologyMap m.hom 0),
    show homologyMap ((T.mapHomologicalComplex _).map u) 0 ≫ τ.hom.app K = _ from τ.hom.naturality u]
  change g ≫ T.map e.inv ≫ (α.inv ≫ α.hom) ≫ T.map (homologyMap u 0) = _
  rw [α.inv_hom_id]; rfl

end

variable {P I : Type} [Divisors P] {d n₀ : ℕ} {X : Model P d} {Y Y' Y'' : X.Over} {H : (convex P).Convex} {M N Q : Y.Mod H} {M' : Y'.Mod H} {M'' : Y''.Mod H}

local notation "𝐡" => Tests.Space.polar H

theorem extends_hull [∀ a, IsLat Y.C (N.obj a)] (f : M ⟶ Q) (k : Q ⟶ N) (emb : Embeds Q) (iso : ∀ a : Deg H, IsConvex a.1 → IsIso ((f ≫ k).app a))
    (dense : ∀ a, Rk ⊤ ((f ≫ k).app a).hom.range = 0) : Extends (f ≫ k) := fun {t} g => by
  have (a : Deg H) : ∃ u : N.obj a →ₗ[Y.Cᵐᵒᵖ] N.obj (a + t), ∀ v, u ((f ≫ k).app a v) = (f ≫ k).app _ (g.app a v) := by
    have le : ((f ≫ k).app a).hom.ker ≤ (g.app a ≫ (f ≫ k).app _).hom.ker := fun v z => by
      obtain ⟨n, c, c'⟩ := ((Tests.Space.eventually_convex a).and (Tests.Space.eventually_convex (a + t))).exists
      refine (congrArg (k.app _) ((injective_iff_map_eq_zero _).1 (emb (a + t) n c') (f.app _ (g.app a v)) (funext fun i => ?_))).trans (map_zero _)
      have : M.act a (n • 𝐡 + a) ((Y.all.axes H).x i ^ n) v = 0 := (injective_iff_map_eq_zero ((f ≫ k).app _).hom).1 ((ConcreteCategory.isIso_iff_bijective _).1 (iso _ c)).1 _
        (congr($((f ≫ k).comm a _ _) v).trans ((congrArg (N.act _ _ _) z).trans (map_zero _)))
      change Q.act (a + t) (n • 𝐡 + (a + t)) _ _ = 0
      rw [← add_assoc]
      exact congr($((g ≫ (GrMod.twistF _ _ t).map f).comm a _ _) v).symm.trans ((congrArg ((g ≫ (GrMod.twistF _ _ t).map f).app _) this).trans (map_zero _))
    obtain ⟨u, e⟩ := Free.exists_extension (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ ((f ≫ k).app a).hom le_rfl le_rfl)) (Submodule.liftQ _ _ le)
      (map_sub _) fun _ _ => LinearMap.map_smul ..
    exact ⟨u, fun v => e (Submodule.Quotient.mk v)⟩
  choose u e using this
  generalize f ≫ k = j at *
  refine ⟨⟨fun a => ModuleCat.ofHom (u a), fun a b x => ModuleCat.hom_ext (sub_eq_zero.1 (LinearMap.ker_eq_top.1 (top_unique (eq_zero_of_null (dense a) ?_))))⟩,
    GrMod.hom_ext fun a => ModuleCat.hom_ext (LinearMap.ext (e a))⟩
  rintro _ ⟨v, rfl⟩
  exact sub_eq_zero.2 (congr(u b ($(j.comm a b x) v)).symm.trans ((e b _).trans (congr($((g ≫ (GrMod.twistF _ _ t).map j).comm a b x) v).trans
    (congrArg (N.act _ _ x) (e a v).symm))))

theorem exists_tidy (E : Y.Sheaf H) : ∃ (N : Y.Mod H) (f : E.M ⟶ N), Extends f ∧ E.IsTidy f := by
  obtain ⟨M, f, ext, i, old, thick⟩ : ∃ (N : Y.Mod H) (f : E.M ⟶ N), Extends f ∧ (∀ a : Deg H, IsConvex a.1 → IsIso (f.app a)) ∧ (∀ a, elen (N.obj a) ≠ ⊤) ∧
      AreUniformlyThick tripleUltrafilter.1 fun _ => N := by
    have i := (Y.all.axes H).isoMod_toCech ((HomologicalComplex.single _ (.up ℤ) 0).obj E.M)
    have s := (Y.all.axes H).saturated_cech ((HomologicalComplex.single _ (.up ℤ) 0).obj E.M)
    generalize ((Y.all.axes H).toCech Y.Cᵐᵒᵖ).app _ = u at i
    have : IsIso (((Y.all.axes H).Q _).map u) := (Axes.isIso_Q_iff _).2 fun j => (i j).imp Axes.negligible_of_torsion Axes.negligible_of_torsion
    refine ⟨_, _, extends_saturation u i s, fun a c => ?_, E.isThickCx.areThick (@asIso _ _ _ _ _ this) s 0 _⟩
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
    iso, fun {h} c => ⟨plain, fun a ε p => ?_, ?_⟩, ?_, fun z => Kills.quot (emb.kills fun a b c l => ?_) plain k (null · |>.2)⟩
  · obtain ⟨n, c⟩ := (Tests.Space.eventually_convex a).exists
    filter_upwards [E.eventually_kernels (v := 𝐡) (ε := ε / (d + 1)) c H.2 (by positivity), eventually_mem_nhdsWithin] with δ thin z s m u
    have := sub_le_iff_le_add'.2 (thin.of_iso (f ≫ g) (two _ c) (two _ (isConvex_add c (le_of_lt z) rfl)) s m u)
    rw [same.dim, same.reach]
    linarith [emb.ker_le (v := δ • 𝐡) fin c s, (le_div_iff₀' (by positivity)).1 this]
  · obtain ⟨_, f', t⟩ := E.exists_tidy
    rw [dim_of_iso _ (iso h c), ← dim_of_iso _ (t.iso h c)]
    refine (t.steady c).dim.congr' (eventually_mem_nhdsWithin.mono fun δ z => ?_)
    have c := isConvex_add c (le_of_lt z) rfl
    exact (dim_of_iso _ (t.iso _ c)).trans (dim_of_iso _ (iso _ c)).symm
  · simpa only [AreUniformlyThick, loss_eq (plain.isOver _).finite (plain.isOver _).finite, loss_eq (fin _) (fin _), same.dim, same.reach, _root_.one_mul] using emb.areThick fin g old onto j thick
  · have := two a c
    rw [← cancel_epi ((f ≫ g).app a), ← (f ≫ g).comm, ← Over.mul, z a b l, Limits.zero_comp, Limits.comp_zero]

def Copy.ofUltra {𝒰 : Ultrafilter I} (L : Transport.Ultra n₀ 𝒰 M M') : Copy n₀ M M' where
  map a b := (L.lim a b).comp (Pi.constAddMonoidHom ..)
  comp _ _ _ _ := L.comp ..
  rank _ _ u := tendsto_nhds_unique (L.rank fun _ => u) tendsto_const_nhds
  scalar _ := L.scalar
  hom g := (L.twist fun _ => g).choose
  app g _ := (L.twist fun _ => g).choose_spec _

theorem Copy.ofUltra_app {𝒰 : Ultrafilter I} (L : Transport.Ultra n₀ 𝒰 M M') {t} (g : M ⟶ M.twist t) (a) :
    ((ofUltra L).hom g).app a = L.lim a (a + t) fun _ => g.app a := (L.twist fun _ => g).choose_spec _

def Copy.trans (C : Copy n₀ M M') (D : Copy n₀ M' M'') : Copy n₀ M M'' where
  map a b := (D.map a b).comp (C.map a b)
  comp p q u v := (congrArg (D.map _ _) (C.comp p q u v)).trans (D.comp p q ..)
  rank p q u := (D.rank p q _).trans (C.rank p q u)
  scalar p l := (congrArg (D.map _ _) (C.scalar p l)).trans (D.scalar p l)
  hom g := D.hom (C.hom g)
  app g p := (D.app _ p).trans (congrArg _ (C.app g p))

theorem Extends.exists_copy {f : M ⟶ N} (h : Extends f) (iso : ∀ a : Deg H, IsConvex a.1 → IsIso (f.app a)) :
    ∃ C : Copy n₀ M N, ∀ (a b : Deg H) u, IsConvex a.1 → f.app a ≫ C.map a b u = u ≫ f.app b := by
  have (a : Deg H) (c : IsConvex a.1) := (iso a c).out
  have _ (a) : Nonempty (N.obj a ⟶ M.obj a) := ⟨0⟩
  choose! g left right using this
  refine ⟨⟨fun a b => .mk' (g a ≫ · ≫ f.app b) (by simp), fun _ c u v => by simp [reassoc_of% left _ c], fun {_ _ _ _ a b} p q u => congrArg ENNReal.toReal ?_,
    fun c _ => by simp [Over.mul, f.comm, reassoc_of% right _ c], fun u => (h u).choose, fun {t a} u c => ?_⟩, fun a b u c => by simp [reassoc_of% left _ c]⟩
  · have inj : (LinearMap.piMap fun j => (f.app (b j)).hom).ker = ⊥ :=
      LinearMap.ker_eq_bot.2 (.piMap fun j => ((ConcreteCategory.isIso_iff_bijective _).1 (iso _ (q j))).1)
    have onto : (LinearMap.piMap fun i => (g (a i)).hom).range = ⊤ := LinearMap.range_eq_top.2 (.piMap fun i v => ⟨_, congr($(left _ (p i)) v)⟩)
    rw [← inj, ← Rk.map_bot, ← LinearMap.range_comp_of_range_eq_top _ onto, ← LinearMap.range_comp]
    congr 2; exact LinearMap.ext fun v => funext fun j => by simp
  · exact ((reassoc_of% right a c) _).symm.trans (congrArg (g a ≫ ·.app a) (h u).choose_spec)

end FormsAsCovers.Summit.Products
