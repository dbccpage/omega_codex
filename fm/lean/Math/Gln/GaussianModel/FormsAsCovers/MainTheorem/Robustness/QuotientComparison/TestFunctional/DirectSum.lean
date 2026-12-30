import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.ModuleSequence

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor irreg)
open scoped ENNReal NNReal
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r K : ℕ} {𝔸 : Axes 𝒜 r} {η δ : ℝ} [Module ℝ G]

section
variable {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (V W : GrMod 𝒜 (ModuleCat.{0} R)) {M N : GrMod 𝒜 (Spaces R)} {κ : Kind 𝒜} {h a : G} {Q Q' : 𝔸.Mod R}

abbrev plus : GrMod 𝒜 (ModuleCat.{0} R) := .mk' (fun a => .of R (V.obj a × W.obj a)) (fun a b x _ => ModuleCat.ofHom ((V.act a b x).hom.prodMap (W.act a b x).hom))
  (fun _ _ _ _ _ _ => by simp only [map_add]; rfl) (fun _ _ => by simp only [GrMod.act_one]; rfl) fun _ _ _ _ _ m _ _ => by rw [act_comp V m, act_comp W m]; rfl

theorem gauge_prodMap {A A' C C' : Type} [AddCommGroup A] [AddCommGroup A'] [AddCommGroup C] [AddCommGroup C'] [Module R A] [Module R A'] [Module R C] [Module R C'] (f : A →ₗ[R] C)
    (g : A' →ₗ[R] C') : 𝔤 (f.prodMap g).range ⊥ = 𝔤 f.range ⊥ + 𝔤 g.range ⊥ := by rw [LinearMap.range_prodMap, ← Submodule.prod_bot, QuaternionForms.Gauge.prod]

theorem matrix_plus {α β : Type} [Fintype α] (a : α → G) (b : β → G) {s : α → β → B} (m : ∀ i j, s i j ∈ 𝒜 (b j - a i)) :
    𝔤 (matrix (plus V W) a b s).range ⊥ = 𝔤 (matrix V a b s).range ⊥ + 𝔤 (matrix W a b s).range ⊥ := by
  let J {α : Type} (a : α → G) : (∀ i, (plus V W).obj (a i)) ≃ₗ[R] (∀ i, V.obj (a i)) × ∀ i, W.obj (a i) :=
    { Equiv.arrowProdEquivProdArrow α (V.obj <| a ·) (W.obj <| a ·) with map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have : (J b).1 ∘ₗ matrix (plus V W) a b s = (matrix V a b s).prodMap (matrix W a b s) ∘ₗ (J a).1 := LinearMap.ext fun v => by
    ext j <;> simp [J, matrix, DirectSum.decompose_of_mem_same 𝒜 (m _ _), Prod.fst_sum, Prod.snd_sum]
  rw [← QuaternionForms.Gauge.map_eq _ (f := (J b).1) (J b).injective, ← LinearMap.range_comp, this, LinearEquiv.range_comp, Submodule.map_bot, gauge_prodMap]

variable {V W}

theorem Casts.plus (x : Casts V ((rowModuleFunctor R 𝒜).obj M) κ h K η) (y : Casts W ((rowModuleFunctor R 𝒜).obj N) κ h K δ) : Casts (plus V W) ((rowModuleFunctor R 𝒜).obj (M ⊞ N)) κ h K (η + δ) := by
  obtain ⟨⟨f, k⟩, g, l⟩ := And.intro x.near y.near
  have length (a) : elen ((Generic.plus V W).obj a) = elen (V.obj a) + elen (W.obj a) := by
    rw [elen_eq_top_bot, elen_eq_top_bot, elen_eq_top_bot, ← QuaternionForms.Gauge.prod, Submodule.prod_top, Submodule.prod_bot]
  let T := rowModuleFunctor R 𝒜
  let F := f.comp (.of (T.map (biprod.inl : M ⟶ M ⊞ N))); let F' := g.comp (.of (T.map (biprod.inr : N ⟶ M ⊞ N)))
  let u (a) : (Generic.plus V W).obj (Subtype.val a) ⟶ _ := ModuleCat.ofHom ((F.app a).hom.coprod (F'.app a).hom)
  have big (a) : erank (f.app a) + erank (g.app a) ≤ erank (u a) := by
    let E := GrMod.eval 𝒜 _ a.1 ⋙ (isFinite R).ι ⋙ Frame.points R
    have e {A C D} (p : A ⟶ C) (q : C ⟶ D) v : (E.map q).hom ((E.map p).hom v) = (E.map (p ≫ q)).hom v := by rw [E.map_comp]; rfl
    refine le_trans (le_of_eq ?_) (imageLength_comp_le_left (u a) (ModuleCat.ofHom ((E.map biprod.fst).hom.prod (E.map biprod.snd).hom)))
    rw [erank_gauge, erank_gauge, erank_gauge, ← gauge_prodMap]
    refine congrArg (fun f : _ →ₗ[R] _ => 𝔤 f.range ⊥) (LinearMap.ext fun v => ?_)
    change _ = ((E.map biprod.fst).hom ((E.map biprod.inl).hom (f.app a v.1) + (E.map biprod.inr).hom (g.app a v.2)),
      (E.map biprod.snd).hom ((E.map biprod.inl).hom (f.app a v.1) + (E.map biprod.inr).hom (g.app a v.2)))
    simp only [map_add, e, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd, E.map_id, E.map_zero]
    exact Prod.ext (add_zero _).symm (zero_add _).symm
  refine ⟨fun m => (length _).trans_ne (ENNReal.add_ne_top.2 ⟨x.finite m, y.finite m⟩), ⟨u, fun a b s m => ?_⟩, fun n m => le_trans ?_ (add_le_add (k n m) (l n m))⟩
  · rw [GrMod.mk'_act m]
    exact ModuleCat.hom_ext (LinearMap.ext fun v => (congrArg₂ (· + ·) congr($(F.comm a b m) v.1) congr($(F'.comm a b m) v.2)).trans (map_add ((T.obj _).act a b s).hom ..).symm)
  have p := x.finite (rung (κ := κ) (h := h) m).2; have q := y.finite (rung (κ := κ) (h := h) m).2
  have := ENNReal.toReal_mono (ne_top_of_le_ne_top ((length _).trans_ne (ENNReal.add_ne_top.2 ⟨p, q⟩)) (imageLength_le_src _)) (big (rung m))
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top p (imageLength_le_src _)) (ne_top_of_le_ne_top q (imageLength_le_src _))] at this
  rw [error, error, error, length, ENNReal.toReal_add p q]
  have e (M : GrMod 𝒜 (Spaces R)) : (elen (((rowModuleFunctor R 𝒜).obj M).obj (n • h))).toReal = len (M.obj (n • h)) := by rw [Frame.length_gradedPoints_obj, ENNReal.toReal_ofReal (len_nonneg _)]
  have key {a b c x y u v w : ℝ} (e : c = a + b) (l : u + v ≤ w) : x + y + c - 2 * w ≤ x + a - 2 * u + (y + b - 2 * v) := by linarith only [e, l]
  exact key ((e _).trans ((Rate.Fast.len_sum M N _).trans (congrArg₂ _ (e M) (e N)).symm)) this

theorem inverts_plus (x : κ.Inverts M a) (y : κ.Inverts N a) : κ.Inverts (M ⊞ N) a := fun z m => by
  have := x z m; have := y z m
  have total (a) : (biprod.fst : M ⊞ N ⟶ _).app a ≫ (biprod.inl : _ ⟶ M ⊞ N).app a + (biprod.snd : M ⊞ N ⟶ _).app a ≫ (biprod.inr : _ ⟶ M ⊞ N).app a = 𝟙 _ :=
    GrMod.congr_app biprod.total a
  refine ⟨(biprod.fst : M ⊞ N ⟶ _).app a ≫ inv (M.act (a - z.g) a z.x) ≫ (biprod.inl : _ ⟶ M ⊞ N).app _ +
    (biprod.snd : M ⊞ N ⟶ _).app a ≫ inv (N.act (a - z.g) a z.x) ≫ (biprod.inr : _ ⟶ M ⊞ N).app _, ?_, ?_⟩
  · rw [Preadditive.comp_add, reassoc_of% (biprod.fst : M ⊞ N ⟶ _).comm, reassoc_of% (biprod.snd : M ⊞ N ⟶ _).comm, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc, total]
  simp only [Preadditive.add_comp, Category.assoc]
  rw [← (biprod.inl : _ ⟶ M ⊞ N).comm, ← (biprod.inr : _ ⟶ M ⊞ N).comm, IsIso.inv_hom_id_assoc, IsIso.inv_hom_id_assoc, total]

theorem IsNear.plus (x : IsNear κ h K M Q η) (y : IsNear κ h K N Q' δ) : IsNear κ h K (M ⊞ N) (Q ⊞ Q') (η + δ) := by
  obtain ⟨⟨Z, u, v, k⟩, Z', u', v', l⟩ := And.intro x.roof y.roof
  let F : 𝔸.Mod R ⥤ GrMod 𝒜 (Spaces R) := { obj := coh 0, map := cohMap, map_id _ := cohMap_id .., map_comp _ _ := cohMap_comp .. }
  have : F.Additive := ⟨cohMap_add ..⟩
  have e : coh 0 (Q ⊞ Q') ≅ coh 0 Q ⊞ coh 0 Q' := have := preservesBinaryBiproducts_of_preservesBiproducts F; F.mapBiprod Q Q'
  have err {A A' C C' : GrMod 𝒜 (Spaces R)} (f : A ⟶ C) (g : A' ⟶ C') (a) : isoError ((biprod.map f g).app a) ≤ isoError (f.app a) + isoError (g.app a) := by
    simp only [isoError_eq, Rate.Fast.len_sum]; linarith [Rate.Fast.rank_sum f g a]
  refine ⟨x.has.sum y.has, NearCommonModule.iso e.symm ⟨Z ⊞ Z', biprod.map u u', biprod.map v v', fun n m => ⟨⟨inverts_plus (k n m).1.1 (l n m).1.1, inverts_plus (k n m).1.2.1 (l n m).1.2.1,
    inverts_plus (k n m).1.2.2 (l n m).1.2.2⟩, (err ..).trans (add_le_add (k n m).2.1 (l n m).2.1), (err ..).trans (add_le_add (k n m).2.2 (l n m).2.2)⟩⟩, fun n m => ?_⟩
  have p := x.irreg n m; have q := y.irreg n m
  have : len ((coh 0 (Q ⊞ Q')).obj (n • h)) = _ := (len_congr ((GrMod.eval _ _ (n • h)).mapIso e)).trans (Rate.Fast.len_sum ..)
  unfold Frame.irreg at p q ⊢
  linarith [(isSize_row (n • h)).le_add (.biprod Q Q')]

end

theorem Scale.Reads.plus [NeZero r] {ι : Type} {A : Rich 𝔸} {D : Scale ι A} {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)]
    {V W : ∀ i, GrMod 𝒜 (ModuleCat.{0} (R i))} {x y} (h : D.Reads η V x) (k : D.Reads δ W y) : D.Reads (η + δ) (fun i => plus (V i) (W i)) (x + y) := by
  obtain ⟨⟨M, Q, deep, near⟩, N, Q', deep', near'⟩ := And.intro h k
  refine ⟨fun i => M i ⊞ N i, fun i => Q i ⊞ Q' i, fun ε p => ?_, (near.and near').mono fun i ⟨a, b⟩ => ⟨a.1.plus b.1, a.2.1.plus b.2.1,
    ((D.natural i).add (.biprod ..) a.2.1.has (a.2.1.has.sum b.2.1.has) b.2.1.has).trans (congrArg₂ _ a.2.2 b.2.2)⟩⟩
  filter_upwards [deep _ (half_pos p), deep' _ (half_pos p), self_mem_nhdsWithin] with θ a b (z : 0 < θ)
  filter_upwards [a, b] with i a b using ⟨a.1.sum b.1, (Kind.gauge_le z.le fun _ m => m.le_add (.biprod (Q i) (Q' i))).trans ((add_le_add a.2 b.2).trans_eq (add_halves ε))⟩

theorem error_comp_le {R : Type} [Ring R] [BigLength R] {A C E : ModuleCat.{0} R} (f : A ⟶ C) (g : C ⟶ E) (a : elen A ≠ ∞) (c : elen C ≠ ∞) : error (f ≫ g) ≤ error f + error g := by
  have key : erank f + erank g ≤ erank (f ≫ g) + elen C := by
    rw [erank_gauge, erank_gauge, erank_gauge, elen_eq_top_bot, ← QuaternionForms.Gauge.map_add_ker _ g.hom f.hom.range, ← QuaternionForms.Gauge.range_add_ker _ g.hom, ModuleCat.hom_comp, LinearMap.range_comp,
      add_assoc, add_comm _ (𝔤 g.hom.range ⊥)]
    gcongr; exact inf_le_right
  have fin := ne_top_of_le_ne_top a (imageLength_le_src (f ≫ g))
  replace key := ENNReal.toReal_le_add key fin c
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top a (imageLength_le_src _)) (ne_top_of_le_ne_top c (imageLength_le_src _))] at key
  simp only [error]; linarith only [key]

theorem Scale.Reads.pull [NeZero r] {ι : Type} {A : Rich 𝔸} {D : Scale ι A} {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)]
    {V W : ∀ i, GrMod 𝒜 (ModuleCat.{0} (R i))} {x} (h : D.Reads η V x) (pos : 0 ≤ δ) (k : ∀ᶠ i in D.𝒰, Casts (W i) (V i) (D.κ i) (D.h i) (reach r) δ) : D.Reads (δ + η) W x := by
  obtain ⟨M, Q, deep, near⟩ := h
  have le := le_add_of_nonneg_left (a := η) pos
  refine ⟨M, Q, deep, ?_⟩
  filter_upwards [near, k] with i ⟨⟨c, g, y⟩, n, e⟩ ⟨a, f, z⟩
  exact ⟨⟨a, f.comp g, fun n m => (error_comp_le (f.app (rung m)) (g.app (rung m)) (a (rung m).2) (c (rung m).2)).trans (add_le_add (z n m) (y n m))⟩,
    ⟨n.has, n.roof.mono le, fun j m => (n.irreg j m).trans le⟩, e⟩

end FormsAsCovers.Summit.Generic
