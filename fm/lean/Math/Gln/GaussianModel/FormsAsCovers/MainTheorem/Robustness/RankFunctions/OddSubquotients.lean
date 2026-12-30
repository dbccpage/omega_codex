import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.RankPullback
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.UniquenessPositiveRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.OddSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.GroundRingLattices

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport Set
open Transport.Frame (rowModuleFunctor)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Summit.Near (EvenSiteBaseChange)
open Products.Rough (HasLengths ex dm ex_mono constants sharp isSharp_sharp submoduleKoszulLength hilbert shift IsSlim convex_of convex_add convex_smul)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {N K : ℕ} {η : ℝ}

open QuaternionForms GaussianFoundations.Laurent Tests.Filtration MulOpposite
open GenericFibreTheory.Rational (Spaces)
open Robustness.Unique (cls)
open Grand.Variety (ev exists_move_on Rk_image_le)
open Robustness.Covers (pullRing)
open Diagonal.PartialClassEmbedding (groundMap)
open Products.Rough (IsNear hom_act)

section
variable {H : (convex P).Convex} {R : Type} [OpField R] {M M' M'' : GrMod (Y.all.deg H) (ModuleCat.{0} Rᵐᵒᵖ)}

theorem exists_lift (f : M ⟶ M'') (g : M' ⟶ M'') (inj : ∀ a, Function.Injective (g.app a).hom) (le : ∀ a x, f.app a x ∈ (g.app a).hom.range) :
    ∃ q : M ⟶ M', ∀ a x, g.app a (q.app a x) = f.app a x := by
  let q a := (LinearEquiv.ofInjective _ (inj a)).symm.toLinearMap ∘ₗ (f.app a).hom.codRestrict _ (le a)
  have e a x : g.app a (q a x) = f.app a x := LinearEquiv.ofInjective_symm_apply (h := inj a) ..
  exact ⟨⟨(ModuleCat.ofHom <| q ·), fun a b s => ModuleCat.hom_ext (LinearMap.ext fun x => inj b ((e ..).trans ((hom_act f s x).trans ((congrArg _ (e a x).symm).trans (hom_act g s _).symm))))⟩, e⟩

theorem injective_gradedPoints_map_of_mono {T U : GrMod (Y.all.deg H) (Spaces Rᵐᵒᵖ)} (f : T ⟶ U) (a) (_ : Mono (f.app a)) : Function.Injective (((rowModuleFunctor _ _).map f).app a).hom :=
  (Transport.Frame.small _).injective.comp (.comp (g := Transport.Frame.postcomp _) (fun _ _ => (cancel_mono ((ObjectProperty.ι _).map (f.app a))).1) (Transport.Frame.small _).symm.injective)

theorem act_of_kills {M : Y.Mod H} {z : Deg H} (k : Summit.Model.Over.Kills M z) (a b) : M.act a b (Y.all.of z 1) = 0 := by
  by_cases e : z + a = b; swap; exact GrMod.act_of_ne _ (of_mem ..) e
  obtain rfl := eq_sub_of_add_eq e
  exact k a b (by simp)

variable [HasLengths M] [HasLengths M']

theorem defect_spaces_eq_defect_top (𝔸 : Axes (Y.all.deg H) d) (a) : Ranks.koszulHomologyLength₃ 𝔸 (spaces M) a = submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules M) a := (flaw_spaces_le_flaw_top ..).antisymm <| by
  obtain ⟨f, null⟩ := exists_null M
  have x := Products.Rough.abs_submoduleKoszulLength_sub_le_sum (z := 𝔸.cen) (e := 𝔸.h) (le_top : Products.GradedSubmodules.map f ⊤ ≤ _) a
  have y := Products.Rough.abs_submoduleKoszulLength_sub_le_sum (z := 𝔸.cen) (e := 𝔸.h) (bot_le : _ ≤ Products.Rough.pre f ⊥) a
  rw [Finset.sum_eq_zero fun T _ => by exact (congrArg (ex ⊤) (Submodule.map_top _)).trans (congrArg ENNReal.toReal (null _).2), Products.Rough.koszulDefect_top_rowModule] at x
  rw [Finset.sum_eq_zero fun T _ => by exact congrArg ENNReal.toReal (null _).1, Products.Rough.submoduleKoszulLength_bot] at y
  have z := Products.Rough.submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem f ⊤ a
  rw [top_inf_eq] at z
  linarith only [abs_le.1 x, abs_le.1 y, z]

theorem isoError_null (f : M ⟶ M') {a} (x : Rk (f.app a).hom.ker ⊥ = 0) (y : Rk ⊤ (f.app a).hom.range = 0) : isoError ((onSpaces f).app a) ≤ 0 := by
  rw [isoError_eq, len_spaces, len_spaces, rank_onSpaces]
  linarith only [Products.Rough.dim_range_eq_sub_dim_ker (f.app a).hom, Products.Rough.ex_of_le (le_top (a := (f.app a).hom.range)), show dm (f.app a).hom.ker = 0 from congrArg ENNReal.toReal x,
    show ex ⊤ (f.app a).hom.range = 0 from congrArg ENNReal.toReal y]

abbrev shortOf (Z : Products.GradedSubmodules M) : ShortComplex (GrMod (Y.all.deg H) (Spaces Rᵐᵒᵖ)) := ⟨onSpaces (M := Products.GradedSubmodules.mod Z) (Products.GradedSubmodules.incl Z), onSpaces (Products.GradedSubmodules.proj Z),
  (Rate.Fast.toSpaces.map_comp ..).symm.trans ((Rate.Fast.toSpaces.congr_map (ObjectProperty.hom_ext _ (GrMod.hom_ext fun a => ModuleCat.hom_ext
    (LinearMap.ext fun v : Z.1 a => (Submodule.Quotient.mk_eq_zero (Z.1 a)).2 v.2)))).trans (Functor.map_zero ..))⟩

open Limits in
theorem shortExact_of_rank {S : ShortComplex (Spaces Rᵐᵒᵖ)} (x : RamanujanBound.rank S.f = len S.X₁) (y : RamanujanBound.rank S.g = len S.X₃) (z : len S.X₂ = len S.X₁ + len S.X₃) : S.ShortExact :=
  .mk' (S.exact_iff_epi_kernel_lift.2 ((epi_iff_rank _).2 (by rw [← rank_comp_mono _ (kernel.ι S.g), kernel.lift_ι]; linarith only [x, y, z, len_kernel S.g])))
    ((mono_iff_rank _).2 x) ((epi_iff_rank _).2 y)

theorem shortOf_exact (Z : Products.GradedSubmodules M) : (shortOf Z).ShortExact := (GrMod.shortExact_iff _).2 fun a => shortExact_of_rank
  ((rank_onSpaces _).trans ((Compare.dim_range_of_injective Subtype.val_injective).trans len_spaces.symm))
  ((rank_onSpaces _).trans ((congrArg dm (Z.1 a).range_mkQ).trans (len_spaces (M := Products.GradedSubmodules.quot Z)).symm)) <| by
    change len ((spaces M).obj a) = len ((spaces (Products.GradedSubmodules.mod Z)).obj a) + len ((spaces (Products.GradedSubmodules.quot Z)).obj a)
    rw [len_spaces, len_spaces, len_spaces]
    exact (eq_add_of_sub_eq' (Products.Rough.ex_of_le (le_top (a := Z.1 a))).symm).trans
      (congrArg₂ _ (Products.Rough.length_top_subtype _).symm (congrArg ENNReal.toReal (Rk.top_bot_quotient _)).symm)

end

section
variable {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange X.self} {J : Site ↪ Site} {γ : 𝔖} {h : Deg H} {B : ℝ}

variable (J γ) in
structure Grounds (F : 𝕋.base.Mod H) (M : GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)) where
  j (a : Deg H) : M.obj a ≃+ F.obj a
  smul {a : Deg H} (c : 𝕋.base.C) (v) : j a (op c • v) = op (γ • c) • j a v
  act {a b : Deg H} {s} : s ∈ X.self.all.sec ↑(b - a) → ∀ v, j b (M.act a b (X.self.all.of (b - a) s) v) = Summit.Model.Over.mul F a b (pullRing 𝕋.base J s) (j a v)

variable (N J γ h B) in
def IsOddFreeCover (F : 𝕋.base.Mod H) : Prop := ∃ (M : _) (g : Grounds J γ F M) (Γ : Bed H 𝕋) (ι : _), Γ.IsFree ∧ Γ.R.IsRowMatrixModel M ι ∧ (∀ x ∈ Icc (1 : ℝ) N, Γ.R.dim (x • h) ≤ B) ∧
  ∀ c : 𝕋.base.C, ∃ s ∈ 𝕋.base.all.sec 0, ∀ a v, ι a ((g.j a).symm (Summit.Model.Over.mul F a a ((moveHom J).compLeft ℕ s) (g.j a v))) = ev c • ι a v

variable (Y H J) in
abbrev onSites : Y.all.Map Y.all H H := ⟨.id _, (moveHom J).compLeft ℕ, fun {_ s} m =>
  let ⟨g, e⟩ := exists_move_on J (countable_range s); mem_of_eq_of_mem (funext fun n => e _ ⟨n, rfl⟩) (Y.hasSwaps.copy g m)⟩

theorem lies_onSites (x) : GaussianFoundations.Laurent.Lies (range J) (Y.all.value ((onSites Y H J).alg x)) := by
  obtain ⟨s, e⟩ : Y.all.value ((onSites Y H J).alg x) ∈ (onSites Y H J).ring.range := by
    induction x using DirectSum.Decomposition.inductionOn (Y.all.deg H) with
    | zero => simpa only [map_zero] using zero_mem _
    | add x y p q => simpa only [map_add] using add_mem p q
    | homogeneous x => rw [← of_value x.2, Map.alg_of _ (value_mem x.2), value_of ((onSites Y H J).mem (value_mem x.2))]; exact ⟨_, rfl⟩
  exact e ▸ lies_pi.2 fun n => (QuaternionForms.lies_move J (Nominal.lies (s n))).mono (image_subset_range ..)

theorem onSites_central (z) (m : z ∈ Subring.center Y.Ring) : (onSites Y H J).ring z = z := by
  obtain ⟨g, e⟩ := exists_move_on J (countable_range z)
  obtain ⟨θ, -, θ', -, i, k⟩ := Y.hasSwaps g z
  exact (show _ = g • z from funext fun n => e _ ⟨n, rfl⟩).trans (by rw [← k, Subring.mem_center_iff.1 m, mul_assoc, i, mul_one])

variable (X γ) in
abbrev renumber : Compare.Mover X := ⟨.id _, id, γ⁻¹⟩

variable (γ) in
abbrev toGround (T : GrMod (𝕋.base.all.deg H) (Spaces 𝕋.base.Cᵐᵒᵖ)) := (renumber X γ).moved.obj ((groundMap 𝕋.base H).res T)

variable {F : 𝕋.base.Mod H} [HasLengths F] {T U : GrMod (𝕋.base.all.deg H) (Spaces 𝕋.base.Cᵐᵒᵖ)}

variable (γ T) in
abbrev plain := (renumber X γ).obj ((rowModuleFunctor _ _).obj ((groundMap 𝕋.base H).res T))

variable (γ) in
abbrev plainMap (f : T ⟶ U) : plain γ T ⟶ plain γ U := (renumber X γ).map ((rowModuleFunctor _ _).map ((gradedRestrictionFunctor (groundMap 𝕋.base H)).map f))

theorem gradedPoints_res_act {X₀ : Summit.Model P d} {Y₀ : X₀.Over} {R : Type} [OpField R] (f : Y₀.all.Map Y.all H H) (M : GrMod (Y.all.deg H) (Spaces Rᵐᵒᵖ)) {a b : Deg H} {s} (m : s ∈ Y₀.all.sec ↑(b - a)) :
    ((rowModuleFunctor _ _).obj (f.res M)).act a b (Y₀.all.of (b - a) s) = ((rowModuleFunctor _ _).obj M).act (f.deg a) (f.deg b) (Y.all.of (f.deg b - f.deg a) (f.ring s)) :=
  (ObjectProperty.ι _ ⋙ Transport.Frame.points _).congr_map (f.res_act M m)

omit [HasLengths F] in
theorem Grounds.symm_smul {M a} (g : Grounds J γ F M) (c : 𝕋.base.Cᵐᵒᵖ) (x) : g.j a ((g.j a).symm (c • x)) = g.j a (op (γ⁻¹ • c.unop) • (g.j a).symm x) := by
  rw [g.smul, smul_inv_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, MulOpposite.op_unop]

omit [HasLengths F] in
theorem Grounds.rk_le {M a} (g : Grounds J γ F M) {U V : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)} {U' V' : Submodule 𝕋.base.Cᵐᵒᵖ (F.obj a)} (x : ∀ v ∈ U, g.j a v ∈ U') (y : ∀ v, g.j a v ∈ V' → v ∈ V) :
    Rk U V ≤ Rk U' V' :=
  (Rk.mono_left fun v m => Submodule.subset_span (by exact ⟨_, x v m, (g.j a).left_inv v⟩)).trans ((Rk_image_le (MulSemiringAction.toRingHom 𝔖 𝕋.base.C γ⁻¹) (g.j a).symm.toAddMonoidHom
    (fun c v => (g.j a).injective (g.symm_smul (op c) v)) U' (Y := V') fun v m => y _ (by simpa using m)).trans_eq (by rw [U'.span_eq]))

omit [HasLengths F] in
theorem Grounds.exists_hom {M M'} {F' : 𝕋.base.Mod H} (g : Grounds J γ F M) (g' : Grounds J γ F' M') (u : F ⟶ F') (null : ∀ a, Rk (u.app a).hom.ker ⊥ = 0 ∧ Rk ⊤ (u.app a).hom.range = 0) :
    ∃ v : M ⟶ M', ∀ a, (∀ x, g'.j a (v.app a x) = u.app a (g.j a x)) ∧ Rk (v.app a).hom.ker ⊥ = 0 ∧ Rk ⊤ (v.app a).hom.range = 0 := by
  obtain ⟨v, e⟩ : ∃ v : ∀ a, M.obj a →ₗ[𝕋.base.Cᵐᵒᵖ] M'.obj a, ∀ a x, g'.j a (v a x) = u.app a (g.j a x) :=
    ⟨fun a => ⟨⟨fun x => (g'.j a).symm (u.app a (g.j a x)), by simp⟩, fun c x => (g'.j a).injective (by induction c; simp [g.smul, g'.smul])⟩, fun a _ => (g'.j a).right_inv _⟩
  refine ⟨GrMod.homMk (ModuleCat.ofHom <| v ·) fun a b x m => ?_, fun a => ⟨e a, le_zero_iff.1 (le_trans ?_ (null a).1.le), le_zero_iff.1 (le_trans ?_ (null a).2.le)⟩⟩
  · rw [← of_value m]
    exact ModuleCat.hom_ext (LinearMap.ext fun y => (g'.j b).injective ((e ..).trans ((congrArg _ (g.act (value_mem m) y)).trans
      ((hom_act u ..).trans ((g'.act (value_mem m) _).trans (congrArg _ (e a y))).symm))))
  · exact g.rk_le (fun x (m : v a x = 0) => (e a x).symm.trans (by simp [m])) fun _ => (g.j a).map_eq_zero_iff.1
  exact g'.rk_le (fun _ _ => trivial) fun x ⟨y, k⟩ => ⟨(g.j a).symm y, (g'.j a).injective ((e ..).trans (by simpa using k))⟩

variable (J γ T) in
def plainGrounds : Grounds J γ ((rowModuleFunctor _ _).obj T) (plain γ ((onSites _ H J).res T)) where
  j _ := .refl _
  smul {a} c (v : ((rowModuleFunctor _ _).obj T).obj a) := congrArg (fun δ : 𝔖 => op (δ • c) • v) (inv_inv γ)
  act k v := by
    rw [(renumber X γ).act_obj k]
    exact congr($((gradedPoints_res_act (groundMap 𝕋.base H) _ k).trans (gradedPoints_res_act (onSites _ H J) T ((groundMap 𝕋.base H).mem k))).hom v)

omit [HasLengths F] in
theorem IsOddFreeCover.hasBed_of (bed : IsOddFreeCover N J γ h B F) {F' : 𝕋.base.Mod H} {V T U W} [HasLengths U] (g' : Grounds J γ F' V) (u : F ⟶ F')
    (null : ∀ a, Rk (u.app a).hom.ker ⊥ = 0 ∧ Rk ⊤ (u.app a).hom.range = 0) (f : T ⟶ V) (p : T ⟶ U) (inj : ∀ a, Function.Injective (f.app a).hom) (onto : ∀ a, Rk ⊤ (p.app a).hom.range = 0)
    (stable : ∀ a, ∀ s ∈ 𝕋.base.all.sec 0, ∀ y, ∃ z, g'.j a (f.app a z) = Summit.Model.Over.mul F' a a ((moveHom J).compLeft ℕ s) (g'.j a (f.app a y))) (eq : spaces U = W) :
    HasFreeCover (𝕋 := 𝕋) N h B W := by
  subst eq
  obtain ⟨M, g, Γ, ι, free, of, bdd, const⟩ := bed
  obtain ⟨v, k⟩ := g.exists_hom g' u null
  obtain ⟨w, dense⟩ := exists_unit U
  let A := Products.Rough.pre v (Products.GradedSubmodules.map f ⊤)
  obtain ⟨q, eq⟩ := exists_lift (Products.GradedSubmodules.incl A ≫ v) f inj fun a x => x.2.imp fun _ => And.right
  obtain ⟨Γ', ι', -, of, le⟩ := Γ.exists_sub of (Products.GradedSubmodules.incl A) (fun _ => Subtype.val_injective) fun a _ c ⟨x, y, _, e⟩ => by
    obtain ⟨s, m, l⟩ := const c
    obtain ⟨z, same⟩ := stable a s m y
    refine ⟨⟨_, z, trivial, (g'.j a).injective (same.trans (.trans ?_ ((k a).1 _).symm))⟩, l a x⟩
    exact (congrArg _ ((congrArg (g'.j a) e).trans ((k a).1 x))).trans ((hom_act u ..).symm.trans (congrArg _ ((g.j a).right_inv _).symm))
  refine ⟨Γ', _, ι', q ≫ p ≫ w, fun _ _ a c => (le _).2 _ _ (free a c), of, fun x m => (le _).1.trans (bdd x m), fun a => dense_comp (le_zero_iff.1 ?_) (dense_comp (onto a) (dense a))⟩
  refine (Rk.anti_right ?_).trans ((Rk.comap_le (f.app a).hom ⊤ (v.app a).hom.range).trans_eq (k a).2.2)
  exact fun y ⟨x, e⟩ => ⟨⟨x, y, trivial, e.symm⟩, inj a ((eq ..).trans e)⟩

theorem dense_plain (p : T ⟶ U) [Epi p] (a) : Rk ⊤ ((plainMap γ p).app a).hom.range = 0 := by
  have key {M M' : Compare.GradedRightModule 𝕋.base.C X H} (f : M ⟶ M') : Rk ⊤ (((renumber X γ).map f).app a).hom.range = Rk ⊤ (f.app a).hom.range :=
    (renumber X γ).rk_eq (fun _ => .rfl) fun _ => .rfl
  refine (key _).trans ((Rk.real_eq_zero_iff (Rk.ne_top _ _)).1 ((Products.Rough.ex_of_le le_top).trans ?_))
  rw [Products.Rough.length_range_rowModule_map, Products.Rough.length_top_rowModule]; exact sub_eq_zero.2 (rank_of_epi (p.app a)).symm

theorem exists_grounds (Φ : Spaces 𝕋.base.Cᵐᵒᵖ ⥤ ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ) [Φ.Additive] (A A') (x : A = GrMod.mapCoefficientsFunctor (𝕋.base.all.deg H) Φ) (y : A' = GrMod.mapCoefficientsFunctor (X.self.all.deg H) Φ)
    (f : T ⟶ (onSites _ H J).res U) : letI q := (renumber X γ).map (A'.map ((gradedRestrictionFunctor (groundMap 𝕋.base H)).map f))
    ∃ g : Grounds J γ (A.obj U) ((renumber X γ).obj (A'.obj ((groundMap 𝕋.base H).res ((onSites _ H J).res U)))), ∀ a, ∀ s ∈ 𝕋.base.all.sec 0, ∀ y, ∃ z,
      g.j a (q.app a z) = Summit.Model.Over.mul (A.obj U) a a ((moveHom J).compLeft ℕ s) (g.j a (q.app a y)) := by
  subst x y
  refine ⟨⟨fun _ => .refl _, fun {a} c (v : Φ.obj (U.obj a)) => congrArg (fun δ : 𝔖 => op (δ • c) • v) (inv_inv γ), fun k v => ?_⟩, fun a s m y =>
    ⟨_, (hom_act ((GrMod.mapCoefficientsFunctor _ Φ).map f) (𝕋.base.all.of (a - a) s) y).trans congr(Φ.map $((onSites _ H J).res_act (a := a) (b := a) (s := s) U (by simpa using m)) _)⟩⟩
  rw [(renumber X γ).act_obj k]
  exact congr((Φ.map $(((groundMap 𝕋.base H).res_act _ k).trans ((onSites _ H J).res_act U ((groundMap 𝕋.base H).mem k)))).hom v)

theorem injective_plain (f : T ⟶ U) [Mono f] (a) : Function.Injective ((plainMap γ f).app a).hom := by
  have key {M M' : Compare.GradedRightModule 𝕋.base.C X H} (f : M ⟶ M') (i : Function.Injective (f.app a).hom) : Function.Injective (((renumber X γ).map f).app a).hom := i
  exact key _ (injective_gradedPoints_map_of_mono ((gradedRestrictionFunctor (groundMap 𝕋.base H)).map f) a ((GrMod.eval _ _ a).map_mono f))

theorem exists_plain (f : T ⟶ (onSites _ H J).res U) : ∃ g : Grounds J γ ((rowModuleFunctor _ _).obj U) (plain γ ((onSites _ H J).res U)), ∀ a, ∀ s ∈ 𝕋.base.all.sec 0, ∀ y, ∃ z,
    g.j a ((plainMap γ f).app a z) = Summit.Model.Over.mul ((rowModuleFunctor _ _).obj U) a a ((moveHom J).compLeft ℕ s) (g.j a ((plainMap γ f).app a y)) :=
  exists_grounds (ObjectProperty.ι _ ⋙ Transport.Frame.points _) (rowModuleFunctor _ _) (rowModuleFunctor _ _) rfl rfl f

theorem moved_eq {R : Type} [OpField R] (m : Compare.Mover X) (M : GrMod (X.self.all.deg H) (Spaces Rᵐᵒᵖ)) : spaces (m.obj ((rowModuleFunctor _ _).obj M)) = m.moved.obj M := rfl

omit [HasLengths F] in
theorem IsOddFreeCover.hasBed (bed : IsOddFreeCover N J γ h B F) {V} (u : F ⟶ (rowModuleFunctor _ _).obj V) (null : ∀ a, Rk (u.app a).hom.ker ⊥ = 0 ∧ Rk ⊤ (u.app a).hom.range = 0)
    (f : T ⟶ (onSites _ H J).res V) (p : T ⟶ U) [Mono f] [Epi p] : HasFreeCover N h B (toGround γ U) :=
  (exists_plain (γ := γ) f).elim fun g k => bed.hasBed_of g u null (plainMap γ f) (plainMap γ p) (injective_plain f) (dense_plain p) k (moved_eq ..)

theorem Grounds.flaw_spaces_eq_of_groundMap {M} [HasLengths M] (g : Grounds J γ F M) {𝔸 : Axes (X.self.all.deg H) d} {𝔹 : Axes (𝕋.base.all.deg H) d} (e : 𝔹.h = 𝔸.h)
    (x : ∀ i, 𝔹.x i = (groundMap 𝕋.base H).alg (𝔸.x i)) (a) : Ranks.koszulHomologyLength₃ 𝔸 (spaces M) a = Ranks.koszulHomologyLength₃ 𝔹 (spaces F) a := by
  rw [defect_spaces_eq_defect_top, defect_spaces_eq_defect_top]
  refine defect_congr₃ 𝔸 𝔹 (ψ := (a + · • 𝔸.h)) (by simp [e]) (φ := MulSemiringAction.toRingHom 𝔖 _ γ) (φ' := MulSemiringAction.toRingHom 𝔖 _ γ⁻¹)
    (fun _ => ⟨(g.j _).toAddHom, fun c => g.smul c.unop⟩) (fun _ => ⟨(g.j _).symm.toAddHom, fun c x => (g.j _).injective (g.symm_smul c x)⟩)
    (fun _ => (g.j _).left_inv) (fun _ => (g.j _).right_inv) fun k l i v eq => ?_
  have mem := axis_mem (a := a) 𝔸 eq i
  rw [← alg_fixed (f := onSites _ H J) rfl onSites_central 𝔹, x, ← of_value mem, Map.alg_of _ (value_mem mem), Map.alg_of _ ((groundMap 𝕋.base H).mem (value_mem mem))]
  exact g.act (value_mem mem) v

theorem isFree_toGround {D} (am : IsAmple (X.self.all.rich H) h) (bed : HasFreeCover N h B (toGround γ U)) {𝔹 : Axes (𝕋.base.all.deg H) d} (e : 𝔹.h = h)
    (x : ∀ i, 𝔹.x i = (groundMap 𝕋.base H).alg (am.axes.x i)) (reg : ∑ n ∈ Finset.Icc 1 N, Ranks.koszulHomologyLength₃ 𝔹 U (n • 𝔹.h) ≤ η)
    (kills : ∀ z : Deg H, z.1 ∈ D → 0 ≤ z.1 ∧ ∀ a b, U.act a b (𝕋.base.all.of z 1) = 0) : IsFree N η D h B (toGround γ U) := by
  refine ⟨bed, ⟨am.axes, inferInstance, rfl, fun j m => (defect_moved_of_fix_center (m := renumber X γ) (fun _ _ => rfl) am.axes _).trans ?_⟩,
    fun z m => kills_moved (kills z m).1 (kills_res (groundMap 𝕋.base H) (kills z m).1 (kills z m).2)⟩
  rw [e] at reg
  rw [defect_res_eq (groundMap 𝕋.base H) (𝔸 := am.axes) e x]
  exact (Finset.single_le_sum (f := fun j => Ranks.koszulHomologyLength₃ 𝔹 U (j • h)) (fun _ _ => Ranks.koszulHomologyLength_nonneg₂) (Finset.mem_Icc.2 m)).trans reg

theorem HasFreeCover.size_le (bed : HasFreeCover N h B (toGround γ U)) (am : IsAmple (X.self.all.rich H) h) (pos : 0 ≤ h.1) {𝔹 : Axes (𝕋.base.all.deg H) d} (e : 𝔹.h = h) :
    (Unique.setting 𝔹 N T).size (cls U) ≤ (Finset.Icc 1 N).card • B := by
  obtain ⟨Γ, _, _, u, hall, of, bdd, onto⟩ := bed
  refine (AddMonoidHom.finsetSum_apply ..).trans_le (Finset.sum_le_card_nsmul _ _ _ fun j m => ?_)
  rw [Finset.mem_Icc] at m
  have := (Γ.grows u hall of onto am pos j (Nat.cast_pos.2 m.1)).1.trans (bdd _ ⟨Nat.one_le_cast.2 m.1, Nat.cast_le.2 m.2⟩)
  rw [Compare.Mover.len_moved, Nat.cast_smul_eq_nsmul, ← e] at this
  exact this

theorem Grounds.exists_iso {M} [HasLengths M] (g : Grounds J γ F M) (u : F ⟶ (rowModuleFunctor _ _).obj T) (null : ∀ a, Rk (u.app a).hom.ker ⊥ = 0 ∧ Rk ⊤ (u.app a).hom.range = 0) :
    ∃ f : spaces M ⟶ toGround γ ((onSites _ H J).res T), ∀ a, isoError (f.app a) ≤ 0 :=
  let ⟨v, k⟩ := g.exists_hom (plainGrounds J γ T) u null; ⟨onSpaces v, fun a => isoError_null v (k a).2.1 (k a).2.2⟩

end

end FormsAsCovers.Summit.Robustness.Values
