import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.SubquotientPresentation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.SpannedComplex

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Transport GenericFibreTheory.Rational Real ZeroObject
open Transport.Frame (rowModuleFunctor rowsOf irreg points pointsIso)
open Robustness.Ranks (cohMap At IsWindow Band lo_ext)
open Language.Thick (coh)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r a b N : ℕ} {𝔸 : Axes 𝒜 r}
  {c h : G} {C η : ℝ} {σ : Stability (𝔸.Mod Kᵐᵒᵖ)} {F F' X Y W : 𝔸.Mod Kᵐᵒᵖ}

section

variable {U V V' : Spaces Kᵐᵒᵖ}

abbrev pt (v : U ⟶ V) := ((points Kᵐᵒᵖ).map v.hom).hom

instance : Finite' K ((points Kᵐᵒᵖ).obj V.obj) := ⟨(Transport.Frame.length_points_obj V).trans_ne ENNReal.ofReal_ne_top⟩

theorem pt_comp (v : U ⟶ V) (p : V ⟶ V') : pt (v ≫ p) = pt p ∘ₗ pt v := congrArg ModuleCat.Hom.hom ((points _).map_comp v.hom p.hom)

theorem length_range_pt_eq_rank (v : U ⟶ V) : dm (pt v).range = RamanujanBound.rank v :=
  (length_top_subtype _).symm.trans ((congrArg ENNReal.toReal (Transport.Frame.erank_points v)).trans (ENNReal.toReal_ofReal (by simp)))

theorem ex_pt (v : U ⟶ V) (p : V ⟶ V') : ex (pt v).range (pt p).ker = RamanujanBound.rank (v ≫ p) := by rw [← length_range_pt_eq_rank, pt_comp, LinearMap.range_comp, dm, ex_map]; rfl

end

structure Shadow {M : GrMod 𝒜 (Spaces Kᵐᵒᵖ)} (Z : GradedSubmodules ((rowModuleFunctor _ 𝒜).obj M)) where
  {N : GrMod 𝒜 (Spaces Kᵐᵒᵖ)}
  φ : N ⟶ M
  [mono : Mono φ]
  len (c : G) : RamanujanBound.len (N.obj c) = dm (Z.1 c)
  same (c : G) (U) : ex (pt (φ.app c)).range U = ex (Z.1 c) U

theorem nonempty_shadow {M : GrMod 𝒜 (Spaces Kᵐᵒᵖ)} (Z : GradedSubmodules ((rowModuleFunctor _ 𝒜).obj M)) : Nonempty (Shadow Z) := by
  have fin : Rate.Fast.HasRows (GradedSubmodules.mod Z) := fun c => Rk.ne_top (M := Z.1 c) ⊤ ⊥
  let φ : Rate.Fast.toSpaces.obj ⟨_, fin⟩ ⟶ M := ⟨fun c => ObjectProperty.homMk ((toQuot _).map ((GradedSubmodules.incl Z).app c) ≫ (pointsIso _).inv.app _), fun a b x =>
    ObjectProperty.hom_ext _ (by
      let back : ((rowModuleFunctor _ 𝒜).obj M).map (toQuot Kᵐᵒᵖ) ⟶ M.map (isFinite Kᵐᵒᵖ).ι :=
        ⟨fun c => (pointsIso Kᵐᵒᵖ).inv.app (M.obj c).obj, fun a b x => (pointsIso Kᵐᵒᵖ).inv.naturality (M.act a b x).hom⟩
      have := ((GrMod.mapCoefficientsFunctor 𝒜 (toQuot Kᵐᵒᵖ)).map (GradedSubmodules.incl Z) ≫ back).comm a b x
      exact this)⟩
  have key (c) {V} (p : _ ⟶ V) : RamanujanBound.rank (φ.app c ≫ p) = ex (Z.1 c) (pt p).ker := by
    refine (Language.Thick.rank_eq_erank _ ((GradedSubmodules.incl Z).app c ≫ (points _).map p.hom) (Arrow.isoMk (.refl _) ((pointsIso _).app V.obj) ?_)).trans
      ((length_top_subtype _).trans ((congrArg dm ((LinearMap.range_comp _ (pt p)).trans (congrArg _ (Z.1 c).range_subtype))).trans (ex_map ..)))
    have := NatIso.naturality_1 (pointsIso Kᵐᵒᵖ) p.hom
    exact (Category.id_comp _).trans (((toQuot _).map_comp ..).trans ((_ ≫= this.symm).trans (by simp [φ])))
  have len (c) := (Rate.Fast.len_toSpaces fin c).trans (length_top_subtype (Z.1 c))
  have full (c) : RamanujanBound.rank (φ.app c) = dm (Z.1 c) := by simpa [pt] using key c (𝟙 _)
  have _ (c : G) : Mono (φ.app c) := Preadditive.mono_of_isZero_kernel _ (isZero_of_len (by rw [len_kernel, len, full, sub_self]))
  have : Mono φ := ⟨fun _ _ e => GrMod.hom_ext fun c => (cancel_mono (φ.app c)).1 (GrMod.congr_app e c)⟩
  refine ⟨φ, len, fun c U => ?_⟩
  have z := key c (cokernel.π (φ.app c)); have z' := ex_pt (φ.app c) (cokernel.π (φ.app c))
  rw [cokernel.condition, RamanujanBound.rank_zero] at z z'
  have e : RamanujanBound.rank (cokernel.π (φ.app c)) = _ := (rank_of_epi _).trans (len_cokernel _)
  have swap (U V : Submodule Kᵐᵒᵖ ((points _).obj (M.obj c).obj)) : ex U V - dm U = ex V U - dm V := by rw [ex_eq U, ex_eq V U, inf_comm]; ring
  generalize cokernel.π (φ.app c) = p at *
  have : ex (Z.1 c) (pt (φ.app c)).range ≤ 0 := by
    linarith! [ex_triangle (Z.1 c) (pt p).ker (pt (φ.app c)).range, swap (pt p).ker (pt (φ.app c)).range, length_range_pt_eq_rank p, length_range_pt_eq_rank (φ.app c), dim_range_eq_sub_dim_ker (pt p), length_top_rowModule M c]
  linarith! [ex_triangle (Z.1 c) (pt (φ.app c)).range U, ex_triangle (pt (φ.app c)).range (Z.1 c) U, swap (Z.1 c) (pt (φ.app c)).range, length_range_pt_eq_rank (φ.app c), full c]

theorem Shadow.rank {Z : GradedSubmodules (rowsOf F)} (s : Shadow Z) (f : F ⟶ X) (c) : ex (Z.1 c) (((rows K 𝔸).map f).app c).hom.ker = RamanujanBound.rank (s.φ.app c ≫ (cohMap f).app c) :=
  (s.same ..).symm.trans (ex_pt ..)

theorem Shadow.submoduleKoszulLength_shadow_eq {M : GrMod 𝒜 (Spaces Kᵐᵒᵖ)} {Z : GradedSubmodules ((rowModuleFunctor _ 𝒜).obj M)} (s : Shadow Z) (𝔸 : Axes 𝒜 r) (c) :
    Robustness.Ranks.koszulHomologyLength₃ 𝔸 s.N c = submoduleKoszulLength 𝔸.cen 𝔸.h Z c := by
  let f := (rowModuleFunctor _ 𝒜).map s.φ
  have same (c U) : ex ((GradedSubmodules.map f ⊤).1 c) U = ex (Z.1 c) U := (congrArg (ex · U) (Submodule.map_top _)).trans (s.same c U)
  have null {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {U V : GradedSubmodules M} (l : U ≤ V) (z : ∀ c, ex (V.1 c) (U.1 c) = 0) : submoduleKoszulLength 𝔸.cen 𝔸.h V c = submoduleKoszulLength 𝔸.cen 𝔸.h U c := by
    simpa [z, sub_eq_zero] using abs_submoduleKoszulLength_sub_le_sum (z := 𝔸.cen) (e := 𝔸.h) l c
  have := submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem f ⊤ c
  rw [koszulDefect_top_rowModule, null bot_le fun c => ?_, submoduleKoszulLength_bot, zero_add, ← null (le_sup_right : _ ≤ Z ⊔ _) fun c => (Rk.real_sup_self ..).trans ((same ..).symm.trans (Rk.real_self _)),
    null le_sup_left fun c => (Rk.real_self_sup ..).trans ((same ..).trans (Rk.real_self _))] at this
  · linarith
  rw [top_inf_eq]; linarith! [dim_range_eq_sub_dim_ker (f.app c).hom, s.same c ⊥, s.len c, length_top_rowModule s.N c]

theorem Shadow.koszulLength_span_le {Z : GradedSubmodules (rowsOf F)} (s : Shadow Z) (𝔸 : Axes 𝒜 r) (c) : Robustness.Ranks.koszulHomologyLength₃ 𝔸 s.N c ≤ submoduleKoszulLength 𝔸.cen 𝔸.h Z c := (s.submoduleKoszulLength_shadow_eq ..).le

structure Spanned (σ : Stability (𝔸.Mod Kᵐᵒᵖ)) (c : G) (Z : GradedSubmodules (rowsOf F)) where
  s : Shadow Z
  T : Robustness.Ranks.Sub σ (At 𝔸 _ c) (Q := F) (s.φ.app c)
  spans : Robustness.Ranks.Spans σ (At 𝔸 _ c) T.w

namespace Spanned

variable {Z : GradedSubmodules (rowsOf F)} (z : Spanned σ c Z)

def escape (g : G) : ℝ := ex (Z.1 g) (((rows K 𝔸).map z.T.q).app g).hom.ker

theorem escape_self : z.escape c = 0 := (z.s.rank ..).trans ((congrArg RamanujanBound.rank z.T.kill).trans (RamanujanBound.rank_zero ..))

theorem eq_zero (x : σ.above (-(7 / 4)) X) (p : z.T.A ⟶ X) (e : ex ((pre ((rows K 𝔸).map z.T.i) Z).1 c) (((rows K 𝔸).map p).app c).hom.ker ≤ 0) : p = 0 := by
  refine z.spans x p (RamanujanBound.rank_eq_zero_iff.1 (le_antisymm ((ex_pt ..).ge.trans ((ex_triangle ..).trans (add_nonpos (le_of_eq ?_) e))) (by simp)))
  refine (ex_map (pt ((cohMap z.T.i).app c)) ..).symm.trans ?_
  rw [← LinearMap.range_comp, ← pt_comp]; exact (congrArg (fun v => ex (pt v).range (Z.1 c)) z.T.fac).trans ((z.s.same ..).trans (Rk.real_self _))

theorem exists_hom {Z' : GradedSubmodules (rowsOf F')} (z' : Spanned σ c Z') (f : F ⟶ F') (l : Z ≤ pre ((rows K 𝔸).map f) Z') : ∃ u, u ≫ z'.T.i = z.T.i ≫ f := by
  refine z'.T.tri.lift _ (z.eq_zero z'.T.above _ (le_trans ?_ ((ex_comap_le (((rows K 𝔸).map (z.T.i ≫ f)).app c).hom ..).trans z'.escape_self.le)))
  rw [Functor.map_comp, Functor.map_comp]; exact ex_mono (fun _ m => l c m) le_rfl

end Spanned

theorem low_le {θ φ : ℝ} (t : IsExt W X Y) (y : σ.above φ Y) (l : θ + 1 / 20 ≤ φ := by linarith) : σ.mass (σ.lo θ X) ≤ 4000 * σ.mass (σ.lo φ W) := by
  simpa [σ.mass_lo_eq_zero.2 y] using lo_ext σ t φ θ l

theorem low_le' {θ φ : ℝ} (t : IsExt W X Y) (w : σ.above φ W) (l : θ + 1 / 20 ≤ φ := by linarith) : σ.mass (σ.lo θ X) ≤ 4000 * σ.mass (σ.lo φ Y) := by
  simpa [σ.mass_lo_eq_zero.2 w] using lo_ext σ t φ θ l

theorem mass_of_below (x : σ.below (-(7 / 4)) X) : σ.mass X ≤ -(50 * σ.proj 0 X) + 51 * σ.mass (σ.lo (-(9 / 2)) X) := by
  have := (Robustness.Ranks.mass_le_mid σ (0 - π) X).2; have := pi_gt_d2; have := pi_lt_d2
  linarith [Descent.proj_sub_pi σ 0 X, σ.mass_hi_eq_zero.2 (x.mono : σ.below (0 - π + 7 / 5) X), σ.monotone_mass_lo X (show 0 - π - 7 / 5 ≤ -(9 / 2) by linarith)]

variable [Algebra ℚ Kᵐᵒᵖ] [Module ℝ G] {A : Language.Rich 𝔸} (w : IsWindow A h a b N C σ)
include w

theorem nonempty_spanned (band : Band σ F) (Z : GradedSubmodules (rowsOf F)) : Nonempty (Spanned σ (a • h) Z) :=
  have ⟨s⟩ := nonempty_shadow Z
  have ⟨T, k⟩ := (w.isRow (Robustness.Ranks.nef_sub w.ample.nef w.order.2.1)).exists_span w.complete band (s.φ.app (a • h))
  ⟨s, T, k⟩

theorem Spanned.length_preimage_eq_sub_escape {Z : GradedSubmodules (rowsOf F)} (z : Spanned σ c Z) : dm ((pre ((rows K 𝔸).map z.T.i) Z).1 (b • h)) = dm (Z.1 (b • h)) - z.escape (b • h) := by
  have _ : Mono ((cohMap z.T.i).app (b • h)) := (w.isRow (c := b • h) (by simp)).mono z.T.tri z.T.above.mono
  have full := (length_range_rowModule_map (cohMap z.T.i) (b • h)).trans ((rank_of_mono _).trans (length_top_rowModule (coh 0 z.T.A) (b • h)).symm)
  obtain ⟨zero, -, mid, -⟩ := rows_tri z.T.tri (b • h)
  rw [Spanned.escape, pre_apply]
  change dm (((rows K 𝔸).map z.T.i).app (b • h)).hom.range = _ at full
  replace zero := LinearMap.range_le_ker_iff.2 (LinearMap.ext (f := (((rows K 𝔸).map z.T.q).app (b • h)).hom ∘ₗ (((rows K 𝔸).map z.T.i).app (b • h)).hom) (g := 0) zero)
  generalize (((rows K 𝔸).map z.T.i).app (b • h)).hom = i, (((rows K 𝔸).map z.T.q).app (b • h)).hom = q, Z.1 (b • h) = U at full zero mid
  have := dim_map_eq_sub_dim_inf_ker i (U.comap i)
  rw [Submodule.map_comap_eq, inf_comm] at this
  linarith! [dim_range_eq_sub_dim_ker i, ex_eq U i.range, ex_triangle U q.ker i.range, ex_mono (le_refl U) zero, dim_submodule_mono (inf_le_right : U.comap i ⊓ i.ker ≤ _), ex_nonneg (U.comap i ⊓ i.ker) ⊥]

theorem exists_small (I : GradedSubmodules (rowsOf Y)) (y : σ.above (-2) Y) (l : dm (I.1 (b • h)) ≤ η) :
    ∃ (O : _) (j : O ⟶ Y), ex (I.1 (a • h)) (((rows K 𝔸).map (toCone j)).app _).hom.ker = 0 ∧ σ.below (1 / 10) O ∧ σ.mass O ≤ C * η := by
  obtain ⟨s⟩ := nonempty_shadow I
  have pos := (ex_nonneg ..).trans l
  have z (c) : Tests.Mods.row (0 : 𝔸.Mod Kᵐᵒᵖ) c ≤ η := (Tests.Mods.row_zero (isZero_zero _)).trans_le pos
  obtain ⟨O, j, e, lo, m⟩ := (w.key s.φ (0 : Y ⟶ 0) (fun n _ => (Robustness.Ranks.irreg_le_row ..).trans (z _)) (le_add_of_nonneg_of_le (by simp) ((len_le_row ..).trans (z _)))).2 y
    (.zero (isZero_zero _)) (le_add_of_nonneg_of_le (by simp) ((s.len _).trans_le l))
  exact ⟨O, j, by rw [s.rank, e, RamanujanBound.rank_zero], lo, by linarith [σ.isNorm.le₁ (ext_cone (j ≫ (0 : Y ⟶ 0))), σ.mass_zero (isZero_zero (𝔸.Mod Kᵐᵒᵖ))]⟩

set_option maxHeartbeats 800000 in
theorem exists_step {U Z : GradedSubmodules (rowsOf F)} {V V' : GradedSubmodules (rowsOf F')} (u : Spanned σ (a • h) U) (z : Spanned σ (a • h) Z) (v : Spanned σ (a • h) V) (v' : Spanned σ (a • h) V')
    (f : F ⟶ F') (l : U ≤ Z) (l' : V ≤ V') (left : U ≤ pre ((rows K 𝔸).map f) V) (right : Z ≤ pre ((rows K 𝔸).map f) V') :
    ∃ W X T, IsExt u.T.A z.T.A W ∧ IsExt v.T.A v'.T.A X ∧ IsExt W X T ∧ Band σ W ∧ Band σ X ∧ σ.mass T ≤ -(50 * σ.proj 0 T) + 10 ^ 17 * (σ.mass (σ.lo (-(1 / 2)) u.T.Z) +
      C * (ex (V'.1 (b • h)) ((V ⊔ GradedSubmodules.map ((rows K 𝔸).map f) Z).1 _) + z.escape (b • h) + v.escape (b • h) - v'.escape (b • h))) := by
  have := pi_gt_d2; have := pi_lt_d2
  obtain ⟨α, hα⟩ := u.exists_hom z (𝟙 _) (by rwa [CategoryTheory.Functor.map_id])
  obtain ⟨β, hβ⟩ := v.exists_hom v' (𝟙 _) (by rwa [CategoryTheory.Functor.map_id])
  rw [Category.comp_id] at hα hβ
  obtain ⟨φ, hφ⟩ := u.exists_hom v f left
  obtain ⟨ψ, hψ⟩ := z.exists_hom v' f right
  have square : α ≫ ψ = φ ≫ β := v'.T.tri.cancel_left (u.T.below.perp (v'.T.above.shift (-1) : σ.above 1 _)) (by simp [hψ, hβ, hφ, reassoc_of% hα])
  obtain ⟨γ, hγ⟩ := (tri_cone α).desc (ψ ≫ toCone β) (by rw [reassoc_of% square, (tri_cone β).zero, comp_zero])
  have t₁ := ((ext_comp hα).iso₂ u.T.tri.coneIso).iso₃ z.T.tri.coneIso
  have b₁ : Band σ (cone α) := ⟨t₁.above₁ u.T.above z.T.above, (ext_cone α).below₃ u.T.below z.T.below⟩
  have b₂ : Band σ (cone β) := ⟨(((ext_comp hβ).iso₂ v.T.tri.coneIso).iso₃ v'.T.tri.coneIso).above₁ v.T.above v'.T.above, (ext_cone β).below₃ v.T.below v'.T.below⟩
  refine ⟨_, _, _, ext_cone α, ext_cone β, ext_cone γ, b₁, b₂, ?_⟩
  obtain ⟨p, hp⟩ : ∃ p, p = toCone β ≫ toCone γ ≫ σ.hiπ (-(7 / 4)) _ := ⟨_, rfl⟩
  have on {X Y Z : 𝔸.Mod Kᵐᵒᵖ} {f : X ⟶ Y} {g : Y ⟶ Z} {k} (e : f ≫ g = k) (x) :
      ((rows K 𝔸).map g).app (b • h) (((rows K 𝔸).map f).app _ x) = ((rows K 𝔸).map k).app _ x := by rw [← e, Functor.map_comp]; rfl
  have none {X Y Z : 𝔸.Mod Kᵐᵒᵖ} {f : X ⟶ Y} {g : Y ⟶ Z} (e : f ≫ g = 0) (x) : ((rows K 𝔸).map g).app (b • h) (((rows K 𝔸).map f).app _ x) = 0 := by
    rw [on e, Functor.map_zero]; rfl
  have small : dm ((GradedSubmodules.map ((rows K 𝔸).map p) (pre ((rows K 𝔸).map v'.T.i) V')).1 (b • h)) ≤
      ex (V'.1 (b • h)) ((V ⊔ GradedSubmodules.map ((rows K 𝔸).map f) Z).1 _) + z.escape (b • h) + v.escape (b • h) - v'.escape (b • h) := by
    let D := (GradedSubmodules.map ((rows K 𝔸).map β) (pre ((rows K 𝔸).map v.T.i) V)).1 (b • h)
    let E := (GradedSubmodules.map ((rows K 𝔸).map ψ) (pre ((rows K 𝔸).map z.T.i) Z)).1 (b • h)
    have inner {F : 𝔸.Mod Kᵐᵒᵖ} {Z : GradedSubmodules (rowsOf F)} (z : Spanned σ (a • h) Z) : ex (Z.1 (b • h)) (Z.1 _ ⊓ (((rows K 𝔸).map z.T.i).app _).hom.range) ≤ z.escape (b • h) :=
      (Rk.real_self_inf ..).trans_le ((ex_triangle ..).trans (add_eq_left.2 (rows_tri z.T.tri _).2.2.1).le)
    have first : ex (V.1 (b • h)) (D.map (((rows K 𝔸).map v'.T.i).app _).hom) ≤ v.escape (b • h) := by
      refine (ex_mono le_rfl ?_).trans (inner v)
      rintro _ ⟨m, x, rfl⟩; exact ⟨_, ⟨x, m, rfl⟩, on hβ x⟩
    have second : ex ((GradedSubmodules.map ((rows K 𝔸).map f) Z).1 (b • h)) (E.map (((rows K 𝔸).map v'.T.i).app _).hom) ≤ z.escape (b • h) := by
      refine (ex_mono le_rfl ?_).trans ((ex_map_le ..).trans (inner z))
      rintro _ ⟨_, ⟨m, x, rfl⟩, rfl⟩; exact ⟨_, ⟨x, m, rfl⟩, (on hψ x).trans (on rfl x).symm⟩
    have third : ex (E.map (((rows K 𝔸).map v'.T.i).app _).hom) (V.1 _) ≤ ex E D :=
      (ex_map ..).trans_le (ex_mono le_rfl (Submodule.map_le_iff_le_comap.2 fun x m => Set.mem_of_eq_of_mem (s := (V.1 (b • h) : Set _)) (on hβ x) m))
    refine (ex_map ..).trans_le ((ex_mono (A := (((rows K 𝔸).map p).app (b • h)).hom.ker) (A' := E ⊔ D) le_rfl
      (sup_le (Submodule.map_le_iff_le_comap.2 fun x _ => none (f := ψ) (g := p) ?_ x) (Submodule.map_le_iff_le_comap.2 fun x _ => none (f := β) (g := p) ?_ x))).trans ?_)
    · rw [hp, ← reassoc_of% hγ, reassoc_of% (tri_cone γ).zero, zero_comp, comp_zero]
    · rw [hp, reassoc_of% (tri_cone β).zero, zero_comp]
    rw [ex_of_le (U' := E ⊔ D) (sup_le (Submodule.map_le_iff_le_comap.2 fun x m => Set.mem_of_eq_of_mem (s := (V'.1 (b • h) : Set _)) ((on hψ x).trans (on rfl x).symm) (right _ m))
      (Submodule.map_le_iff_le_comap.2 fun x m => Set.mem_of_eq_of_mem (s := (V'.1 (b • h) : Set _)) (on hβ x) (l' _ m))), v'.length_preimage_eq_sub_escape w, GradedSubmodules.sup_apply, sup_comm (V.1 _),
      ex_of_le (U := V'.1 _) (U' := _ ⊔ _) (sup_le ((gc _).l_le right _) (l' _))]
    linarith [ex_eq' E D, ex_eq' ((GradedSubmodules.map ((rows K 𝔸).map f) Z).1 (b • h)) (V.1 _), ex_triangle (V.1 (b • h)) (D.map (((rows K 𝔸).map v'.T.i).app _).hom) ⊥,
      ex_triangle ((GradedSubmodules.map ((rows K 𝔸).map f) Z).1 (b • h)) (E.map (((rows K 𝔸).map v'.T.i).app _).hom) (V.1 _),
      (ex_map (((rows K 𝔸).map v'.T.i).app _).hom D ⊥).trans_le (ex_mono le_rfl bot_le)]
  obtain ⟨O, j, dies, lo, mass⟩ := exists_small w _ (σ.above_hi ..).mono small
  have epi {X Y Z : 𝔸.Mod Kᵐᵒᵖ} {f : X ⟶ Y} {g : cone f ⟶ σ.hi (-(7 / 4)) Z} (x : σ.below (1 / 5) X) (e : toCone f ≫ g = 0) : g = 0 :=
    (tri_cone f).cancel_right ((x.shift 1 : σ.below (-2) _).perp (σ.above_hi ..)) (e.trans comp_zero.symm)
  have epi' {X Z : 𝔸.Mod Kᵐᵒᵖ} {g : _ ⟶ σ.hi (-(7 / 4)) Z} (e : σ.hiπ (-(7 / 4)) X ≫ g = 0) : g = 0 :=
    (σ.isTri ..).cancel_right (((σ.below_lo ..).shift 1 : σ.below (-2) _).perp (σ.above_hi ..)) (e.trans comp_zero.symm)
  have zero := v'.eq_zero (σ.above_hi ..) (p ≫ toCone j ≫ σ.hiπ (-(7 / 4)) _) (le_trans (ex_mono le_rfl fun x (e : _ = _) => by
    rw [Functor.map_comp, Functor.map_comp]; exact (congrArg (((rows K 𝔸).map (σ.hiπ ..)).app _) e).trans (map_zero _)) ((ex_map ..).symm.trans dies).le)
  simp only [hp, Category.assoc] at zero
  have below : σ.below (-(7 / 4)) (cone j) := Slicing.isZero_hi.1 ((IsZero.iff_id_eq_zero _).2
    (epi' ((Category.comp_id _).trans (epi lo.mono (epi' (epi b₁.2 (epi v.T.below zero)))))))
  have t := σ.isExt (-(7 / 4)) (cone γ)
  have m₁ := low_le (θ := -4) (φ := -(15 / 4)) ((σ.isExt (-(1 / 2)) u.T.Z).shift 1) ((σ.above_hi ..).shift 1)
  have m₂ := low_le' (θ := -(41 / 10)) (φ := -4) t₁.rot.rot z.T.above.mono
  have m₃ := low_le' (θ := -(42 / 10)) (φ := -(41 / 10)) (ext_cone γ).rot b₂.1.mono
  have m₄ := low_le' (θ := -(9 / 2)) (φ := -(42 / 10)) t.inv ((σ.above_hi ..).shift (-1))
  have m₅ := low_le' (θ := -(9 / 2)) (φ := -4) (ext_cone j).rot (σ.above_hi ..).mono
  linarith [σ.mass_lo_le (-(15 / 4)) ((σ.lo (-(1 / 2)) u.T.Z)⟦(1 : ℤ)⟧), σ.mass_lo_le (-4) (O⟦(1 : ℤ)⟧), σ.mass_shift O 1, σ.mass_shift (σ.lo (-(1 / 2)) u.T.Z) 1,
    mass_of_below below, mass_of_below (σ.below_lo (-(7 / 4)) (cone γ)), σ.isNorm.le_add t, σ.isNorm.le_add (ext_cone j), σ.proj_additive 0 t, σ.proj_additive 0 (ext_cone j),
    (show σ.proj 0 O ≤ _ from Stability.proj_le ..).trans (σ.norm_Z_le O), σ.mass_nonneg O, σ.mass_nonneg (σ.lo (-(1 / 2)) u.T.Z)]

end FormsAsCovers.Summit.Products.Rough
