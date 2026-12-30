import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Functor.Lengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Functor.Defs
import Gln.GaussianModel.FormsAsCovers.PresentedModules.SmallCategory

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language GenericFibreTheory.Rational Finset
open GaussianFoundations.Laurent (OpField)
open Grand.Lift (Carrier)
open FormsAsCovers.Summit.Far.Lift (Support numbers huge IsSylvester Lifts)
open Robustness.Ranks (Kind)
open Language.Thick (coh)
open scoped Grand.GradedComplexes ModuleCat.Algebra

set_option backward.isDefEq.respectTransparency true in
theorem exists_finites {P V : Type*} [Category P] [Preadditive P] [small : EssentiallySmall.{0} P] [Category V] [Abelian V] [SemiLength V] [Linear ℚ V] (H : P ⥤ V) [H.Additive] :
    ∃ (L : Type) (_ : Ring L) (_ : Algebra ℚ L) (_ : BigLength L) (F : P ⥤ FiniteLengthCat L), F.Additive ∧ ∀ {X Y} (f : X ⟶ Y), (moduleLength L (F.map f).hom.hom.range).toReal = rank (H.map f) := by
  obtain ⟨D, _, ⟨e⟩⟩ := small
  obtain ⟨U, W, ⟨i⟩⟩ : ∃ (U : P ⥤ D) (W : D ⥤ V), Nonempty (H ≅ U ⋙ W) := ⟨e.functor, e.inverse ⋙ H, ⟨Functor.isoWhiskerRight e.unitIso H⟩⟩
  have := Functor.additive_of_iso i
  obtain ⟨L, _, _, _, M, m, one, add, comp, -, size⟩ := Summit.Near.Copy.exists_modules W.obj (· ⟶ ·) fun _ _ => W.map
  have fin (j) : elen (M j) < ⊤ := by
    have := (size j j (𝟙 _)).1
    rw [W.map_id, one, LinearMap.range_id, moduleLength_congr Submodule.topEquiv] at this
    exact this.trans_lt ENNReal.ofReal_lt_top
  let O (X : P) : FiniteLengthCat L := ⟨M (U.obj X), fin (U.obj X)⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance, ⟨O, fun {X Y} f => ObjectProperty.homMk (X := O X) (Y := O Y) (ModuleCat.ofHom (m (U.obj X) (U.obj Y) (W.map (U.map f)))), fun _ => ?_, fun _ _ => ?_⟩,
    ⟨fun {X Y f g} => ?_⟩, fun f => ?_⟩
  · simp only [U.map_id, W.map_id, one]; rfl
  · simp only [U.map_comp, W.map_comp, ← comp]; rfl
  · have e : W.map (U.map (f + g)) = W.map (U.map f) + W.map (U.map g) := (U ⋙ W).map_add
    simp only [e, add]; rfl
  rw [← rank_comp_mono (H.map f) (i.hom.app _), i.hom.naturality, rank_epi_comp]
  exact (congrArg ENNReal.toReal (size _ _ (U.map f)).1).trans (ENNReal.toReal_ofReal (rank_nonneg _))

theorem exists_spaces {σ R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {c : Ops σ (Spaces R) → ℝ} (h : IsSylvester c) :
    ∃ (L : Type) (_ : Ring L) (_ : Algebra ℚ L) (_ : BigLength L) (H : Ops σ (Spaces R) ⥤ Spaces L), Lifts H c := by
  let _ : Linear ℚ (Serre.Quot (BigLength.null R)) := Localization.linear ℚ (toQuot R) (BigLength.null R).isoModSerre
  obtain ⟨V, H, l⟩ := h.exists_lift
  have := l.additive
  have : EssentiallySmall.{0} (Ops σ (Spaces R)) :=
    let ⟨_, _, ⟨E⟩⟩ : EssentiallySmall.{0} (Spaces R) := inferInstance
    let F := E.functor
    have : (onOps σ F).Faithful := ⟨fun e => Ops.hom_ext (F.map_injective (congrArg Ops.Hom.f e))⟩
    have : (onOps σ F).Full := ⟨fun f => ⟨⟨F.preimage f.f, fun s => F.map_injective (by simpa using f.comm s)⟩, Ops.hom_ext (F.map_preimage _)⟩⟩
    essentiallySmall_of_fully_faithful (onOps σ F)
  obtain ⟨L, _, _, _, F, _, same⟩ := exists_finites H
  have key {X Y} (f : X ⟶ Y) : rank ((F ⋙ blur L).map f) = rank (H.map f) := (rank_blur (F.map f)).trans (same f)
  exact ⟨L, inferInstance, inferInstance, inferInstance, F ⋙ blur L, inferInstance, fun X => by simpa only [CategoryTheory.Functor.map_id, rank_id, l.len] using key (𝟙 X), fun f => (key f).trans (l.rank f)⟩

variable {G B S K R L : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} [OpField K] [Algebra ℚ K] [Ring R] [Algebra ℚ R] [BigLength R] [Ring L] [BigLength L] {κ : Kind 𝒜} {D : Support A}
  (unit : ∀ c ∈ D.charts, c.u ∈ κ.unit)

abbrev pencilOf (M : (Away R κ).FullSubcategory) := Inverts.pencil (D := D) (M := M.obj) (fun c m => M.2 _ _ (unit c m)) (BinaryBiproduct.bicone ..)

theorem pencilOf_total (M : (Away R κ).FullSubcategory) : (pencilOf unit M).IsTotal := biprod.total

theorem pencilOf_hom {M N : (Away R κ).FullSubcategory} (f : M.obj ⟶ N.obj) : ((pencilOf unit M).hom (pencilOf unit N) f).f = biprod.map (f.app _) (f.app _) := biprod.map_eq.symm

variable (R) in
abbrev pencils : (Away R κ).FullSubcategory ⥤ Ops (Far.Lift.Sym A) (Spaces R) where
  obj M := ops D (BinaryBiproduct.bicone (M.obj.obj _) (M.obj.obj _))
  map f := (pencilOf unit _).hom (pencilOf unit _) f.hom
  map_id M := Ops.hom_ext (by simpa [Pencil.hom] using! pencilOf_total unit M)
  map_comp _ _ := (Pencil.hom_comp ..).symm

instance : (pencils R unit).Additive := ⟨fun {_ _ f g} => Ops.hom_ext <| by
  simp only [Pencil.hom, show ∀ a, (f + g).hom.app a = f.hom.app a + g.hom.app a from fun _ => rfl, Preadditive.add_comp, Preadditive.comp_add]; exact add_add_add_comm ..⟩

theorem rank_pencils {c : Ops (Far.Lift.Sym A) (Spaces R) → ℝ} {H : _ ⥤ Spaces L} (l : Lifts H c) {M N : (Away R κ).FullSubcategory} (f : M ⟶ N) (p) :
    rank (H.map ((pencils R unit).map f)) = len (H.obj ((pencils R unit).obj N)) - len (H.obj ((pencils R unit).obj ⟨cokernel f.hom, p⟩)) := by
  let π : N ⟶ ⟨_, p⟩ := ObjectProperty.homMk (cokernel.π f.hom)
  let g := cokernel.desc ((pencils R unit).map f) ((pencils R unit).map π)
    (by rw [← Functor.map_comp, show f ≫ π = 0 from ObjectProperty.hom_ext _ (cokernel.condition _), Functor.map_zero])
  have _e (a : G) : Epi (π.hom.app a) := (GrMod.eval 𝒜 _ a).map_epi (cokernel.π f.hom)
  have : Epi ((pencils R unit).map π).f := (pencilOf_hom unit π.hom).symm ▸ inferInstance
  have : Epi g.f := epi_of_epi_fac (f := (cokernel.π ((pencils R unit).map f)).f) (h := ((pencils R unit).map π).f) (congrArg Ops.Hom.f (show cokernel.π _ ≫ g = (pencils R unit).map π from cokernel.π_desc ..))
  have e (a) : len ((cokernel f.hom).obj a) = _ := (len_congr (PreservesCokernel.iso (GrMod.eval 𝒜 _ a) f.hom)).trans (len_cokernel (f.hom.app a))
  have : IsIso ((Ops.forget _ _).map g) := isIso_of_epi_of_len_le g.f <| by
    refine ((len_congr (PreservesCokernel.iso (Ops.forget _ _) ((pencils R unit).map f))).trans (len_cokernel _)).trans_le ?_
    change len (N.obj.obj _ ⊞ N.obj.obj _) - rank ((pencilOf unit M).hom (pencilOf unit N) f.hom).f ≤ len ((cokernel f.hom).obj _ ⊞ (cokernel f.hom).obj _)
    rw [pencilOf_hom, len_biprod, len_biprod, e, e]; linarith [rank_biprod_map (f.hom.app (low D)) (f.hom.app (high D))]
  have := isIso_of_reflects_iso g (Ops.forget _ _)
  rw [l.rank, ← len_congr (H.mapIso (asIso g)), l.len, l.len]

variable (T : Halves 𝒜)

variable (𝔸) in
abbrev Halves.axes : Grand.AxesMap 𝔸 𝔸 := have e (i) : T.od (𝔸.x i) = 𝔸.x i := (T.central (𝔸.cen i)).1
  ⟨.id _, T.od, fun _ _ => T.auxMap_mem, fun i y => (e i).symm ▸ (Subring.mem_center_iff.1 (𝔸.cen i).2 y).symm, fun i => ⟨1, Ideal.subset_span ⟨i, by simp [e]⟩⟩⟩

theorem Halves.exists_iso (M : GrMod 𝒜 (Spaces R)) (a) : Nonempty (T.part M a ≅ moved (T.axes 𝔸) 0 (M.twist a)) := by
  have cast {a a' b b'} (p : a = a') (q : b = b') (x) : M.act a b x ≫ eqToHom (congrArg M.obj q) = eqToHom (congrArg M.obj p) ≫ M.act a' b' x := by subst p q; simp
  have k (g : G) : g + a = g + 0 + a := by rw [add_zero]
  exact ⟨Axes.Hom.isoMk' (fun g => eqToIso (congrArg M.obj (k g))) fun _ _ _ m => (cast (k _) (k _) _).trans (_ ≫= (moved_act (T.axes 𝔸) 0 (M.twist a) m).symm)⟩

variable (R) in
include R in
theorem rows_mem {N : ℕ} (le : (numbers r).N ≤ N) {a} (m : a ∈ [low D, high D]) : ∃ n ∈ Icc 1 N, n • D.h = a := by
  have := (D.window R).order
  obtain rfl | rfl := List.mem_pair.1 m <;> exact ⟨_, mem_Icc.2 (by omega), rfl⟩

variable {T} {t isTest affine} (V : Carrier K R) (pos : 0 < (moduleLength R V.V).toReal) {M : GrMod 𝒜 (Spaces Kᵐᵒᵖ)} {a : G} {Q : 𝔸.Mod Kᵐᵒᵖ} {ν η : ℝ} {N : ℕ} (le : (numbers r).N ≤ N)
  (w : (Probe.mk D t isTest (T.axes 𝔸) affine).Weighs 0 Q ν η) (p : Away Kᵐᵒᵖ κ (T.part M a))
include pos le w

theorem size_pencils_le_of_roof (k : Generic.NearCommonModule κ D.h N (M.twist a) (coh 0 Q) η) : (Probe.mk D t isTest (T.axes 𝔸) affine).size V ((pencils _ unit).obj ⟨_, p⟩) ≤ ν / huge r + 3 * η := by
  obtain ⟨Z, u, v, k⟩ := k
  have zero (g) : (T.axes 𝔸).deg g + 0 = g := add_zero g
  refine w.le V (pencilOf unit ⟨_, p⟩) (T.exists_iso M a).some pos (pencilOf_total ..) (fun c m => ?_) u v fun g m => ?_
  · obtain ⟨n, l, e⟩ := rows_mem R (D := D) le (a := low D) (by simp)
    rw [moved_act _ _ _ (by simpa using c.u.mem)]
    change IsIso (Z.act (_ + 0) (_ + 0) (T.od c.u.cen))
    rw [add_zero, add_zero, (T.central _).1]; exact e ▸ (k n l).1.1 _ (unit c m)
  obtain ⟨n, l, rfl⟩ := rows_mem R le m
  rw [zero]; exact (k n l).2

theorem abs_size_le (v : M.twist a ⟶ coh 0 Q) (k : ∀ n ∈ Icc 1 N, isoError (v.app (n • D.h)) ≤ η) :
    |(Probe.mk D t isTest (T.axes 𝔸) affine).size V ((pencils _ unit).obj ⟨_, p⟩) - ν / huge r| ≤ η :=
  w.abs_le V (pencilOf unit ⟨_, p⟩) (T.exists_iso M a).some pos v fun g m => by
    obtain ⟨n, l, rfl⟩ := rows_mem R le m
    rw [show (T.axes 𝔸).deg (n • D.h) + 0 = n • D.h from add_zero _]; exact k n l

end FormsAsCovers.Summit.Prime.Lift
