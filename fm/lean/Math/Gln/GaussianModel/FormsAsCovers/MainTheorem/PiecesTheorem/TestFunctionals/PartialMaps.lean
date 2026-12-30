import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.AlmostRegularComplex
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Limit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.NearbyPolarisationRegularity

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset GenericFibreTheory.Rational Robustness.Ranks
open FormsAsCovers.Rate.Fast (toSpaces HasRows len_toSpaces)
open Transport.Frame (points toPoints rowModuleFunctor pointsIso liftToModuleHom)
open scoped ENNReal
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {R : Type} [Ring R] [BigLength R]
  {V M N : GrMod 𝒜 (ModuleCat.{0} R)} {a b c : G} {s : B} {W : Set G}
local notation "𝔤" => Grand.ParametrisedFamilies.gauge R

theorem act_comp {C : Type*} [Category C] [Preadditive C] (M : GrMod 𝒜 C) (m : s ∈ 𝒜 (b - a)) (c t) : M.act a c (t * s) = M.act a b s ≫ M.act b c t := by
  apply M.act_mul <;> first | exact m | exact sub_add_cancel ..

theorem mul_mem_sub {t} (m : s ∈ 𝒜 (b - a)) (k : t ∈ 𝒜 (c - b)) : t * s ∈ 𝒜 (c - a) := by simpa using SetLike.mul_mem_graded k m

theorem erank_gauge {M N : ModuleCat.{0} R} (f : M ⟶ N) : erank f = 𝔤 f.hom.range ⊥ := Diagonal.PartialClassEmbedding.erank_eq f

theorem elen_eq_top_bot (M : ModuleCat.{0} R) : elen M = 𝔤 (⊤ : Submodule R M) ⊥ := by rw [← imageLength_of_epi (𝟙 M), erank_gauge]; simp

abbrev spaces (h : HasRows M) : GrMod 𝒜 (Spaces R) := toSpaces.obj ⟨M, h⟩

def spacesMap (h : HasRows M) (k : HasRows N) (f : M ⟶ N) : spaces h ⟶ spaces k := toSpaces.map (ObjectProperty.homMk f)

theorem rank_spacesMap (h : HasRows M) (k : HasRows N) (f a) : rank ((spacesMap h k f).app a) = (erank (f.app a)).toReal := Language.Thick.rank_eq_erank _ (f.app a) (.refl _)

theorem rank_spaces (h : HasRows M) (a b s) : rank ((spaces h).act a b s) = (erank (M.act a b s)).toReal := Language.Thick.rank_eq_erank _ (M.act a b s) (.refl _)

theorem hasRows_rowModule (M : GrMod 𝒜 (Spaces R)) : HasRows ((rowModuleFunctor R 𝒜).obj M) := fun a => (Frame.length_gradedPoints_obj M a).trans_ne ENNReal.ofReal_ne_top

def pointRowsModuleIso (M : GrMod 𝒜 (Spaces R)) : M ≅ spaces (hasRows_rowModule M) :=
  GrMod.isoMk (fun a => ObjectProperty.isoMk _ ((pointsIso R).app (M.obj a).obj)) fun a b x => ObjectProperty.hom_ext _ ((pointsIso R).hom.naturality (M.act a b x).hom)

variable (V) in
structure Part where
  row (a : G) : Submodule R (V.obj a)
  keeps ⦃a b : G⦄ ⦃s : B⦄ : s ∈ 𝒜 (b - a) → row a ≤ (row b).comap (V.act a b s).hom

namespace Part
instance : Preorder (Part V) := .lift row
instance : Top (Part V) := ⟨⊤, fun _ _ _ _ => le_top⟩
instance : Bot (Part V) := ⟨⊥, fun _ _ _ _ => bot_le⟩
instance : Min (Part V) := ⟨fun X Y => ⟨X.row ⊓ Y.row, fun _ _ _ m => inf_le_inf (X.keeps m) (Y.keeps m)⟩⟩
variable (Y X : Part V) {Y' X' Z : Part V}

abbrev sub : GrMod 𝒜 (ModuleCat.{0} R) := .mk' (fun a => .of R (Y.row a)) (fun a b s m => ModuleCat.ofHom ((V.act a b s).hom.restrict (Y.keeps m)))
  (fun _ _ _ _ _ _ => by ext; simp) (fun _ _ => by ext; simp) fun _ _ _ _ _ m _ _ => by ext; simp [act_comp V m]

theorem act_sub (m : s ∈ 𝒜 (b - a)) : Y.sub.act a b s = ModuleCat.ofHom ((V.act a b s).hom.restrict (Y.keeps m)) := GrMod.mk'_act m

def ι : Y.sub ⟶ V := GrMod.homMk (fun a => ModuleCat.ofHom (Y.row a).subtype) fun _ _ _ m => by rw [GrMod.mk'_act m]; rfl

abbrev quot : GrMod 𝒜 (ModuleCat.{0} R) := .mk' (fun a => .of R (V.obj a ⧸ X.row a)) (fun a b s m => ModuleCat.ofHom ((X.row a).mapQ _ (V.act a b s).hom (X.keeps m)))
  (fun _ _ _ _ _ _ => by ext; simp) (fun _ _ => by ext; simp) fun _ _ _ _ _ m _ _ => by ext; simp [act_comp V m]

def proj : V ⟶ X.quot := GrMod.homMk (fun a => ModuleCat.ofHom (X.row a).mkQ) fun _ _ _ m => by rw [GrMod.mk'_act m]; rfl

abbrev map (f : V ⟶ M) : Part M := ⟨fun a => (Y.row a).map (f.app a).hom, fun a b s m _ ⟨v, i, e⟩ => ⟨_, Y.keeps m i, e ▸ congr($(f.comm a b s) v)⟩⟩

abbrev mod := (Y.map X.proj).sub

theorem elen_mod_obj (a) : elen ((Y.mod X).obj a) = 𝔤 (Y.row a) (X.row a) := (Diagonal.PartialClassEmbedding.gauge_eq ..).symm

theorem erank_ι {N} (f : V.obj a ⟶ N) : erank (Y.ι.app a ≫ f) = 𝔤 ((Y.row a).map f.hom) ⊥ :=
  (erank_gauge _).trans (congrArg (𝔤 · ⊥) ((LinearMap.range_comp ..).trans (congrArg _ (Y.row a).range_subtype)))

theorem finite (h : HasRows V) (A C : Submodule R (V.obj a)) : 𝔤 A C ≠ ∞ := ne_top_of_le_ne_top (elen_eq_top_bot (V.obj a) ▸ h a) ((𝔤).mono le_top bot_le)

theorem finite_sub (h : HasRows V) : HasRows Y.sub := fun a => (elen_eq_top_bot _).trans_ne (((𝔤).top_bot_subtype (Y.row a)).trans_ne (finite h _ _))

theorem finite_mod (h : HasRows V) : HasRows (Y.mod X) := fun a => (elen_mod_obj Y X a).trans_ne (finite h _ _)

variable {Y X}

def step {Y' X' : Part M} (f : V.obj a ⟶ M.obj b) (y : Y.row a ≤ (Y'.row b).comap f.hom) (x : X.row a ≤ (X'.row b).comap f.hom) : (Y.mod X).obj a ⟶ (Y'.mod X').obj b :=
  ModuleCat.ofHom (((X.row a).mapQ _ f.hom x).restrict fun _ ⟨v, i, e⟩ => ⟨f v, y i, e ▸ rfl⟩)

theorem erank_step {Y' X' : Part M} (f : V.obj a ⟶ M.obj b) (y : Y.row a ≤ (Y'.row b).comap f.hom) (x : X.row a ≤ (X'.row b).comap f.hom) :
    erank (step f y x) = 𝔤 ((Y.row a).map f.hom) (X'.row b) := by
  have : Mono ((Y'.map X'.proj).ι.app b) := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  refine (imageLength_comp_mono _ ((Y'.map X'.proj).ι.app b)).symm.trans (((Y.map X.proj).erank_ι (ModuleCat.ofHom ((X.row a).mapQ _ f.hom x))).trans ?_)
  refine .trans ?_ (((𝔤).map_bot (f := (X'.row b).mkQ) _).trans (congrArg _ (X'.row b).ker_mkQ))
  exact congrArg (𝔤 · ⊥) ((Submodule.map_comp ..).symm.trans (Submodule.map_comp f.hom (X'.row b).mkQ _))

theorem act_mod (m : s ∈ 𝒜 (b - a)) : (Y.mod X).act a b s = step (V.act a b s) (Y.keeps m) (X.keeps m) := by
  have e : X.quot.act a b s = ModuleCat.ofHom ((X.row a).mapQ _ (V.act a b s).hom (X.keeps m)) := GrMod.mk'_act m
  exact ((Y.map X.proj).act_sub m).trans (ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext congr($e (Subtype.val v))))

theorem hom_ext {N} {f g : (Y.mod X).obj a ⟶ N} (h : ∀ v (m : v ∈ Y.row a), f ⟨_, v, m, rfl⟩ = g ⟨_, v, m, rfl⟩) : f = g := by ext ⟨_, v, m, rfl⟩; exact h v m

def hom (y : Y ≤ Y') (x : X ≤ X') : Y.mod X ⟶ Y'.mod X' :=
  GrMod.homMk (fun a => step (𝟙 _) (y a) (x a)) fun _ _ _ m => by rw [act_mod m, act_mod m]; exact hom_ext fun _ _ => rfl

variable (h : HasRows V)

variable (Y X) in
def sp : GrMod 𝒜 (Spaces R) := spaces (finite_mod Y X h)

def spMap (y : Y ≤ Y') (x : X ≤ X') : Y.sp X h ⟶ Y'.sp X' h := spacesMap _ _ (hom y x)

theorem len_subquotient_eq (a) : len ((Y.sp X h).obj a) = (𝔤 (Y.row a) (X.row a)).toReal := (len_toSpaces ..).trans (congrArg _ (elen_mod_obj ..))

theorem rank_spMap (y : Y ≤ Y') (x : X ≤ X') (a) : rank ((spMap h y x).app a) = (𝔤 (Y.row a) (X'.row a)).toReal :=
  (rank_spacesMap ..).trans (congrArg _ ((erank_step (𝟙 _) (y a) (x a)).trans (by simp)))

theorem rank_act (m : s ∈ 𝒜 (b - a)) : rank ((Y.sp X h).act a b s) = (𝔤 ((Y.row a).map (V.act a b s).hom) (X.row b)).toReal := by
  rw [sp, rank_spaces, act_mod m, erank_step]

theorem exists_short (x : X ≤ Y) (y : Y ≤ Z) : ∃ z, (ShortComplex.mk (spMap h y (le_refl X)) (spMap h le_rfl x) z).ShortExact := by
  have z : hom y (le_refl X) ≫ hom le_rfl x = 0 := GrMod.hom_ext fun a => hom_ext fun v m => Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 m)
  refine ⟨(toSpaces.map_comp ..).symm.trans ((congrArg toSpaces.map (ObjectProperty.hom_ext _ z)).trans (toSpaces.map_zero ..)), (GrMod.shortExact_iff _).2 fun a => ?_⟩
  refine .mk' (exact_of_len_le ?_) ((mono_iff_rank _).2 ((rank_spMap h y le_rfl a).trans (len_subquotient_eq h a).symm)) ((epi_iff_rank _).2 ((rank_spMap h le_rfl x a).trans (len_subquotient_eq h a).symm))
  change len ((Z.sp X h).obj a) ≤ rank ((spMap h y (le_refl X)).app a) + rank ((spMap h (le_refl Z) x).app a)
  rw [len_subquotient_eq, rank_spMap, rank_spMap, ← (𝔤).add_of_le (y a) (x a), add_comm]; exact ENNReal.toReal_add_le

variable (Y) in
def incl : Y.mod ⊥ ⟶ V := Part.ι _ ≫ GrMod.homMk (fun a => ModuleCat.ofHom ((⊥ : Submodule R (V.obj a)).liftQ .id bot_le)) fun _ _ _ m => by
  rw [GrMod.mk'_act m]; exact ModuleCat.hom_ext (Submodule.linearMap_qext _ rfl)

theorem erank_incl {N} (f : V.obj a ⟶ N) : erank (Y.incl.app a ≫ f) = 𝔤 ((Y.row a).map f.hom) ⊥ :=
  ((Y.map (⊥ : Part V).proj).erank_ι (ModuleCat.ofHom ((⊥ : Submodule R (V.obj a)).liftQ .id bot_le) ≫ f)).trans (congrArg (𝔤 · ⊥) (Submodule.map_comp ..).symm)

theorem mono_incl : Mono (spacesMap (finite_mod Y ⊥ h) h Y.incl) := (GrMod.mono_iff _).2 fun a => by
  rw [mono_iff_rank, rank_spacesMap, len_toSpaces, elen_mod_obj, ← Category.comp_id (Y.incl.app a), erank_incl, ModuleCat.hom_id, Submodule.map_id]; rfl

theorem exists_mono {M : GrMod 𝒜 (Spaces R)} (Y : Part V) (e : M ≅ spaces h) : ∃ φ : Y.sp ⊥ h ⟶ M, Mono φ := ⟨_, mono_comp' (mono_incl (Y := Y) h) (IsIso.mono_of_iso e.inv)⟩

end Part

variable (W V M) in
structure Shadow where
  app (a : W) : V.obj a ⟶ M.obj a
  comm (a b : W) ⦃s : B⦄ : s ∈ 𝒜 (b - a) → V.act a b s ≫ app b = app a ≫ M.act a b s

namespace Shadow

def of (f : V ⟶ M) : Shadow V M W := ⟨(f.app ·), fun _ _ _ _ => f.comm ..⟩

variable (f : Shadow V M W)

def comp (g : Shadow M N W) : Shadow V N W := ⟨fun a => f.app a ≫ g.app a, fun a b _ m => by rw [reassoc_of% f.comm a b m, g.comm a b m, Category.assoc]⟩

def mono {W'} (l : W' ⊆ W) : Shadow V M W' := ⟨fun a => f.app ⟨a, l a.2⟩, fun _ _ => f.comm ⟨_, _⟩ ⟨_, _⟩⟩

def gen (X : Part V) : Part M where
  row b := ⨆ (a : W) (s : 𝒜 (b - a)), ((X.row a).map (f.app a).hom).map (M.act a b s).hom
  keeps _ c t m := iSup₂_le fun a s => Submodule.map_le_iff_le_comap.1 <| le_iSup₂_of_le a ⟨_, mul_mem_sub s.2 m⟩ <| by
    rw [act_comp M s.2]; exact (Submodule.map_comp ..).ge

theorem row_gen (X : Part V) (a : W) : (f.gen X).row a = (X.row a).map (f.app a).hom :=
  le_antisymm (iSup₂_le fun b s => by rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨_, X.keeps s.2 m, congr($(f.comm b a s.2) v)⟩)
    (le_iSup₂_of_le a ⟨1, by rw [sub_self]; exact SetLike.one_mem_graded 𝒜⟩ (by simp))

theorem gen_mono : Monotone f.gen := fun _ _ l _ => iSup₂_mono fun a _ => Submodule.map_mono (Submodule.map_mono (l a))

theorem le_gen (X : Part V) (a : W) : X.row a ≤ ((f.gen X).row a).comap (f.app a).hom := Submodule.map_le_iff_le_comap.1 (f.row_gen X a).ge

def mod (Y X : Part V) : Shadow (Y.mod X) ((f.gen Y).mod (f.gen X)) W := ⟨fun a => Part.step (f.app a) (f.le_gen Y a) (f.le_gen X a), fun a b _ m => by
  rw [Part.act_mod m, Part.act_mod m]; exact Part.hom_ext fun v _ => Subtype.ext (congrArg Submodule.Quotient.mk congr($(f.comm a b m) v))⟩

end Shadow

def error {M N : ModuleCat.{0} R} (f : M ⟶ N) : ℝ := (elen M).toReal + (elen N).toReal - 2 * (erank f).toReal

variable {κ : Kind 𝒜} {h : G} {K n : ℕ} {η δ : ℝ}

variable (κ h K) in
def window : Set G := {c | ∃ n ∈ Icc 1 K, c = n • h ∨ ∃ y ∈ κ.unit, c = n • h - y.g}

abbrev rung (m : n ∈ Icc 1 K) : window κ h K := ⟨n • h, n, m, .inl rfl⟩

variable (κ h K V) in
def IsOnto : Prop := ∀ n ∈ Icc 1 K, ∀ y ∈ κ.unit, Epi (V.act (n • h - y.g) (n • h) y.x)

variable (κ h K V M η) in
structure Casts : Prop where
  finite {a : G} : a ∈ window κ h K → elen (V.obj a) ≠ ∞
  near : ∃ f : Shadow V M (window κ h K), ∀ n (m : n ∈ Icc 1 K), error (f.app (rung m)) ≤ η

variable [Module ℝ G] [Algebra ℚ R]

theorem NearCommonModule.trans {A C D : GrMod 𝒜 (Spaces R)} (x : NearCommonModule κ h K A C η) : NearCommonModule κ h K C D δ → NearCommonModule κ h K A D (η + δ + δ) := fun ⟨_, u, v, k⟩ =>
  (x.pull u fun n m => ⟨(k n m).1.1, (k n m).2.1⟩).push v fun n m => ⟨(k n m).1.2.2, (k n m).2.2⟩

theorem NearCommonModule.of_onto {Z A C : GrMod 𝒜 (Spaces R)} (u : Z ⟶ A) (v : Z ⟶ C) (k : ∀ n ∈ Icc 1 K, (∀ y ∈ κ.unit, Epi (Z.act (n • h - y.g) (n • h) y.x)) ∧
    (κ.Inverts A (n • h) ∧ κ.Inverts C (n • h)) ∧ isoError (u.app (n • h)) ≤ η ∧ isoError (v.app (n • h)) ≤ η) : NearCommonModule κ h K A C η := by
  refine ⟨_, image.ι (biprod.lift u v) ≫ biprod.fst, image.ι _ ≫ biprod.snd, fun n m => ?_⟩
  obtain ⟨onto, inv, x, y⟩ := k n m
  generalize n • h = c at onto inv x y
  have err {D} (p : A ⊞ C ⟶ D) : isoError ((image.ι (biprod.lift u v) ≫ p).app c) ≤ isoError ((biprod.lift u v ≫ p).app c) := by
    grw [isoError_eq, isoError_eq, len_image_obj, rank_le_src ((biprod.lift u v).app _)]
    gcongr; rw [← image.fac_assoc (biprod.lift u v) p, GrMod.comp_app]; exact rank_comp_le_right ..
  refine ⟨⟨fun y l => ?_, inv⟩, (err _).trans (by rwa [biprod.lift_fst]), (err _).trans (by rwa [biprod.lift_snd])⟩
  have := onto y l; have := inv.1 y l; have := inv.2 y l
  have := epi_act_sum (M := A) (N := C) (a := c - y.g) (b := c) (x := y.x) inferInstance inferInstance
  have := isIso_of_epi_of_len_le ((A ⊞ C).act (c - y.g) c y.x) (by rw [len_sum, len_sum, len_congr (asIso (A.act (c - y.g) c y.x)), len_congr (asIso (C.act (c - y.g) c y.x))])
  exact @isIso_of_mono_of_epi _ _ _ _ _ _ (mono_act (image.ι (biprod.lift u v)) inferInstance) (epi_act (factorThruImage (biprod.lift u v)) inferInstance)

set_option maxHeartbeats 600000 in
theorem Casts.nearCommonModule_of_casts (x : Casts V M κ h K η) (y : Casts V N κ h K η) (onto : IsOnto V κ h K) (p : HasRows M) (q : HasRows N)
    (inv : ∀ n ∈ Icc 1 K, κ.Inverts (spaces p) (n • h) ∧ κ.Inverts (spaces q) (n • h)) : NearCommonModule κ h K (spaces p) (spaces q) η := by
  obtain ⟨⟨f, u⟩, g, v⟩ := And.intro x.near y.near
  let F : Shadow V (M ⊞ N) (window κ h K) := ⟨fun a => (f.comp (.of biprod.inl)).app a + (g.comp (.of biprod.inr)).app a, fun a b _ m => by
    rw [Preadditive.comp_add, Preadditive.add_comp, Shadow.comm _ a b m, Shadow.comm _ a b m]⟩
  have fin : HasRows (F.gen ⊤).sub := Part.finite_sub _ fun a =>
    ((objectLength_congr (@Functor.mapBiprod _ _ _ _ _ _ (GrMod.eval 𝒜 _ a) M N _ _ (have := preservesBinaryBiproducts_of_preservesBiproducts (GrMod.eval 𝒜 (ModuleCat.{0} R) a)
      inferInstance))).trans (objectLength_biprod ..)).trans_ne (ENNReal.add_ne_top.2 ⟨p a, q a⟩)
  let e (a : window κ h K) : V.obj a ⟶ (F.gen ⊤).sub.obj a := ModuleCat.ofHom ((F.app a).hom.codRestrict _ fun _ => F.le_gen ⊤ a trivial)
  have epi (a) : Epi (e a) := (ModuleCat.epi_iff_surjective _).2 fun w => ((F.row_gen ⊤ a).le w.2).imp fun _ k => Subtype.ext k.2
  have err {D} (d : HasRows D) (j : M ⊞ N ⟶ D) (a : window κ h K) {t} (k : F.app a ≫ j.app a = t) : isoError ((spacesMap fin d (Part.ι _ ≫ j)).app a) ≤ error t := by
    rw [isoError_eq, rank_spacesMap, len_toSpaces, len_toSpaces, ← k, error, ← imageLength_epi_comp (e a), ← imageLength_of_epi (e a)]
    exact sub_le_sub_right (add_le_add_left (ENNReal.toReal_mono (x.finite a.2) (imageLength_le_src _)) _) _
  refine .of_onto _ _ fun n m => ⟨fun y o => (epi_iff_rank _).2 ?_, inv n m,
    (err p biprod.fst (rung m) (by simp [F, Shadow.comp, Shadow.of, ← GrMod.comp_app])).trans (u n m),
    (err q biprod.snd (rung m) (by simp [F, Shadow.comp, Shadow.of, ← GrMod.comp_app])).trans (v n m)⟩
  have mem : y.x ∈ 𝒜 (n • h - (n • h - y.g)) := by rw [sub_sub_cancel]; exact y.mem
  have := onto n m y o
  have : Epi ((F.gen ⊤).sub.act (n • h - y.g) (n • h) y.x) := epi_of_epi_fac (f := e ⟨_, n, m, .inr ⟨y, o, rfl⟩⟩) (h := V.act (n • h - y.g) (n • h) y.x ≫ e (rung m)) <| by
    rw [GrMod.mk'_act mem]; exact ModuleCat.hom_ext (LinearMap.ext fun w => Subtype.ext congr($(F.comm ⟨_, n, m, .inr ⟨y, o, rfl⟩⟩ (rung m) mem) w).symm)
  rw [rank_spaces, imageLength_of_epi, len_toSpaces]

end FormsAsCovers.Summit.Generic
