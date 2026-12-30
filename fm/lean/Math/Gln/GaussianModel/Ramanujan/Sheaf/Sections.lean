import Gln.GaussianModel.Ramanujan.Sheaf.Regular
import Gln.GaussianModel.Ramanujan.Sheaf.Tensor
import Gln.GaussianModel.Ramanujan.Variety.Koszul.FiniteModuleProducts

namespace RamanujanBound.GrMod
open CategoryTheory Limits Function Variety Filter TensorProduct
noncomputable section

variable {k : Type} [CommRing k] {X : Variety k} [X.Projective] {C D : Type} [SmallCategory C] [Abelian C] [SmallCategory D] [Abelian D]
  (E : X.Sheaf C) {F : X.Sheaf C} (V : X.Mod) {V' V'' : X.Mod} [Module.Finite X.A V] [Module.Finite X.A V'] [Module.Finite X.A V''] {a b c g : X.G}

def tensorIso : V.tensor E.el ≅ (E.tensor V).el := Mod.isoOfBijective ⟨E.tensorElements V _, E.tensorElements_mem V _⟩ (E.tensorElements_bijective V _)

theorem good_tensor : (E.tensor V).el.Good g ↔ (E.el.tensor V).Good g := by
  let e := (TensorProduct.comm X.A E.el V).trans (.ofBijective _ (E.tensorElements_bijective V (FreydMitchellEmbedding C)))
  refine (Mod.good_congr (Mod.ofHom (E.el.tensor V) (E.tensor V).el e.toLinearMap fun g t h => ?_) e.bijective).symm
  refine (Submodule.span_le (p := ((E.tensor V).el.deg g).comap (e.toLinearMap.restrictScalars k))).2 ?_ h
  rintro _ ⟨a, b, m, hm, v, hv, rfl, rfl⟩
  exact E.tensorElements_mem V _ (V.tmul_mem _ hv hm)

theorem isRegular_tensor [E.IsRegular] (h : ∀ x : X.Point, Module.Flat x.Ring (x.Stalk E.el) ∨ Module.Flat x.Ring (x.Stalk V)) :
    (E.tensor V).IsRegular := by
  obtain ⟨B, hB⟩ := Mod.exists_good_tensor V
  exact ⟨(B.eventually_all.2 fun b _ => (tendsto_add_large b).eventually E.isRegular).mono fun g e => (E.good_tensor V).2 (hB _ h g e)⟩

class RegularNear (Z : Set X.Point) : Prop where
  out (V : X.Mod) [Module.Finite X.A V] : X.supp V ⊆ Z → (E.tensor V).IsRegular

theorem regularNear_of_flat [E.IsRegular] {Z : Set X.Point} (h : X.FlatOn Z E.el) : E.RegularNear Z :=
  ⟨fun V _ l => E.isRegular_tensor V fun x => (em (x ∈ X.supp V)).imp (fun m => h x (l m)) fun n =>
    have : Subsingleton (x.Stalk V) := Module.notMem_support_iff.1 n; inferInstance⟩

abbrev sec : X.Sheaf C := (E.tensor V).sat

def sectionOfElement : V ⊗[X.A] E.el →ₗ[X.A] (E.sec V).el := (E.tensor V).toSat.el.hom ∘ₗ E.tensorElements V _

abbrev toSec : V.tensor E.el ⟶ (E.sec V).el := ⟨E.sectionOfElement V, fun h => (E.tensor V).toSat.el.map_mem (E.tensorElements_mem V _ h)⟩

theorem isoOn_sectionOfElement : X.IsoOn .univ (E.sectionOfElement V) := (isoNear_toSatOn _ _).isoOn.comp (.of_bijective (E.tensorElements_bijective V _))

theorem sectionOfElement_tmul {v : V} (hv : v ∈ V.deg g) (e : g + a = b) (m) :
    E.sectionOfElement V (v ⊗ₜ E.of _ a m) = (E.sec V).of _ b ((FreydMitchellEmbedding C).map (E.tmul V a b v ≫ (E.tensor V).toSat.app b) m) := by
  simp [sectionOfElement, E.tensorElements_tmul V _ hv e]

theorem op_sectionOfElement (r t) : (E.sec V).op _ r (E.sectionOfElement V t) = E.sectionOfElement V ((E.op (FreydMitchellEmbedding C) r).hom.lTensor V t) := by
  simp [sectionOfElement, tensorElements_op, modMap_op]

variable {V}

def secLin (u : V →ₗ[X.A] V') : (E.sec V).el →ₗ[X.A] (E.sec V').el := Classical.epsilon fun v => ∀ t, v (E.sectionOfElement V t) = E.sectionOfElement V' (u.rTensor _ t)

def secHom (u : V →ₗ[X.A] V') (a b : X.G) : (E.sec V).obj a ⟶ (E.sec V').obj b :=
  Classical.epsilon fun f => ∀ m, (E.sec V').of _ b ((FreydMitchellEmbedding C).map f m) = (E.sec V').el.proj b (E.secLin u ((E.sec V).of _ a m))

def secMap (u : V ⟶ V') : E.sec V ⟶ E.sec V' := satMap _ (E.lTensor u)

variable {E} in
abbrev Hom.sec (f : E ⟶ F) (V : X.Mod) [Module.Finite X.A V] : E.sec V ⟶ F.sec V := satMap _ (rTensor V f)

variable [HasSat .univ (E.tensor V')]

variable {E} in
theorem sec_ext {f f' : (F.sec V).el →ₗ[X.A] (E.sec V').el} (h : ∀ v m, f (F.sectionOfElement V (v ⊗ₜ m)) = f' (F.sectionOfElement V (v ⊗ₜ m))) : f = f' :=
  (saturated _ _).hom_ext (f := F.toSec V) (F.isoOn_sectionOfElement V).surj (LinearMap.congr_fun (ext' (g := f ∘ₗ F.sectionOfElement V) (h := f' ∘ₗ F.sectionOfElement V) h))

@[simp] theorem secLin_sectionOfElement (u : V →ₗ[X.A] V') (t) : E.secLin u (E.sectionOfElement V t) = E.sectionOfElement V' (u.rTensor _ t) :=
  Classical.epsilon_spec ((saturated _ _).exists_extend (f := E.toSec V) (E.isoOn_sectionOfElement V) (E.sectionOfElement V' ∘ₗ u.rTensor _)) t

@[simp] theorem secLin_id : E.secLin (.id : V' →ₗ[X.A] V') = .id := sec_ext (by simp)
@[simp] theorem secLin_zero : E.secLin (0 : V →ₗ[X.A] V') = 0 := sec_ext (by simp)
@[simp] theorem secLin_add (u v : V →ₗ[X.A] V') : E.secLin (u + v) = E.secLin u + E.secLin v := sec_ext (by simp)
@[simp] theorem secLin_sub (u v : V →ₗ[X.A] V') : E.secLin (u - v) = E.secLin u - E.secLin v := sec_ext (by simp)
@[simp] theorem secLin_smul (x : X.A) (u : V →ₗ[X.A] V') : E.secLin (x • u) = x • E.secLin u := sec_ext (by simp)

theorem secLin_comp [HasSat .univ (E.tensor V'')] (u : V →ₗ[X.A] V') (v : V' →ₗ[X.A] V'') : E.secLin (v ∘ₗ u) = E.secLin v ∘ₗ E.secLin u :=
  sec_ext (by simp)

theorem secLin_op (u : V →ₗ[X.A] V') (r m) : E.secLin u ((E.sec V).op _ r m) = (E.sec V').op _ r (E.secLin u m) :=
  LinearMap.congr_fun (sec_ext (f := E.secLin u ∘ₗ ((E.sec V).op _ r).hom) (f' := ((E.sec V').op _ r).hom ∘ₗ E.secLin u) (by simp [op_sectionOfElement])) m

theorem secLin_mem {u : V →ₗ[X.A] V'} (hu : u ∈ V.homDeg V' g) : E.secLin u ∈ (E.sec V).el.homDeg (E.sec V').el g := by
  refine (saturated _ _).mem_homDeg (f := E.toSec V) (E.isoOn_sectionOfElement V).surj fun d t ht =>
    (Submodule.span_le (p := ((E.sec V').el.deg (d + g)).comap ((E.secLin u ∘ₗ E.sectionOfElement V).restrictScalars k))).2 ?_ ht
  rintro _ ⟨a, b, v, hv, m, hm, rfl, rfl⟩
  simpa using (E.toSec V').map_mem (V'.tmul_mem (l := a + b + g) _ (hu _ _ hv) hm)

theorem of_secHom' (u : V →ₗ[X.A] V') (m) :
    (E.sec V').of _ b ((FreydMitchellEmbedding C).map (E.secHom u a b) m) = (E.sec V').el.proj b (E.secLin u ((E.sec V).of _ a m)) :=
  Classical.epsilon_spec (exists_app (((E.sec V').el.proj b).toAddMonoidHom.comp (E.secLin u).toAddMonoidHom) a b (by simp) (by simp [secLin_op])) m

theorem of_secHom {u : V →ₗ[X.A] V'} (hu : u ∈ V.homDeg V' (b - a)) (m) :
    (E.sec V').of _ b ((FreydMitchellEmbedding C).map (E.secHom u a b) m) = E.secLin u ((E.sec V).of _ a m) :=
  (E.of_secHom' u m).trans (Mod.proj_of_mem _ (by simpa using E.secLin_mem hu a _ (of_mem _ _ m)))

variable {E} in
theorem obj_ext {W : C} {f f' : W ⟶ F.obj a} (h : ∀ m, F.of _ a ((FreydMitchellEmbedding C).map f m) = F.of _ a ((FreydMitchellEmbedding C).map f' m)) : f = f' :=
  hom_ext_elements (FreydMitchellEmbedding C) (by simpa using h)

@[simp] theorem secHom_id : E.secHom (.id : V' →ₗ[X.A] V') a a = 𝟙 _ := obj_ext fun m => by rw [of_secHom']; simp [← of_part]
@[simp] theorem secHom_zero : E.secHom (0 : V →ₗ[X.A] V') a b = 0 := obj_ext fun m => by rw [of_secHom']; simp
@[simp] theorem secHom_add (u v : V →ₗ[X.A] V') : E.secHom (u + v) a b = E.secHom u a b + E.secHom v a b :=
  obj_ext fun m => by simp [-of_inj, of_secHom']

@[simp] theorem secHom_sum {ι : Type*} (s : Finset ι) (u : ι → V →ₗ[X.A] V') : E.secHom (∑ i ∈ s, u i) a b = ∑ i ∈ s, E.secHom (u i) a b :=
  map_sum (AddMonoidHom.mk' (fun u : V →ₗ[X.A] V' => E.secHom u a b) E.secHom_add) u s

@[simp] theorem secHom_sub (u v : V →ₗ[X.A] V') : E.secHom (u - v) a b = E.secHom u a b - E.secHom v a b :=
  map_sub (AddMonoidHom.mk' (fun u : V →ₗ[X.A] V' => E.secHom u a b) E.secHom_add) u v

@[reassoc] theorem secHom_comp [HasSat .univ (E.tensor V'')] {u : V →ₗ[X.A] V'} (hu : u ∈ V.homDeg V' (b - a)) (v : V' →ₗ[X.A] V'') :
    E.secHom u a b ≫ E.secHom v b c = E.secHom (v ∘ₗ u) a c := obj_ext fun m => by
  rw [Functor.map_comp, ModuleCat.comp_apply, of_secHom', E.of_secHom hu, of_secHom', secLin_comp]; rfl

@[reassoc] theorem act_secHom {x : X.A} (hx : x ∈ X.deg (b - a)) (u : V →ₗ[X.A] V') :
    (E.sec V).act a b x ≫ E.secHom u b c = E.secHom (x • u) a c := obj_ext fun m => by simp [-of_inj, of_secHom', of_act _ _ hx]

@[reassoc] theorem secHom_act {x : X.A} (hx : x ∈ X.deg (c - b)) (u : V →ₗ[X.A] V') :
    E.secHom u a b ≫ (E.sec V').act b c x = E.secHom (x • u) a c :=
  obj_ext fun m => by simp [-of_inj, of_secHom', of_act _ _ hx, Mod.proj_smul _ hx]

@[simp] theorem modMap_secMap_eq_secLin (u : V ⟶ V') : (modMap (FreydMitchellEmbedding C) (E.secMap u)).hom = E.secLin u.hom := sec_ext fun v m => by
  rw [secLin_sectionOfElement]
  simpa only [sectionOfElement, LinearMap.comp_apply, tensorElements_lTensor, modMap_comp, Mod.hom_comp, secMap] using
    congr(modMap (FreydMitchellEmbedding C) $(toSatOn_satMap (Z := .univ) (E.lTensor u)) (E.tensorElements V _ (v ⊗ₜ m)))

theorem secMap_app (u : V ⟶ V') : (E.secMap u).app a = E.secHom u.hom a a :=
  obj_ext fun m => by rw [E.of_secHom (hom_mem u a), ← modMap_secMap_eq_secLin, modMap_of]

@[simp] theorem secMap_id : E.secMap (𝟙 V') = 𝟙 _ := by simp [secMap]
@[simp] theorem secMap_zero : E.secMap (0 : V ⟶ V') = 0 := hom_ext_el (by simp)
@[simp] theorem secMap_add (u v : V ⟶ V') : E.secMap (u + v) = E.secMap u + E.secMap v := hom_ext_el (by simp)
@[simp] theorem secMap_comp [HasSat .univ (E.tensor V'')] (u : V ⟶ V') (v : V' ⟶ V'') : E.secMap (u ≫ v) = E.secMap u ≫ E.secMap v := by
  simp [secMap]

@[reassoc] theorem toSat_secHom (u : V →ₗ[X.A] V') :
    (E.tensor V).toSat.app a ≫ E.secHom u a b = E.tensorHom V V' a b u ≫ (E.tensor V').toSat.app b := tensor_ext fun c v hv => obj_ext fun m => by
  rw [← Category.assoc, Functor.map_comp, ModuleCat.comp_apply, of_secHom', ← E.sectionOfElement_tmul V hv (sub_add_cancel ..), secLin_sectionOfElement,
    E.tmul_tensorHom_assoc hv, LinearMap.rTensor_tmul]
  induction u v using V'.induction with
  | add v w a b => simp only [add_tmul, map_add, a, b]; simp
  | mem g v hv =>
    by_cases e : g + c = b
    · rw [E.sectionOfElement_tmul V' hv e, ← of_part, part_of]
    · rw [E.sectionOfElement_tmul V' hv rfl, ← of_part, part_of_ne _ _ e, E.tmul_of_ne hv e]; simp

variable {E} in
@[simp] theorem sec_sectionOfElement (f : F ⟶ E) (t) : modMap (FreydMitchellEmbedding C) (f.sec V') (F.sectionOfElement V' t) = E.sectionOfElement V' (f.el.hom.lTensor V' t) := by
  simpa only [sectionOfElement, LinearMap.comp_apply, tensorElements_modMap, modMap_comp, Mod.hom_comp] using
    congr(modMap (FreydMitchellEmbedding C) $(toSatOn_satMap (Z := .univ) (rTensor V' f)) (F.tensorElements V' _ t))

variable {E} in
theorem secLin_sec [HasSat .univ (E.tensor V)] [HasSat .univ (F.tensor V')] (f : F ⟶ E) (u : V →ₗ[X.A] V') (m) :
    E.secLin u ((f.sec V).el m) = (f.sec V').el (F.secLin u m) :=
  LinearMap.congr_fun (sec_ext (f := E.secLin u ∘ₗ (f.sec V).el.hom) (f' := (f.sec V').el.hom ∘ₗ F.secLin u) (by simp)) m

variable {E} in
@[reassoc] theorem sec_secHom [HasSat .univ (E.tensor V)] [HasSat .univ (F.tensor V')] (f : F ⟶ E) (u : V →ₗ[X.A] V') :
    (f.sec V).app a ≫ E.secHom u a b = F.secHom u a b ≫ (f.sec V').app b := obj_ext fun m => by
  simp only [Functor.map_comp, ModuleCat.comp_apply, of_secHom', ← modMap_of, secLin_sec, Mod.proj_hom]

variable (V') in
theorem exists_secIso : ∃ e : (V'.tensor E.el).H 0 ≅ (E.sec V').el, ∀ t, e.hom (X.toH _ t) = E.sectionOfElement V' t := by
  have i := (V'.tensor E.el).isoOn_univ_toH_hom
  obtain ⟨v, e⟩ := (saturated (E.tensor V') _).exists_hom i (E.toSec V')
  have j : X.IsoOn .univ (v.hom ∘ₗ (V'.tensor E.el).toH.hom) := (LinearMap.ext e : v.hom ∘ₗ _ = E.sectionOfElement V').symm ▸ E.isoOn_sectionOfElement V'
  exact ⟨Mod.isoOfBijective v (SaturatedOn.bijective (saturated_H _) (saturated _ _) (j.of_comp_right i.surj)), e⟩

variable (V') (T : C ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]

instance : HasSat .univ (tensor (E.map T) V') := (IsoNear.of_isIso (E.tensorMap V' T)).hasSat

instance [(E.tensor V).IsRegular] : (tensor (E.map T) V).IsRegular := .of_iso (asIso (E.tensorMap V T)).symm

instance {Z : Set X.Point} [r : E.RegularNear Z] : RegularNear (E.map T) Z := ⟨fun V _ l => have := r.out V l; inferInstance⟩

def secIso : sec (E.map T) V' ≅ (E.sec V').map T :=
  haveI := isIso_satMap (IsoNear.of_isIso (Z := .univ) (E.tensorMap V' T)).isoOn
  asIso (satMap _ (E.tensorMap V' T)) ≪≫ (E.tensor V').satIso _ T

@[reassoc] theorem toSat_secIso : (tensor (E.map T) V').toSat ≫ (E.secIso V' T).hom = E.tensorMap V' T ≫ (mapCoefficientsFunctor _ T).map (E.tensor V').toSat := by
  rw [secIso, Iso.trans_hom, asIso_hom, toSatOn_satMap_assoc, toSatOn_satIso]

variable {V'}

@[reassoc] theorem secHom_secIso [HasSat .univ (E.tensor V)] (u : V →ₗ[X.A] V') :
    secHom (E.map T) u a b ≫ (E.secIso V' T).hom.app b = (E.secIso V T).hom.app a ≫ T.map (E.secHom u a b) := by
  have k a b : (tensor (E.map T) V).toSat.app a ≫ secHom (E.map T) u a b ≫ (E.secIso V' T).hom.app b =
      (tensor (E.map T) V).toSat.app a ≫ (E.secIso V T).hom.app a ≫ T.map (E.secHom u a b) := by
    rw [toSat_secHom_assoc, ← comp_app, ← comp_app_assoc, toSat_secIso, toSat_secIso, comp_app, comp_app_assoc, tensorHom_tensorMap_assoc]
    exact _ ≫= (T.map_comp ..).symm.trans ((T.congr_map (E.toSat_secHom u).symm).trans (T.map_comp ..))
  refine obj_ext (F := (E.sec V').map T) fun m => ((isSat (E.tensor V') .univ).map T).saturated.eq fun x hx => ?_
  obtain ⟨s, n, _, o⟩ := isoNear_toSatOn (tensor (E.map T) V) _ a x hx
  obtain ⟨t, e⟩ := (mem_range_modMap _ _).1 (o _ (of_mem _ _ m)) (s.deg + a)
  rw [smul_of _ _ s.mem rfl, part_of] at e
  have d a : s.val ∈ X.deg (s.deg + a - a) := by simpa using s.mem
  have := congr((FreydMitchellEmbedding D).map $(k (s.deg + a) (s.deg + b)) t)
  rw [Functor.map_comp, ModuleCat.comp_apply, Functor.map_comp _ (Hom.app _ _), ModuleCat.comp_apply, e] at this
  refine ⟨s, n, ?_⟩
  simp only [smul_of _ _ s.mem rfl, ← ModuleCat.comp_apply, ← Functor.map_comp] at this ⊢
  refine congrArg _ (.trans (congrArg (fun f => (FreydMitchellEmbedding D).map f m) ?_) (this.trans (congrArg (fun f => (FreydMitchellEmbedding D).map f m) ?_)))
  · rw [Category.assoc, ← (E.secIso V' T).hom.comm, secHom_act_assoc (E.map T) (d b) u, act_secHom_assoc (E.map T) (d a) u]
  · rw [Hom.comm_assoc, Category.assoc]
    exact _ ≫= (T.map_comp ..).symm.trans ((T.congr_map ((E.act_secHom (d a) u).trans (E.secHom_act (d b) u).symm)).trans (T.map_comp ..))

@[reassoc] theorem secMap_secIso [HasSat .univ (E.tensor V)] (u : V ⟶ V') :
    secMap (E.map T) u ≫ (E.secIso V' T).hom = (E.secIso V T).hom ≫ (mapCoefficientsFunctor _ T).map (E.secMap u) :=
  hom_ext fun a => by simp only [comp_app, secMap_app]; exact secHom_secIso ..

variable {E} in
@[reassoc] theorem sec_secIso [HasSat .univ (F.tensor V')] (f : F ⟶ E) :
    Hom.sec ((mapCoefficientsFunctor _ T).map f) V' ≫ (E.secIso V' T).hom = (F.secIso V' T).hom ≫ (mapCoefficientsFunctor _ T).map (f.sec V') :=
  cancel_of_surjOn (isoNear_toSatOn _ _).isoOn.surj ((isSat (E.tensor V') .univ).map T).saturated <| by
    rw [toSatOn_satMap_assoc, toSat_secIso, toSat_secIso_assoc, rTensor_tensorMap_assoc, ← (mapCoefficientsFunctor _ T).map_comp, ← (mapCoefficientsFunctor _ T).map_comp, toSatOn_satMap]

end
end RamanujanBound.GrMod
