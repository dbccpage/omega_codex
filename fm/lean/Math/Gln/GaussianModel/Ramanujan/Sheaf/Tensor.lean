import Gln.GaussianModel.Ramanujan.Sheaf.Bilinear

namespace RamanujanBound.GrMod
open CategoryTheory Limits Variety TensorProduct
noncomputable section

variable {k : Type} [CommRing k] {X : Variety k} [IsNoetherianRing X.A] {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  (E : X.Sheaf C) {F H : X.Sheaf C} (V : X.Mod) {V' V'' : X.Mod} [Module.Finite X.A V] [Module.Finite X.A V'] [Module.Finite X.A V'']
  {a b c g : X.G} {W : C} {x : X.A}

def tensorObj (b : X.G) : C := (exists_universal E V b).choose

def bilin (b : X.G) : Bilin E V b (E.tensorObj V b) := (exists_universal E V b).choose_spec.choose

theorem universal (b : X.G) : (E.bilin V b).Universal := (exists_universal E V b).choose_spec.choose_spec

def tmul (a b : X.G) : V →+ (E.obj a ⟶ E.tensorObj V b) := (E.bilin V b).app a

@[simp] theorem bilin_app (a b) : (E.bilin V b).app a = E.tmul V a b := rfl

variable {V}

theorem tmul_of_ne {v : V} (hv : v ∈ V.deg g) (n : g + a ≠ b) : E.tmul V a b v = 0 := (E.bilin V b).of_ne hv n

@[reassoc] theorem act_tmul (hx : x ∈ X.deg (b - a)) (v : V) : E.act a b x ≫ E.tmul V b c v = E.tmul V a c (x • v) :=
  ((E.bilin V c).smul v hx (sub_add_cancel ..)).symm

@[reassoc] theorem act_tmul' {v : V} (hv : v ∈ V.deg (c - b)) (x : X.A) : E.act a b x ≫ E.tmul V b c v = E.tmul V a c (x • v) :=
  ((E.bilin V c).smul' hv (sub_add_cancel ..) a x).symm

theorem tmul_proj (v : V) : E.tmul V a b (V.proj (b - a) v) = E.tmul V a b v := by
  induction v using V.induction with
  | add v w hv hw => simp [hv, hw]
  | mem g v hv =>
    rw [V.proj_eq_ite hv]; split_ifs with e
    exacts [rfl, by rw [map_zero, E.tmul_of_ne hv (mt eq_sub_of_add_eq e)]]

variable {E} in
theorem tensor_ext {f f' : E.tensorObj V b ⟶ W} (h : ∀ a, ∀ v ∈ V.deg (b - a), E.tmul V a b v ≫ f = E.tmul V a b v ≫ f') : f = f' :=
  (E.universal V b).ext h

variable {E} in
def tensorDesc (ν : Bilin E V b W) : E.tensorObj V b ⟶ W := ((E.universal V b).desc ν).choose

@[reassoc (attr := simp)] theorem tmul_tensorDesc (ν : Bilin E V b W) (a v) : E.tmul V a b v ≫ tensorDesc ν = ν.app a v :=
  ((E.universal V b).desc ν).choose_spec a v

private def bilinHom (a b : X.G) (u : V →ₗ[X.A] V') : Bilin E V a (E.tensorObj V' b) where
  app c := .mk' (fun v => E.tmul V' c b (u (V.proj (a - c) v))) (by simp)
  of_ne hv n := by simp [V.proj_of_ne hv (mt eq_sub_iff_add_eq.1 n)]
  smul {g c c' x} v hx e := by
    obtain rfl := eq_sub_of_add_eq e
    simp [V.proj_smul hx, E.act_tmul hx]

def tensorHom (V V' : X.Mod) [Module.Finite X.A V] [Module.Finite X.A V'] (a b : X.G) : (V →ₗ[X.A] V') →+ (E.tensorObj V a ⟶ E.tensorObj V' b) :=
  .mk' (fun u => tensorDesc (E.bilinHom a b u)) fun _ _ => tensor_ext (by simp [bilinHom])

@[reassoc] theorem tmul_tensorHom {v : V} (hv : v ∈ V.deg (a - c)) (u) : E.tmul V c a v ≫ E.tensorHom V V' a b u = E.tmul V' c b (u v) := by
  simp [tensorHom, bilinHom, V.proj_of_mem hv]

@[reassoc] theorem tmul_tensorHom' {u} (hu : u ∈ V.homDeg V' (b - a)) (v : V) : E.tmul V c a v ≫ E.tensorHom V V' a b u = E.tmul V' c b (u v) := by
  induction v using V.induction with
  | add v w hv hw => simp [hv, hw]
  | mem g v hv =>
    by_cases e : g + c = a
    · exact E.tmul_tensorHom (eq_sub_of_add_eq e ▸ hv) u
    · rw [E.tmul_of_ne hv e, E.tmul_of_ne (hu _ _ hv) (by grind), zero_comp]

theorem tensorHom_of_ne {u} (hu : u ∈ V.homDeg V' g) (n : g + a ≠ b) : E.tensorHom V V' a b u = 0 :=
  tensor_ext fun c v hv => by rw [E.tmul_tensorHom hv, E.tmul_of_ne (hu _ _ hv) (by grind), comp_zero]

@[simp] theorem tensorHom_id (a) : E.tensorHom V V a a .id = 𝟙 _ := tensor_ext fun c v hv => by simp [E.tmul_tensorHom hv]

@[reassoc] theorem tensorHom_comp {u} (hu : u ∈ V.homDeg V' (b - a)) (u') :
    E.tensorHom V V' a b u ≫ E.tensorHom V' V'' b c u' = E.tensorHom V V'' a c (u' ∘ₗ u) := tensor_ext fun d v hv => by
  rw [E.tmul_tensorHom_assoc hv, E.tmul_tensorHom hv, E.tmul_tensorHom (by simpa using hu _ _ hv)]; rfl

theorem lsmul_mem (V : X.Mod) (hx : x ∈ X.deg g) : LinearMap.lsmul X.A V x ∈ V.homDeg V g := fun _ _ h => V.smul_mem' hx h
theorem hom_mem {V V' : X.Mod} (f : V ⟶ V') (a : X.G) : f.hom ∈ V.homDeg V' (a - a) := fun _ _ h => by simpa using f.map_mem h

variable (V)

def tensorAct (a b : X.G) : X.A →+ (E.tensorObj V a ⟶ E.tensorObj V b) := (E.tensorHom V V a b).comp (LinearMap.lsmul X.A V).toAddMonoidHom

theorem tensorAct_eq : E.tensorAct V a b x = E.tensorHom V V a b (LinearMap.lsmul X.A V x) := rfl

abbrev tensor : X.Sheaf C where
  obj := E.tensorObj V
  act := E.tensorAct V
  act_of_ne hx := E.tensorHom_of_ne (lsmul_mem V hx)
  act_one a := tensor_ext fun c v hv => by simp [tensorAct_eq, E.tmul_tensorHom hv]
  act_mul c y hx e := by
    simp only [tensorAct_eq]; rw [E.tensorHom_comp (lsmul_mem V (eq_sub_of_add_eq e ▸ hx))]; congr 1; ext; exact mul_smul ..

@[reassoc] theorem tmul_act (hx : x ∈ X.deg (b - a)) (v : V) : E.tmul V c a v ≫ E.tensorAct V a b x = E.tmul V c b (x • v) :=
  E.tmul_tensorHom' (lsmul_mem V hx) v

@[reassoc] theorem tmul_act' {v : V} (hv : v ∈ V.deg (a - c)) (x) : E.tmul V c a v ≫ E.tensorAct V a b x = E.tmul V c b (x • v) :=
  E.tmul_tensorHom hv _

variable {V} in
@[simps] def lTensor (f : V ⟶ V') : E.tensor V ⟶ E.tensor V' :=
  ⟨fun a => E.tensorHom V V' a a f.hom, fun a b x => tensor_ext fun c v hv => by
    simp [E.tmul_act'_assoc V hv, E.tmul_tensorHom' (hom_mem f _), E.tmul_tensorHom_assoc hv, E.tmul_act' V' (f.map_mem hv)]⟩

@[simp] theorem lTensor_id : E.lTensor (𝟙 V) = 𝟙 _ := by ext; simp
@[simp] theorem lTensor_comp (f : V ⟶ V') (f' : V' ⟶ V'') : E.lTensor (f ≫ f') = E.lTensor f ≫ E.lTensor f' := by
  ext; simp [E.tensorHom_comp (hom_mem f _)]

variable {E}

def Bilin.precomp {V : X.Mod} (f : E ⟶ F) (μ : Bilin F V b W) : Bilin E V b W where
  app a := .mk' (fun v => f.app a ≫ μ.app a v) (by simp)
  of_ne hv n := by simp [μ.of_ne hv n]
  smul v hx e := by simp [μ.smul v hx e]

@[simp] theorem Bilin.precomp_app {V : X.Mod} (f : E ⟶ F) (μ : Bilin F V b W) (a v) : (μ.precomp f).app a v = f.app a ≫ μ.app a v := rfl

def rTensor (f : E ⟶ F) : E.tensor V ⟶ F.tensor V :=
  ⟨fun b => tensorDesc ((F.bilin V b).precomp f), fun a b x => tensor_ext fun c v hv => by simp [tmul_act'_assoc _ V hv, tmul_act' _ V hv]⟩

@[reassoc (attr := simp)] theorem tmul_rTensor (f : E ⟶ F) (v) : dsimp% E.tmul V a b v ≫ (rTensor V f).app b = f.app a ≫ F.tmul V a b v := by
  simp [rTensor]

@[simp] theorem rTensor_id : rTensor V (𝟙 E) = 𝟙 _ := hom_ext fun _ => tensor_ext (by simp)
@[simp] theorem rTensor_comp (f : E ⟶ F) (f' : F ⟶ H) : rTensor V (f ≫ f') = rTensor V f ≫ rTensor V f' := hom_ext fun _ => tensor_ext (by simp)
@[simp] theorem rTensor_add (f f' : E ⟶ F) : rTensor V (f + f') = rTensor V f + rTensor V f' := hom_ext fun _ => tensor_ext (by simp)
@[simp] theorem rTensor_zero : rTensor V (0 : E ⟶ F) = 0 := hom_ext fun _ => tensor_ext (by simp)
@[simp] theorem rTensor_smul {K : Type*} [Field K] [Linear K C] (r : K) (f : E ⟶ F) : rTensor V (r • f) = r • rTensor V f :=
  hom_ext fun _ => tensor_ext (by simp)

@[reassoc] theorem tensorHom_rTensor (f : E ⟶ F) (u) :
    E.tensorHom V V' a b u ≫ (rTensor V' f).app b = (rTensor V f).app a ≫ F.tensorHom V V' a b u :=
  tensor_ext fun c v hv => by simp [tmul_tensorHom_assoc _ hv, tmul_tensorHom _ hv]

@[reassoc] theorem lTensor_rTensor (f : E ⟶ F) (u : V ⟶ V') : E.lTensor u ≫ rTensor V' f = rTensor V f ≫ F.lTensor u :=
  hom_ext fun _ => tensorHom_rTensor ..

variable (C) in
abbrev tensorF : X.Sheaf C ⥤ X.Sheaf C where
  obj E := E.tensor V
  map := rTensor V

instance : (tensorF C V).Additive where

section
variable (E) (T : C ⥤ D) [T.Additive]

def tensorMap : (E.map T).tensor V ⟶ (E.tensor V).map T :=
  ⟨fun b => tensorDesc ((E.bilin V b).map T), fun a b x => tensor_ext fun c v hv => by
    rw [tmul_act'_assoc _ V hv, tmul_tensorDesc, tmul_tensorDesc_assoc, Bilin.map_app, Bilin.map_app, bilin_app, ← E.tmul_act' V hv]
    exact T.map_comp ..⟩

@[reassoc (attr := simp)] theorem tmul_tensorMap (v) : dsimp% (E.map T).tmul V a b v ≫ (E.tensorMap V T).app b = T.map (E.tmul V a b v) :=
  tmul_tensorDesc ..

instance [PreservesFiniteColimits T] : IsIso (E.tensorMap V T) := (isIso_iff _).2 fun b => by
  have u := (E.universal V b).map T
  obtain ⟨f, hf⟩ := u.desc ((E.map T).bilin V b)
  refine ⟨f, tensor_ext fun a v _ => ?_, u.ext fun a v _ => ?_⟩
  · rw [tmul_tensorMap_assoc, Category.comp_id]; exact hf a v
  · rw [reassoc_of% hf, Category.comp_id]; exact tmul_tensorMap ..

@[reassoc] theorem tensorHom_tensorMap (u) :
    (E.map T).tensorHom V V' a b u ≫ (E.tensorMap V' T).app b = (E.tensorMap V T).app a ≫ T.map (E.tensorHom V V' a b u) :=
  tensor_ext fun c v hv => by rw [tmul_tensorHom_assoc _ hv, tmul_tensorMap, tmul_tensorMap_assoc, ← E.tmul_tensorHom hv, T.map_comp]

@[reassoc] theorem lTensor_tensorMap (u : V ⟶ V') : (E.map T).lTensor u ≫ E.tensorMap V' T = E.tensorMap V T ≫ (mapCoefficientsFunctor _ T).map (E.lTensor u) :=
  hom_ext fun _ => tensorHom_tensorMap ..

@[reassoc] theorem rTensor_tensorMap (f : E ⟶ F) :
    rTensor V ((mapCoefficientsFunctor _ T).map f) ≫ F.tensorMap V T = E.tensorMap V T ≫ (mapCoefficientsFunctor _ T).map (rTensor V f) := hom_ext fun _ => tensor_ext fun c v hv => by
  rw [comp_app, comp_app, tmul_rTensor_assoc, tmul_tensorMap, tmul_tensorMap_assoc]
  exact (T.map_comp ..).symm.trans ((T.congr_map (tmul_rTensor V f v).symm).trans (T.map_comp ..))
end

variable (E) {R : Type*} [Ring R] (U : C ⥤ ModuleCat.{0} R) [U.Additive]

private theorem exists_tensorElements : ∃ t : V ⊗[X.A] E.mod U →ₗ[X.A] (E.tensor V).mod U,
    ∀ a b, ∀ v ∈ V.deg (b - a), ∀ m, t (v ⊗ₜ E.of U a m) = (E.tensor V).of U b (U.map (E.tmul V a b v) m) := by
  let f : V →+ E.mod U →+ (E.tensor V).mod U := (DirectSum.toAddMonoid fun g => .mk'
    (fun v : V.deg g => E.desc U fun a => ((E.tensor V).of U (g + a)).comp (U.map (E.tmul V a _ v)).hom.toAddMonoidHom)
      fun _ _ => addHom_ext (by simp)).comp (DirectSum.decomposeAddEquiv V.deg).toAddMonoidHom
  have e {g a b v} (hv : v ∈ V.deg g) (e : g + a = b) (m) : f v (E.of U a m) = (E.tensor V).of U b (U.map (E.tmul V a b v) m) := by
    subst e; simp [f, DirectSum.decompose_of_mem _ hv]
  clear_value f
  have s (x : X.A) v m : f (x • v) m = x • f v m ∧ f v (x • m) = f (x • v) m := by
    induction m using mod_induction with
    | add m n hm hn => simp [hm, hn]
    | of a m =>
    induction v using V.induction with
    | add v w hv hw => simp [hv, hw]
    | mem g v hv =>
    induction x using X.O.induction with
    | add x y hx hy => simp [add_smul, hx, hy]
    | mem h x hx =>
      rw [e (V.smul_mem hx hv) rfl, e hv rfl, smul_of _ U hx (add_assoc ..).symm, smul_of _ U hx rfl, e hv (b := h + g + a) (by abel)]
      constructor
      · rw [← E.tmul_act V (a := g + a) (by simpa)]; simp
      · rw [← E.act_tmul (b := h + a) (by simpa)]; simp
  exact ⟨lift (.mk₂ X.A (f · ·) (by simp) (fun x v m => (s x v m).1) (by simp) fun x v m => (s x v m).2.trans (s x v m).1),
    fun a b v hv => e hv (sub_add_cancel ..)⟩

def tensorElements : V ⊗[X.A] E.mod U →ₗ[X.A] (E.tensor V).mod U := (E.exists_tensorElements V U).choose

theorem tensorElements_tmul {v : V} (hv : v ∈ V.deg g) (e : g + a = b) (m) :
    E.tensorElements V U (v ⊗ₜ E.of U a m) = (E.tensor V).of U b (U.map (E.tmul V a b v) m) :=
  (E.exists_tensorElements V U).choose_spec a b v (eq_sub_of_add_eq e ▸ hv) m

omit [IsNoetherianRing X.A] [Module.Finite X.A V] in
variable {E V U} in
theorem tensorElements_ext {M : Type*} [AddCommGroup M] [Module X.A M] {f f' : V ⊗[X.A] E.mod U →ₗ[X.A] M}
    (h : ∀ g a, ∀ v ∈ V.deg g, ∀ m, f (v ⊗ₜ E.of U a m) = f' (v ⊗ₜ E.of U a m)) : f = f' := ext' fun v m => by
  induction m using mod_induction with
  | add m n hm hn => simp [tmul_add, hm, hn]
  | of a m =>
  induction v using V.induction with
  | add v w hv hw => simp [add_tmul, hv, hw]
  | mem g v hv => exact h g a v hv m

theorem tensorElements_mem {t} (h : t ∈ (V.tensor (E.mod U)).deg g) : E.tensorElements V U t ∈ ((E.tensor V).mod U).deg g := by
  refine (Submodule.span_le (p := (((E.tensor V).mod U).deg g).comap ((E.tensorElements V U).restrictScalars k))).2 ?_ h
  rintro _ ⟨a, b, v, hv, _, hm, e, rfl⟩
  obtain ⟨m, rfl⟩ := (E.mem_deg U).1 hm
  simp [E.tensorElements_tmul V U hv e m]

theorem tensorElements_bijective [PreservesFiniteColimits U] : Function.Bijective (E.tensorElements V U) := by
  let T := U ⋙ forget₂ _ AddCommGrpCat
  have : PreservesFiniteColimits T := comp_preservesFiniteColimits ..
  have u b := (E.universal V b).map T
  have this (b) : ∃ f : U.obj (E.tensorObj V b) →+ V ⊗[X.A] E.mod U, ∀ a, ∀ v ∈ V.deg (b - a), ∀ m, f (U.map (E.tmul V a b v) m) = v ⊗ₜ E.of U a m := by
    obtain ⟨f, hf⟩ := (u b).desc (W' := .of (V ⊗[X.A] E.mod U))
      { app a := .mk' (fun v => AddCommGrpCat.ofHom ((TensorProduct.mk X.A V _ (V.proj (b - a) v)).toAddMonoidHom.comp (E.of U a)))
          fun v w => AddCommGrpCat.ext fun m => by rw [map_add]; exact add_tmul ..
        of_ne {g a v} hv n := AddCommGrpCat.ext fun m => show V.proj (b - a) v ⊗ₜ[X.A] E.of U a m = 0 by
          rw [V.proj_of_ne hv (mt eq_sub_iff_add_eq.1 n), zero_tmul]
        smul {g a a' x} v hx e := AddCommGrpCat.ext fun m =>
          show V.proj (b - a) (x • v) ⊗ₜ[X.A] E.of U a m = V.proj (b - a') v ⊗ₜ E.of U a' (U.map (E.act a a' x) m) by
            rw [← E.smul_of U hx e, V.proj_smul hx, smul_tmul, show b - a - g = b - a' by grind] }
    exact ⟨f.hom, fun a v hv m => (congr($(hf a v) m) : _ = V.proj (b - a) v ⊗ₜ E.of U a m).trans (by rw [V.proj_of_mem hv])⟩
  choose f hf using this
  refine Function.bijective_iff_has_inverse.2 ⟨(E.tensor V).desc U f, fun t => ?_, mod_induction (fun b m => ?_) (by simp +contextual)⟩
  · induction t with
    | add s t hs ht => simp [hs, ht]
    | tmul v m =>
    induction m using mod_induction with
    | add m n hm hn => simp [tmul_add, hm, hn]
    | of a m =>
    induction v using V.induction with
    | add v w hv hw => simp [add_tmul, hv, hw]
    | mem g v hv => rw [E.tensorElements_tmul V U hv rfl, desc_of, hf _ _ _ (by simpa)]
  · have := (u b).ext (W' := .of ((E.tensor V).mod U)) (f := AddCommGrpCat.ofHom ((E.tensorElements V U).toAddMonoidHom.comp (f b)))
      (g := AddCommGrpCat.ofHom ((E.tensor V).of U b)) fun a v hv => AddCommGrpCat.ext fun m =>
        (congrArg (E.tensorElements V U) (hf b a v hv m)).trans (E.tensorElements_tmul V U hv (sub_add_cancel ..) m)
    rw [desc_of]; exact congr($this m)

theorem tensorElements_op (r : R) (t) : E.tensorElements V U ((E.op U r).hom.lTensor V t) = (E.tensor V).op U r (E.tensorElements V U t) :=
  LinearMap.congr_fun (tensorElements_ext (f := E.tensorElements V U ∘ₗ (E.op U r).hom.lTensor V) (f' := ((E.tensor V).op U r).hom ∘ₗ E.tensorElements V U)
    fun g a v hv m => by simp [E.tensorElements_tmul V U hv rfl]) t

variable {E} in
theorem tensorElements_modMap (f : E ⟶ F) (t) : F.tensorElements V U ((modMap U f).hom.lTensor V t) = modMap U (rTensor V f) (E.tensorElements V U t) :=
  LinearMap.congr_fun (tensorElements_ext (f := F.tensorElements V U ∘ₗ (modMap U f).hom.lTensor V) (f' := (modMap U (rTensor V f)).hom ∘ₗ E.tensorElements V U)
    fun g a v hv m => by
      simpa [tensorElements_tmul _ V U hv rfl, -tmul_rTensor, -of_inj] using congr((F.tensor V).of U _ (U.map $(tmul_rTensor V f v (b := g + a)) m)).symm) t

variable {V} in
theorem tensorElements_lTensor (f : V ⟶ V') (t) : E.tensorElements V' U (f.hom.rTensor _ t) = modMap U (E.lTensor f) (E.tensorElements V U t) :=
  LinearMap.congr_fun (tensorElements_ext (f := E.tensorElements V' U ∘ₗ f.hom.rTensor _) (f' := (modMap U (E.lTensor f)).hom ∘ₗ E.tensorElements V U)
    fun g a v hv m => by simp [E.tensorElements_tmul V U hv rfl, E.tensorElements_tmul V' U (f.map_mem hv) rfl, ← E.tmul_tensorHom' (hom_mem f _)]) t

end
end RamanujanBound.GrMod
