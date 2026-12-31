import Gln.GaussianModel.Ramanujan.Sheaf.Abelian
import Gln.GaussianModel.Ramanujan.LengthCategory.ModuleEmbedding
import Gln.GaussianModel.Ramanujan.Variety.GradedModules

namespace RamanujanBound
open CategoryTheory Limits
noncomputable section

variable {k : Type} [CommRing k] {X : Variety k}

abbrev Variety.Sheaf (X : Variety k) (C : Type*) [Category C] [Preadditive C] := GrMod X.deg C

abbrev FreydMitchellRing (C : Type) [SmallCategory C] [Abelian C] : Type := Abelian.FreydMitchell.EmbeddingRing C

def FreydMitchellEmbedding (C : Type) [SmallCategory C] [Abelian C] : C ⥤ ModuleCat.{0} (FreydMitchellRing C) := Abelian.FreydMitchell.functor C

section
variable (C : Type) [SmallCategory C] [Abelian C]
instance : (FreydMitchellEmbedding C).Additive := by unfold FreydMitchellEmbedding; infer_instance
instance : (FreydMitchellEmbedding C).Full := by unfold FreydMitchellEmbedding; infer_instance
instance : (FreydMitchellEmbedding C).Faithful := by unfold FreydMitchellEmbedding; infer_instance
instance : PreservesFiniteLimits (FreydMitchellEmbedding C) := by unfold FreydMitchellEmbedding; infer_instance
instance : PreservesFiniteColimits (FreydMitchellEmbedding C) := by unfold FreydMitchellEmbedding; infer_instance
attribute [irreducible] FreydMitchellEmbedding
end

namespace GrMod
section Any
variable {C : Type*} [Category C] [Preadditive C] {R : Type*} [Ring R] (E : X.Sheaf C) {F H : X.Sheaf C} (U : C ⥤ ModuleCat.{0} R) [U.Additive]
  {a b g : X.G} {x : X.A}

def Total : Type := DirectSum X.G fun a => U.obj (E.obj a)

namespace Total

instance instAddCommGroup : AddCommGroup (E.Total U) := inferInstanceAs (AddCommGroup (DirectSum _ _))

def of (a : X.G) : U.obj (E.obj a) →+ E.Total U := DirectSum.of (fun a => U.obj (E.obj a)) a
def desc (f : ∀ a, U.obj (E.obj a) →+ E.Total U) : E.Total U →+ E.Total U := DirectSum.toAddMonoid f
@[simp] theorem desc_of (f m) : desc E U f (of E U a m) = f a m := DirectSum.toAddMonoid_of ..

variable {E U} in
theorem hom_ext {f g : E.Total U →+ E.Total U} (h : ∀ a m, f (of E U a m) = g (of E U a m)) : f = g := DirectSum.addHom_ext h

def actDeg (g : X.G) : X.deg g →+ E.Total U →+ E.Total U :=
  .mk' (fun x => desc E U fun a => (of E U (g + a)).comp (U.map (E.act a _ x)).hom.toAddMonoidHom) fun x y => hom_ext (by simp)

theorem actDeg_of (x : X.deg g) (e : g + a = b) (m) : actDeg E U g x (of E U a m) = of E U b (U.map (E.act a b x) m) := by
  subst e; simp [actDeg]

def actAll : X.A →+* AddMonoid.End (E.Total U) :=
  (DirectSum.toSemiring (A := fun g => X.deg g) (R := AddMonoid.End (E.Total U)) (actDeg E U)
    (hom_ext fun a m => (actDeg_of E U _ (zero_add a) m).trans (congrArg (of E U a) (by simp)))
    fun {g h} x y => hom_ext fun a m => (actDeg_of E U _ (add_assoc g h a) m).trans <| by
      change _ = actDeg E U g x (actDeg E U h y (of E U a m))
      rw [actDeg_of E U _ rfl, actDeg_of E U _ rfl]
      simp [E.act_mul _ x y.2 rfl]).comp (DirectSum.decomposeRingEquiv X.deg).toRingHom

instance : Module X.A (E.Total U) := .compHom _ (actAll E U)
instance instModule : Module k (E.Total U) := .compHom _ (algebraMap k X.A)
instance : IsScalarTower k X.A (E.Total U) := .of_algebraMap_smul fun _ _ => rfl

theorem smul_of (hx : x ∈ X.deg g) (e : g + a = b) (m) : x • of E U a m = of E U b (U.map (E.act a b x) m) := by
  have : actAll E U x = actDeg E U g ⟨x, hx⟩ :=
    (congrArg (DirectSum.toAddMonoid (actDeg E U)) (DirectSum.decompose_of_mem X.deg hx)).trans (DirectSum.toAddMonoid_of ..)
  exact (DFunLike.congr_fun this _).trans (actDeg_of E U _ e m)

def deg (a : X.G) : Submodule k (E.Total U) where
  toAddSubmonoid := AddMonoidHom.mrange (of E U a)
  smul_mem' c _ := by rintro ⟨m, rfl⟩; exact ⟨_, (smul_of E U (SetLike.algebraMap_mem_graded X.deg c) (zero_add a) m).symm⟩

theorem internal : DirectSum.IsInternal (deg E U) := by
  refine isInternal_of_proj (Submodule.eq_top_iff'.2 fun m => DirectSum.induction_on m (zero_mem (⨆ a, deg E U a))
    (fun a m => Submodule.mem_iSup_of_mem (p := deg E U) a ⟨m, rfl⟩) fun _ _ => add_mem (s := ⨆ a, deg E U a))
    fun a => ⟨desc E U fun b => if b = a then of E U b else 0, ?_⟩
  rintro b _ ⟨m, rfl⟩
  rw [desc_of]; split_ifs <;> rfl
end Total

def mod : X.Mod where
  carrier := E.Total U
  deg := Total.deg E U
  internal := Total.internal E U
  smul_mem hx := by rintro ⟨m, rfl⟩; exact ⟨_, (Total.smul_of E U hx rfl m).symm⟩

def of (a : X.G) : U.obj (E.obj a) →+ E.mod U := Total.of E U a

def part (a : X.G) : E.mod U →+ U.obj (E.obj a) := DFinsupp.evalAddMonoidHom (β := fun a => U.obj (E.obj a)) a

def desc {M : Type*} [AddCommGroup M] (f : ∀ a, U.obj (E.obj a) →+ M) : E.mod U →+ M := DirectSum.toAddMonoid f

@[simp] theorem desc_of {M : Type*} [AddCommGroup M] (f : ∀ a, U.obj (E.obj a) →+ M) (m) : E.desc U f (no_index (E.of U a m)) = f a m :=
  DirectSum.toAddMonoid_of ..

@[simp] theorem part_of (m) : E.part U a (no_index (E.of U a m)) = m := DirectSum.of_eq_same ..
theorem part_of_ne (h : a ≠ b) (m) : E.part U b (E.of U a m) = 0 := DirectSum.of_eq_of_ne _ _ _ h.symm
theorem of_injective (a) : Function.Injective (E.of U a) := Function.LeftInverse.injective (E.part_of U)
@[simp] theorem of_inj {m n} : E.of U a m = E.of U a n ↔ m = n := (E.of_injective U a).eq_iff
@[simp] theorem of_eq_zero {m} : E.of U a m = 0 ↔ m = 0 := map_eq_zero_iff _ (E.of_injective U a)

variable {E U} in
@[elab_as_elim] theorem mod_induction {P : E.mod U → Prop} (of : ∀ a m, P (E.of U a m)) (add : ∀ m n, P m → P n → P (m + n)) (m) : P m :=
  DirectSum.induction_on m (map_zero (E.of U 0) ▸ of 0 0 : P 0) of add

variable {E U} in
theorem addHom_ext {M : Type*} [AddCommGroup M] {f g : E.mod U →+ M} (h : ∀ a m, f (E.of U a m) = g (E.of U a m)) : f = g :=
  DirectSum.addHom_ext h

theorem part_ext {m n : E.mod U} (h : ∀ a, E.part U a m = E.part U a n) : m = n := DFinsupp.ext h
theorem smul_of (hx : x ∈ X.deg g) (e : g + a = b) (m) : x • E.of U a m = E.of U b (U.map (E.act a b x) m) := Total.smul_of E U hx e m
theorem of_act (hx : x ∈ X.deg (b - a)) (m) : E.of U b (U.map (E.act a b x) m) = x • E.of U a m := (E.smul_of U hx (sub_add_cancel ..) m).symm
theorem mem_deg {m} : m ∈ (E.mod U).deg a ↔ ∃ n, E.of U a n = m := .rfl
@[simp] theorem of_mem (m) : (no_index (E.of U a m)) ∈ (E.mod U).deg a := ⟨m, rfl⟩

attribute [irreducible] mod of part desc

theorem of_part (m) : E.of U a (E.part U a m) = (E.mod U).proj a m := by
  induction m using mod_induction with
  | of b m => rw [(E.mod U).proj_eq_ite (E.of_mem U m)]; obtain rfl | h := eq_or_ne b a <;> simp [part_of_ne, *]
  | add m n hm hn => simp only [map_add, hm, hn]

def descLin {M : Type*} [AddCommGroup M] [Module X.A M] (f : ∀ a, U.obj (E.obj a) →+ M)
    (h : ∀ a b, ∀ x ∈ X.deg (b - a), ∀ m, f b (U.map (E.act a b x) m) = x • f a m) : E.mod U →ₗ[X.A] M where
  __ := E.desc U f
  map_smul' x m := by
    change E.desc U f _ = x • E.desc U f m
    induction m using mod_induction with
    | add m n hm hn => simp [hm, hn]
    | of a m =>
      induction x using X.O.induction with
      | add x y hx hy => simp only [add_smul, map_add, hx, hy]
      | mem g x hx => rw [E.smul_of U hx rfl, desc_of, desc_of, h _ _ _ (by simpa)]

@[simp] theorem descLin_of {M : Type*} [AddCommGroup M] [Module X.A M] (f : ∀ a, U.obj (E.obj a) →+ M) (h m) :
    E.descLin U f h (no_index (E.of U a m)) = f a m := E.desc_of U f m

def descHom (M : X.Mod) (f : ∀ a, U.obj (E.obj a) →+ M) (h : ∀ a b, ∀ x ∈ X.deg (b - a), ∀ m, f b (U.map (E.act a b x) m) = x • f a m)
    (mem : ∀ a m, f a m ∈ M.deg a) : E.mod U ⟶ M := ⟨E.descLin U f h, fun h => by obtain ⟨m, rfl⟩ := (E.mem_deg U).1 h; simp [mem]⟩

@[simp] theorem descHom_of (M f h mem m) : E.descHom U M f h mem (no_index (E.of U a m)) = f a m := E.desc_of U f m

def op (r : R) : E.mod U ⟶ E.mod U :=
  E.descHom U _ (fun a => (E.of U a).comp (DistribSMul.toAddMonoidHom _ r)) (fun a b x hx m => by simp [← E.of_act U hx]) (by simp)

@[simp] theorem op_of (r : R) (m) : E.op U r (no_index (E.of U a m)) = E.of U a (r • m) := E.descHom_of U ..

variable {E}

def modMap (f : E ⟶ F) : E.mod U ⟶ F.mod U :=
  E.descHom U _ (fun a => (F.of U a).comp (U.map (f.app a)).hom.toAddMonoidHom) (fun a b x hx m => by
    simpa [← F.of_act U hx, -Hom.comm] using congr(U.map $(f.comm a b x) m)) (by simp)

@[simp] theorem modMap_of (f : E ⟶ F) (m) : modMap U f (no_index (E.of U a m)) = F.of U a (U.map (f.app a) m) := E.descHom_of U ..

variable {U} in
theorem linear_ext {M : Type*} [AddCommGroup M] [Module X.A M] {f g : E.mod U →ₗ[X.A] M} (h : ∀ a m, f (E.of U a m) = g (E.of U a m)) : f = g :=
  LinearMap.toAddMonoidHom_injective (addHom_ext h)

variable {U} in
theorem mod_ext {M : X.Mod} {f g : E.mod U ⟶ M} (h : ∀ a m, f (E.of U a m) = g (E.of U a m)) : f = g := Variety.Mod.hom_injective (linear_ext h)

@[simp] theorem modMap_id : modMap U (𝟙 E) = 𝟙 _ := mod_ext (by simp)
@[simp] theorem modMap_comp (f : E ⟶ F) (g : F ⟶ H) : modMap U (f ≫ g) = modMap U f ≫ modMap U g := mod_ext (by simp)
@[simp] theorem modMap_zero : (modMap U (0 : E ⟶ F)).hom = 0 := linear_ext (by simp)
@[simp] theorem modMap_add (f g : E ⟶ F) : (modMap U (f + g)).hom = (modMap U f).hom + (modMap U g).hom := linear_ext (by simp)
@[simp] theorem modMap_sub (f g : E ⟶ F) : (modMap U (f - g)).hom = (modMap U f).hom - (modMap U g).hom := linear_ext (by simp)
@[reassoc] theorem op_comp_modMap (r : R) (f : E ⟶ F) : E.op U r ≫ modMap U f = modMap U f ≫ F.op U r := mod_ext (by simp)
theorem modMap_op (r : R) (f : E ⟶ F) (m) : modMap U f (E.op U r m) = F.op U r (modMap U f m) := congr($(op_comp_modMap U r f) m)

@[simp] theorem part_modMap (f : E ⟶ F) (m) : F.part U a (modMap U f m) = U.map (f.app a) (E.part U a m) :=
  F.of_injective U a (by rw [← modMap_of, of_part, of_part, Variety.Mod.proj_hom])

theorem modMap_injective [U.Faithful] : Function.Injective (modMap U : (E ⟶ F) → _) := fun f g h =>
  hom_ext fun a => U.map_injective (by ext m; simpa using congr($h (E.of U a m)))

theorem injective_modMap (f : E ⟶ F) : Function.Injective (modMap U f) ↔ ∀ a, Function.Injective (U.map (f.app a)) :=
  ⟨fun h a m n e => E.of_injective U a (h (by simpa)), fun h m n e => part_ext _ U fun a => h a (by simpa using congr(F.part U a $e))⟩

theorem mem_range_modMap (f : E ⟶ F) {n} : (∃ m, modMap U f m = n) ↔ ∀ a, ∃ m, U.map (f.app a) m = F.part U a n := by
  refine ⟨by rintro ⟨m, rfl⟩; simp, fun h => (F.mod U).mem_of_proj_mem (S := (modMap U f).hom.range) fun a => ?_⟩
  obtain ⟨m, e⟩ := h a
  exact ⟨E.of U a m, by rw [modMap_of, e, of_part]⟩

theorem surjective_modMap (f : E ⟶ F) : Function.Surjective (modMap U f) ↔ ∀ a, Function.Surjective (U.map (f.app a)) :=
  ⟨fun h a n => by simpa using (mem_range_modMap U f).1 (h (F.of U a n)) a, fun h _ => (mem_range_modMap U f).2 fun a => h a _⟩

theorem exact_modMap (f : E ⟶ F) (g : F ⟶ H) :
    Function.Exact (modMap U f) (modMap U g) ↔ ∀ a, Function.Exact (U.map (f.app a)) (U.map (g.app a)) := by
  refine ⟨fun h a n => ⟨fun e => ?_, ?_⟩, fun h n => .trans ?_ (mem_range_modMap U f).symm⟩
  · simpa using (mem_range_modMap U f).1 ((h (F.of U a n)).1 (by simpa)) a
  · rintro ⟨m, rfl⟩; simpa using h.apply_apply_eq_zero (E.of U a m)
  · exact ⟨fun e a => (h a _).1 (by simpa using congr(H.part U a $e)), fun e => part_ext _ U fun a => by simpa using (h a _).2 (e a)⟩
end Any

section Exact
variable {C : Type*} [Category C] [Abelian C] {R : Type*} [Ring R] {E F : X.Sheaf C} (U : C ⥤ ModuleCat.{0} R) [U.Additive] [U.Faithful]
  [PreservesFiniteLimits U] [PreservesFiniteColimits U]

theorem mono_iff_mod (f : E ⟶ F) : Mono f ↔ Function.Injective (modMap U f) := by
  rw [mono_iff, injective_modMap]; simp only [mono_iff_elements U]

theorem epi_iff_mod (f : E ⟶ F) : Epi f ↔ Function.Surjective (modMap U f) := by
  rw [epi_iff, surjective_modMap]; simp only [epi_iff_elements U]

theorem isIso_iff_mod (f : E ⟶ F) : IsIso f ↔ Function.Bijective (modMap U f) := by
  rw [isIso_iff_mono_and_epi, mono_iff_mod U, epi_iff_mod U]; rfl

theorem exact_iff_mod (S : ShortComplex (X.Sheaf C)) : S.Exact ↔ Function.Exact (modMap U S.f) (modMap U S.g) := by
  rw [exact_iff, exact_modMap]; exact forall_congr' fun _ => exact_iff_elements U _
end Exact

variable {C : Type} [SmallCategory C] [Abelian C] {E F H : X.Sheaf C}

abbrev el (E : X.Sheaf C) : X.Mod := E.mod (FreydMitchellEmbedding C)

abbrev Hom.el (f : E ⟶ F) : E.el ⟶ F.el := modMap (FreydMitchellEmbedding C) f

theorem hom_ext_el {f g : E ⟶ F} (h : ∀ m, f.el m = g.el m) : f = g := modMap_injective (FreydMitchellEmbedding C) (Variety.Mod.hom_ext h)

theorem exists_app {k' : Type} [CommRing k'] {Y : Variety k'} {F : Y.Sheaf C} (u : E.el →+ F.el) (a : X.G) (b : Y.G)
    (mem : ∀ m ∈ E.el.deg a, u m ∈ F.el.deg b) (h : ∀ r m, u (E.op (FreydMitchellEmbedding C) r m) = F.op (FreydMitchellEmbedding C) r (u m)) :
    ∃ f : E.obj a ⟶ F.obj b, ∀ m, F.of (FreydMitchellEmbedding C) b ((FreydMitchellEmbedding C).map f m) = u (E.of (FreydMitchellEmbedding C) a m) := by
  have e m : F.of (FreydMitchellEmbedding C) b (F.part _ b (u (E.of _ a m))) = u (E.of _ a m) := by rw [of_part, F.el.proj_of_mem (mem _ (by simp))]
  refine ⟨(FreydMitchellEmbedding C).preimage (ModuleCat.ofHom ⟨⟨fun m => F.part _ b (u (E.of _ a m)), by simp⟩, fun r m => F.of_injective _ b ?_⟩), by simpa⟩
  simp only [RingHom.id_apply]; rw [e, ← op_of, ← op_of, e, h]

theorem exists_hom_elements_eq (u : E.el ⟶ F.el) (h : ∀ r m, u (E.op (FreydMitchellEmbedding C) r m) = F.op (FreydMitchellEmbedding C) r (u m)) : ∃ f : E ⟶ F, f.el = u := by
  choose f hf using fun a => exists_app u.hom.toAddMonoidHom a a (fun _ => u.map_mem) h
  refine ⟨homMk f fun a b x hx => hom_ext_elements (FreydMitchellEmbedding C) fun m => F.of_injective _ b ?_, mod_ext fun a m => by simpa using hf a m⟩
  simp [-of_inj, hf, of_act, hx]

def ofElementMap (u : E.el ⟶ F.el) (h : ∀ r m, u (E.op (FreydMitchellEmbedding C) r m) = F.op (FreydMitchellEmbedding C) r (u m)) : E ⟶ F := (exists_hom_elements_eq u h).choose

@[simp] theorem modMap_ofEl (u : E.el ⟶ F.el) (h) : modMap (FreydMitchellEmbedding C) (ofElementMap u h) = u := (exists_hom_elements_eq u h).choose_spec

end GrMod
end
end RamanujanBound
