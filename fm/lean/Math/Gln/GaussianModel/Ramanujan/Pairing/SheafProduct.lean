import Gln.GaussianModel.Ramanujan.Pairing.Defs
import Gln.GaussianModel.Ramanujan.Pairing.LocallyNull

noncomputable section
namespace RamanujanBound.Pairing
open CategoryTheory Limits Function TensorProduct

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {R : Type} [Ring R] {M N P : GrMod 𝒜 (ModuleCat.{0} R)} {a g : G}

namespace Tot

theorem map_ext {f f' : M ⟶ N} (h : ∀ t, map f t = map f' t) : f = f' := by
  ext a m; exact of_injective N a (by simpa using h (of M a m))

@[simp] theorem map_zero' : map (0 : M ⟶ N) = 0 := hom_ext (by simp)

variable (M) in
def part (a : G) : Tot M →ₗ[R] M.obj a := DirectSum.component R G (fun a => M.obj a) a

@[simp] theorem part_of (m) : part M a (of M a m) = m := DirectSum.component.lof_self R (M := fun a => M.obj a) a m

theorem of_part_of (m) : of M g (part M g (of M a m)) = if a = g then of M a m else 0 := by
  obtain rfl | h := eq_or_ne a g
  · simp
  · rw [ite_eq_right h, of_eq_zero]; exact DirectSum.of_eq_of_ne (β := fun a => M.obj a) a g m h.symm

theorem part_map (f : M ⟶ N) (t) : part N a (map f t) = f.app a (part M a t) := by rw [map_eq]; rfl

theorem of_part_smul {x : B} (hx : x ∈ 𝒜 g) {b} (e : g + a = b) (t) : of M b (part M b (x • t)) = x • of M a (part M a t) := by
  induction t using induction with
  | add _ _ u v => simp [u, v]
  | of c m => rw [smul_of M hx rfl, of_part_of, of_part_of, ← smul_of M hx rfl]; simp [← e]

theorem epi_of_surjective {f : M ⟶ N} (h : Surjective (map f)) : Epi f :=
  (GrMod.epi_iff f).2 fun a => (ModuleCat.epi_iff_surjective _).2 fun n =>
    let ⟨t, e⟩ := h (of N a n); ⟨part M a t, by simp [← part_map, e]⟩

theorem mono_of_injective {f : M ⟶ N} (h : Injective (map f)) : Mono f :=
  ⟨fun u v e => map_ext fun t => h (by simpa using congr(map $e t))⟩

theorem exact_of_le {S : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R))} (h : ∀ t, map S.g t = 0 → ∃ s, map S.f s = t) : S.Exact :=
  (GrMod.exact_iff S).2 fun a => (ShortComplex.moduleCat_exact_iff _).2 fun (n : S.X₂.obj a) (z : S.g.app a n = 0) =>
    let ⟨t, e⟩ := h (of _ a n) (by simpa); ⟨part _ a t, show S.f.app a _ = n by simp [← part_map, e]⟩

theorem exists_hom (φ : Tot M →ₗ[R] Tot N) (smul : ∀ (x : B) t, φ (x • t) = x • φ t) (mem : ∀ a m, φ (of M a m) ∈ (of N a).range) :
    ∃ f : M ⟶ N, map f = φ :=
  have e a m : of N a (part N a (φ (of M a m))) = φ (of M a m) := by obtain ⟨n, e⟩ := mem a m; simp [← e]
  ⟨GrMod.homMk (fun a => ModuleCat.ofHom (part N a ∘ₗ φ ∘ₗ of M a)) fun a b x hx => by
    ext m; exact of_injective N b ((e b (M.act a b x m)).trans (by simp [of_act _ hx, smul, e])), hom_ext fun a m => (map_of ..).trans (e a m)⟩

end Tot

variable (𝒜 R) in
structure Graded (T : Type) [AddCommGroup T] [Module R T] [Module B T] where
  deg : G → Submodule R T
  smul_mem {g a b : G} {x : B} {t : T} : x ∈ 𝒜 g → t ∈ deg a → g + a = b → x • t ∈ deg b

namespace Graded

variable {T T' : Type} [AddCommGroup T] [Module R T] [Module B T] [SMulCommClass B R T] [AddCommGroup T'] [Module R T'] [Module B T']
  [SMulCommClass B R T'] (𝒯 : Graded 𝒜 R T) (𝒯' : Graded 𝒜 R T')

abbrev mod : GrMod 𝒜 (ModuleCat.{0} R) :=
  .mk' (fun a => .of R (𝒯.deg a)) (fun _ _ x hx => ModuleCat.ofHom ((DistribSMul.toLinearMap R T x).restrict fun _ h => 𝒯.smul_mem hx h (by simp)))
    (by intros; ext; exact add_smul ..) (by intros; ext; exact one_smul ..) (by intros; ext; exact mul_smul ..)

def val : Tot 𝒯.mod →ₗ[R] T := Tot.desc _ fun a => (𝒯.deg a).subtype

@[simp] theorem val_of (m) : 𝒯.val (Tot.of _ a m) = m.1 := Tot.desc_of ..

theorem val_smul (x : B) (t) : 𝒯.val (x • t) = x • 𝒯.val t := by
  induction t using Tot.induction with
  | add _ _ a b => simp [a, b]
  | of a m =>
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add _ _ a b => simp only [add_smul, map_add, a, b]
    | homogeneous x => rw [Tot.smul_of _ x.2 rfl, val_of, val_of, GrMod.mk'_act (by simp)]; rfl

def hom (φ : T →ₗ[R] T') (smul : ∀ (x : B) t, φ (x • t) = x • φ t) (mem : ∀ a, 𝒯.deg a ≤ (𝒯'.deg a).comap φ) : 𝒯.mod ⟶ 𝒯'.mod :=
  ⟨fun a => ModuleCat.ofHom (φ.restrict (mem a)), by intros; ext; exact smul ..⟩

theorem val_hom (φ smul mem t) : 𝒯'.val (Tot.map (𝒯.hom 𝒯' φ smul mem) t) = φ (𝒯.val t) := by
  induction t using Tot.induction with
  | add _ _ a b => simp [a, b]
  | of a m => rw [Tot.map_of, val_of, val_of]; rfl

theorem val_bijective (span : ⨆ a, 𝒯.deg a = ⊤) (proj : ∀ g, ∃ p : T →+ T, ∀ a, ∀ t ∈ 𝒯.deg a, p t = if a = g then t else 0) : Bijective 𝒯.val := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun t z => DFinsupp.ext fun g => (Tot.of_eq_zero 𝒯.mod).1 ?_,
    LinearMap.range_eq_top.1 (top_unique (span ▸ iSup_le fun a t h => ⟨_, 𝒯.val_of ⟨t, h⟩⟩))⟩
  obtain ⟨p, h⟩ := proj g
  have e t : 𝒯.val (Tot.of _ g (Tot.part _ g t)) = p (𝒯.val t) := by
    induction t using Tot.induction with
    | add _ _ a b => simp only [map_add, a, b]
    | of a m => rw [Tot.of_part_of, apply_ite 𝒯.val, val_of, h a _ m.2, map_zero]
  exact (Tot.of_eq_zero _).2 (Subtype.ext ((𝒯.val_of _).symm.trans ((e t).trans (by rw [z, map_zero]; rfl))))

end Graded

variable {k : Type} [CommRing k] {X : Variety k} [Algebra X.A B]

instance (priority := 80) : Module X.A (Tot M) := .compHom _ (algebraMap X.A B)
instance : IsScalarTower X.A B (Tot M) := .of_algebraMap_smul fun _ _ => rfl
instance : SMulCommClass X.A R (Tot M) := ⟨fun x => smul_comm (algebraMap X.A B x)⟩

variable (X) in
def lin (f : M ⟶ N) : Tot M →ₗ[X.A] Tot N := { Tot.map f with map_smul' x := Tot.map_smul f (algebraMap X.A B x) }

@[simp] theorem coe_lin (f : M ⟶ N) : ⇑(lin X f) = Tot.map f := rfl

theorem exists_lift {T W : Type} [AddCommGroup T] [Module X.A T] [AddCommGroup W] (V : X.Mod) (φ : X.G → T →+ V →+ W)
    (h : ∀ g b, ∀ x ∈ X.deg g, ∀ v ∈ V.deg b, ∀ t, φ (g + b) t (x • v) = φ b (x • t) v) :
    ∃ ψ : T ⊗[X.A] V →+ W, ∀ b, ∀ v ∈ V.deg b, ∀ t, ψ (t ⊗ₜ v) = φ b t v := by
  obtain ⟨f, e⟩ : ∃ f : V →+ T →+ W, ∀ b, ∀ v ∈ V.deg b, f v = (φ b).flip v :=
    ⟨(DirectSum.toAddMonoid fun b => (φ b).flip.comp (V.deg b).subtype.toAddMonoidHom).comp (DirectSum.decomposeAddEquiv V.deg).toAddMonoidHom,
      fun b v hv => by simp [DirectSum.decompose_of_mem _ hv]⟩
  refine ⟨liftAddHom f.flip fun x t v => ?_, fun b v hv t => by simp [e b v hv]⟩
  induction v using V.induction with
  | add _ _ u v => simp only [smul_add, map_add, u, v]
  | mem b v hv =>
    induction x using X.O.induction with
    | add _ _ u v => simp only [add_smul, map_add, AddMonoidHom.add_apply, u, v]
    | mem g x hx => simp [e _ _ hv, e _ _ (V.smul_mem hx hv), h g b x hx v hv]

section
variable {S T T' U V : Type} [Ring S] [AddCommGroup T] [Module X.A T] [Module S T] [SMulCommClass X.A S T] [AddCommGroup T'] [Module X.A T']
  [Module S T'] [SMulCommClass X.A S T'] [AddCommGroup U] [Module X.A U] [AddCommGroup V] [Module X.A V]

theorem lTensor_smul (u : U →ₗ[X.A] V) (x : S) (t) : u.lTensor T (x • t) = x • u.lTensor T t := by
  induction t <;> simp_all [smul_tmul']

theorem rTensor_smul (f : T →ₗ[X.A] T') (h : ∀ (x : S) t, f (x • t) = x • f t) (x : S) (t) : f.rTensor V (x • t) = x • f.rTensor V t := by
  induction t <;> simp_all [smul_tmul']

end
end RamanujanBound.Pairing

namespace RamanujanBound.Axes.Base
open CategoryTheory Limits Function TensorProduct Pairing

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {k : Type} [CommRing k] {X : Variety k} [Algebra X.A B] (β : 𝔸.Base X) (M : GrMod 𝒜 (ModuleCat.{0} R))
  {N : GrMod 𝒜 (ModuleCat.{0} R)} (V : X.Mod) {U W : X.Mod} {a g : G} {b : X.G}

def graded : Graded 𝒜 R (Tot M ⊗[X.A] V) where
  deg g := .span R {z | ∃ a m b, ∃ v ∈ V.deg b, a + β.deg b = g ∧ Tot.of M a m ⊗ₜ v = z}
  smul_mem {g a c x t} hx h e := by
    refine (Submodule.mem_comap (f := DistribSMul.toLinearMap R _ x)).1 (Submodule.span_le.2 ?_ h)
    rintro _ ⟨a, m, b, v, hv, rfl, rfl⟩
    exact Submodule.subset_span ⟨g + a, _, b, v, hv, by rw [← e, add_assoc], congrArg (· ⊗ₜ v) (Tot.smul_of M hx rfl m).symm⟩

variable {M V}

theorem tmul_mem {t} {v : V} (ht : t ∈ (Tot.of M a).range) (hv : v ∈ V.deg b) (e : a + β.deg b = g) : t ⊗ₜ v ∈ (β.graded M V).deg g :=
  let ⟨m, h⟩ := ht; Submodule.subset_span ⟨a, m, b, v, hv, e, h ▸ rfl⟩

@[elab_as_elim] theorem graded_induction {P : Tot M ⊗[X.A] V → Prop} {t} (h : t ∈ (β.graded M V).deg g)
    (tmul : ∀ a m b, ∀ v ∈ V.deg b, a + β.deg b = g → P (Tot.of M a m ⊗ₜ v)) (add : ∀ s t, P s → P t → P (s + t)) : P t := by
  refine Submodule.closure_induction (p := fun t _ => P t) (by simpa using tmul g 0 0 0) (fun _ _ _ _ => add _ _) ?_ h
  rintro c _ ⟨a, m, b, v, hv, e, rfl⟩
  simpa [smul_tmul'] using tmul a (c • m) b v hv e

variable (M V) in
theorem graded_bijective : Bijective (β.graded M V).val := by
  refine Graded.val_bijective _ (Submodule.eq_top_iff'.2 fun t => ?_) fun g => ?_
  · induction t with
    | add _ _ a b => exact add_mem a b
    | tmul t v =>
      induction t using Tot.induction with
      | add _ _ a b => rw [add_tmul]; exact add_mem a b
      | of a m =>
        induction v using V.induction with
        | add _ _ a b => rw [tmul_add]; exact add_mem a b
        | mem b v hv => exact Submodule.mem_iSup_of_mem _ (β.tmul_mem ⟨m, rfl⟩ hv rfl)
  obtain ⟨p, h⟩ := exists_lift (T := Tot M) V (fun b => (LinearMap.toAddMonoidHom'.comp (TensorProduct.mk X.A (Tot M) V).toAddMonoidHom).comp
      (Tot.of M _ ∘ₗ Tot.part M (g - β.deg b)).toAddMonoidHom) fun c b x hx v _ t =>
    (smul_tmul ..).symm.trans (congrArg (· ⊗ₜ v) (Tot.of_part_smul (β.mem hx) (by rw [map_add]; abel) t).symm)
  refine ⟨p, fun c t m => β.graded_induction m (fun a m b v hv e => ?_) fun _ _ a b => by rw [map_add, a, b]; split <;> simp⟩
  refine (h b v hv _).trans ((congrArg (· ⊗ₜ v) (Tot.of_part_of m)).trans ?_)
  simp [eq_sub_iff_add_eq, e, ite_tmul]

variable (R V) in
def times : GrMod 𝒜 (ModuleCat.{0} R) ⥤ GrMod 𝒜 (ModuleCat.{0} R) where
  obj M := (β.graded M V).mod
  map {M N} f := Graded.hom _ _ { (lin X f).rTensor V with map_smul' := rTensor_smul _ (Tot.map f).map_smul } (rTensor_smul (lin X f) (Tot.map_smul f))
    fun _ => Submodule.span_le.2 fun _ ⟨_, m, _, _, hv, e, z⟩ => z ▸ β.tmul_mem ⟨_, (Tot.map_of f m).symm⟩ hv e
  map_id M := by ext a m; exact congr(LinearMap.rTensor V $(show lin X (𝟙 M) = .id by ext; simp) m.1).trans (by simp)
  map_comp f g := by
    ext a m
    exact congr(LinearMap.rTensor V $(show lin X (f ≫ g) = lin X g ∘ₗ lin X f by ext; simp) m.1).trans (LinearMap.rTensor_comp_apply ..)

variable (M V) in
def el : Tot ((β.times R V).obj M) ≃ₗ[R] Tot M ⊗[X.A] V := .ofBijective _ (β.graded_bijective M V)

@[simp] theorem elementMap_smul (x : B) (t) : β.el M V (x • t) = x • β.el M V t := Graded.val_smul ..

@[simp] theorem elementMap_map (f : M ⟶ N) (t) : β.el N V (Tot.map ((β.times R V).map f) t) = (lin X f).rTensor V (β.el M V t) :=
  Graded.val_hom _ _ _ (by exact rTensor_smul (lin X f) (Tot.map_smul f)) _ _

theorem el_of_mem_deg (m) : β.el M V (Tot.of _ g m) ∈ (β.graded M V).deg g :=
  (show β.el M V (Tot.of _ g m) = m.1 from Graded.val_of ..) ▸ m.2

theorem mem_range {t} (h : β.el M V t ∈ (β.graded M V).deg g) : t ∈ (Tot.of _ g).range := ⟨⟨_, h⟩, (β.el M V).injective (Graded.val_of ..)⟩

theorem hom_ext {f f' : N ⟶ (β.times R V).obj M} (h : ∀ t, β.el M V (Tot.map f t) = β.el M V (Tot.map f' t)) : f = f' :=
  Tot.map_ext fun t => (β.el M V).injective (h t)

theorem exists_timesMap (u : V ⟶ W) : ∃ η : β.times R V ⟶ β.times R W, ∀ M t, β.el M W (Tot.map (η.app M) t) = u.hom.lTensor _ (β.el M V t) := by
  have this M : ∃ f : (β.times R V).obj M ⟶ (β.times R W).obj M, ∀ t, β.el M W (Tot.map f t) = u.hom.lTensor _ (β.el M V t) :=
    ⟨_, (β.graded M V).val_hom (β.graded M W) { u.hom.lTensor _ with map_smul' := lTensor_smul _ } (lTensor_smul u.hom) fun _ =>
      Submodule.span_le.2 <| by rintro _ ⟨_, m, _, _, hv, e, rfl⟩; exact β.tmul_mem ⟨m, rfl⟩ (u.map_mem hv) e⟩
  choose f h using this
  exact ⟨⟨f, fun _ _ _ => β.hom_ext fun t => by simp [h]; simp [← LinearMap.comp_apply]⟩, h⟩

attribute [irreducible] times el

variable (R) in
def timesMap (u : V ⟶ W) : β.times R V ⟶ β.times R W := (β.exists_timesMap u).choose

@[simp] theorem el_timesMap_eq_lTensor (u : V ⟶ W) (t) : β.el M W (Tot.map ((β.timesMap R u).app M) t) = u.hom.lTensor _ (β.el M V t) :=
  (β.exists_timesMap u).choose_spec ..

instance : (β.times R V).Additive := ⟨fun {_ _ f g} => β.hom_ext fun t => by simp [show lin X (f + g) = lin X f + lin X g by ext; simp]⟩

theorem exists_desc (φ : Tot M ⊗[X.A] V →ₗ[X.A] Tot N) (op : ∀ (c : R) t v, φ ((c • t) ⊗ₜ v) = c • φ (t ⊗ₜ v))
    (smul : ∀ (x : B) t v, φ ((x • t) ⊗ₜ v) = x • φ (t ⊗ₜ v)) (mem : ∀ a m b, ∀ v ∈ V.deg b, φ (Tot.of M a m ⊗ₜ v) ∈ (Tot.of N (a + β.deg b)).range) :
    ∃ f : (β.times R V).obj M ⟶ N, ∀ t, Tot.map f t = φ (β.el M V t) :=
  have (x : B) t : φ (x • t) = x • φ t := by induction t <;> simp_all [smul_tmul']
  (Tot.exists_hom ({ φ with map_smul' c t := by induction t <;> simp_all [smul_tmul'] } ∘ₗ (β.el M V).toLinearMap) (by simp [this])
    fun g m => β.graded_induction (P := fun t => φ t ∈ (Tot.of N g).range) (β.el_of_mem_deg m) (fun a m b v hv e => e ▸ mem a m b v hv)
      fun _ _ a b => by rw [map_add]; exact add_mem a b).imp fun _ h => LinearMap.congr_fun h

theorem timesMap_comp_eq_zero {u : U ⟶ V} {v : V ⟶ W} (h : ∀ m, v (u m) = 0) : β.timesMap R u ≫ β.timesMap R v = 0 :=
  NatTrans.ext (funext fun M => β.hom_ext fun t => by simp [← LinearMap.lTensor_comp_apply, show v.hom ∘ₗ u.hom = 0 from LinearMap.ext h])

variable (M)

theorem epi_timesMap {v : V ⟶ W} (s : Surjective v) : Epi ((β.timesMap R v).app M) :=
  Tot.epi_of_surjective fun t =>
    let ⟨z, e⟩ := LinearMap.lTensor_surjective (Tot M) (g := v.hom) s (β.el M W t)
    ⟨(β.el M V).symm z, (β.el M W).injective (by simpa)⟩

abbrev timesShort {u : U ⟶ V} {v : V ⟶ W} (h : ∀ m, v (u m) = 0) : ShortComplex (GrMod 𝒜 (ModuleCat.{0} R)) :=
  .mk ((β.timesMap R u).app M) ((β.timesMap R v).app M) (congr_app (β.timesMap_comp_eq_zero h) M)

theorem exact_timesShort {u : U ⟶ V} {v : V ⟶ W} (e : Exact u v) (s : Surjective v) : (β.timesShort M e.apply_apply_eq_zero).Exact :=
  Tot.exact_of_le fun t z =>
    let ⟨y, h⟩ := (lTensor_exact (Tot M) (f := u.hom) (g := v.hom) e s (β.el M V t)).1 (by rw [← el_timesMap_eq_lTensor, z, map_zero])
    ⟨(β.el M U).symm y, (β.el M V).injective (by simpa)⟩

end RamanujanBound.Axes.Base
