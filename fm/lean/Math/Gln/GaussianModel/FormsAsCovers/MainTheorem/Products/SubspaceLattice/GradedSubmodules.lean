import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.SectionRanks

noncomputable section

namespace FormsAsCovers.Summit.Products

open CategoryTheory RamanujanBound

variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R]
  (M : GrMod 𝒜 (ModuleCat.{0} R)) {a b s t w : G}

def GradedSubmodules : CompleteSublattice (∀ a, Submodule R (M.obj a)) := .mk' {N | ∀ a b x, N a ≤ (N b).comap (M.act a b x).hom}
  (fun _ h a b x => by simpa only [sSup_apply] using iSup_le fun N => (h N.2 a b x).trans (Submodule.comap_mono (le_iSup_of_le N le_rfl)))
  fun _ h a b x => by simpa only [sInf_apply, Submodule.comap_iInf] using iInf_mono fun N => h N.2 a b x

structure Shifted (s : G) where
  app (a b : G) : M.obj a →ₗ[R] M.obj b
  comm ⦃a b a' b' : G⦄ : a + s = a' → b + s = b' → ∀ x v, app b b' (M.act a b x v) = M.act a' b' x (app a a' v)

abbrev power (κ : Type) : GrMod 𝒜 (ModuleCat.{0} R) where
  obj a := .of R (κ → M.obj a)
  act a b := .mk' (fun x => ModuleCat.ofHom ((M.act a b x).hom.compLeft κ)) fun _ _ => by ext; simp
  act_of_ne m h := by ext; simp [M.act_of_ne m h]; rfl
  act_one _ := by ext; simp
  act_mul c y m h := by ext; simp [M.act_mul c y m h]

variable {M}

namespace GradedSubmodules

theorem act_mem (N : GradedSubmodules M) {v} (h : v ∈ N.1 a) (b x) : M.act a b x v ∈ N.1 b := N.2 a b x h

theorem le_iff {N N' : GradedSubmodules M} : N ≤ N' ↔ ∀ a, N.1 a ≤ N'.1 a := .rfl

@[ext] theorem ext {N N' : GradedSubmodules M} (h : ∀ a, N.1 a = N'.1 a) : N = N' := Subtype.ext (funext h)

@[simp] theorem sup_apply (N N' : GradedSubmodules M) (a) : (N ⊔ N').1 a = N.1 a ⊔ N'.1 a := rfl
@[simp] theorem inf_apply (N N' : GradedSubmodules M) (a) : (N ⊓ N').1 a = N.1 a ⊓ N'.1 a := rfl
@[simp] theorem top_apply (a) : (⊤ : GradedSubmodules M).1 a = ⊤ := rfl
@[simp] theorem bot_apply (a) : (⊥ : GradedSubmodules M).1 a = ⊥ := rfl

def gen (V : Submodule R (M.obj a)) : GradedSubmodules M := ⟨fun b => ⨆ x ∈ 𝒜 (b - a), V.map (M.act a b x).hom, fun b c y => iSup₂_le fun x m => by
  rintro _ ⟨v, h, rfl⟩
  induction y using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add y z p q => simpa using add_mem (Submodule.mem_comap.1 p) (Submodule.mem_comap.1 q)
  | @homogeneous g y =>
    by_cases e : g + b = c
    · refine Submodule.mem_iSup_of_mem (y.1 * x) (Submodule.mem_iSup_of_mem ?_ ⟨v, h, by simp [M.act_mul c y.1 m (sub_add_cancel ..)]⟩)
      rw [← e, add_sub_assoc]; exact SetLike.mul_mem_graded y.2 m
    · simp [M.act_of_ne y.2 e]⟩

abbrev mod (N : GradedSubmodules M) : GrMod 𝒜 (ModuleCat.{0} R) where
  obj a := .of R (N.1 a)
  act a b := .mk' (fun x => ModuleCat.ofHom ((M.act a b x).hom.restrict (N.2 a b x))) fun _ _ => by ext; simp [LinearMap.restrict_apply]
  act_of_ne m h := by ext; simp [M.act_of_ne m h, LinearMap.restrict_apply]
  act_one _ := by ext; simp [LinearMap.restrict_apply]
  act_mul c y m h := by ext; simp [M.act_mul c y m h, LinearMap.restrict_apply]

abbrev quot (N : GradedSubmodules M) : GrMod 𝒜 (ModuleCat.{0} R) where
  obj a := .of R (M.obj a ⧸ N.1 a)
  act a b := .mk' (fun x => ModuleCat.ofHom (Submodule.mapQ _ _ (M.act a b x).hom (N.2 a b x))) fun _ _ => by ext; simp
  act_of_ne m h := by ext; simp [M.act_of_ne m h]
  act_one _ := by ext; simp
  act_mul c y m h := by ext; simp [M.act_mul c y m h]

def incl (N : GradedSubmodules M) : mod N ⟶ M := ⟨fun a => ModuleCat.ofHom (N.1 a).subtype, fun _ _ _ => rfl⟩

def proj (N : GradedSubmodules M) : M ⟶ quot N := ⟨fun a => ModuleCat.ofHom (N.1 a).mkQ, fun _ _ _ => rfl⟩

def map {M' : GrMod 𝒜 (ModuleCat.{0} R)} (f : M ⟶ M') (N : GradedSubmodules M) : GradedSubmodules M' := ⟨fun a => (N.1 a).map (f.app a).hom, fun a b x _ ⟨v, h, e⟩ =>
  ⟨_, act_mem N h b x, e ▸ congr($(f.comm a b x) v)⟩⟩

abbrev step (A N : GradedSubmodules M) : GrMod 𝒜 (ModuleCat.{0} R) := mod (map (proj A) N)

def pow (κ : Type) (N : GradedSubmodules M) : GradedSubmodules (power M κ) := ⟨fun a => .pi .univ fun _ => N.1 a, fun _ b x _ h j m => act_mem N (h j m) b x⟩

end GradedSubmodules

namespace Shifted

variable (u : Shifted M s)

def map (N : GradedSubmodules M) : GradedSubmodules M := ⟨fun b => (N.1 (b - s)).map (u.app _ b), fun _ _ x _ ⟨v, h, e⟩ =>
  ⟨_, GradedSubmodules.act_mem N h _ x, e ▸ u.comm (sub_add_cancel ..) (sub_add_cancel ..) x v⟩⟩

def comap (N : GradedSubmodules M) : GradedSubmodules M := ⟨fun a => (N.1 (a + s)).comap (u.app a _), fun a b x v h => by
  simpa only [Submodule.mem_comap, u.comm rfl rfl] using GradedSubmodules.act_mem N h _ x⟩

theorem map_apply (h : a + s = b) (N) : (u.map N).1 b = (N.1 a).map (u.app a b) := by cases eq_sub_of_add_eq h; rfl

theorem comap_apply (h : a + s = b) (N) : (u.comap N).1 a = (N.1 b).comap (u.app a b) := by cases h; rfl

theorem gc : GaloisConnection u.map u.comap := fun N N' => by
  refine ⟨fun h a => Submodule.map_le_iff_le_comap.1 (u.map_apply rfl N ▸ h (a + s)), fun h b => Submodule.map_le_iff_le_comap.2 ?_⟩
  exact u.comap_apply (sub_add_cancel b s) N' ▸ h (b - s)

@[simps] def central (M : GrMod 𝒜 (ModuleCat.{0} R)) (s : G) (z : Subring.center B) : Shifted M s := ⟨fun a b => (M.act a b z).hom, by
  rintro a b _ _ rfl rfl x v; exact congr($(((Axes.toTwistF 𝒜 _ z s).app M).comm a b x) v)⟩

@[simps] def ofHom (f : M ⟶ M.twist s) : Shifted M s := ⟨fun a b => (f.app a ≫ M.act (a + s) b 1).hom, by
  rintro a b _ _ rfl rfl x v; simp only [GrMod.act_one, Category.comp_id]; exact congr($(f.comm a b x) v)⟩

@[simps] def toHom : M ⟶ M.twist s := ⟨fun a => ModuleCat.ofHom (u.app a (a + s)), fun _ _ x => by ext v; exact u.comm rfl rfl x v⟩

@[simps] def comp (v : Shifted M t) : Shifted M (s + t) := ⟨fun a b => v.app (a + s) b ∘ₗ u.app a (a + s), fun a b a' b' h k x y => by
  simp only [LinearMap.comp_apply, u.comm rfl rfl, v.comm ((add_assoc ..).trans h) ((add_assoc ..).trans k)]⟩

@[simps] def cast (h : s = t) : Shifted M t := ⟨u.app, h ▸ u.comm⟩

@[simps] def sum {κ : Type*} [Fintype κ] (u : κ → Shifted M s) : Shifted M s := ⟨fun a b => ∑ j, (u j).app a b, fun _ _ _ _ h k x v => by simp [Shifted.comm _ h k]⟩

@[simps] def pow (κ : Type) : Shifted (power M κ) s := ⟨fun a b => (u.app a b).compLeft κ, fun _ _ _ _ h k x v => funext fun j => u.comm h k x (v j)⟩

def matrix {κ : Type} [Fintype κ] (u : κ → κ → Shifted M s) : Shifted (power M κ) s :=
  ⟨fun a b => .pi fun i => ∑ j, (u i j).app a b ∘ₗ .proj (φ := fun _ => M.obj a) j, fun _ _ _ _ h k x v => by ext; simp [Shifted.comm _ h k]⟩

@[simp] theorem matrix_apply {κ : Type} [Fintype κ] (u : κ → κ → Shifted M s) (v : κ → M.obj a) (i) :
    (matrix u).app a b v i = ∑ j, (u i j).app a b (v j) := by simp [matrix]

end Shifted

end FormsAsCovers.Summit.Products
