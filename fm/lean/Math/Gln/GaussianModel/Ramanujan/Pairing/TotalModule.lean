import Gln.GaussianModel.Ramanujan.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian

noncomputable section
namespace RamanujanBound.Pairing
open CategoryTheory

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {R : Type} [Ring R] (M : GrMod 𝒜 (ModuleCat.{0} R)) {N P : GrMod 𝒜 (ModuleCat.{0} R)} {a b g : G} {x : B}

def Tot : Type := DirectSum G fun a => M.obj a

instance : AddCommGroup (Tot M) := inferInstanceAs (AddCommGroup (DirectSum _ _))
instance : Module R (Tot M) := inferInstanceAs (Module R (DirectSum _ _))

namespace Tot

def of (a : G) : M.obj a →ₗ[R] Tot M := DirectSum.lof R G (fun a => M.obj a) a

def desc {W : Type} [AddCommGroup W] [Module R W] (f : ∀ a, M.obj a →ₗ[R] W) : Tot M →ₗ[R] W := DirectSum.toModule R G W f

@[simp] theorem desc_of {W : Type} [AddCommGroup W] [Module R W] (f : ∀ a, M.obj a →ₗ[R] W) (m) : desc M f (of M a m) = f a m :=
  DirectSum.toModule_lof R (M := fun a => M.obj a) a m

theorem of_injective (a) : Function.Injective (of M a) := DirectSum.of_injective (β := fun a => M.obj a) a

@[simp] theorem of_eq_zero {m} : of M a m = 0 ↔ m = 0 := map_eq_zero_iff _ (of_injective M a)

variable {M} in
@[elab_as_elim] theorem induction {Q : Tot M → Prop} (of : ∀ a m, Q (of M a m)) (add : ∀ m n, Q m → Q n → Q (m + n)) (m) : Q m :=
  DirectSum.induction_on m (show Q 0 by simpa using of 0 0) of add

variable {M} in
theorem hom_ext {W : Type} [AddCommGroup W] [Module R W] {f g : Tot M →ₗ[R] W} (h : ∀ a m, f (of M a m) = g (of M a m)) : f = g :=
  LinearMap.ext (induction h fun _ _ a b => by simp [a, b])

def actDeg (g : G) : 𝒜 g →+ Module.End R (Tot M) :=
  .mk' (fun x => desc M fun a => of M (g + a) ∘ₗ (M.act a _ x).hom) fun _ _ => hom_ext (by simp)

theorem actDeg_of (x : 𝒜 g) (e : g + a = b) (m) : actDeg M g x (of M a m) = of M b (M.act a b x m) := by
  subst e; exact desc_of ..

def act : B →+* Module.End R (Tot M) :=
  (DirectSum.toSemiring (A := fun g => 𝒜 g) (actDeg M) (hom_ext fun a m => by simp [actDeg_of M _ (zero_add a)])
    fun {g h} x y => hom_ext fun a m => by
      rw [Module.End.mul_apply, actDeg_of M _ (add_assoc ..), actDeg_of M _ rfl, actDeg_of M _ rfl]
      simp [M.act_mul _ x y.2 rfl]).comp (DirectSum.decomposeRingEquiv 𝒜).toRingHom

instance (priority := 90) instModule : Module B (Tot M) := .compHom _ (act M)
instance instSMulCommClass : SMulCommClass B R (Tot M) := ⟨fun x => (act M x).map_smul⟩
instance : SMulCommClass R B (Tot M) := .symm ..

theorem smul_of (hx : x ∈ 𝒜 g) (e : g + a = b) (m) : x • of M a m = of M b (M.act a b x m) := by
  change act M x _ = _
  simpa [act, DirectSum.decomposeRingEquiv, DirectSum.decompose_of_mem 𝒜 hx] using actDeg_of M ⟨x, hx⟩ e m

theorem of_act (hx : x ∈ 𝒜 (b - a)) (m) : of M b (M.act a b x m) = x • of M a m := (smul_of M hx (sub_add_cancel ..) m).symm

variable {M}

theorem smul_mem (hx : x ∈ 𝒜 g) {t} (h : t ∈ (of M a).range) (e : g + a = b) : x • t ∈ (of M b).range := by
  obtain ⟨m, rfl⟩ := h
  exact ⟨_, (smul_of M hx e m).symm⟩

def map (f : M ⟶ N) : Tot M →ₗ[R] Tot N := desc M fun a => of N a ∘ₗ (f.app a).hom

@[simp] theorem map_of (f : M ⟶ N) (m) : map f (of M a m) = of N a (f.app a m) := desc_of ..

@[simp] theorem map_smul (f : M ⟶ N) (x : B) (t) : map f (x • t) = x • map f t := by
  induction t using induction with
  | add _ _ a b => simp [a, b]
  | of a m =>
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add _ _ a b => simp only [add_smul, map_add, a, b]
    | homogeneous x => rw [smul_of M x.2 rfl, map_of, map_of, smul_of N x.2 rfl]; exact congrArg _ congr($(f.comm ..) m)

@[simp] theorem map_id : map (𝟙 M) = .id := hom_ext (by simp)
@[simp] theorem map_comp (f : M ⟶ N) (g : N ⟶ P) : map (f ≫ g) = map g ∘ₗ map f := hom_ext (by simp)
@[simp] theorem map_add' (f g : M ⟶ N) : map (f + g) = map f + map g := hom_ext (by simp)

end Tot
end RamanujanBound.Pairing
