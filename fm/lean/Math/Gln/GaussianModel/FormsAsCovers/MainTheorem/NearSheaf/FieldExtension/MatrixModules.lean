import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.LengthIsomorphism
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Algebra

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Near.Copy

open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Matrix Finset
open GaussianFoundations (Site)
open Grand.Lift (Carrier)

variable {G B S K R α β γ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] [Ring R]
  [BigLength R] [Fintype α] [Fintype β] {V V' : Type} [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] (φ : K →+* Module.End R V) {U : Set Site}

def mat : Matrix γ α K →+ (α → V) →ₗ[R] γ → V := .mk' (fun A => .pi fun k => ∑ i, φ (A k i) ∘ₗ .proj i) fun _ _ => LinearMap.ext fun _ => by ext; simp [sum_add_distrib]

set_option linter.unusedSectionVars false

theorem mat_apply (A : Matrix γ α K) (v k) : mat φ A v k = ∑ i, φ (A k i) (v i) := by simp [mat]

@[simp] theorem mat_mat (A : Matrix γ β K) (C : Matrix β α K) (v) : mat φ A (mat φ C v) = mat φ (A * C) v := by ext; simpa [mat_apply, mul_apply] using sum_comm

variable {φ} in
theorem mat_comm {φ' : K →+* Module.End R V'} (f : V →ₗ[R] V') {A : Matrix γ α K} (h : ∀ i j v, f (φ (A i j) v) = φ' (A i j) (f v)) (v) : f ∘ mat φ A v = mat φ' A (f ∘ v) := by
  ext; simp [mat_apply, h]

theorem mlen_range_mat (M : Carrier K R) (A : Matrix β α K) : moduleLength R (mat M.φ A).range = moduleLength R M.V * .ofReal (Mx.rk A) := by
  rw [show mat M.φ A = FormsAsCovers.Near.Lift.matrixOn M Aᵀ from LinearMap.ext fun _ => funext fun _ => (mat_apply ..).trans (FormsAsCovers.Near.Lift.matrixOn_apply M Aᵀ ..).symm,
    FormsAsCovers.Near.Lift.mlen_matrixOn_range_eq_mul, Mx.rk, Gauge.real, ENNReal.ofReal_toReal (Rk_ne_top (Mx.fg_img A) _), Mx.img_eq_span]; rfl

variable (𝒜 K) in
structure Rows where
  ι : G → Type
  [fin : ∀ a, Fintype (ι a)]
  act (a b) : B → Matrix (ι b) (ι a) K
  add {a b x y} : x ∈ 𝒜 (b - a) → y ∈ 𝒜 (b - a) → act a b (x + y) = act a b x + act a b y
  mul {a b c x y} : x ∈ 𝒜 (b - a) → y ∈ 𝒜 (c - b) → act b c y * act a b x = act a c (y * x)

namespace Rows

attribute [instance] fin

variable (E F : Rows K 𝒜) (M M' : Carrier K R) {a b : G} {x : B}

abbrev one (a) := E.act a a 1

theorem one_mem (a : G) : 1 ∈ 𝒜 (a - a) := (sub_self a).symm ▸ SetLike.GradedOne.one_mem

theorem act_one (m : x ∈ 𝒜 (b - a)) : E.act a b x * E.one a = E.act a b x := by rw [E.mul (one_mem a) m, mul_one]

theorem one_act (m : x ∈ 𝒜 (b - a)) : E.one b * E.act a b x = E.act a b x := by rw [E.mul m (one_mem b), one_mul]

@[simp] theorem one_one (a) : E.one a * E.one a = E.one a := E.act_one (one_mem a)

def ActionLiesOn (U : Set Site) : Prop := ∀ ⦃a b x⦄, x ∈ 𝒜 (b - a) → ∀ i j, Lies U (E.act a b x i j)

@[ext] structure Hom where
  app (a : G) : Matrix (F.ι a) (E.ι a) K
  comm {a b : G} {x : B} : x ∈ 𝒜 (b - a) → app b * E.act a b x = F.act a b x * app a
  one (a : G) : app a * E.one a = app a

@[simps] def Hom.id : Hom E E := ⟨E.one, fun m => (E.one_act m).trans (E.act_one m).symm, E.one_one⟩

@[simps] def Hom.zero : Hom E F := ⟨0, by simp, by simp⟩

variable {E F} in
def Hom.EntriesLieOn (f : Hom E F) (U : Set Site) : Prop := ∀ a i j, Lies U (f.app a i j)

abbrev wild : GrMod 𝒜 (ModuleCat.{0} R) := .mk' (fun a => .of _ (mat M.φ (E.one a)).range)
  (fun a b x m => ModuleCat.ofHom ((mat M.φ (E.act a b x)).restrict fun v _ => ⟨mat M.φ (E.act a b x) v, by rw [mat_mat, E.one_act m]⟩))
  (fun _ _ _ _ p q => by ext : 3; simp [E.add p q]) (fun a _ => by ext ⟨_, v, rfl⟩ : 3; simp)
  fun _ _ _ _ _ p q _ => by ext v : 3; exact (congrArg (mat M.φ · v.1) (E.mul p q).symm).trans (mat_mat ..).symm

variable {E F M M'}

theorem val_act (m : x ∈ 𝒜 (b - a)) (v) : ((E.wild M).act a b x v).1 = mat M.φ (E.act a b x) v.1 := by rw [GrMod.mk'_act m]; rfl

@[simp] theorem mat_one (v : (E.wild M).obj a) : mat M.φ (E.one a) v.1 = v.1 := by obtain ⟨_, v, rfl⟩ := v; simp

def Hom.with (f : Hom E F) (φ : K →+* Module.End R M.V) (h : ∀ ⦃a b x⦄, x ∈ 𝒜 (b - a) → mat M.φ (E.act a b x) = mat φ (E.act a b x) ∧ mat M.φ (F.act a b x) = mat φ (F.act a b x)) :
    E.wild M ⟶ F.wild M :=
  GrMod.homMk (fun a => ModuleCat.ofHom ((mat φ (f.app a)).restrict (p := (mat M.φ (E.one a)).range) (q := (mat M.φ (F.one a)).range) fun v _ =>
    ⟨mat φ (f.app a) v, by rw [(h (one_mem a)).2, mat_mat, ← f.comm (one_mem a), f.one]⟩)) fun a b x m => ModuleCat.hom_ext <| LinearMap.ext fun v => Subtype.ext <|
      (congrArg (mat φ _) (val_act m v)).trans (.trans (by rw [(h m).1, (h m).2, mat_mat, f.comm m, ← mat_mat]; rfl) (val_act m _).symm)

abbrev Hom.wild (f : Hom E F) (M : Carrier K R) := f.with M.φ fun _ _ _ _ => ⟨rfl, rfl⟩

def ActionLiesOn.map (h : E.ActionLiesOn U) (f : M.V →ₗ[R] M'.V) (c : ∀ {x}, Lies U x → ∀ v, f (M.φ x v) = M'.φ x (f v)) : E.wild M ⟶ E.wild M' :=
  GrMod.homMk (fun a => ModuleCat.ofHom ((f.compLeft _).restrict (p := (mat M.φ (E.one a)).range) (q := (mat M'.φ (E.one a)).range) fun _ ⟨v, e⟩ =>
    ⟨f ∘ v, e ▸ (mat_comm f (fun i j => c (h (one_mem a) i j)) v).symm⟩)) fun _ _ _ m => ModuleCat.hom_ext <| LinearMap.ext fun v => Subtype.ext <|
      (congrArg (f ∘ ·) (val_act m v)).trans ((mat_comm f (fun i j => c (h m i j)) _).trans (val_act (E := E) (M := M') m ⟨f ∘ v.1, _⟩).symm)

theorem hom_ext {N} {f g : N ⟶ E.wild M} (h : ∀ a v, (f.app a v).1 = (g.app a v).1) : f = g :=
  GrMod.hom_ext fun a => ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (h a v))

theorem ActionLiesOn.natural (h : E.ActionLiesOn U) (k : F.ActionLiesOn U) {f : Hom E F} (o : f.EntriesLieOn U) (u : M.V →ₗ[R] M'.V) (c) : f.wild M ≫ k.map u c = h.map u c ≫ f.wild M' :=
  hom_ext fun a v => mat_comm u (fun i j => c (o a i j)) v.1

theorem erank_eq (f : (E.wild M).obj a ⟶ (F.wild M).obj b) {A} (e : ∀ v, (f v).1 = mat M.φ A v.1) (one : A * E.one a = A) : erank f = moduleLength R M.V * .ofReal (Mx.rk A) := by
  rw [← mlen_range_mat, erank, moduleLength_congr (Submodule.equivSubtypeMap _ f.hom.range)]
  refine congrArg (fun X : Submodule R _ => moduleLength R X) (le_antisymm ?_ ?_)
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, (e v).symm⟩
  · rintro _ ⟨v, rfl⟩; exact ⟨_, ⟨⟨_, v, rfl⟩, rfl⟩, (e _).trans (by rw [mat_mat, one])⟩

variable {r : ℕ} (𝔸 : Axes 𝒜 r)

variable (E) in
def Splits (a : Finset (Fin (r + 1)) → G) : Prop := ∃ h k : ∀ T U, Matrix (E.ι (a T)) (E.ι (a U)) K, ∀ T U,
  ∑ W, (E.act (a W) (a T) (Koszul.coef 𝔸.cen T W).1 * h W U + k T W * E.act (a U) (a W) (Koszul.coef 𝔸.cen W U).1) = if T = U then E.act (a U) (a T) 1 else 0

end Rows

end FormsAsCovers.Summit.Near.Copy
