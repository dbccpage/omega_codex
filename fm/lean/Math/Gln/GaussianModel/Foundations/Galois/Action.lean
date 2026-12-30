import Gln.GaussianModel.Foundations.Galois.Field

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology
variable {L : Lin} [Sited L] {ι : Type} [Finite ι] {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

structure Action (G : Type*) [Group G] [TopologicalSpace G] (L : Lin) [Sited L] where
  toFun : G → SitedFieldEmbedding L L
  one_apply {ι : Type} [Finite ι] (X : L.Sub ι) : toFun 1 X = X
  mul_apply {ι : Type} [Finite ι] (g h) (X : L.Sub ι) : toFun (g * h) X = toFun h (toFun g X)
  continuous {ι : Type} [Finite ι] (X : L.Sub ι) : Continuous fun g => toFun g X

instance : CoeFun (Action G L) fun _ => G → SitedFieldEmbedding L L := ⟨Action.toFun⟩

namespace Action
variable (ρ : Action G L) {X : L.Sub ι} {g : G}
attribute [simp] one_apply
attribute [fun_prop] continuous

@[simp] theorem inv_apply_apply : ρ g⁻¹ (ρ g X) = X := by simp [← mul_apply]
@[simp] theorem apply_inv_apply : ρ g (ρ g⁻¹ X) = X := by simp [← mul_apply]

def Faithful : Prop := ∀ g, (∀ (ι : Type) [Finite ι] (X : L.Sub ι), ρ g X = X) → g = 1

def fixedBy (s : Set G) : SubField L := ⨅ g ∈ s, .equalizer (ρ g) (.id L)
def fixed : SubField L := ρ.fixedBy .univ

@[simp] theorem fixedBy_apply {s : Set G} : ρ.fixedBy s X ↔ ∀ g ∈ s, ρ g X = X := by simp [fixedBy]
@[simp] theorem fixed_apply : ρ.fixed X ↔ ∀ g, ρ g X = X := by simp [fixed]

def fixing (F : SubField L) : Subgroup G where
  carrier := {g | ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, F X → ρ g X = X}
  one_mem' _ _ X _ := ρ.one_apply X
  mul_mem' h k _ _ X x := by rw [mul_apply, h x, k x]
  inv_mem' h _ _ X x := (congrArg (ρ _ ·) (h x)).symm.trans ρ.inv_apply_apply

theorem mem_fixing {F : SubField L} : g ∈ ρ.fixing F ↔ ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, F X → ρ g X = X := .rfl

theorem isClosed_fixing (F : SubField L) : IsClosed (ρ.fixing F : Set G) :=
  isClosed_of_closure_subset fun _ h _ _ X x =>
    closure_minimal (fun _ k => ρ.mem_fixing.1 k x) (isClosed_eq (ρ.continuous X) continuous_const) h

def comp (f : H →* G) (c : Continuous f) : Action H L := ⟨fun h => ρ (f h), by simp, by simp [mul_apply], fun X => (ρ.continuous X).comp c⟩
def restrict (H : Subgroup G) : Action H L := ρ.comp H.subtype continuous_subtype_val

@[simp] theorem comp_apply (f : H →* G) (c h) : ρ.comp f c h = ρ (f h) := rfl
@[simp] theorem restrict_apply (H : Subgroup G) (h : H) : ρ.restrict H h = ρ h := rfl
@[simp] theorem fixed_restrict (H : Subgroup G) : (ρ.restrict H).fixed = ρ.fixedBy H := by ext; simp

theorem Faithful.restrict {ρ : Action G L} (h : ρ.Faithful) (H : Subgroup G) : (ρ.restrict H).Faithful := fun g e => Subtype.ext (h g e)

theorem Faithful.eq {ρ : Action G L} (h : ρ.Faithful) {g k : G} (e : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), ρ g X = ρ k X) : g = k :=
  mul_inv_eq_one.1 (h _ fun ι _ X => by simp [mul_apply, e])

def Tame (X : L.Sub ι) : Prop := ∀ ε > 0, ∃ Y, rk Y ≤ rk X + ε ∧ ∀ᶠ g in 𝓝 1, ρ g X ≤ Y

end Action

def SubField.IsGalois (K : SubField L) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G) (ρ : Action G L),
    ρ.Faithful ∧ ρ.fixed = K

def NoSmallSubgroups (G : Type*) [Group G] [TopologicalSpace G] : Prop := ∃ V ∈ 𝓝 (1 : G), ∀ S : Subgroup G, (S : Set G) ⊆ V → S = ⊥

end GaussianFoundations.Galois
