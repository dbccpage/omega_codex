import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.Cover

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function MeasureTheory

section
variable {G : Type*} [Group G]

def ConjLE (Γ H : Subgroup G) : Prop := ∃ g : G, ∀ x ∈ Γ, g⁻¹ * x * g ∈ H

variable (G) in
def diagSub : Subgroup (G × G) := (MonoidHom.fst G G).eqLocus (.snd G G)

@[simp] theorem mem_diagSub {p : G × G} : p ∈ diagSub G ↔ p.1 = p.2 := .rfl

variable [TopologicalSpace G]

def subHom (H : Subgroup G) : H →ₜ* G := ⟨H.subtype, continuous_subtype_val⟩

def quotHom (N : Subgroup G) [N.Normal] : G →ₜ* G ⧸ N := ⟨QuotientGroup.mk' N, continuous_quot_mk⟩

def conjHom [IsTopologicalGroup G] (g : G) : G →ₜ* G :=
  ⟨.mk' (g⁻¹ * · * g) fun _ _ => by group, show Continuous (g⁻¹ * · * g) by fun_prop⟩

@[simp] theorem subHom_apply (H : Subgroup G) (x) : subHom H x = x := rfl
@[simp] theorem quotHom_apply (N : Subgroup G) [N.Normal] (x) : quotHom N x = x := rfl
@[simp] theorem conjHom_apply [IsTopologicalGroup G] (g x : G) : conjHom g x = g⁻¹ * x * g := rfl

end

variable {R L : Type} [OpField R] [OpField L] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  {Δ Δ' : Type} [Group Δ] [TopologicalSpace Δ] [Group Δ'] [TopologicalSpace Δ']
  {T : Type*} [MeasurableSpace T] [MulAction G T] [MeasurableSMul₂ G T]

instance instPolishSpaceQuotientSubgroupOfIsClosedCoe (H : Subgroup G) [IsClosed (H : Set G)] : PolishSpace (G ⧸ H) := let _ := TopologicalSpace.metrizableSpaceMetric (G ⧸ H); inferInstance

variable (G) in
def haarLaw : Measure G := .haarMeasure ⊤

instance : (haarLaw G).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
instance : IsProbabilityMeasure (haarLaw G) := ⟨Measure.haarMeasure_self⟩

def OpHom.SameConstants (φ : R →ₒ L) : Prop := ∀ (g : Sym) (S : Set Site) (x : ℕ → L), S.Countable → (∀ s ∈ S, g s = s) →
  ∃ θ : R, IsUnit θ ∧ Lies Sᶜ θ ∧ ∀ n, φ θ * x n = g • x n * φ θ

structure OpAction (Δ L : Type) [Group Δ] [TopologicalSpace Δ] [OpField L] where
  toFun : Δ → L →ₒ L
  one_apply (x) : toFun 1 x = x
  mul_apply (d e x) : toFun (d * e) x = toFun d (toFun e x)
  continuous (x) : Continuous fun d => toFun d x

namespace OpAction

instance : CoeFun (OpAction Δ L) fun _ => Δ → L →ₒ L := ⟨toFun⟩
attribute [simp] one_apply mul_apply

def comp (ρ : OpAction Δ L) (f : Δ' →ₜ* Δ) : OpAction Δ' L := ⟨fun d => ρ (f d), by simp, by simp, fun x => (ρ.continuous x).comp f.continuous⟩

@[simp] theorem comp_apply (ρ : OpAction Δ L) (f : Δ' →ₜ* Δ) (d) : ρ.comp f d = ρ (f d) := rfl

structure Over (ρ : OpAction Δ L) (φ : R →ₒ L) : Prop where
  mem_range {x} : x ∈ range φ ↔ ∀ d, ρ d x = x
  constants : φ.SameConstants

def Faithful (ρ : OpAction Δ L) : Prop := ∀ d, (∀ x, ρ d x = x) → d = 1

def Moves (ρ : OpAction Δ L) (u : Frame →[Sym] Label L G) (f : Δ →ₜ* G) : Prop := ∀ d a, (u a).image (ρ d) = (u a).map (· * f d)

variable {ρ : OpAction Δ L} {φ : R →ₒ L} {x : L}

@[simp] theorem inv_apply_apply (d) : ρ d⁻¹ (ρ d x) = x := by simp [← mul_apply]
@[simp] theorem apply_inv_apply (d) : ρ d (ρ d⁻¹ x) = x := by simp [← mul_apply]
theorem one_eq : ρ 1 = .id L := OpHom.ext ρ.one_apply
theorem mul_eq (d e) : ρ (d * e) = (ρ d).comp (ρ e) := OpHom.ext (ρ.mul_apply d e)
theorem surjective (d) : Surjective (ρ d) := fun _ => ⟨_, apply_inv_apply d⟩
theorem Faithful.eq (h : ρ.Faithful) {d e} (k : ∀ x, ρ d x = ρ e x) : d = e := inv_mul_eq_one.1 (h _ (by simp [← k]))
theorem Over.fixes (h : ρ.Over φ) (d x) : ρ d (φ x) = φ x := h.mem_range.1 ⟨x, rfl⟩ d
theorem Over.comp_eq (h : ρ.Over φ) (d) : (ρ d).comp φ = φ := OpHom.ext (h.fixes d)

end OpAction

def OpHom.IsGalois (φ : R →ₒ L) : Prop :=
  ∃ (Δ : Type) (_ : Group Δ) (_ : TopologicalSpace Δ) (_ : IsTopologicalGroup Δ) (_ : CompactSpace Δ) (ρ : OpAction Δ L), ρ.Over φ

class AlgClosed (F : Type) [OpField F] : Prop where
  iso_one {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] (Y : Cover F G) : Y ≋ 1

namespace Label
variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]

def imageOn (s : Frame →[Sym] Label R U) (φ : R →ₒ L) : Frame →[Sym] Label L U := ⟨fun a => (s a).image φ, by simp⟩

def mapOn (s : Frame →[Sym] Label R U) (f : U → V) (m : Measurable f := by fun_prop) : Frame →[Sym] Label R V := ⟨fun a => (s a).map f m, by simp⟩

@[simp] theorem imageOn_apply (s : Frame →[Sym] Label R U) (φ : R →ₒ L) (a) : imageOn s φ a = (s a).image φ := rfl
@[simp] theorem mapOn_apply (s : Frame →[Sym] Label R U) (f : U → V) (m a) : mapOn s f m a = (s a).map f m := rfl

def act (c : Label R G) (s : Label R T) : Label R T := (c.pair s).map fun p => p.1 • p.2

structure IsAct (c : Label R G) (s s' : Label R T) : Prop where
  commute : c.Commute s
  eq : c.act s = s'

end Label

namespace Cover
variable (Y : Cover R G)

def IsSection (s : Frame →[Sym] Label R T) : Prop := ∀ ⦃a b⦄, a ⫫ b → (Y a b).IsAct (s b) (s a)

def Reduces (H : Subgroup G) : Prop := ∃ (_ : IsClosed (H : Set G)) (s : Frame →[Sym] Label R (G ⧸ H)), Y.IsSection s

structure HasGroup (Γ : Subgroup G) : Prop where
  reduces : Y.Reduces Γ
  conjLE {H} : Y.Reduces H → ConjLE Γ H

def Connected : Prop := Y.HasGroup ⊤

def IsHaar : Prop := ∀ ⦃a b⦄, a ⫫ b → (Y a b).law = haarLaw G

structure Monodromy (φ : R →ₒ L) (ρ : OpAction Δ L) (u : Frame →[Sym] Label L G) (f : Δ →ₜ* G) : Prop where
  galois : ρ.Over φ
  solves : (Y.image φ).Solves u
  moves : ρ.Moves u f

end Cover
end GaussianFoundations.Laurent
