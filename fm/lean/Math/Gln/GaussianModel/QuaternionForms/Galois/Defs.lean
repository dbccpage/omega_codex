import Gln.GaussianModel.QuaternionForms.Foundations.ValuedField
import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.Main
import Gln.GaussianModel.Foundations.Laurent.Series.Ultrapower

noncomputable section
open GaussianFoundations.Laurent Set Function MeasureTheory

variable {F L : Type}

abbrev QuaternionForms.CField.along [QuaternionForms.CField F] [OpField L] (φ : F →ₒ L) (h : φ.SameConstants) : QuaternionForms.CField L where
  const := (QuaternionForms.consts F).map φ.toRingHom
  isClosed_const := φ.isometry.isClosedEmbedding.isClosedMap _ QuaternionForms.CField.isClosed_const
  smul_const := by rintro g _ ⟨c, m, rfl⟩; exact ⟨g • c, QuaternionForms.CField.smul_const g m, map_smul φ g c⟩
  regular_const := by
    rintro _ ⟨c, m, rfl⟩
    obtain ⟨d, n, e⟩ := QuaternionForms.CField.regular_const m
    exact ⟨φ d, ⟨d, n, rfl⟩, by simpa using congrArg φ e⟩
  fraction_const := let ⟨c, m, e⟩ := QuaternionForms.CField.fraction_const (E := F); ⟨φ c, ⟨c, m, rfl⟩, by simpa using e⟩
  swaps_const g T x c f := by
    have k : (QuaternionForms.Const.incl F).SameConstants := fun g T x c f =>
      let ⟨θ, m, u, l, e⟩ := QuaternionForms.CField.swaps_const g T x c f
      ⟨.mk θ m, QuaternionForms.Const.isUnit_coe.1 u, QuaternionForms.Const.lies_coe.1 l, e⟩
    obtain ⟨θ, u, l, e⟩ := h.comp k g T x c f
    exact ⟨_, ⟨θ, θ.mem, rfl⟩, u.map (φ.comp (QuaternionForms.Const.incl F)), (φ.comp (QuaternionForms.Const.incl F)).lies_iff.2 l, e⟩

namespace GaussianFoundations.Laurent
variable [OpField F] [OpField L] {Δ : Type} [Group Δ] [TopologicalSpace Δ]

def OpAction.IsNormal [MeasurableSpace Δ] [CGroup Δ] (ρ : OpAction Δ L) (u : Label L Δ) : Prop := ∀ g, u.image (ρ g) = u.map (· * g)

namespace Label
variable {T : Type*} [MeasurableSpace T]

def HasDirectIntegral (u : Label L T) (b : T → L) (x : L) : Prop := ∀ s V, MeasurableSet V → ‖u V * (x - b s)‖ ≤ ∫ t in V, ‖b t - b s‖ ∂u.law

def directIntegral₂ (u : Label L T) (b : T → L) : L := Classical.epsilon (u.HasDirectIntegral b)

structure Integrand (u : Label L T) (b : T → L) : Prop where
  measurable : StronglyMeasurable b
  apart : b ⫫ u

end Label

namespace OpAction.Over
variable {ρ : OpAction Δ L} {φ : F →ₒ L} (o : ρ.Over φ) (H : Subgroup Δ)

def Fixed : Type := (o.exists_fixedField H).choose

instance : OpField (o.Fixed H) := (o.exists_fixedField H).choose_spec.choose

def toFixed : F →ₒ o.Fixed H := (o.exists_fixedField H).choose_spec.choose_spec.choose
def ofFixed : o.Fixed H →ₒ L := (o.exists_fixedField H).choose_spec.choose_spec.choose_spec.choose

@[simp] theorem ofFixed_comp : (o.ofFixed H).comp (o.toFixed H) = φ := (o.exists_fixedField H).choose_spec.choose_spec.choose_spec.choose_spec.1
@[simp] theorem ofFixed_toFixed (x) : o.ofFixed H (o.toFixed H x) = φ x := DFunLike.congr_fun (o.ofFixed_comp H) x

theorem over_ofFixed : (ρ.comp (subHom H)).Over (o.ofFixed H) := (o.exists_fixedField H).choose_spec.choose_spec.choose_spec.choose_spec.2

theorem mem_range_ofFixed {x} : x ∈ range (o.ofFixed H) ↔ ∀ d ∈ H, ρ d x = x := by simpa using (o.over_ofFixed H).mem_range

theorem exists_quotAction [H.Normal] : ∃ ρ' : OpAction (Δ ⧸ H) (o.Fixed H), ∀ (d : Δ) x, o.ofFixed H (ρ' d x) = ρ d (o.ofFixed H x) := by
  have f x := (o.mem_range_ofFixed H).1 (mem_range_self x)
  obtain ⟨σ, e⟩ := ρ.exists_restrict (o.ofFixed H) fun d x => (o.mem_range_ofFixed H).2 fun h m => by
    simpa [ρ.mul_apply] using congrArg (ρ d) (f x _ (‹H.Normal›.conj_mem' h m d))
  let τ : Δ ⧸ H → o.Fixed H →ₒ o.Fixed H := Quotient.lift σ fun a b r => OpHom.ext fun x => (o.ofFixed H).injective <| by
    simpa [e, ρ.mul_apply] using (congrArg (ρ a) (f x _ (QuotientGroup.leftRel_apply.1 r))).symm
  exact ⟨⟨τ, σ.one_apply, by rintro ⟨a⟩ ⟨b⟩; exact σ.mul_apply a b,
    fun x => (QuotientGroup.isQuotientMap_mk H).continuous_iff.2 (σ.continuous x)⟩, e⟩

variable [H.Normal]

def quotAction : OpAction (Δ ⧸ H) (o.Fixed H) := (o.exists_quotAction H).choose

@[simp] theorem ofFixed_quotAction : ∀ (d : Δ) x, o.ofFixed H (o.quotAction H d x) = ρ d (o.ofFixed H x) := (o.exists_quotAction H).choose_spec

theorem over_toFixed : (o.quotAction H).Over (o.toFixed H) where
  mem_range {x} := by
    simp only [Set.mem_range, QuotientGroup.forall_mk, ← (o.ofFixed H).injective.eq_iff, ofFixed_quotAction, ofFixed_toFixed]
    exact o.mem_range
  constants := OpHom.SameConstants.right (ψ := o.ofFixed H) (by simpa using o.constants)

theorem faithful_quotAction [IsTopologicalGroup Δ] [CompactSpace Δ] (f : ρ.Faithful) (c : IsClosed (H : Set Δ)) : (o.quotAction H).Faithful :=
  QuotientGroup.forall_mk.2 fun d e => (QuotientGroup.eq_one_iff d).2 <| o.mem_of_fixes f c fun x m => by
    obtain ⟨x, rfl⟩ := (o.mem_range_ofFixed H).2 m
    rw [← ofFixed_quotAction, e]

end GaussianFoundations.Laurent.OpAction.Over
