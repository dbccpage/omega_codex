import Gln.GaussianModel.QuaternionForms.Galois.Defs
import Gln.GaussianModel.QuaternionForms.Disc.Scaling

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology

variable {F L D D' : Type} [VField F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']

def IsCover [OpField L] (S : Scaling F D) (φ : F →ₒ L) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : MetricSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (ρ : OpAction G L), ρ.Over φ ∧ ρ.Faithful ∧
    (∀ σ, ∃ τ : L →ₒ L, ∀ a, τ (φ a) = φ (S σ a)) ∧
    ∀ σ (τ : L →ₒ L), (∀ a, τ (φ a) = φ (S σ a)) → ∃ c : G → G, Isometry c ∧ ∀ g a, ρ g (τ a) = τ (ρ (c g) a)

def ScaledHom.gal (π : ScaledHom D' D) : Subgroup D' := (π : D' →* D).ker

namespace ScaledHom
variable (π : ScaledHom D' D)

@[simp] theorem mem_gal {σ} : σ ∈ π.gal ↔ π σ = 1 := .rfl
@[simp] theorem map_gal (g : π.gal) : π g = 1 := g.2
@[simp] theorem pos_gal (g : π.gal) : pos (g : D') = 0 := by rw [← π.pos_map]; simp
instance normal_gal : π.gal.Normal := MonoidHom.normal_ker _
instance isClosed_gal : IsClosed (π.gal : Set D') := isClosed_singleton.preimage π.continuous
theorem isCompact_gal : IsCompact (π.gal : Set D') := π.isCompact_preimage isCompact_singleton

instance cGroup_gal : CGroup π.gal :=
  { compact := isCompact_iff_compactSpace.1 π.isCompact_gal, second := inferInstanceAs (SecondCountableTopology (π.gal : Set D')) }

end ScaledHom

variable [VField L]

structure Scaling.Covers (S' : Scaling L D') (S : Scaling F D) (φ : F →ᵥ L) (π : ScaledHom D' D) : Prop where
  apply_map (σ a) : S' σ (φ a) = φ (S (π σ) a)
  surjective : Surjective π
  mem_consts {c} : c ∈ consts L ↔ ∃ a ∈ consts F, φ a = c
  continuous (a) : Continuous fun g : π.gal => S' g a
  fixed {a} : (∀ g, π g = 1 → S' g a = a) → a ∈ range φ
  small {V : Set D'} : V ∈ 𝓝 1 → ∀ᶠ g : π.gal in 𝓝 1, ∀ σ : D', σ * g * σ⁻¹ ∈ V

namespace Scaling.Covers
variable {S' : Scaling L D'} {S : Scaling F D} {φ : F →ᵥ L} {π : ScaledHom D' D} (c : S'.Covers S φ π)

def action : OpAction π.gal L := ⟨fun g => S' (g : D')⁻¹, by simp [S'.one_apply], by simp [S'.mul_apply], fun a => (c.continuous a).comp continuous_inv⟩

theorem action_apply (g : π.gal) : c.action g = S' (g : D')⁻¹ := rfl
theorem faithful : c.action.Faithful := fun _ h => Subtype.ext (inv_eq_one.1 (S'.faithful _ h))

include c in
theorem map_const {a : F} (h : a ∈ consts F) : φ a ∈ consts L := c.mem_consts.2 ⟨a, h, rfl⟩

theorem galois : c.action.Over φ.toOpHom where
  mem_range := ⟨by rintro ⟨a, rfl⟩ g; simp [action_apply, c.apply_map, S.one_apply],
    fun h => c.fixed fun g m => by simpa [action_apply] using h ⟨g, m⟩⁻¹⟩
  constants g T x k f := by
    obtain ⟨_, m, u, l, e⟩ := CField.swaps_const g T x k f
    obtain ⟨θ, -, rfl⟩ := c.mem_consts.1 m
    exact ⟨θ, by simpa [isUnit_iff_rank] using u, φ.toOpHom.lies_iff.1 l, e⟩

end QuaternionForms.Scaling.Covers
