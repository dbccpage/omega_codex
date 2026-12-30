import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Isotropy
import Gln.GaussianModel.SteinbergForms.Frames.PolynomialRates.Defs
import Gln.GaussianModel.SteinbergForms.Frames.Defs
import Gln.GaussianModel.SteinbergForms.Model.RationalFrames.TowerProperties.KernelProducts

namespace SteinbergForms.Functions

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} {𝒯 : Set (Fn.Sub Unit)} {ι : Type} [Finite ι] {s t : Width}

omit [Complete Fn] in
theorem act_flow (φ t) (X : Fn.Sub ι) : 𝓕.act φ (𝓕.act (𝓕.flow t) X) = 𝓕.act (𝓕.flow t) (𝓕.act φ X) := by
  rw [← Action.mul_apply, ← Action.mul_apply, flow, 𝓕.Fr_comm]

namespace Realisation

structure Obeys (ρ : 𝓕.Realisation) (𝒯 : Set (Fn.Sub Unit)) : Prop where
  balls : HasBalls G
  rates : ρ.HasRates 𝒯
  corrects : ρ.v.Corrects
  isotropic : ρ.v.Isotropic
  generating : ρ.S.Generating

variable (ρ : 𝓕.Realisation) (φ : Φ)

@[reducible] noncomputable def conj : 𝓕.Realisation :=
  have le {θ : ℝ} (p : 0 < θ) (χ) : (θ * (𝓕.scaling φ).scale.least) • (𝓕.scaling χ).scale ≤ θ • (𝓕.scaling (χ * φ)).scale := fun i => by
    have := (𝓕.scaling χ).scale_pos i
    dsimp; grw [𝓕.scale_mul, Width.least_le _ i, mul_right_comm, mul_assoc]; rfl
  { ρ.toVariable with
    emb := ρ.emb.comp (𝓕.act φ)
    aut := (𝓕.scaling φ).aut.trans ρ.aut
    preserving := ρ.preserving.comp (𝓕.scaling φ).preserving
    const_mem X := by simpa using ρ.const_mem _
    mem _ := ρ.mem _
    emb_translate g X := by simp [𝓕.act_translate, ρ.emb_translate]
    values h ε p := (ρ.values h ε p).mono fun _ ⟨C, d⟩ => ⟨𝓕.base φ⁻¹ C, by simpa⟩
    still X ε p := have ⟨θ, q, h⟩ := ρ.still X ε p
      ⟨_, mul_pos q (𝓕.scaling φ).scale_pos.least, fun χ => (h (χ * φ)).imp fun _ k => ⟨k.1, fun ψ s l => by
        simpa only [Action.mul_apply] using! k.2 ψ s (l.trans (le q χ))⟩⟩
    generates p s l ε e := have ⟨ι, i, B, h⟩ := ρ.generates p s l ε e; ⟨ι, i, 𝓕.act φ⁻¹ B, by simpa [act_flow φ] using h⟩ }

theorem conj_emb (X : Fn.Sub ι) : (ρ.conj φ).emb X = ρ.emb (𝓕.act φ X) := rfl

theorem conj_aut (g) : (ρ.conj φ).aut g = ρ.aut ((𝓕.scaling φ).aut g) := rfl

variable {ρ}

theorem Obeys.conj (h : ρ.Obeys 𝒯) (φ) : (ρ.conj φ).Obeys 𝒯 :=
  ⟨h.1, ⟨h.rates.1, fun m χ => by simpa [act_flow φ, Action.mul_apply] using h.rates.2 m (χ * φ)⟩, h.3, h.4, h.5⟩

end Realisation

end SteinbergForms.Functions
