import Gln.GaussianModel.SteinbergForms.Frames.RationalTowers.BoundedWidth
import Gln.GaussianModel.SteinbergForms.Frames.RationalSystems
import Gln.GaussianModel.SteinbergForms.Frames.PolynomialRates.Defs

namespace SteinbergForms.Functions
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Real SteinbergRankThree.Pads

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  (𝓕 : Functions G Φ E Fn) {𝒯 : Set (Fn.Sub Unit)} {A : Fn.Sub Unit} {ε : ℝ}

def IsEntropy (e : FullSys Fn → ℝ) : Prop := ∀ (X M : FullSys Fn) {Λ ε : ℝ}, 1 ≤ Λ → X.1.hull 𝓕.const.range Λ ≤ ε * Λ →
  e (X * M) ≤ e M + (log Λ + 1 + ε * log X.1.rank⁻¹)

structure Tame (𝒯 : Set (Fn.Sub Unit)) (X : FullSys Fn) : Prop where
  mild : ∃ c, ∀ e, 𝓕.IsEntropy e → ∀ φ, Mild e c (𝓕.conj φ X)
  slim (ρ : 𝓕.Realisation) : ρ.HasRates 𝒯 → ρ.v.HasPolynomialWidth fun s => push ρ.emb (𝓕.level X s)

def tame (𝒯 : Set (Fn.Sub Unit)) : Submonoid (FullSys Fn) where
  carrier := {X | 𝓕.Tame 𝒯 X}
  one_mem' := ⟨⟨0, by simp [Mild]⟩, fun ρ _ => by simpa using Variety.Var.HasPolynomialWidth.one (v := ρ.v)⟩
  mul_mem' := fun ⟨⟨_, a⟩, x⟩ ⟨⟨_, b⟩, y⟩ => ⟨⟨_, fun e h φ => map_mul (𝓕.conj φ) .. ▸ (a e h φ).mul (b e h φ)⟩,
    fun ρ r => by simpa using (x ρ r).mul (y ρ r)⟩

end SteinbergForms.Functions
