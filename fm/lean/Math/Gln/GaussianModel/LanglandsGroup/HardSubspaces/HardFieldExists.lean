import Gln.GaussianModel.LanglandsGroup.HardSubspaces.Separating
import Gln.GaussianModel.MaassForms.HardSubspace.Main

namespace LanglandsGroupTheory.Hard
open GaussianFoundations GaussianFoundations.Integers Maass Filter
open Maass.HardSubspace₂ (Separating)

variable {L L' : Lin} [World L] [World L']

theorem of_fields {τ} (W : AllFields τ L) (sep : Separating (Neutral : Class L)) : Hard (constants L) :=
  of_separating sep (hasPackings le_rfl) (Maass.HardSubspace₂.halves W.rat)

theorem extend (h : Hard (constants L)) (φ : Ext L L') : Hard (constants L') := h.map (φ.toFieldEmbedding.toPartialFieldEmb _) le_rfl fun _ _ _ => φ.neutral_iff.2

theorem exists_large_hard_constants : ∃ (L : Lin) (_ : World L), Integers.Large L ∧ Nonempty (Integers.Theta L) ∧ Hard (constants L) := by
  obtain ⟨L, _, W, swaps, _, sep, B, C, kurt⟩ := Maass.HardSubspace₂.separatingWorlds.out
  obtain ⟨b, h⟩ := W.exists_theta swaps ⟨C, Motives.Fields.NumberFieldEmbedding.hasCharges B kurt⟩
  obtain ⟨L₀, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun n => b n) Nat.hyperfilter_le_atTop (by simp)
  obtain ⟨Θ, -⟩ := h Λ fun _ => dvd_rfl
  obtain ⟨L₁, _, φ, -, large⟩ := largeExtensions.exists_large L₀ Θ.primes (Λ.hasSwaps_neutral fun _ => swaps)
  exact ⟨L₁, _, large, ⟨Θ.map φ.weak⟩, (of_fields (.stretch Λ fun _ => W) (sep.stretch Λ)).extend φ⟩

end LanglandsGroupTheory.Hard
