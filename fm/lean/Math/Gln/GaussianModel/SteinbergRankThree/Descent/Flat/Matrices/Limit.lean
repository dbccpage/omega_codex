import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.NaturalTests
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Limit

noncomputable section

namespace SteinbergRankThree.Descent

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Filter Topology

variable {I α κ : Type} [Finite α] [Finite κ] {P : Set Site}

namespace FlatAmalgam

variable {K F : Lin} [Tensor K] [Tensor F] {e : SitedFieldEmbedding K F} (𝒰 : Ultrafilter I) (c : I → FlatAmalgam e)

abbrev uprod : FlatAmalgam e where
  N := FieldUltraproduct 𝒰 fun i => (c i).N
  E := FieldUltraproduct 𝒰 fun i => (c i).E
  base := .ulim 𝒰 fun i => (c i).base
  left := .uprod 𝒰 fun i => (c i).left
  right := .ulim 𝒰 fun i => (c i).right
  flat := .ultra _ fun i => (c i).flat
  comm := by rw [SitedFieldEmbedding.uprod_comp_ultralimit]; simp only [comm]; ext1; simp

theorem tendsto_test (g : α → Perm Site) (X : α → ∀ i, (c i).N.Sub κ) [∀ a, HasLim (X a)] (Y : F.Sub (α × κ)) :
    Tendsto (fun i => rk ((pi fun a => perm (g a) ((c i).left (X a i))) ⊓ (c i).right Y)) 𝒰
      (𝓝 (rk ((pi fun a => perm (g a) ((uprod 𝒰 c).left (ulim 𝒰 (X a)))) ⊓ (uprod 𝒰 c).right Y))) := by
  simpa using tendsto_rk_ultralimit 𝒰 fun i => (pi fun a => perm (g a) ((c i).left (X a i))) ⊓ (c i).right Y

end FlatAmalgam

namespace Matrices

variable {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)] {𝒰 : Ultrafilter I} {X : ∀ i, (K i).Sub κ} [HasLim X]

protected theorem Stable.ulim {a δ : I → ℝ} {a' δ' : ℝ} (h : ∀ᶠ i in 𝒰, Stable P (a i) (δ i) (X i)) (s : Tendsto a 𝒰 (𝓝 a')) (t : Tendsto δ 𝒰 (𝓝 δ')) :
    Stable P a' δ' (ulim 𝒰 X) := fun B off => by
  obtain ⟨B, b, o, rfl⟩ := (FieldUltraproduct.ultra 𝒰 K).exists_lim_on_sites off
  have : HasLim B := ⟨b⟩
  simpa [FieldUltraproduct.ultra_lim] using le_of_tendsto_of_tendsto (tendsto_rk_ultralimit 𝒰 fun i => X i ⊓ (B i).pow κ) ((s.mul (tendsto_rk_ultralimit 𝒰 B)).add t)
    (h.mono fun i h => h (o i))

variable (𝒰 X) in
theorem tendsto_surplus (P : Set Site) (c : ℝ) : Tendsto (fun i => Hall.surplus P c (X i)) 𝒰 (𝓝 (Hall.surplus P c (ulim 𝒰 X))) := by
  have t (B : ∀ i, (K i).Sub κ) [HasLim B] := (tendsto_rk_ultralimit 𝒰 fun i => X i ⊓ B i).sub ((tendsto_rk_ultralimit 𝒰 B).const_mul c)
  have : HasLim fun i => Hall.crowd P c (X i) := .of_imp X fun i _ o => On.mono (Hall.crowd_on o) fun _ h => h.1
  obtain ⟨B, b, o, e⟩ := (FieldUltraproduct.ultra 𝒰 K).exists_lim_on_sites (Hall.crowd_off (S := P) (c := c) (K := ulim 𝒰 X))
  have : HasLim B := ⟨b⟩
  refine (t fun i => Hall.crowd P c (X i)).trans_eq (congrArg _ (le_antisymm ?_ ?_))
  · rw [ultralimit_inf]; exact Hall.le_surplus (on_ultralimit (.of_forall fun _ => Hall.crowd_off)) ..
  · rw [Hall.surplus, ← e, FieldUltraproduct.ultra_lim, ← ultralimit_inf]
    exact le_of_tendsto_of_tendsto' (t B) (t _) fun i => Hall.le_surplus (o i) ..

end Matrices
end SteinbergRankThree.Descent
