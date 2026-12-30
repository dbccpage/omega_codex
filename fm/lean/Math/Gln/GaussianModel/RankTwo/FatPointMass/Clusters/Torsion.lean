import Gln.GaussianModel.MaassForms.RichFields.Basic

namespace RankTwoForms.Mass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub
variable {K k : Lin} [Sited K] [Sited k]

theorem torsionFree_iff {K : Lin} : IsAddTorsionFree K.M ↔ ∀ n : ℕ, n ≠ 0 → (ker (.of (fun x i => n • x i) (by simp) : Mat Unit Unit) : K.Sub Unit) ≤ ⊥ := by
  refine ⟨fun _ n h x => by simp [funext_iff, h], fun h => ⟨fun n z x y e => sub_eq_zero.1 ?_⟩⟩
  exact congrFun (mem_bot.1 (h n z (x := fun _ => x - y) (by simpa [funext_iff, smul_sub, sub_eq_zero] using e))) ()

theorem torsionFree_emb (σ : SitedFieldEmbedding K k) : IsAddTorsionFree k.M ↔ IsAddTorsionFree K.M := by
  simp only [torsionFree_iff, le_bot_iff, ← rk_eq_zero]
  refine forall₂_congr fun n _ => ?_
  rw [← σ.rk_eq]; simp [-rk_eq_zero]

end RankTwoForms.Mass
