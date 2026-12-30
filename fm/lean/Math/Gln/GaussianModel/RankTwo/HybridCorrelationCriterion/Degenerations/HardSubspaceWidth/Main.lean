import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.HardSubspaceWidth.SiteChoice
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.TwistedSheafDegeneration

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass

theorem exists_inv_le : ∃ C : ℝ, ∀ {A₀ A : Multi} {base : A₀.Hom A} {n} [NeZero n] {lam : ∀ j : Fin n, (A.S j).SystemClass₂} {η Λ θ} (𝓗 : HardSubspace₂.HardSubspace A₀.k 2)
    (T : Tower base lam (Fin 𝓗.b × Fin 𝓗.b) η Λ), T.curve base lam ∈ (A.upow T.𝒰).curves T.u n → 0 < η → 1 ≤ θ → T.Narrows θ → (Λ / η) ^ 2 ≤ 𝓗.m →
      1 / 𝓗.L ≤ C * 𝓗.b ^ 2 * (θ * η) := by
  obtain ⟨C, h⟩ := Narrow.exists_inv_le
  refine ⟨max C 8, fun {A₀ A base n _ lam η Λ θ} 𝓗 T c pos one narrows long => ?_⟩
  have b : (1 : ℝ) ≤ 𝓗.b := mod_cast one_le_two.trans 𝓗.two_le_b
  obtain l | l := le_total (1 / 𝓗.L : ℝ) (C * η)
  · calc
      _ ≤ max C 8 * 1 ^ 2 * (1 * η) := by grw [l, ← le_max_left]; simp
      _ ≤ _ := by gcongr
  obtain ⟨ℓ, mono, e⟩ := exists_monotone c (Multi.id _)
  refine (h (b := base.upow T.𝒰) (H := T.height) (𝓗.map (udiag T.𝒰 _)) T.labels T.sections mono pos (one_pos.trans_le one) l long T.apart (fun y => ?_)
    (fun y y' => (e _).trans_le (T.towerSourceBound y y')) T.smooth fun R r i => ?_).trans ?_
  · exact (e _).trans ((congrArg (T.curve base lam ⟨_, Multi.id _, ·⟩) (funext fun i => (SitedFieldEmbedding.sysMap_sys ..).symm)).trans (T.level y))
  · obtain ⟨δ, h⟩ := narrows R r i
    exact ⟨δ, fun g W p X x => (h (L := Narrow.move T.labels g 𝓗.y) (y := 𝓗.y) (fun j => funext fun i => sys_perm ..) x p).trans_eq
      (congrArg (fun x => θ * (X.corank * (x - T.height))) (e _).symm)⟩
  · grw [← le_max_right C 8]
    exact le_of_eq (by simp only [HardSubspace₂.HardSubspace.map]; ring)

end RankTwoForms.Hybrid
