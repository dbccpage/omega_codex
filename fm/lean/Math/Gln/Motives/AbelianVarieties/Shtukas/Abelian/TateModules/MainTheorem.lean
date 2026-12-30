import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.RationalTraceSummand
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.WeightOneEmbedding
import Gln.Motives.Shtukas.AbelianVarieties.Statement.Main

set_option backward.isDefEq.respectTransparency false
namespace ShtukaTheory.Abelian.TateModuleRepresentations
open Weights.Statement hiding AbsoluteGaloisGroupOfRationals TheoremB

theorem theoremB [Chebotarev] {ℓ p₀ : ℕ} [Fact ℓ.Prime] (hA : MostPrimesBoundEveryPrimeNumberField ℓ p₀) (hC : PurityOfConstituentsNumberField ℓ p₀) (H : NumberFieldAbelianVarietyTheorems)
    (occ : ∀ W : WeightOne ℓ, W.Connected → W.Occurs) : TheoremB ℓ := by
  intro K V _ _ _ _ _ ρ gal ss small
  obtain ⟨V₀, V₁, c, h₀, h₁⟩ := exists_split hA hC gal ss small
  refine ⟨V₀, V₁, c, h₀.finite (galois_sub gal _).continuous (semisimple_sub ss _), ?_⟩
  suffices ∃ n, 0 < n ∧ IsTate (piRep fun _ : Fin n => V₁.toRepresentation) by
    obtain ⟨n, pos, h⟩ := this
    let e := directSumEquiv fun _ : Fin n => V₁.toRepresentation
    obtain ⟨A, h⟩ := h.congr e.toLinearEquiv e.isIntertwining
    exact ⟨n, A, pos, h⟩
  rcases subsingleton_or_nontrivial V₁.toSubmodule with _ | _
  · exact ⟨1, one_pos, _, ⟨.zero _⟩⟩
  obtain ⟨m, τ, f, tate, inj⟩ := exists_embedding (H K).1 occ (galois_sub gal _) (semisimple_sub ss _) h₁
  obtain ⟨X, ⟨e⟩⟩ := exists_model H tate
  obtain ⟨n, ne, mem⟩ := X.exists_multiple (f := e.toIntertwiningMap.comp f) (e.toLinearEquiv.injective.comp inj) <|
    eventually_frobs.2 <| h₁.mono fun v h σ hσ => (h σ hσ).trace.elim fun a h => ⟨a, h.1.trans (by simp)⟩
  obtain ⟨Y, hY⟩ := model_of_mem H mem
  obtain ⟨e⟩ := nonempty_equiv (semisimple_pi (fun _ : Fin n => V₁.toRepresentation) fun _ => semisimple_sub ss _)
    (Y.semisimple ℓ) (funext fun σ => by simp [character_pi, hY])
  exact ⟨n, Nat.pos_of_ne_zero ne, Y.A, ⟨(Y.S ℓ).congr e.toLinearEquiv e.isIntertwining⟩⟩

end ShtukaTheory.Abelian.TateModuleRepresentations
