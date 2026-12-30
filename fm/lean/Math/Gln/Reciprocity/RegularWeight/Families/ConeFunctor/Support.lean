import Gln.Reciprocity.RegularWeight.Families.ConeFunctor.ExactSequence
import Gln.Reciprocity.RegularWeight.Families.Patching.AdicCompletenessLocalBase
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor

namespace ChangeOfWeight

theorem coneSupHolds : T.ConeSup := by
  intro A _ Δ _ Tp _ U 𝔇 p _ t u 𝒦 𝒦₀ hA hA0 M f hf j v
  obtain ⟨α, β, hinj, hex⟩ := ConeExactSequence.coneEx 𝔇 t u M
  have h0 : ∀ k (z : LocalizedModule (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (Pk.PlainCohomologyLimit 𝔇 M k)),
      f • z = 0 := by
    intro k z
    obtain ⟨e0⟩ := hA0 M k
    rw [← e0.apply_symm_apply z, ← LinearEquiv.map_smul, hf, LinearEquiv.map_zero]
  obtain ⟨e⟩ := hA M j
  rw [← e.symm_apply_apply v, ← LinearEquiv.map_smul]
  suffices hs : f ^ 2 • e v = 0 by rw [hs]; exact e.symm.map_zero
  cases j with
  | zero => exact ConeExactSequence.sq_smul_eq_zero_of_injective (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (α 0) hinj f (h0 0) (e v)
  | succ k => exact ConeExactSequence.sq_kill (Submonoid.powers ((p : ℕ) : ∀ n, 𝔇.H n)) (β k) (α (k + 1)) (hex k).2.2 f (h0 k) (h0 (k + 1)) (e v)

end ChangeOfWeight
