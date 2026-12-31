import Gln.Reciprocity.FontaineMazur.DeRham.Purity.Defs
import Gln.Reciprocity.FontaineMazur.Traces.UPlusStatement
import Gln.Reciprocity.FontaineMazur.Character.Defs
import Gln.Reciprocity.FontaineMazur.Traces.Purity.Weights

namespace FontaineMazurTheory.DeRham

open Character

variable {Ω n : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] [Fintype n] [DecidableEq n]
  {ℓ : ℕ} [Fact ℓ.Prime] {M : Gal(Ω/ℚ) →* Matrix n n ℤ_[ℓ]}

theorem HasIntegralTraces.exists_sum (h : HasIntegralTraces M) (U : Traces.UPlus) :
    ∃ (bad weights : Finset ℕ) (τ : ℕ → Gal(Ω/ℚ) → PadicAlgCl ℓ), (∀ w, IsArithmetic bad ⊤ w (τ w)) ∧
      ∀ g, algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (M g).trace = ∑ w ∈ weights, τ w g := by
  obtain ⟨continuous, ⟨first, unramified⟩, E, _, _, ι, exceptions, few, small⟩ := h
  let j := (algebraMap _ (PadicAlgCl ℓ)).comp ι
  obtain ⟨bad, weights, τ, arithmetic, sum, -⟩ := (Traces.Purity.isLattice_of M continuous
    (inertiaOutside_le_of_isClosed (bad := .range first) (isClosed_singleton.preimage continuous)
      fun p good prime => unramified p prime (by simpa using good)) fun _ => rfl).exists_sum
    (E := j.toRatAlgHom.fieldRange) U ⟨exceptions, few, fun ε pos => (small ε pos).mono fun p small prime out => by
      obtain ⟨b, eq, le⟩ := small prime out
      have := (Traces.Purity.isSmallInteger_map j b).mono le
      rwa [RingHom.comp_apply, eq] at this⟩
  exact ⟨bad, weights, τ, arithmetic, fun g => (congrFun sum g).trans (Finset.sum_apply ..)⟩

end FontaineMazurTheory.DeRham
