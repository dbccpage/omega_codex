import Gln.Reciprocity.FontaineMazur.Local.Tower
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.InvariantMeasure
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Degree
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Frequencies
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.WeilGroup
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.Discriminant

open MeasureTheory Set Real NumberField Module

namespace FontaineMazurTheory.Local.Tower

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} (T : Tower K Ω G) {q : ℕ}

variable [IsAlgClosed Ω]

theorem ae_exists_prime (hq : q.Prime) : ∀ᵐ v, T.prime v = q → ∃ 𝔔 : Ideal (𝓞 Ω), 𝔔.IsMaximal ∧ (q : 𝓞 Ω) ∈ 𝔔 ∧
    ∀ φ ∈ localSet (T.kernel v), ∀ j : ℕ, φ.u = j * log q → IsFrobeniusPow 𝔔 q j (T.gal φ.sheet) := by
  filter_upwards [T.ae_isPrimeKernel hq, T.ae_exists_prime_of_terms hq (fun N _ => T.ae_exists_actsAsPow N hq)
    fun N good _ => T.ae_frobeniusVonMangoldt_ne_zero N hq good] with v first second above using second (first above)

theorem setLIntegral_ramification_le (hq : q.Prime) (N : Level Ω) :
    ∫⁻ v in {v | T.prime v = q}, T.kernel v {φ | φ.u = 0 ∧ T.gal φ.sheet ∉ N} ≤
      .ofReal ((discr N.Fixed).natAbs.factorization q / finrank ℚ N.Fixed * log q) :=
  T.setLIntegral_le_rootExponent hq N (T.ae_exists_prime hq)

end FontaineMazurTheory.Local.Tower
