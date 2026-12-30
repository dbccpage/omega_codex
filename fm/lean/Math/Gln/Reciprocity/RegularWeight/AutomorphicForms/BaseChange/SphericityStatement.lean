import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CuspFormDefs
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.HarrisTaylorStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AnisotropicGroup
import Gln.Functoriality.SmallRank.NumberFields.Towers.QuadraticSteps
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.SphericalAfterBaseChange

def SphUp : Prop := ∀ (k : Fld) [NumberField k] (N p : ℕ) [Fact p.Prime] (hN : 0 < N) (P : AutomorphicRepresentationsGL.Cusp k (Fin N)),
  P.Unitary → (∀ u ∈ UnitaryTraceFormula.ovP k p, AutomorphicRepresentationsGL.SC (P.loc u)) → ∃ N₀ : Fld, FiniteDimensional ℚ N₀ ∧
    ∀ (K : Fld) [NumberField K] (h : k ≤ K) (π : AutomorphicRepresentationsGL.Cusp K (Fin N)), π.Unitary →
      TotallyRealFunctoriality.IsWeilRestriction {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf π hN} → ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc K Q ≤ Gal N₀ →
        PolarisedDeformation.Sph π Q

end EichlerShimuraIwahori.SphericalAfterBaseChange
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false

namespace EichlerShimuraIwahori.FrobeniusElementExistence
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem frob_exists (k K : Fld) [NumberField k] [FiniteDimensional ℚ K] (M : ℕ) (B : Finset ℕ) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ (∀ q ∈ B, q.Prime → (q : Zb) ∉ P) ∧ (p : Zb) ∉ P ∧
      ∃ φ, IsFrob k P φ ∧ φ ∈ Gal K ∧ ((p ^ M : ℕ) : ℤ) ∣ (Nat.card (NumberField.RingOfIntegers k ⧸ P.under (NumberField.RingOfIntegers k)) : ℤ) - 1 := by
  have hp : p.Prime := Fact.out
  have fc : FiniteDimensional ℚ (cyc (p ^ M)) := fd_cyc (pow_pos hp.pos M)
  have f0 : FiniteDimensional ℚ ↥(k ⊔ K ⊔ cyc (p ^ M)) := inferInstance
  obtain ⟨N, fN, hle, hnml⟩ := exists_normal (k ⊔ K ⊔ cyc (p ^ M))
  have hGal : GalOver k N := ⟨le_sup_left.trans (le_sup_left.trans hle), fun g _ => hnml g⟩
  let B' : Finset ℕ := insert p (B.filter Nat.Prime)
  have hB' : ∀ q ∈ B', q.Prime := fun q hq => by
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hp
    · exact (Finset.mem_filter.1 hq).2
  obtain ⟨P, hP, hPB, -, φ, hφ, hφN⟩ := PolarisedDeformation.hu.cheb k N fN hGal 1 (one_mem _) B' hB'
  have hφN' : φ ∈ Gal N := by simpa using inv_mem hφN
  have hpP : (p : Zb) ∉ P := hPB p (Finset.mem_insert_self _ _)
  refine ⟨P, hP, fun q hq hq' => hPB q (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hq, hq'⟩)), hpP, φ, hφ,
    Gal_anti (le_sup_right.trans (le_sup_left.trans hle)) hφN', ?_⟩
  have hc : φ ∈ Gal (cyc (p ^ M)) := Gal_anti (le_sup_right.trans hle) hφN'
  have : P.IsMaximal := hP
  obtain ⟨l, hl, hlP⟩ := exists_prime_under P
  have hcop : (p ^ M).Coprime l := Nat.Coprime.pow_left _ ((Nat.coprime_primes hp hl).2 (by
    rintro rfl; exact hpP hlP))
  have : NeZero ((p ^ M : ℕ) : Qb) := ⟨by exact_mod_cast (pow_pos hp.pos M).ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ M)
  have e1 := LocalLiftingRing.B.pow_fix hP hl hlP hcop hζ.pow_eq_one hφ.2
  have e2 := mem_Gal_cyc.1 hc ζ hζ.pow_eq_one
  rw [e2] at e1
  have e3 : ζ ^ 1 = ζ ^ Nat.card (NumberField.RingOfIntegers k ⧸ P.under (NumberField.RingOfIntegers k)) := by
    rw [pow_one]; exact e1
  rw [(hζ.isOfFinOrder (pow_pos hp.pos M).ne').pow_eq_pow_iff_modEq, ← hζ.eq_orderOf] at e3
  exact (Nat.modEq_iff_dvd.1 e3)

end
end EichlerShimuraIwahori.FrobeniusElementExistence
end
