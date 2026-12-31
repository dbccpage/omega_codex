import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FrobeniusCongruences.CyclotomicCongruence
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.TraceDual
import Gln.Functoriality.SmallRank.NumberFields.Towers.SplitPrimes
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.TrivialCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.PairingOfInductions
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace CompleteSplittingFrobenius
theorem dec_of_split (L : Fld) [NumberField L] {p : ℕ} (hp : p.Prime) (hs : MiddleDegreeVanishing.SplitsCompletelyIn L p) (Q : Ideal Zb)
    (hQ : Q.IsMaximal) (hpQ : (p : Zb) ∈ Q) : CharactersWithLocalConditions.Dec Q ≤ Gal L := by
  let _ : IwahoriModel.Rank := ⟨1, Nat.one_pos⟩
  have : Fact p.Prime := ⟨hp⟩
  have hM : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hc := IwahoriModel.PlacesOverCount.card_over hp hs
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by simp [hp.ne_zero]
  have hc' : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 L)).ncard = Module.finrank ℚ L := by
    rw [← IsDedekindDomain.coe_primesOverFinset hne, Set.ncard_coe_finset, hc]
  exact fun g hg => AutomorphyLifting.SplitPrimesAndLiftingRestatement.dec_le L hp hc' hQ hpQ hg
theorem split_t : SplittingCongruence.SplitT := by
  unfold SplittingCongruence.SplitT
  intro L N _ _ fN gN hLN P₀ P ℓ₀ ℓ φ₀ φ F₀ F hIne hrel hs₀
  have hnm : ∀ g : G, ∀ h ∈ Gal N, g * h * g⁻¹ ∈ Gal N := fun g h hh => gN.2 g (AutomorphyLiftingStatement.Gal_bot g) h hh
  have hNL : Gal N ≤ Gal L := IntermediateField.fixingSubgroup_antitone hLN
  have := F₀.1
  have := F.1
  have hbot : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have hφ₀D : φ₀ ∈ CharactersWithLocalConditions.Dec P₀ := CharactersWithLocalConditions.frob_Dec F₀.2.2.2
  refine MiddleDegreeVanishing.PlacesUpToConjugation.splitC F.2.1 fun Q hQ hℓQ => ?_
  obtain ⟨σ, rfl⟩ := AutomorphyLiftingStatement.same_bot F.2.1 F.1 hQ F.2.2.1 hℓQ
  intro g hg
  have hD : σ⁻¹ * g * σ ∈ CharactersWithLocalConditions.Dec P := AutomorphyLiftingStatement.mem_Dec_smul.1 hg
  obtain ⟨j, i, hi, n, hn, e⟩ := CharactersWithLocalConditions.cyc N bot_le F.2.2.2 (AutomorphyLiftingStatement.Gal_bot _) hD
  have hg' : g = (σ * φ * σ⁻¹) ^ j * (σ * i * σ⁻¹) * (σ * n * σ⁻¹) := by
    have : g = σ * (σ⁻¹ * g * σ) * σ⁻¹ := by group
    rw [this, e]; simp only [conj_pow]; group
  have h0 : σ * φ₀ * σ⁻¹ ∈ Gal L := by
    have hmax : (σ • P₀).IsMaximal := TotallyRealModularity.PairingOfInductions.max_smul σ F₀.1
    have hmem : (ℓ₀ : Zb) ∈ σ • P₀ := by
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      have e : σ⁻¹ • (ℓ₀ : Zb) = ℓ₀ := map_natCast (MulSemiringAction.toRingHom G Zb σ⁻¹) ℓ₀
      rw [e]; exact F₀.2.2.1
    refine dec_of_split L F₀.2.1 hs₀ _ hmax hmem (AutomorphyLiftingStatement.mem_Dec_smul.2 ?_)
    simpa [mul_assoc] using hφ₀D
  have h1 : σ * φ * σ⁻¹ ∈ Gal L := by
    have : σ * φ * σ⁻¹ = (σ * φ₀ * σ⁻¹) * (σ * (φ⁻¹ * φ₀)⁻¹ * σ⁻¹) := by group
    rw [this]
    exact mul_mem h0 (hNL (hnm σ _ (inv_mem hrel)))
  rw [hg']
  exact mul_mem (mul_mem (pow_mem h1 j) (hNL (hnm σ i (hIne hi.1)))) (hNL (hnm σ n hn))
end CompleteSplittingFrobenius
end AutomorphicCohomology
