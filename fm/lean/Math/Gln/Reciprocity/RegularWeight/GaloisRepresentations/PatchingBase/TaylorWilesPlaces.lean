import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.HeckeData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.BlockConjugation
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.MatrixUltralimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.ChainOfCongruences
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.HeckePolynomials

open scoped Classical Pointwise
open NumberField Filter CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)

set_option linter.unusedSectionVars false
noncomputable section
namespace NearbyCycles
namespace TaylorWilesPlaces
theorem taylorWiles_family_lower_level {q p n k : ℕ} {F L : Fld} {T : Finset (Ideal Zb)} {Q : FramedDeformation.TaylorWilesPrimes q} (h : Q.Ok p (k + n) F L T) :
    Q.Ok p n F L T :=
  ⟨h.max, h.out, h.inj, fun i => (h.split i).trans (inf_le_inf_left _ (Gal_anti (PolarisedDeformation.mk2.cyc_mono
    (pow_dvd_pow p (by omega))))), h.frob, h.tame⟩
variable {L : Fld} [NumberField L] [IsCMField L]
theorem ne_of_split {E₀ : Fld} {w : Pl L} (h : UnitarySimilitudeShimura.SplitE E₀ w) : cP w ≠ w := by
  obtain ⟨x, hx, -, hx'⟩ := h
  intro e
  have e' : AutomorphyLiftingStatement.conjPlace L w = w := e
  rw [e'] at hx'
  exact hx' hx
theorem maximal_real_subfield_le (L : Fld) : PolarisedDeformation.kp L ≤ L := inf_le_left
variable {q p n : ℕ} {T : Finset (Ideal Zb)} {Q : FramedDeformation.TaylorWilesPrimes q} {w : Fin q → Pl L}
theorem w_inj (hQ : Q.Ok p n (PolarisedDeformation.kp L) L T) (hov : ∀ i, TameTaylorWilesSystems.Ov (w i) (Q.P i)) : Function.Injective w := by
  intro i j h
  apply hQ.inj i j
  obtain ⟨g, hg, e⟩ := FramedDeformation.CongruentOneLimit.same_of_ov' (hov i) (h ▸ hov j)
  exact ⟨g, Gal_anti (maximal_real_subfield_le L) hg, e⟩
theorem c_ne (hL : PolarisedDeformation.CM (PolarisedDeformation.kp L) L) (hQ : Q.Ok p n (PolarisedDeformation.kp L) L T) (hov : ∀ i, TameTaylorWilesSystems.Ov (w i) (Q.P i))
    (hsp : ∀ i, cP (w i) ≠ w i) (i j : Fin q) : cP (w i) ≠ w j := by
  intro h
  obtain ⟨c, hc, hc'⟩ := FramedDeformation.OfDataH.conj_ex L hL
  have o := LocalGlobalTorsion.T.HeckeDataPlaces.liesOver_conjugatePlace (hov i) ⟨hc, hc'⟩
  rw [h] at o
  obtain ⟨g, hg, e⟩ := FramedDeformation.CongruentOneLimit.same_of_ov' o (hov j)
  have hij : i = j := hQ.inj i j ⟨g * c, mul_mem (Gal_anti (maximal_real_subfield_le L) hg) hc, by rw [e, mul_smul]⟩
  subst hij
  exact hsp i h
theorem leave {l : ℕ} (hl : 1 < l) {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) (x : ℕ → Pl L)
    (hd : ∀ n, l ^ n ∣ Ideal.absNorm (x n).asIdeal - 1) (v : Pl L) : ∀ᶠ n in (U : Filter ℕ), x n ≠ v := by
  apply hU
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  refine eventually_atTop.2 ⟨Ideal.absNorm v.asIdeal, fun n hn e => ?_⟩
  have hdv := hd n
  rw [e] at hdv
  have hpos : 0 < Ideal.absNorm v.asIdeal - 1 := by omega
  have := Nat.le_of_dvd hpos hdv
  have := Nat.lt_pow_self (n := n) hl
  omega
end TaylorWilesPlaces
end NearbyCycles
