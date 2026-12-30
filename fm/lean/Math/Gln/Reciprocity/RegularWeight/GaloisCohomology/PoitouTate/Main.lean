import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.DualModulePairing
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.ChainOfCongruences
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Reciprocity.RegularWeight.GaloisCohomology.GreenbergWiles.SahLemma
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.ArithmeticSide
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CoefficientFunctionals
import Gln.Reciprocity.RegularWeight.GaloisCohomology.GreenbergWiles.ComplexCriterion
import Gln.Reciprocity.RegularWeight.GaloisCohomology.GreenbergWiles.LocalExistence
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField

noncomputable section
namespace FramedDeformation.GreenbergWiles₄.TaylorWilesSubstatementProofs

theorem epsChar : TaylorWilesStatements.EpsChar := by
  intro p N F Λ _ ε hp hN hcyc g hg
  have h0 : 0 < p ^ N := pow_pos hp.pos N
  have : NeZero (p ^ N) := ⟨h0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ N)
  have k : ∀ g : G, ∃ i, ∀ z : Qb, z ^ p ^ N = 1 → g z = z ^ i := fun g => by
    obtain ⟨i, -, e⟩ := hζ.eq_pow_of_pow_eq_one (ξ := g ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
    refine ⟨i, fun z hz => ?_⟩
    obtain ⟨m, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [map_pow, ← e, ← pow_mul, ← pow_mul, mul_comm]
  have hε : ∀ g ∈ Gal F, ∃ i : ℕ, ε g = i ∧ ∀ z : Qb, z ^ p ^ N = 1 → g z = z ^ i := fun g hg => by
    obtain ⟨i, hi⟩ := k g; exact ⟨i, hcyc g hg i hi, hi⟩
  refine ⟨?_, fun h' hh' => ?_⟩
  · obtain ⟨i, hi1, hi2⟩ := hε g hg
    obtain ⟨i', hi1', hi2'⟩ := hε g⁻¹ (inv_mem hg)
    have e : ζ ^ (i * i') = ζ ^ 1 := by
      have h2 := hi2' ζ hζ.pow_eq_one
      calc ζ ^ (i * i') = (ζ ^ i') ^ i := by rw [← pow_mul, mul_comm]
        _ = g (ζ ^ i') := (hi2 _ (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])).symm
        _ = g (g⁻¹ ζ) := by rw [h2]
        _ = ζ ^ 1 := by rw [pow_one, ← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
    have hmod : i * i' % p ^ N = 1 % p ^ N := by
      have hm1 : ζ ^ (i * i' % p ^ N) = ζ ^ (1 % p ^ N) := by
        rw [hζ.eq_orderOf, pow_mod_orderOf, pow_mod_orderOf, e]
      exact hζ.pow_inj (Nat.mod_lt _ h0) (Nat.mod_lt _ h0) hm1
    have hc : ∀ m : ℕ, ((m : ℕ) : Λ) = ((m % p ^ N : ℕ) : Λ) := fun m => by
      conv_lhs => rw [← Nat.mod_add_div m (p ^ N)]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hN, zero_mul, add_zero]
    have hcast : ((i * i' : ℕ) : Λ) = 1 := by
      rw [hc, hmod, ← hc, Nat.cast_one]
    exact isUnit_iff_exists_inv.2 ⟨ε g⁻¹, by rw [hi1, hi1', ← Nat.cast_mul, hcast]⟩
  · obtain ⟨i, hi1, hi2⟩ := hε g hg
    obtain ⟨j, hj1, hj2⟩ := hε h' hh'
    have := hcyc (g * h') (mul_mem hg hh') (j * i) (fun z hz => by
      rw [AlgEquiv.mul_apply, hj2 z hz, map_pow, hi2 z hz, ← pow_mul, mul_comm i j])
    rw [this, hi1, hj1, Nat.cast_mul, mul_comm]

theorem sel : TaylorWilesStatements.SelmerChebotarevTamePrimes := by
  intro p F N1 Nf B g hp hF fN1 fNf gNf hFN1 hyp220 hg hB hpB hT
  have := hF.1
  have : NumberField F := CharactersWithLocalConditions.nf F
  have hbot : ∀ x : G, x ∈ Gal (⊥ : Fld) := fun x => mem_Gal.2 fun y hy => by
    obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hy; exact x.commutes r
  have : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have hg0 : g ∈ Gal (⊥ : Fld) := hbot g
  obtain ⟨P, hP, hoff, hine, φ, hφ, hφg⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ ⊥ Nf fNf gNf g hg0 B hB
  have : P.IsMaximal := hP
  have hφN1 : φ ∈ Gal N1 := by
    have : φ = g * (φ⁻¹ * g)⁻¹ := by group
    rw [this]; exact mul_mem hg (inv_mem (Gal_anti hyp220 hφg))
  have hdec : Dec P ≤ Gal N1 := fun x hx =>
    ClassFieldsTheory.R.loc_le_Gal (k := ⊥) (M := N1) bot_le hφ hφN1 (fun y hy => Gal_anti hyp220 (hine hy))
      ⟨hx, hbot x⟩
  have hFr : IsFrob F P φ := PolarisedDeformation.mk2.frob_up hP hφ (hdec.trans (Gal_anti hFN1))
  obtain ⟨τ, hτ⟩ := hT p F P hp hF.1 hP (hoff p hpB)
  exact ⟨P, φ, τ, hP, fun r hr _ => hoff r hr, hdec, hFr, hφg, hτ⟩

end FramedDeformation.GreenbergWiles₄.TaylorWilesSubstatementProofs
end
end
section

namespace FramedDeformation

theorem existsTaylorWilesPrimes_holds : FramedDeformation.T.ExistsTaylorWilesPrimes :=
  GreenbergWiles₄.TaylorWilesExistence.twEx GreenbergWiles₄.TaylorWilesSubstatementProofs.epsChar GreenbergWiles₄.ltEx_holds GreenbergWiles₄.kill_holds GreenbergWiles₄.TaylorWilesSubstatementProofs.sel FramedDeformation.tameEx_holds

end FramedDeformation

end
section

namespace FramedDeformation
open GreenbergWiles₄

theorem GreenbergWiles₄.algebraicTateTheorem_holds : AlgebraicTateTheorem :=
  SelmerAlgebraOfParts.algebraicTateTheorem_of_parts complexCriterion_holds homologyDegreesTwoThree_holds projectiveModPrimePow_holds pair_holds split_holds
    (selmerEqKerDifferential_holds HomCoordinateMatrices.coordinatesOfComposite_holds HomCoordinateMatrices.crdBij) ex3_holds ex2_holds (cardEq_holds HomCoordinateMatrices.coordinatesOfComposite_holds HomCoordinateMatrices.crdBij)

theorem poitouTateModPrimePow_holds : T.PoitouTateModPrimePow :=
  PoitouTateAssembly.gWN GreenbergWiles₄.algebraicTateTheorem_holds qTr_holds datEx_holds kumEx_holds
    (chiEx_holds tameCharacterModPrimePow_holds stab_holds (inv_holds hens_holds) (tau_holds hens_holds)) chiVal_holds
    selmerToMaps_holds selmerFromMaps_holds valuesLinearInGenerators_holds dualTr_holds

end FramedDeformation

end
