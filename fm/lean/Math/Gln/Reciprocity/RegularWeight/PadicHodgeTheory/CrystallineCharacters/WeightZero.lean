import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.UnramifiedCharacter
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.UnramifiedPowers
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.Restriction
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.CrystallineCharacterSlope
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.SuccessiveApproximation
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.JordanTypes
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.DeepSubgroups
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.ResidueDegrees
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT PadicHodge Filter Topology
set_option linter.unusedSectionVars false

noncomputable section
namespace PeriodModule
namespace InertiaTrivialCharacterProduct
variable {p : ℕ} [Fact p.Prime] {x : Pt} {j : Qb →+* Ql p} {e : x.K →+* Ql p}

theorem character_prod_eq_one_on_inertia (hCr : CrystallineFormsOverFiniteExtension p) (h : T.Emb x j e) {ψ : Γ p → x.K}
    (c : ClassFieldsTheory.LA.Ch (localGaloisComap j x.k x.P) fun γ => e (ψ γ)) (w : (LocalCoefficients.Gal.TT p)ˣ)
    (w2 : ∀ g ∈ localGaloisComap j x.k x.P, LocalCoefficients.Gal.sg g w.val = e (ψ g) • w.val)
    (rc : ∀ γ (w : x.W), (w : G) = res j γ → (w : G) ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → ψ γ = weilReciprocityMap x w)
    {θ : Γ p → (Qp p)ˣ} {bθ : Qp p} {d : Γ p → ℤ} (hθ : SemistableCompatibility.IsIntegralCrystallineCharacter (localGaloisComap j x.k x.P) θ bθ d) {T : Finset (Γ p)}
    (hT : ∀ δ, ∃! δ', δ' ∈ T ∧ Classicality.SameFixedFieldEmbedding (localGaloisComap j x.k x.P) δ δ') :
    ∀ γ ∈ localGaloisComap j x.k x.P, Deg γ 0 0 → ((θ γ : (Qp p)ˣ) : Qp p) * ∏ δ ∈ T, δ (e (ψ γ)) ^ d δ = 1 := by
  intro γ hγ hdeg
  have o := ClassFieldsTheory.LA.opH h
  obtain ⟨f, hf⟩ := SemistableCompatibility.ResidueDegreeFrobenius.exists_residueDegree o
  obtain ⟨E, fd, ψE, -, hB, hE⟩ := hCr 1 _ f ⊥ (fun _ => θ) (fun _ => bθ) (fun _ => d) o hf (fun _ => hθ)
  obtain ⟨h0, hv⟩ := hE 0
  choose A hA using WeightZeroCharacterProduct.crystalline_conjugate_weight_neg_one h c hB w w2 rc hf
  have hd : ∀ δ δ', Classicality.SameFixedFieldEmbedding (localGaloisComap j x.k x.P) δ δ' → d δ = d δ' := fun δ δ' hs =>
    SameEmbeddingWeights.weight_eq_of_sameEmbedding (PhiModuleTheory.T.deRhamBasis_laws p) (PhiModuleTheory.T.lawSMain p) o h0.2.1.1 h0.2.2.2 hs
  have P := WeightZeroCharacterProduct.crystalline_mul_prod_zpow d h0 hA T
  rw [WeightZeroCharacterProduct.wt_zero hT hd] at P
  have U := (crysUnr p hB o hf P).2 γ hγ hdeg
  let φ : (OE E)ˣ →* (Qp p)ˣ := Units.map (OE E).val.toMonoidHom
  have e1 := congrArg (fun u => ((φ u : (Qp p)ˣ) : Qp p)) U
  simp only [Pi.mul_apply, Finset.prod_apply, Pi.pow_apply, map_mul, map_prod, map_zpow, Units.val_mul,
    Units.coe_prod, Units.val_zpow_eq_zpow_val, map_one, Units.val_one] at e1
  have k1 : ((φ (ψE 0 γ) : (Qp p)ˣ) : Qp p) = θ γ := hv γ hγ
  have k2 : ∀ δ, ((φ (CrystallineCharacterPower.chi h c hB δ γ) : (Qp p)ˣ) : Qp p) = δ (e (ψ γ)) := fun δ =>
    CrystallineCharacterPower.chi_val h c hB δ hγ
  rw [k1, Finset.prod_congr rfl (fun δ _ => by rw [k2])] at e1
  exact e1

end InertiaTrivialCharacterProduct
end PeriodModule

end
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT PadicHodge Filter Topology
set_option linter.unusedSectionVars false

noncomputable section
namespace PeriodModule

theorem crystallineCharacterUnitCongruence_of (p : ℕ) [Fact p.Prime] (hCr : CrystallineFormsOverFiniteExtension p) : CrystallineCharacterUnitCongruence p := by
  intro c H θ bθ d hH hθ hc H'' T hle hH'' hT a ha1 hfix
  obtain ⟨x, j, e, h, rfl⟩ := OpenSubgroupDecompositionGroup.setup H'' hH''
  obtain ⟨π, ψ, f, w, cc, rc, -, -, w2⟩ := LocalCoefficients.Gal.lt_char h
  have rc' := OpenSubgroupDecompositionGroup.lubinTate_eq_reciprocity_on_inertia rc
  have hθ'' : SemistableCompatibility.IsIntegralCrystallineCharacter (localGaloisComap j x.k x.P) θ bθ d :=
    ⟨CrystallineDataRestriction.crys_res hθ.1 hle hH'', DeRhamReciprocity.F.BlockSumRelation.BlockSumAdditivity.integralLocalRep_mono hle hθ.2.1, hθ.2.2.1, hθ.2.2.2.1,
      fun H' hH' o f hf => hθ.2.2.2.2 H' (hH'.trans hle) o f hf⟩
  have a0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha1]; exact one_ne_zero)
  obtain ⟨γ, hγ, hdeg, hψ⟩ := UnitValueSurjectivity.exists_inertia_map_eq_unit h rc' (a := a⁻¹) (fun g hg => by rw [map_inv₀, hfix g hg])
    (by rw [norm_inv, ha1, inv_one])
  have K := InertiaTrivialCharacterProduct.character_prod_eq_one_on_inertia hCr h cc w w2 rc' hθ'' hT γ hγ hdeg
  simp only [hψ, map_inv₀, inv_zpow', zpow_neg] at K
  rw [Finset.prod_inv_distrib, mul_inv_eq_one₀ (Finset.prod_ne_zero_iff.2 fun δ _ =>
    zpow_ne_zero _ ((map_ne_zero δ).2 a0))] at K
  rw [← K]
  exact hc γ (hle hγ)

theorem crystallineCharacterUnitCongruence_holds (p : ℕ) [Fact p.Prime] : CrystallineCharacterUnitCongruence p := crystallineCharacterUnitCongruence_of p (crystallineFormsOverFiniteExtension_holds p)

end PeriodModule

end
end
