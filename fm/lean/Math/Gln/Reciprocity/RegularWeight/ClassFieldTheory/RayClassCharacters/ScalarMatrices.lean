import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.ModuleTwist
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.PrincipalValues
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.MonomialModuleExistence
import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.ChebotarevPrime
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.FullSymmetricFunctions
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.RayRelation
section

open ChangeOfWeight Filter CategoryTheory NumberField
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq prodGL rationalToAdelicGL₅ localToAdelicGL localComponentGL)
open NormFunctor (LvJ levelAwayFromPrime IsHyperspecialOutsideLevel IwahoriPowerSubgroupPi)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ScalarMatrixIwahori
variable {L : Fld} [NumberField L] [IsCMField L]

theorem sc_comm {K : Type} [Field K] (m : ℕ) (c : Kˣ) (g : GL (Fin m) K) :
    Commute (Matrix.GeneralLinearGroup.scalar (Fin m) c) g := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul]
  exact (Matrix.scalar_commute (c : K) (fun _ => Commute.all _ _) g.val).eq

theorem sc_fix (m : ℕ) (γ : Lˣ) (z : GLLines L m) : Matrix.GeneralLinearGroup.scalar (Fin m) γ • z = z := by
  refine Projectivization.ind (P := fun z : GLLines L m =>
    (Matrix.GeneralLinearGroup.scalar (Fin m) γ • z) = z) (fun v hv => ?_) z
  show Projectivization.map _ _ (Projectivization.mk L v hv) = Projectivization.mk L v hv
  rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff]
  refine ⟨γ, ?_⟩
  funext k
  simp [IntegralDuality.stdRep, Matrix.mulVec_diagonal, Matrix.scalar_apply]
  rfl

theorem scalar_mem_iwahori_of_units {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E] (Lc : LocalDataAtPrime l O E)
    (m : ℕ) (X : ∀ v : Lc.V, (Lc.K v)ˣ) (h1 : ∀ v, (X v : Lc.K v) ∈ Lc.Ov v)
    (h2 : ∀ v, (((X v)⁻¹ : (Lc.K v)ˣ) : Lc.K v) ∈ Lc.Ov v) :
    ((fun v => Matrix.GeneralLinearGroup.scalar (Fin m) (X v)) : Lc.G m) ∈ Lc.SemilocalIwahoriSubgroup m := by
  refine Subgroup.subset_closure (fun v i j => ⟨?_, ?_, fun hij => ?_⟩)
  · show (Matrix.GeneralLinearGroup.scalar (Fin m) (X v)).val i j ∈ _
    rw [ScalarLevelComponents.sc_val]; split_ifs
    exacts [h1 v, (Lc.Ov v).zero_mem]
  · show ((Matrix.GeneralLinearGroup.scalar (Fin m) (X v))⁻¹).val i j ∈ _
    rw [ScalarLevelComponents.sc_inv_val]; split_ifs
    exacts [h2 v, (Lc.Ov v).zero_mem]
  · show (Matrix.GeneralLinearGroup.scalar (Fin m) (X v)).val i j * _ ∈ _
    rw [ScalarLevelComponents.sc_val, if_neg (fun e => lt_irrefl _ (e ▸ hij)), zero_mul]
    exact (Lc.Ov v).zero_mem

end ScalarMatrixIwahori
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CentralOperatorExistence
open ProductCongruenceModIdeal
open T UnitTorsionStatements CentralUnitDefs CentralUnitOperatorDefs PrincipalValueDefs in
set_option maxHeartbeats 1000000 in
theorem opZ_holds : OpZOf := by
  intro hC hGE _ l _ E L _ _ q U _ _ F Z hF hZ hZb 𝒢 h𝒢 o Φ hΦ γ lst a b y hlst hm hK hy
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer F.ϖ).mp hF.coefficientConditions.irr
  have hl : ((l : ℕ) : OE E) ∈ F.I := by
    show _ ∈ Ideal.span {F.ϖ}
    rw [← hmax]; exact hF.coefficientConditions.pm
  have hcq := fun n => hC L Rank.r l (q + q) 1 U F.Λ₂ F.𝒬₂ F.J F.S F.ix₂ (OE E) (OE E) (F.Lc.dbl.G Rank.r)
    (IxG F.Lc.V Rank.r) F.I (fun _ => F.ϖ) Z.c₂ Z.Pk₂ F.PG F.Gl.jG (by have := hF.two; omega) hF.generalLinearData hF.lev.good hF.generalLinearAtP₂
    (fun _ => Ideal.mem_span_singleton_self _) hl n (γ n) (lst n) (a n) (b n) (hlst n) (hm n)
  choose c₀ hc₀ hop using hcq
  have hnil : ∀ n zz, IsNilpotent (F.𝒬₂.P F.I (fun _ : Fin 1 => F.ϖ) Z.c₂ n zz) := by
    intro n zz
    have h0 : IsNilpotent (F.𝒬₂.o F.I n F.ϖ) := ⟨F.Λ₂.κ n, by
      rw [← map_pow]; exact PackageSwapEquivalence.o_zero F.𝒬₂ F.I n _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _)⟩
    unfold GlobalLevelData.P
    rw [Fin.sum_univ_one]
    exact (Commute.all _ _).isNilpotent_mul_right h0
  let v : ∀ n, PlaceRankIndex (q + q) Rank.r → (F.𝒬₂.R F.I n)ˣ := fun n zz => (hnil n zz).isUnit_one_add.unit
  have hv : ∀ n zz, (v n zz : F.𝒬₂.R F.I n) = 1 + F.𝒬₂.P F.I (fun _ : Fin 1 => F.ϖ) Z.c₂ n zz := fun n zz =>
    IsUnit.unit_spec _
  have hvw : ∀ n (w : NormFunctor.WQ (q + q) Rank.r) zz, w • (v n zz : F.𝒬₂.R F.I n) = v n (w • zz) := by
    intro n w zz
    rw [hv, hv, smul_add, smul_one, PackageSwapEquivalence.fam_smul F.𝒬₂ F.I n _ _ hZ.eqv.2]
  let c' : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n := fun n =>
    (⟨((∏ zz, v n zz ^ b n zz.1 : (F.𝒬₂.R F.I n)ˣ) : F.𝒬₂.R F.I n), fun w => inv_prod (v n) (b n) (hvw n) w⟩ :
      FixedPoints.subring (F.𝒬₂.R F.I n) (NormFunctor.WQ (q + q) Rank.r))
  have hval : ∀ n, InvariantRing.val _ _ (((lst n).map fun i => F.𝒬₂.tW F.I n (MvPolynomial.X i)).prod * y n * c' n) =
      ((lst n).map (F.𝒬₂.op F.I n)).prod * ((∏ z, F.𝒬₂.t F.I n z ^ a n z.1 : (F.𝒬₂.R F.I n)ˣ) : F.𝒬₂.R F.I n) *
        ((∏ zz, v n zz ^ b n zz.1 : (F.𝒬₂.R F.I n)ˣ) : F.𝒬₂.R F.I n) := by
    intro n
    rw [map_mul, map_mul, map_list_prod, List.map_map, hy n]
    rfl
  have hmem : ∀ n, InvariantRing.val _ _ (((lst n).map fun i => F.𝒬₂.tW F.I n (MvPolynomial.X i)).prod * y n * c' n) -
      InvariantRing.val _ _ (c₀ n) ∈ NormFunctor.diamondEliminationIdeal (F.𝒬₂.δ F.I n) (F.𝒬₂.P F.I (fun _ : Fin 1 => F.ϖ) Z.c₂ n) := by
    intro n
    rw [hval n, hc₀ n, Finset.prod_mul_distrib, Units.val_mul, ← mul_assoc, ← mul_sub]
    refine Ideal.mul_mem_left _ _ (prod_sub_mem _ (v n) (F.𝒬₂.δ F.I n) (fun zz => ?_) (fun zz => b n zz.1))
    have h4 : (v n zz : F.𝒬₂.R F.I n) - F.𝒬₂.δ F.I n zz =
        -((F.𝒬₂.δ F.I n zz : F.𝒬₂.R F.I n) - 1 - F.𝒬₂.P F.I (fun _ : Fin 1 => F.ϖ) Z.c₂ n zz) := by
      rw [hv]; ring
    rw [h4]
    exact (Ideal.neg_mem_iff _).2 (Ideal.subset_span ⟨zz, rfl⟩)
  have key : ∀ n (X : ModuleCat.{0} (OE E)) (w : ((Z.Pk₂.𝒟.F n).obj X).V),
      (((lst n).map fun i => F.𝒬₂.tW F.I n (MvPolynomial.X i)).prod * y n * c' n) •
        ((Z.Pk₂.𝒟.F n).obj X).ρ (scE (γ n)) w = w := by
    intro n X w
    apply Z.Pk₂.hD.inj n X
    have h1 := Z.Pk₂.hD.lin n X (c₀ n) (((Z.Pk₂.𝒟.F n).obj X).ρ (scE (γ n)) w)
    have h2 := Z.Pk₂.hD.lin n X (((lst n).map fun i => F.𝒬₂.tW F.I n (MvPolynomial.X i)).prod * y n * c' n)
      (((Z.Pk₂.𝒟.F n).obj X).ρ (scE (γ n)) w)
    rw [hop n X w] at h1
    rw [h2]
    conv_rhs => rw [h1]
    rw [← sub_eq_zero, ← sub_smul]
    exact quo_zero _ _ _ (Z.Pk₂.hE.F n) X _ _ (hmem n)
  have hι : ∀ n, F.PG.ι (scE (γ n)) = fun v => Matrix.GeneralLinearGroup.scalar (Fin Rank.r) (ScalarLimitValues.doubledLocalUnitValue F.κ (γ n) v) := by
    intro n; rw [hF.generalLinearAtP₂.iot]; funext v; exact ScalarLimitValues.jG_ratGL_scalar hGE hF.loc F.Gl (γ n) v
  refine ⟨c', fun n => ⟨v n, hv n, rfl⟩, ⟨fun n g => ScalarMatrixIwahori.sc_comm _ _ g, fun n g => ?_, hK, fun n z => ScalarMatrixIwahori.sc_fix _ _ z, ?_⟩⟩
  · rw [hι n]
    show _ * _ = _ * _
    funext v
    exact (ScalarMatrixIwahori.sc_comm _ _ (g v)).eq
  · intro n M _ _ x
    apply (hΦ.ex₂.2.1 n _).1
    rw [hΦ.ex₂.1.lin, hΦ.ex₂.1.act]
    exact key n _ _
end CentralOperatorExistence
end Classicality
end
end
section

set_option linter.unusedVariables false
namespace Classicality
theorem principalDivisorValueOfInputs_holds (hD : PrincipalValueDefs.DeepOf) (hP : PrincipalValueDefs.ProdOneAddPowCongrOneOfIntegral) : SatakeSubmultiset.PrincipalDivisorValueOfInputs :=
  fun hC hG hI hO => PrincipalValueAssembly.principalDivisorValue_of (hD hG) (CentralOperatorExistence.opZ_holds hC hG) (hP hI) TopElementarySymmetric.esymmTopEqBlockProd_holds hI hO
end Classicality
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SmallSumNormOne
open T UnitTorsionStatements SatakeSubmultiset BlockSymmetricValues SmallDeterminantDefs
section alg
set_option linter.unusedSectionVars false
variable {K : Type} [NormedField K] [IsUltrametricDist K]
theorem add_lt {x y : K} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
theorem norm_one_of {u x : K} (hu : ‖u‖ = 1) (h : ‖u - x‖ < 1) : ‖x‖ = 1 := by
  have h1 : ‖x‖ ≤ 1 := by
    have e : x = u + -(u - x) := by ring
    rw [e]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hu.le ?_)
    rw [norm_neg]; exact h.le
  refine le_antisymm h1 (not_lt.1 fun h2 => ?_)
  have e : u = x + (u - x) := by ring
  have := add_lt h2 h
  rw [← e, hu] at this
  exact lt_irrefl _ this
theorem mul_lt {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hy
theorem key (vz T y D Dw Dw' cw cw' a a' : K) (ha : ‖a‖ ≤ 1) (ha' : ‖a'‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hcw : ‖cw‖ = 1) (hcw' : ‖cw'‖ = 1) (hP : ‖a * a' * y - 1‖ < 1) (hw : ‖cw * a - Dw‖ < 1)
    (hw' : ‖cw' * a' - Dw'‖ < 1) (hC : ‖D * Dw * Dw' - cw * cw'‖ < 1) (hE : ‖vz + T - y‖ < 1)
    (hdet : ‖T - D‖ < 1) : ‖vz‖ < 1 := by
  have hP1 : ‖a * a' * y‖ = 1 := norm_one_of (u := 1) norm_one (by rw [norm_sub_rev]; exact hP)
  have hA : ‖a‖ = 1 := by
    refine le_antisymm ha ?_
    rw [norm_mul, norm_mul] at hP1
    calc (1 : ℝ) = ‖a‖ * ‖a'‖ * ‖y‖ := hP1.symm
      _ ≤ ‖a‖ * 1 * 1 := by gcongr
      _ = ‖a‖ := by ring
  have hu : ‖cw * a‖ = 1 := by rw [norm_mul, hcw, hA, one_mul]
  have hDw : ‖Dw‖ = 1 := norm_one_of hu hw
  have hu' : ‖cw' * a'‖ ≤ 1 := by rw [norm_mul, hcw', one_mul]; exact ha'
  have hDw' : ‖Dw'‖ ≤ 1 := by
    have e : Dw' = cw' * a' + -(cw' * a' - Dw') := by ring
    rw [e]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hu' ?_)
    rw [norm_neg]; exact hw'.le
  have hDw'1 : ‖Dw'‖ = 1 := by
    have hA' : ‖a'‖ = 1 := by
      refine le_antisymm ha' ?_
      rw [norm_mul, norm_mul] at hP1
      calc (1 : ℝ) = ‖a‖ * ‖a'‖ * ‖y‖ := hP1.symm
        _ ≤ 1 * ‖a'‖ * 1 := by gcongr
        _ = ‖a'‖ := by ring
    exact norm_one_of (u := cw' * a') (by rw [norm_mul, hcw', hA', one_mul]) hw'
  have e1 : Dw * Dw' * (y - D) = (Dw - cw * a) * Dw' * y + cw * a * (Dw' - cw' * a') * y +
      cw * cw' * (a * a' * y - 1) + -(D * Dw * Dw' - cw * cw') := by ring
  have t1 : ‖(Dw - cw * a) * Dw' * y‖ < 1 := by
    rw [mul_assoc, mul_comm]
    exact mul_lt (by rw [norm_mul]; exact mul_le_one₀ hDw' (norm_nonneg _) hy) (by rw [norm_sub_rev]; exact hw)
  have t2 : ‖cw * a * (Dw' - cw' * a') * y‖ < 1 := by
    rw [mul_assoc, mul_comm (Dw' - _), ← mul_assoc]
    exact mul_lt (by rw [norm_mul]; exact mul_le_one₀ hu.le (norm_nonneg _) hy) (by rw [norm_sub_rev]; exact hw')
  have t3 : ‖cw * cw' * (a * a' * y - 1)‖ < 1 := mul_lt (by rw [norm_mul, hcw, hcw', one_mul]) hP
  have t4 : ‖-(D * Dw * Dw' - cw * cw')‖ < 1 := by rw [norm_neg]; exact hC
  have h5 : ‖Dw * Dw' * (y - D)‖ < 1 := by rw [e1]; exact add_lt (add_lt (add_lt t1 t2) t3) t4
  have hyD : ‖y - D‖ < 1 := by rwa [norm_mul, norm_mul, hDw, hDw'1, one_mul, one_mul] at h5
  have e2 : vz = (vz + T - y) + (y - D) + -(T - D) := by ring
  rw [e2]
  exact add_lt (add_lt hE hyD) (by rw [norm_neg]; exact hdet)
end alg
section
open T UnitTorsionStatements SatakeSubmultiset BlockSymmetricValues SmallDeterminantDefs
theorem smallDetOfPrincipalValues_of (hE : VzE) (hC : PrincipalPlacePairChoice) : SmallDetOfPrincipalValues := by
  intro hPE hRF hI hPV hPS _ l _ E L _ _ q U _ _ F Z hF₀ hZ₀ hZ 𝒢 hG M s hs o Φ hΦ j z' h₁ h₂ i
  obtain ⟨y, hyE, hy⟩ := hE l E L q U F Z hF₀ hZ₀ hZ 𝒢 hG M s hs o Φ hΦ j z' h₁ h₂ i
  have hOv : Over Φ j z' := ⟨h₁, h₂⟩
  obtain ⟨e, he⟩ := hPV l E L q U F Z hF₀ hZ₀ hZ 𝒢 hG o Φ hΦ j z' hOv
  obtain ⟨φ, w, w', φw, φw', iw, iw', γ, hn, hcw, hcw', hD⟩ := hC hPE hRF l E L q U F Z hF₀ hZ₀ hZ 𝒢 hG e i
  have hP := (he w w' iw iw' γ (fun n => by
    obtain ⟨-, -, -, a4, a5, -, -, a8, a9, -, a11⟩ := hn n
    exact ⟨a4, a5, a8, a9, a11⟩)).2 i y hyE (fun n => (hn n).2.2.2.2.2.2.2.2.2.1)
  have hw := hPS l E L q U F Z hF₀ hZ₀ hZ 𝒢 hG o Φ hΦ j z' hOv w φw iw (fun n => by
    obtain ⟨-, a2, -, -, -, a6, -, a8, -, -, -⟩ := hn n
    exact ⟨a2, a6, a8⟩)
  have hw' := hPS l E L q U F Z hF₀ hZ₀ hZ 𝒢 hG o Φ hΦ j z' hOv w' φw' iw' (fun n => by
    obtain ⟨-, -, a3, -, -, -, a7, -, a9, -, -⟩ := hn n
    exact ⟨a3, a7, a9⟩)
  have hdet := hG.det i φ (fun n => (hn n).1)
  have hint := hI l E L q U F Z hF₀ hZ₀ hZ 𝒢 hG o Φ hΦ j z' hOv
  exact key _ _ _ _ _ _ _ _ _ _ (hint _) (hint _) (hint _) (by rw [norm_pow, hcw, one_pow])
    (by rw [norm_pow, hcw', one_pow]) hP hw hw' hD hy hdet
end
section
open T UnitTorsionStatements SatakeSubmultiset BlockSymmetricValues SmallDeterminantDefs PointAgreement FullSymmetricFunctions FullSymmetricValues
theorem vzE_holds : VzE := by
  intro _ l _ E L _ _ q U _ _ F Z hF₀ hZ₀ hZ 𝒢 hG M s hs o Φ hΦ j z' h₁ h₂ i
  have hr : Rank.r < 2 * Rank.r + 1 := by omega
  refine ⟨SymmetricFunctionRepresentative hZ₀ 𝒢 i true Rank.r + cst2 Z (BlockElementarySymmetric 𝒢 i true Rank.r), fun n => ?_, ?_⟩
  · show InvariantRing.val _ _ (SymmetricFunctionRepresentative hZ₀ 𝒢 i true Rank.r n + cst2 Z (BlockElementarySymmetric 𝒢 i true Rank.r) n) = _
    rw [map_add, SymmetricFunctionRepresentative, dif_pos hr, val_cst2, ← TT_split hZ₀ 𝒢 i true Rank.r n hr]
    simp only [WeylInvariantRepresentative.TT, if_true, Finset.esymm_map_val]
    rfl
  · have e : vW z' (SymmetricFunctionRepresentative hZ₀ 𝒢 i true Rank.r + cst2 Z (BlockElementarySymmetric 𝒢 i true Rank.r)) =
        z' (constantPolynomialHom F (SymmetricFunctionRepresentative hZ₀ 𝒢 i true Rank.r)) + z' (constantPolynomialHom F (cst2 Z (BlockElementarySymmetric 𝒢 i true Rank.r))) := by
      rw [← map_add, ← map_add]; rfl
    rw [e, apply_constantPolynomialHom_WN hZ₀ 𝒢 z' i true Rank.r hr, z_cst hZ₀ Φ z' h₁, coe_EN_eq_esymm, ResidualTorusValueProof.esymm_card']
    · simp
    · simpa using ResidualTorusValueProof.card_blk' Rank.r true
end
section
open T UnitTorsionStatements SmallGenerators ResidualTorusValues BlockSymmetricValues SmallDeterminantSupportPoint
theorem small_sum {K : Type} [NormedField K] [IsUltrametricDist K] (v a c : K) (h₁ : ‖v‖ < 1)
    (h₂ : ‖a - c‖ < 1) : ‖v + a - c‖ < 1 := by
  have e : v + a - c = v + (a - c) := by ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h₁ h₂)
theorem sdCC_of (hS : BlockDeterminantSmall) : BlockProductCloseToFrobeniusDet := by
  intro _ l _ E L _ _ q U _ _ F Z hF₀ hZ₀ hZ 𝒢 hG M s hs o Φ hΦ j z' h₁ h₂ i
  have hv := hS l E L q U F Z hF₀ hZ₀ hZ 𝒢 hG M s hs o Φ hΦ j z' h₁ h₂ i
  choose φ hφ using fun n => FramedDeformation.ReSt.frobEx_holds L (F.Λ.w n i)
  exact ⟨φ, hφ, small_sum _ _ _ hv (hG.det i φ hφ)⟩
end
end SmallSumNormOne
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
open SatakeSubmultiset SmallDeterminantDefs
theorem sdFinOf_holds (hC : PrincipalPlacePairChoice) : SdFinOf := fun hPE hRF hI hPV hPS =>
  SmallSumNormOne.sdCC_of (SmallSumNormOne.smallDetOfPrincipalValues_of SmallSumNormOne.vzE_holds hC hPE hRF hI hPV hPS)
end Classicality

end
end
section

open Filter NumberField
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open AdelicSymplecticBasics (Pl)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CharacterValueNorm₂
open UnitNormEstimates
variable {l : ℕ} [Fact l.Prime]

def cv (χ : G → (Ol l)ˣ) (g : G) : Ql l := (((χ g : (Ol l)ˣ) : Ol l) : Ql l)

theorem norm_charValue_eq_one (χ : G → (Ol l)ˣ) (g : G) : ‖cv χ g‖ = 1 := unit_norm (χ g)

theorem charValue_ne_zero (χ : G → (Ol l)ˣ) (g : G) : cv χ g ≠ 0 := by
  intro h
  have := norm_charValue_eq_one χ g
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem charValue_mul {L : Fld} {χ : G → (Ol l)ˣ} (hχ : AutomorphyLiftingStatement.IsHom (Gal L) χ) {a b : G} (ha : a ∈ Gal L) (hb : b ∈ Gal L) :
    cv χ (a * b) = cv χ a * cv χ b := by
  unfold cv
  rw [hχ a ha b hb]
  push_cast
  rfl

theorem charValue_one₂ {L : Fld} {χ : G → (Ol l)ˣ} (hχ : AutomorphyLiftingStatement.IsHom (Gal L) χ) : cv χ 1 = 1 := by
  have h := charValue_mul hχ (Gal L).one_mem (Gal L).one_mem
  rw [mul_one] at h
  have h0 := charValue_ne_zero χ 1
  have : cv χ 1 * cv χ 1 = cv χ 1 * 1 := by rw [mul_one]; exact h.symm
  exact mul_left_cancel₀ h0 this

theorem charValue_inv {L : Fld} {χ : G → (Ol l)ˣ} (hχ : AutomorphyLiftingStatement.IsHom (Gal L) χ) {a : G} (ha : a ∈ Gal L) :
    cv χ a⁻¹ = (cv χ a)⁻¹ := by
  have h := charValue_mul hχ ha ((Gal L).inv_mem ha)
  rw [mul_inv_cancel, charValue_one₂ hχ] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem cont_fin (L : Fld) [NumberField L] (χ : G → (Ol l)ˣ) (hχ : AutomorphyLiftingStatement.IsHom (Gal L) χ)
    (hc : ContinuousOn (fun g => (((χ g : (Ol l)ˣ) : Ol l) : Ql l)) (Gal L)) (K : ℕ) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ h ∈ Gal M, ‖cv χ h - 1‖ ≤ ‖(l : Ql l)‖ ^ K := by
  have hL : ((Gal L : Subgroup G) : Set G) ∈ nhds (1 : G) :=
    (krullTopology_mem_nhds_one_iff ℚ Qb _).mpr ⟨L, inferInstance, subset_rfl⟩
  have hct : ContinuousAt (cv χ) 1 := hc.continuousAt hL
  have hpos : 0 < ‖(l : Ql l)‖ ^ K := by
    apply pow_pos
    rw [norm_pos_iff]
    exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hs : cv χ ⁻¹' Metric.closedBall 1 (‖(l : Ql l)‖ ^ K) ∈ nhds (1 : G) := by
    apply hct.preimage_mem_nhds
    rw [charValue_one₂ hχ]; exact Metric.closedBall_mem_nhds 1 hpos
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).mp hs
  refine ⟨E, hE, fun h hh => ?_⟩
  have := hsub hh
  simpa [Metric.mem_closedBall, dist_eq_norm] using this

theorem lim_near {U : Ultrafilter ℕ} {x : ℕ → Ql l} {y : Ql l} (h : Tendsto x (U : Filter ℕ) (nhds y)) {δ : ℝ}
    (hδ : ∀ᶠ n in (U : Filter ℕ), ‖x n - 1‖ ≤ δ) : ‖y - 1‖ ≤ δ := by
  have := (Metric.isClosed_closedBall (x := (1 : Ql l)) (ε := δ)).mem_of_tendsto h
    (hδ.mono fun n hn => by simpa [Metric.mem_closedBall, dist_eq_norm] using hn)
  simpa [Metric.mem_closedBall, dist_eq_norm] using this

theorem lim_norm {U : Ultrafilter ℕ} {x : ℕ → Ql l} {y : Ql l} (h : Tendsto x (U : Filter ℕ) (nhds y))
    (h1 : ∀ n, ‖x n‖ = 1) : ‖y‖ = 1 := by
  have := h.norm
  simp only [h1] at this
  exact (tendsto_nhds_unique this tendsto_const_nhds)

theorem over_l {L : Fld} [NumberField L] (w : Pl L) (h : (l : 𝓞 L) ∈ w.asIdeal) : l ∣ Ideal.absNorm w.asIdeal := by
  have hl : l.Prime := Fact.out
  have h1 : Ideal.span {(l : 𝓞 L)} ≤ w.asIdeal := (Ideal.span_singleton_le_iff_mem _).2 h
  have h2 := Ideal.absNorm_dvd_absNorm_of_le h1
  rw [Ideal.absNorm_span_singleton] at h2
  have e : (l : 𝓞 L) = algebraMap ℤ (𝓞 L) (l : ℤ) := by simp
  rw [e, Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast] at h2
  obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hl).1 h2
  have hne : Ideal.absNorm w.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact w.isPrime.ne_top
  rcases k with _ | k
  · exact absurd (by simpa using hk') hne
  · rw [hk']; exact dvd_pow_self l (Nat.succ_ne_zero k)

theorem norm_pos {L : Fld} [NumberField L] (w : Pl L) : 0 < Ideal.absNorm w.asIdeal := by
  apply Nat.pos_of_ne_zero
  rw [Ne, Ideal.absNorm_eq_zero_iff]
  exact w.ne_bot

theorem not_pow_dvd_absNorm_sq_sub_one {L : Fld} [NumberField L] {χ : G → (Ol l)ˣ} {c : ℕ}
    (hfr : ∀ (w : Pl L) φ, w ∉ UnitaryTraceFormula.ovP L l → FrAt w φ → ((χ φ⁻¹ : (Ol l)ˣ) : Ol l) = Ideal.absNorm w.asIdeal)
    {w : Pl L} {φ : G} (hw : FrAt w φ) (hns : ‖(l : Ql l)‖ ^ (c + 1) < ‖cv χ φ⁻¹ ^ 2 - 1‖) :
    ¬ l ^ (c + 1) ∣ Ideal.absNorm w.asIdeal ^ 2 - 1 := by
  have hl : l.Prime := Fact.out
  have hN := norm_pos w
  by_cases hov : w ∈ UnitaryTraceFormula.ovP L l
  · intro hd
    have h1 : l ∣ Ideal.absNorm w.asIdeal := over_l w hov
    have h2 : l ∣ Ideal.absNorm w.asIdeal ^ 2 - 1 := (dvd_pow_self l (Nat.succ_ne_zero c)).trans hd
    have h3 : l ∣ Ideal.absNorm w.asIdeal ^ 2 := h1.trans (dvd_pow_self _ two_ne_zero)
    have h4 := Nat.dvd_sub h3 h2
    have h5 : 1 ≤ Ideal.absNorm w.asIdeal ^ 2 := Nat.one_le_pow _ _ hN
    rw [Nat.sub_sub_self h5] at h4
    exact hl.one_lt.ne' (Nat.dvd_one.1 h4)
  · have e := hfr w φ hov hw
    have ev : cv χ φ⁻¹ = (Ideal.absNorm w.asIdeal : Ql l) := by
      unfold cv; rw [e]; simp
    exact FramedDeformation.ReSt.powNotDvdSqSubOneOfCongr_holds l c _ _ hN hns (by rw [norm_charValue_eq_one]) (by rw [ev, sub_self, norm_zero]; positivity)

end CharacterValueNorm₂
end Classicality
end
end
section

open Filter NumberField
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FrobeniusElementChoice
open UnitNormEstimates CharacterValueNorm₂
variable {l : ℕ} [Fact l.Prime]

theorem frL {L : Fld} {w : Pl L} {ψ : G} (hu : FrAt w ψ) : ψ ∈ Gal L := by
  obtain ⟨P, -, hP⟩ := hu
  exact hP.1

theorem eps_le (c : ℕ) : ‖(l : Ql l)‖ ^ (c + 1) ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (nat_le_one l)

theorem lt_norm_charValue_mul_sq_sub_one {L M₀ : Fld} {χ : G → (Ol l)ˣ} (hχ : AutomorphyLiftingStatement.IsHom (Gal L) χ) {c : ℕ}
    (hM₀ : ∀ h ∈ Gal M₀, ‖cv χ h - 1‖ ≤ ‖(l : Ql l)‖ ^ (c + 1)) {a b : G} (ha : a ∈ Gal L) (hb : b ∈ Gal L)
    (hbM : b ∈ Gal M₀) (hn : ‖(l : Ql l)‖ ^ (c + 1) < ‖cv χ a ^ 2 - 1‖) :
    ‖(l : Ql l)‖ ^ (c + 1) < ‖cv χ (a * b) ^ 2 - 1‖ := by
  rw [charValue_mul hχ ha hb]
  exact not_sq_mul (eps_le c) (norm_charValue_eq_one χ a).le (hM₀ b hbM) hn

theorem lt_norm_charValue_inv_sq_sub_one {L : Fld} {χ : G → (Ol l)ˣ} (hχ : AutomorphyLiftingStatement.IsHom (Gal L) χ) {c : ℕ} {a : G} (ha : a ∈ Gal L)
    (hn : ‖(l : Ql l)‖ ^ (c + 1) < ‖cv χ a ^ 2 - 1‖) : ‖(l : Ql l)‖ ^ (c + 1) < ‖cv χ a⁻¹ ^ 2 - 1‖ := by
  rw [charValue_inv hχ ha]
  exact not_sq_inv (by positivity) (norm_charValue_eq_one χ a).le (charValue_ne_zero χ a) hn

theorem pick_sigma {L : Fld} {χ : G → (Ol l)ˣ} (hχ : AutomorphyLiftingStatement.IsHom (Gal L) χ) {c : ℕ} {g₂ φ : G} (hg₂ : g₂ ∈ Gal L)
    (hφ : φ ∈ Gal L) (h4 : ‖(l : Ql l)‖ ^ (c + 1) < ‖cv χ g₂ ^ 4 - 1‖) :
    ∃ σ ∈ Gal L, ‖(l : Ql l)‖ ^ (c + 1) < ‖cv χ σ ^ 2 - 1‖ ∧ ‖(l : Ql l)‖ ^ (c + 1) < ‖cv χ (φ * σ) ^ 2 - 1‖ := by
  rcases three (norm_charValue_eq_one χ φ).le (norm_charValue_eq_one χ g₂).le h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨g₂, hg₂, h1, by rw [charValue_mul hχ hφ hg₂]; exact h2⟩
  · have hg : g₂ * g₂ ∈ Gal L := (Gal L).mul_mem hg₂ hg₂
    have e : cv χ (g₂ * g₂) = cv χ g₂ ^ 2 := by rw [charValue_mul hχ hg₂ hg₂, sq]
    exact ⟨g₂ * g₂, hg, by rw [e]; exact h1, by rw [charValue_mul hχ hφ hg, e]; exact h2⟩

end FrobeniusElementChoice
end Classicality
end
end
section

open Filter NumberField
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace FrobeniusPlacePairChoice
open UnitNormEstimates CharacterValueNorm₂ FrobeniusElementChoice
variable {l : ℕ} [Fact l.Prime]

theorem level {L E₀ : Fld} [NumberField L] [IsCMField L] (hP : T.PrincipalSplitPrimeExists) (hR : T.RayClassFieldExists) (hB : UnitarySimilitudeShimura.Base L E₀)
    {χ : G → (Ol l)ˣ} (hχ : AutomorphyLiftingStatement.IsHom (Gal L) χ)
    (hfr : ∀ (w : Pl L) φ, w ∉ UnitaryTraceFormula.ovP L l → FrAt w φ → ((χ φ⁻¹ : (Ol l)ˣ) : Ol l) = Ideal.absNorm w.asIdeal)
    {c : ℕ} {g₂ : G} (hg₂ : g₂ ∈ Gal L) (h4 : ‖(l : Ql l)‖ ^ (c + 1) < ‖cv χ g₂ ^ 4 - 1‖)
    {M₀ : Fld} [FiniteDimensional ℚ M₀] (hM₀ : ∀ h ∈ Gal M₀, ‖cv χ h - 1‖ ≤ ‖(l : Ql l)‖ ^ (c + 1))
    (M' : Fld) [FiniteDimensional ℚ M'] (Tm : Finset (Pl L)) (e : Pl L → ℕ) (Sn : Finset (Pl L)) (hTS : Tm ⊆ Sn)
    {v : Pl L} (hv : v ∉ Tm) {φ : G} (hφ : FrAt v φ) :
    ∃ (w w' : Pl L) (φw φw' : G) (γ : Lˣ), w ∉ Sn ∧ w' ∉ Sn ∧ cP w ≠ w ∧ cP w' ≠ w' ∧ UnitarySimilitudeShimura.SplitE E₀ w ∧
      UnitarySimilitudeShimura.SplitE E₀ w' ∧ ¬ l ^ (c + 1) ∣ Ideal.absNorm w.asIdeal ^ 2 - 1 ∧
      ¬ l ^ (c + 1) ∣ Ideal.absNorm w'.asIdeal ^ 2 - 1 ∧ FrAt w φw ∧ FrAt w' φw' ∧
      φ * φw * φw' ∈ Gal M₀ ∧ φ * φw * φw' ∈ Gal M' ∧
      IsPrincipalWithDivisor Tm e 1 (Finsupp.single w 1 + Finsupp.single w' 1 + Finsupp.single v 1) γ := by
  obtain ⟨N, hN⟩ := hR L Tm e
  haveI : FiniteDimensional ℚ N := hN.1
  have hc1 := (hP hR L E₀ hB).1
  have hφL : φ ∈ Gal L := frL hφ
  obtain ⟨σ, hσ, hs1, hs2⟩ := pick_sigma hχ hg₂ hφL h4
  obtain ⟨w, φw, hwS, -, hcw, hspw, hfw, hσw⟩ := hc1 Sn σ hσ (M₀ ⊔ M' ⊔ N) inferInstance
  have hφwL : φw ∈ Gal L := frL hfw
  have hx : (φ * φw)⁻¹ ∈ Gal L := (Gal L).inv_mem ((Gal L).mul_mem hφL hφwL)
  obtain ⟨w', φw', hwS', -, hcw', hspw', hfw', hx'⟩ := hc1 Sn (φ * φw)⁻¹ hx (M₀ ⊔ M' ⊔ N) inferInstance
  rw [inv_inv] at hx'
  have hφwL' : φw' ∈ Gal L := frL hfw'
  have m0 : ∀ y ∈ Gal (M₀ ⊔ M' ⊔ N), y ∈ Gal M₀ := fun y hy =>
    EigenvalueMultisetRestriction.gal_anti (le_sup_left.trans le_sup_left) hy
  have m1 : ∀ y ∈ Gal (M₀ ⊔ M' ⊔ N), y ∈ Gal M' := fun y hy =>
    EigenvalueMultisetRestriction.gal_anti (le_sup_right.trans le_sup_left) hy
  have m2 : ∀ y ∈ Gal (M₀ ⊔ M' ⊔ N), y ∈ Gal N := fun y hy => EigenvalueMultisetRestriction.gal_anti le_sup_right hy
  have hσφwL : σ⁻¹ * φw ∈ Gal L := (Gal L).mul_mem ((Gal L).inv_mem hσ) hφwL
  have hxL : φ * φw * φw' ∈ Gal L := (Gal L).mul_mem ((Gal L).mul_mem hφL hφwL) hφwL'
  have n1 : ‖(l : Ql l)‖ ^ (c + 1) < ‖cv χ φw ^ 2 - 1‖ := by
    have := lt_norm_charValue_mul_sq_sub_one hχ hM₀ hσ hσφwL (m0 _ hσw) hs1
    rwa [mul_inv_cancel_left] at this
  have hW : ¬ l ^ (c + 1) ∣ Ideal.absNorm w.asIdeal ^ 2 - 1 := not_pow_dvd_absNorm_sq_sub_one hfr hfw (lt_norm_charValue_inv_sq_sub_one hχ hφwL n1)
  have n2 : ‖(l : Ql l)‖ ^ (c + 1) < ‖cv χ (φ * φw) ^ 2 - 1‖ := by
    have := lt_norm_charValue_mul_sq_sub_one hχ hM₀ ((Gal L).mul_mem hφL hσ) hσφwL (m0 _ hσw) hs2
    rwa [mul_assoc, mul_inv_cancel_left] at this
  have n3 : ‖(l : Ql l)‖ ^ (c + 1) < ‖cv χ φw' ^ 2 - 1‖ := by
    have := lt_norm_charValue_mul_sq_sub_one hχ hM₀ hx hxL (m0 _ hx') (lt_norm_charValue_inv_sq_sub_one hχ ((Gal L).mul_mem hφL hφwL) n2)
    rwa [← mul_assoc, inv_mul_cancel, one_mul] at this
  have hW' : ¬ l ^ (c + 1) ∣ Ideal.absNorm w'.asIdeal ^ 2 - 1 := not_pow_dvd_absNorm_sq_sub_one hfr hfw' (lt_norm_charValue_inv_sq_sub_one hχ hφwL' n3)
  obtain ⟨g, -, hg1, hray⟩ := hN.2.2.2.2 1
  have hg : g = 1 := hg1 fun _ _ => rfl
  subst hg
  obtain ⟨γ, hγ⟩ := hray 3 ![v, w, w'] ![φ, φw, φw'] ![1, 1, 1]
    (by
      intro j
      fin_cases j
      · exact ⟨hv, hφ⟩
      · exact ⟨fun h => hwS (hTS h), hfw⟩
      · exact ⟨fun h => hwS' (hTS h), hfw'⟩)
    (by simpa [List.ofFn_succ, mul_assoc] using m2 _ hx')
  refine ⟨w, w', φw, φw', γ, hwS, hwS', hcw, hcw', hspw, hspw', hW, hW', hfw, hfw', m0 _ hx', m1 _ hx', ?_⟩
  have e : (∑ j : Fin 3, Finsupp.single (![v, w, w'] j) ((![1, 1, 1] : Fin 3 → ℤ) j)) =
      Finsupp.single w 1 + Finsupp.single w' 1 + Finsupp.single v 1 := by
    simp [Fin.sum_univ_three]
    abel
  rwa [e] at hγ

end FrobeniusPlacePairChoice
end Classicality
end
end
