import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.CentralCharacter
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.MonomialModuleExistence
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.WeylInvariantProducts
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.GeneratorSmallness
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.IntegralLimitHomomorphism
import Gln.Reciprocity.RegularWeight.NumberFields.Places.CongruenceUnits
section

open ChangeOfWeight Filter NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (rationalToAdelicGL₅ localToAdelicGL)
open NormFunctor (IwahoriPowerSubgroupPi)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PrincipalValueDefs
open T UnitTorsionStatements SatakeSubmultiset CentralUnitDefs CentralUnitOperatorDefs
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  (F : UnitaryHeckeFrame l E L q U)
def ScalarProductMemLevel (n : ℕ) (γ : Lˣ) (lst : List (F.𝒬₂.I n)) (a b : Fin (q + q) → ℤ) : Prop :=
  rationalToAdelicGL₅ L Rank.r (Matrix.GeneralLinearGroup.scalar (Fin Rank.r) γ) * ((lst.map fun i => localToAdelicGL (F.ix₂ n i).1
      (if (F.ix₂ n i).2.2 then UnitaryTraceFormula.tk (F.ix₂ n i).1 Rank.r Rank.r else (UnitaryTraceFormula.tk (F.ix₂ n i).1 Rank.r Rank.r)⁻¹)).prod *
    (F.𝒬₂.D n).j (fun i => TameTaylorWilesSystems.diagonalPowerOnSet (F.Λ₂.π n i ^ a i * F.Λ₂.u n i ^ b i) Finset.univ))⁻¹ ∈
      (F.𝒬₂.D n).lev (IwahoriPowerSubgroupPi (F.Λ₂.w n) Rank.r (l ^ n))
def ind (a : Fin q) : Fin (q + q) → ℤ := fun z => if z = Fin.castAdd q a then 1 else 0
end
def Deep : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∃ e : ℕ → Pl L → ℕ,
  (∀ n (w w' : Pl L) (i : F.𝒬₂.I n) (γ : Lˣ), w ∉ F.PlacesWithAuxiliary n → w' ∉ F.PlacesWithAuxiliary n → F.ix₂ n i = (w, Rank.r, true) → cP w' ≠ w' →
    IsPrincipalWithDivisor (modulusPlaces 𝒢) (e n) 1 (Finsupp.single w 1 - Finsupp.single w' 1) γ →
    ∃ (j' : F.𝒬₂.I n) (b : Fin (q + q) → ℤ), F.ix₂ n j' = (w', Rank.r, false) ∧ ScalarProductMemLevel F n γ [i, j'] 0 b) ∧
  (∀ n (w : Pl L) (i j : F.𝒬₂.I n), w ∉ F.PlacesWithAuxiliary n → F.ix₂ n i = (w, Rank.r, true) → F.ix₂ n j = (w, Rank.r, false) →
    ScalarProductMemLevel F n 1 [i, j] 0 0) ∧
  (∀ n (w w' : Pl L) (i i' : F.𝒬₂.I n) (a : Fin q) (γ : Lˣ), w ∉ F.PlacesWithAuxiliary n → w' ∉ F.PlacesWithAuxiliary n → F.ix₂ n i = (w, Rank.r, true) →
    F.ix₂ n i' = (w', Rank.r, true) →
    IsPrincipalWithDivisor (modulusPlaces 𝒢) (e n) 1 (Finsupp.single w 1 + Finsupp.single w' 1 + Finsupp.single (F.Λ.w n a) 1) γ →
    ∃ b : Fin (q + q) → ℤ, ScalarProductMemLevel F n γ [i, i'] (ind a) b) ∧
  ∀ γ : ℕ → Lˣ, (∀ n, ∃ d, IsPrincipalWithDivisor (modulusPlaces 𝒢) (e n) 1 d (γ n)) →
    ScLim U (fun n => F.PG.ι (scE (γ n))) 1 ∧ ∀ n, F.PG.ι (scE (γ n)) ∈ F.PG.K
def OpZ : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok →
  ∀ (γ : ℕ → Lˣ) (lst : ∀ n, List (F.𝒬₂.I n)) (a b : ℕ → Fin (q + q) → ℤ) (y : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n),
    (∀ n, ∀ i ∈ lst n, (F.ix₂ n i).2.1 = Rank.r) → (∀ n, ScalarProductMemLevel F n (γ n) (lst n) (a n) (b n)) →
    (∀ n, F.PG.ι (scE (γ n)) ∈ F.PG.K) →
    (∀ n, InvariantRing.val _ _ (y n) = ((∏ z, F.𝒬₂.t F.I n z ^ a n z.1 : (F.𝒬₂.R F.I n)ˣ) : F.𝒬₂.R F.I n)) →
    ∃ c' : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n, (∀ n, IsInvariantUnitProduct Z (b n) n (c' n)) ∧ CentralAdjointLimitData l (GLLines L Rank.r) Φ.𝒳₂ F.PG (fun n => scE (γ n))
      (fun n => TensorExtensionRing.inl _ _ _ (((lst n).map fun i => F.𝒬₂.tW F.I n (MvPolynomial.X i)).prod * y n * c' n))
def ProdOneAddPowCongrOne : Prop := ForallPointsOver fun l _ E L _ _ q U F Z 𝒢 z' => ∀ (b : ℕ → Fin (q + q) → ℤ) (c' : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n),
  (∀ n, IsInvariantUnitProduct Z (b n) n (c' n)) → ‖vW z' c' - 1‖ < 1
def EsymmTopEqBlockProd : Prop := ∀ [Rank] (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (q : ℕ) (U : Ultrafilter ℕ)
  (F : UnitaryHeckeFrame l E L q U) (n : ℕ) (a : Fin q) (y : F.𝒬₂.WeylInvariantLevelRing F.I n), F.𝒬₂.IsElementarySymmetricInvariant F.I n (Fin.castAdd q a) Rank.r y →
    InvariantRing.val _ _ y = ((∏ z, F.𝒬₂.t F.I n z ^ ind a z.1 : (F.𝒬₂.R F.I n)ˣ) : F.𝒬₂.R F.I n)
def DeepOf : Prop := GlobEx → Deep
def OpZOf : Prop := CentralElementsAction → GlobEx → OpZ
def ProdOneAddPowCongrOneOfIntegral : Prop := PointsOverIntegral → ProdOneAddPowCongrOne
end PrincipalValueDefs
end Classicality
end
end
section

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ResidualValueCongruences
variable {K : Type} [NormedField K] [IsUltrametricDist K]
theorem norm_eq_one_of (P : K) (h : ‖P - 1‖ < 1) : ‖P‖ = 1 := by
  have h1 : ‖(1 : K)‖ ≠ ‖P - 1‖ := by rw [norm_one]; exact ne_of_gt h
  have h2 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1
  rw [add_sub_cancel, norm_one] at h2
  rw [h2]; exact max_eq_left h.le
theorem congr_one (A B J P P' : K) (hA : A * J * P = 1) (hB : B * J * P' = 1) (hBn : ‖B‖ ≤ 1) (hJ : ‖J‖ ≤ 1)
    (hP : ‖P - 1‖ < 1) (hP' : ‖P' - 1‖ < 1) : ‖A - B‖ < 1 := by
  have e1 := norm_eq_one_of P hP
  have e2 := norm_eq_one_of P' hP'
  have nB := congrArg norm hB
  rw [norm_mul, norm_mul, e2, mul_one, norm_one] at nB
  have hJ1 : ‖J‖ = 1 := le_antisymm hJ (by
    have := mul_le_of_le_one_left (norm_nonneg J) hBn
    linarith)
  have nA := congrArg norm hA
  rw [norm_mul, norm_mul, e1, hJ1, mul_one, mul_one, norm_one] at nA
  rw [hJ1, mul_one] at nB
  have key : A - B = A * B * J * (P' - P) := by linear_combination B * hA - A * hB
  rw [key, norm_mul, norm_mul, norm_mul, nA, nB, hJ1, one_mul, one_mul, one_mul]
  have : P' - P = (P' - 1) + (1 - P) := by ring
  rw [this]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hP' ?_)
  rw [norm_sub_rev]; exact hP
theorem congr_two (A B Y P : K) (h : A * B * Y * P = 1) (hP : ‖P - 1‖ < 1) : ‖A * B * Y - 1‖ < 1 := by
  have e1 := norm_eq_one_of P hP
  have n1 := congrArg norm h
  rw [norm_mul, e1, mul_one, norm_one] at n1
  have key : A * B * Y - 1 = A * B * Y * (1 - P) := by linear_combination h
  rw [key, norm_mul, n1, one_mul, norm_sub_rev]
  exact hP
end ResidualValueCongruences
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PrincipalValueAssembly
open T UnitTorsionStatements SatakeSubmultiset CentralUnitDefs CentralUnitOperatorDefs PrincipalValueDefs ResidualValueCongruences
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U}
theorem vW_map_mul (z' : ConePolynomialRing F →+* Ql l) (x y : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n) :
    vW z' (fun n => x n * y n) = vW z' x * vW z' y := by
  unfold vW
  rw [← map_mul]
  exact congrArg z' (funext fun n => by simp only [Pi.mul_apply, map_mul])
theorem vW_map_one (z' : ConePolynomialRing F →+* Ql l) : vW z' (fun n => (1 : F.𝒬₂.WeylInvariantLevelRing F.I n)) = 1 := by
  unfold vW
  rw [← map_one z']
  exact congrArg z' (funext fun n => by simp only [Pi.one_apply, map_one])
end
set_option maxHeartbeats 1000000 in
theorem principalDivisorValue_of (hD : Deep) (hO : OpZ) (hP : ProdOneAddPowCongrOne) (hE : EsymmTopEqBlockProd) (hI : PointsOverIntegral) (hC : CenOne) : PrincipalDivisorValue := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hZb 𝒢 h𝒢 o Φ hΦ j z' hz
  obtain ⟨e, h1, hinv, h2, hlim⟩ := hD l E L q U F Z hF hZ hZb 𝒢 h𝒢
  have hInt := hI l E L q U F Z hF hZ hZb 𝒢 h𝒢 o Φ hΦ j z' hz
  have hPb := hP l E L q U F Z hF hZ hZb 𝒢 h𝒢 o Φ hΦ j z' hz
  have hCo := hC l E L q U F Z hF hZ hZb 𝒢 h𝒢 o Φ hΦ j z' hz
  have hOp := hO l E L q U F Z hF hZ hZb 𝒢 h𝒢 o Φ hΦ
  have hp1 : ∀ n, IsPrincipalWithDivisor (modulusPlaces 𝒢) (e n) 1 0 ((fun _ : ℕ => (1 : Lˣ)) n) := fun n =>
    ⟨fun v _ => by simp, fun u _ => by simp⟩
  refine ⟨e, fun w w' i i' γ hw => ⟨fun hγ => ?_, fun a y hy hγ => ?_⟩⟩
  · choose j' b hj hm using fun n => h1 n (w n) (w' n) (i n) (γ n) (hw n).1 (hw n).2.1 (hw n).2.2.1 (hw n).2.2.2.2 (hγ n)
    have hl1 := hlim γ fun n => ⟨_, hγ n⟩
    have hl2 := hlim (fun _ => 1) fun n => ⟨0, hp1 n⟩
    obtain ⟨c₁, hb₁, hz₁⟩ := hOp γ (fun n => [i n, j' n]) 0 b (fun _ => 1) (fun n x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [(hw n).2.2.1]
      · rw [hj n]) hm hl1.2 (fun n => by simp)
    obtain ⟨c₂, hb₂, hz₂⟩ := hOp (fun _ => 1) (fun n => [i' n, j' n]) 0 0 (fun _ => 1) (fun n x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [(hw n).2.2.2.1]
      · rw [hj n]) (fun n => hinv n (w' n) (i' n) (j' n) (hw n).2.1 (hw n).2.2.2.1 (hj n)) hl2.2 (fun n => by simp)
    have e₁ := hCo _ _ hz₁ hl1.1
    have e₂ := hCo _ _ hz₂ hl2.1
    have hA : valueAtOperators z' i * vW z' (fun n => F.𝒬₂.tW F.I n (MvPolynomial.X (j' n))) * vW z' c₁ = 1 := by
      rw [← e₁]; unfold valueAtOperators vW; rw [← map_mul, ← map_mul]
      exact congrArg z' (funext fun n => by simp [map_mul])
    have hB : valueAtOperators z' i' * vW z' (fun n => F.𝒬₂.tW F.I n (MvPolynomial.X (j' n))) * vW z' c₂ = 1 := by
      rw [← e₂]; unfold valueAtOperators vW; rw [← map_mul, ← map_mul]
      exact congrArg z' (funext fun n => by simp [map_mul])
    exact congr_one _ _ _ _ _ hA hB (hInt _) (hInt _) (hPb b c₁ hb₁) (hPb 0 c₂ hb₂)
  · choose b hm using fun n => h2 n (w n) (w' n) (i n) (i' n) a (γ n) (hw n).1 (hw n).2.1 (hw n).2.2.1 (hw n).2.2.2.1 (hγ n)
    have hl1 := hlim γ fun n => ⟨_, hγ n⟩
    obtain ⟨c₁, hb₁, hz₁⟩ := hOp γ (fun n => [i n, i' n]) (fun _ => ind a) b y (fun n x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [(hw n).2.2.1]
      · rw [(hw n).2.2.2.1]) hm hl1.2 (fun n => hE l E L q U F n a (y n) (hy n))
    have e₁ := hCo _ _ hz₁ hl1.1
    have hA : valueAtOperators z' i * valueAtOperators z' i' * vW z' y * vW z' c₁ = 1 := by
      rw [← e₁]; unfold valueAtOperators vW; rw [← map_mul, ← map_mul, ← map_mul]
      exact congrArg z' (funext fun n => by simp [map_mul])
    exact congr_two _ _ _ _ hA (hPb b c₁ hb₁)
end PrincipalValueAssembly
end Classicality
end
end
section

open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TopElementarySymmetric
open PrincipalValueDefs
theorem esymm_top_eq_prod_fin {R : Type} [CommRing R] {m : ℕ} (t : Fin m → R) : NormFunctor.elementarySymmetricValue t m = ∏ a, t a := by
  unfold NormFunctor.elementarySymmetricValue
  have h : (Finset.univ : Finset (Fin m)).powersetCard m = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin m))
  rw [h, Finset.sum_singleton]
theorem esymmTopEqBlockProd_holds : EsymmTopEqBlockProd := by
  intro _ l _ E L _ _ q U F n a y hy
  unfold GlobalLevelData.IsElementarySymmetricInvariant at hy
  rw [hy, esymm_top_eq_prod_fin, Units.coe_prod]
  rw [Fintype.prod_prod_type, Finset.prod_eq_single (Fin.castAdd q a) (fun x _ hx => by simp [ind, hx]) (by simp)]
  simp [ind]
end TopElementarySymmetric
end Classicality
end
end
section

open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ProductValueCongrOne
open T UnitTorsionStatements SatakeSubmultiset CentralUnitOperatorDefs PrincipalValueDefs

set_option maxHeartbeats 1000000 in
theorem prodOneAddPowCongrOne_of : ProdOneAddPowCongrOneOfIntegral := by
  intro hI _ l _ E L _ _ q U _ _ F Z hF hZ hZb 𝒢 h𝒢 o Φ hΦ j z' hO b c' hPB
  have hInt : ∀ s, ‖z' s‖ ≤ 1 := hI l E L q U F Z hF hZ hZb 𝒢 h𝒢 o Φ hΦ j z' hO
  let oW : ∀ n, OE E →+* F.𝒬₂.WeylInvariantLevelRing F.I n := fun n =>
    (F.𝒬₂.o F.I n).codRestrict (FixedPoints.subring (F.𝒬₂.R F.I n) (NormFunctor.WQ (q + q) Rank.r))
      (fun a w => PackageSwapEquivalence.o_fix F.𝒬₂ F.I n w a)
  have hY : ∀ n, ∃ Y : F.𝒬₂.WeylInvariantLevelRing F.I n, c' n = 1 + oW n F.ϖ * Y := by
    intro n
    obtain ⟨v, hv, hc⟩ := hPB n
    obtain ⟨Y, hYi, hYe⟩ := InvariantProductOneAdd.prod_zpow (G := NormFunctor.WQ (q + q) Rank.r) (F.𝒬₂.o F.I n F.ϖ)
      (fun g => PackageSwapEquivalence.o_fix F.𝒬₂ F.I n g _) (fun z => F.𝒬₂.laurentToHecke F.I n (Z.c₂ n z 0))
      (fun g => MulAction.toPerm g)
      (fun g z => by
        show _ = F.𝒬₂.laurentToHecke F.I n (Z.c₂ n (g • z) 0)
        rw [hZ.eqv.2 n g z 0, PackageSwapEquivalence.laurent_mapDomain_eq_smul])
      v (fun z => by rw [hv]; unfold GlobalLevelData.P; rw [Fin.sum_univ_one])
      (fun z => b n z.1) (fun g z => congrArg (b n) (ProductCongruenceModIdeal.fst_smul g z))
    refine ⟨⟨Y, hYi⟩, ?_⟩
    apply Subtype.ext
    show InvariantRing.val _ _ (c' n) = _
    rw [hc, hYe]
    rfl
  choose Y hY using hY
  let φ : OE E →+* ConePolynomialRing F := Pi.ringHom fun n => MvPolynomial.C.comp ((TensorExtensionRing.inl _ _ _).comp (oW n))
  have key : (fun n => MvPolynomial.C (TensorExtensionRing.inl _ _ _ (c' n)) : ConePolynomialRing F) =
      1 + φ F.ϖ * fun n => MvPolynomial.C (TensorExtensionRing.inl _ _ _ (Y n)) := by
    funext n
    rw [hY n]
    simp only [Pi.add_apply, Pi.one_apply, Pi.mul_apply, map_add, map_one, map_mul]
    rfl
  have hl0 : ((l : ℕ) : OE E) ≠ 0 := by
    intro h
    have h2 := congrArg Subtype.val h
    simp only [Subring.coe_natCast, ZeroMemClass.coe_zero, Nat.cast_eq_zero] at h2
    exact (Fact.out : l.Prime).ne_zero h2
  have hs := UniformizerNormBound.norm_unif_lt F.ϖ hF.coefficientConditions.irr l hl0 φ z' hInt
  unfold vW
  rw [key, map_add, map_one, add_sub_cancel_left, map_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hs (hInt _)

end ProductValueCongrOne

theorem prodOneAddPowCongrOneOfIntegral_holds : PrincipalValueDefs.ProdOneAddPowCongrOneOfIntegral := ProductValueCongrOne.prodOneAddPowCongrOne_of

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
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SmallDeterminantDefs
open T UnitTorsionStatements SatakeSubmultiset BlockSymmetricValues
def SmallDetOfPrincipalValues : Prop := PrincipalSplitPrimeExists → RayClassFieldExists → PointsOverIntegral → PrincipalDivisorValue → CentralValueResiduallyDet → BlockDeterminantSmall
def VzE : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ M s, (∀ o, o F.v₀ = true → IsSidonDirection (Z := Z) (o := o) M s) →
  ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → ∀ j, ∀ z' : ConePolynomialRing F →+* Ql l, (∀ b, z' (Φ.ρ₀ b) = Φ.pointOnThirdRing b) →
    (∀ b, (∀ x : ModP Φ j, b • x = 0) → z' b = 0) → ∀ i : Fin q, ∃ y : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n,
      (∀ n, F.𝒬₂.IsElementarySymmetricInvariant F.I n (Fin.castAdd q i) Rank.r (y n)) ∧
      ‖vz 𝒢 z' (i, true, ⟨Rank.r, by omega⟩) + ∏ a ∈ firstBlock Rank.r, (((𝒢.τ (i, a) : (OE E)ˣ) : OE E) : Ql l) - vW z' y‖ < 1
def PrincipalPlacePairChoice : Prop := PrincipalSplitPrimeExists → RayClassFieldExists → ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ (e : ℕ → Pl L → ℕ) (i : Fin q),
  ∃ (φ : ℕ → G) (w w' : ℕ → Pl L) (φw φw' : ℕ → G) (iw iw' : ∀ n, F.𝒬₂.I n) (γ : ℕ → Lˣ),
    (∀ n, FrAt (F.Λ.w n i) (φ n) ∧ w n ∈ 𝒢.W n ∧ w' n ∈ 𝒢.W n ∧ w n ∉ F.PlacesWithAuxiliary n ∧ w' n ∉ F.PlacesWithAuxiliary n ∧
      FrAt (w n) (φw n) ∧ FrAt (w' n) (φw' n) ∧ F.ix₂ n (iw n) = (w n, Rank.r, true) ∧
      F.ix₂ n (iw' n) = (w' n, Rank.r, true) ∧
      IsPrincipalWithDivisor (modulusPlaces 𝒢) (e n) 1 (Finsupp.single (w n) 1 + Finsupp.single (w' n) 1 + Finsupp.single (F.Λ.w n i) 1) (γ n) ∧
      cP (w' n) ≠ w' n) ∧
    ‖(𝒢.χU fun n => (φw n)⁻¹ : Ql l)‖ = 1 ∧ ‖(𝒢.χU fun n => (φw' n)⁻¹ : Ql l)‖ = 1 ∧
    ‖(𝒢.ρ fun n => (φ n)⁻¹).val.det * (𝒢.ρ fun n => (φw n)⁻¹).val.det * (𝒢.ρ fun n => (φw' n)⁻¹).val.det -
      (𝒢.χU (fun n => (φw n)⁻¹) : Ql l) ^ (Rank.r * (Rank.r - 1) / 2) *
        (𝒢.χU (fun n => (φw' n)⁻¹) : Ql l) ^ (Rank.r * (Rank.r - 1) / 2)‖ < 1
end SmallDeterminantDefs
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DeepLevelDefs
open T UnitTorsionStatements SatakeSubmultiset CentralUnitDefs CentralUnitOperatorDefs PrincipalValueDefs
def DeepLevelExistsNonConjFixed : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∃ e : ℕ → Pl L → ℕ,
  (∀ n (w w' : Pl L) (i : F.𝒬₂.I n) (γ : Lˣ), w ∉ F.PlacesWithAuxiliary n → w' ∉ F.PlacesWithAuxiliary n → cP w' ≠ w' → F.ix₂ n i = (w, Rank.r, true) →
    IsPrincipalWithDivisor (modulusPlaces 𝒢) (e n) 1 (Finsupp.single w 1 - Finsupp.single w' 1) γ →
    ∃ (j' : F.𝒬₂.I n) (b : Fin (q + q) → ℤ), F.ix₂ n j' = (w', Rank.r, false) ∧ ScalarProductMemLevel F n γ [i, j'] 0 b) ∧
  (∀ n (w : Pl L) (i j : F.𝒬₂.I n), w ∉ F.PlacesWithAuxiliary n → F.ix₂ n i = (w, Rank.r, true) → F.ix₂ n j = (w, Rank.r, false) →
    ScalarProductMemLevel F n 1 [i, j] 0 0) ∧
  (∀ n (w w' : Pl L) (i i' : F.𝒬₂.I n) (a : Fin q) (γ : Lˣ), w ∉ F.PlacesWithAuxiliary n → w' ∉ F.PlacesWithAuxiliary n → F.ix₂ n i = (w, Rank.r, true) →
    F.ix₂ n i' = (w', Rank.r, true) →
    IsPrincipalWithDivisor (modulusPlaces 𝒢) (e n) 1 (Finsupp.single w 1 + Finsupp.single w' 1 + Finsupp.single (F.Λ.w n a) 1) γ →
    ∃ b : Fin (q + q) → ℤ, ScalarProductMemLevel F n γ [i, i'] (ind a) b) ∧
  ∀ γ : ℕ → Lˣ, (∀ n, ∃ d, IsPrincipalWithDivisor (modulusPlaces 𝒢) (e n) 1 d (γ n)) →
    ScLim U (fun n => F.PG.ι (scE (γ n))) 1 ∧ ∀ n, F.PG.ι (scE (γ n)) ∈ F.PG.K
def DeepROf : Prop := GlobEx → DeepLevelExistsNonConjFixed
end DeepLevelDefs
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (rationalToAdelicGL₅ prodGL localComponentGL localToAdelicGL)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LocalComponentDiagonalMembership
open T UnitTorsionStatements CentralUnitDefs ScalarUnitMatrixComponents ScalarNearOneLevel
section
set_option linter.unusedSectionVars false
variable {L : Fld} [NumberField L] {m : ℕ}
theorem cmp_loc_self (w : Pl L) (x : GL (Fin m) (Fv L w)) : localComponentGL w (localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)
theorem cmp_loc_ne {w w' : Pl L} (h : w' ≠ w) (x : GL (Fin m) (Fv L w)) : localComponentGL w' (localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))
theorem tk_top_eq_scalar_unif (w : Pl L) : UnitaryTraceFormula.tk w m m = Matrix.GeneralLinearGroup.scalar (Fin m) (SymplecticTransfer.unif w) := by
  apply Units.ext
  ext i j
  simp [UnitaryTraceFormula.tk, SymplecticTransfer.tμ, SymplecticTransfer.dg, Matrix.scalar_apply, Matrix.diagonal_apply]
theorem component_loc_tk_eq_scalar_zpow (v w : Pl L) (b : Bool) : localComponentGL v (localToAdelicGL w (if b then UnitaryTraceFormula.tk w m m else (UnitaryTraceFormula.tk w m m)⁻¹)) =
    Matrix.GeneralLinearGroup.scalar (Fin m) (SymplecticTransfer.unif v ^ (if v = w then (if b then 1 else -1) else 0 : ℤ)) := by
  by_cases h : v = w
  · subst h; rw [cmp_loc_self, tk_top_eq_scalar_unif]; cases b <;> simp
  · rw [cmp_loc_ne h, if_neg h, zpow_zero, map_one]
end
section
set_option linter.unusedSectionVars false
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  (F : UnitaryHeckeFrame l E L q U)
def tq (n : ℕ) (γ : Lˣ) (a : Fin (q + q) → ℤ) (i : Fin (q + q)) : (Fv L (F.Λ₂.w n i))ˣ :=
  Units.map (algebraMap L (Fv L (F.Λ₂.w n i))).toMonoidHom γ * (F.Λ₂.π n i ^ a i)⁻¹
def gq (n : ℕ) (γ : Lˣ) (P : ArithmeticGroupCohomology.GLa L Rank.r) (a b : Fin (q + q) → ℤ) : ArithmeticGroupCohomology.GLa L Rank.r :=
  rationalToAdelicGL₅ L Rank.r (Matrix.GeneralLinearGroup.scalar (Fin Rank.r) γ) *
    (P * (F.𝒬₂.D n).j (fun i => TameTaylorWilesSystems.diagonalPowerOnSet (F.Λ₂.π n i ^ a i * F.Λ₂.u n i ^ b i) Finset.univ))⁻¹
variable {F}
theorem cmp_sc (γ : Lˣ) (v : Pl L) : localComponentGL v (rationalToAdelicGL₅ L Rank.r (Matrix.GeneralLinearGroup.scalar (Fin Rank.r) γ)) =
    Matrix.GeneralLinearGroup.scalar (Fin Rank.r) (Units.map (algebraMap L (Fv L v)).toMonoidHom γ) :=
  Units.ext (cmp_val γ v)
theorem cmp_at (hg : GeneralLinearGlobalData F.𝒬₂ F.J F.ix₂) (n : ℕ) (γ : Lˣ) (P : ArithmeticGroupCohomology.GLa L Rank.r) (a b : Fin (q + q) → ℤ) (i : Fin (q + q))
    (hP : localComponentGL (F.Λ₂.w n i) P = 1) :
    localComponentGL (F.Λ₂.w n i) (gq F n γ P a b) = TameTaylorWilesSystems.uniformiserDiagonal₂ (tq F n γ a i * (F.Λ₂.u n i ^ b i)⁻¹) (fun _ => 1) := by
  rw [← hg.proj n _ i, gq, map_mul, map_inv, map_mul, (F.𝒬₂.D n).pj, Pi.mul_apply, Pi.inv_apply, Pi.mul_apply,
    hg.proj, hg.proj, hP, one_mul, PhiModuleTheory.DeepUnitScalarComparison.cmp_scal, PhiModuleTheory.DiagonalTwistFactorisation.diagonalPowerOnSet_univ, PhiModuleTheory.DiagonalTwistFactorisation.diagonalPower_one_mul_inv]
  congr 1
  unfold tq
  rw [mul_inv, mul_assoc]
theorem dia_integralGLSubgroup {w : Pl L} (t : (Fv L w)ˣ) (ht : Valued.v (t : Fv L w) = 1) :
    TameTaylorWilesSystems.uniformiserDiagonal₂ t (fun _ : Fin Rank.r => (1 : ℤ)) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin Rank.r) := by
  have e : TameTaylorWilesSystems.uniformiserDiagonal₂ t (fun _ : Fin Rank.r => (1 : ℤ)) = Matrix.GeneralLinearGroup.scalar (Fin Rank.r) t := by
    apply Units.ext; rw [PhiModuleTheory.DiagonalTwistFactorisation.diagonalPow_val]; ext i j; simp [Matrix.scalar_apply]
  rw [e]; exact sc_K t ((UnitaryTraceFormula.UnramifiedReciprocity.norm_one_iff t.ne_zero).2 ht)
theorem scalar_product_mem_level_of_components (hg : GeneralLinearGlobalData F.𝒬₂ F.J F.ix₂) (n : ℕ) (γ : Lˣ) (P : ArithmeticGroupCohomology.GLa L Rank.r) (a : Fin (q + q) → ℤ) (c : Pl L → ℤ)
    (hP : ∀ v, localComponentGL v P = Matrix.GeneralLinearGroup.scalar (Fin Rank.r) (SymplecticTransfer.unif v ^ c v))
    (hc : ∀ i, c (F.Λ₂.w n i) = 0)
    (hJ : ∀ v, v ∉ UnitaryTraceFormula.ovP L l → (∀ i, v ≠ F.Λ₂.w n i) →
      Matrix.GeneralLinearGroup.scalar (Fin Rank.r) (Units.map (algebraMap L (Fv L v)).toMonoidHom γ * (SymplecticTransfer.unif v ^ c v)⁻¹) ∈ F.J v)
    (ht : ∀ i, Valued.v ((tq F n γ a i : (Fv L (F.Λ₂.w n i))ˣ) : Fv L (F.Λ₂.w n i)) = 1) :
    ∃ b, gq F n γ P a b ∈ (F.𝒬₂.D n).lev (NormFunctor.IwahoriPowerSubgroupPi (F.Λ₂.w n) Rank.r (l ^ n)) := by
  have hP1 : ∀ i, localComponentGL (F.Λ₂.w n i) P = 1 := fun i => by rw [hP, hc, zpow_zero, map_one]
  choose b hb using fun i => PhiModuleTheory.DiagonalTwistFactorisation.tw_fac (F.Λ₂.tw n i) (tq F n γ a i) (ht i)
  refine ⟨fun i => (b i : ℤ), ?_, ?_⟩
  · show _ ∈ F.𝒬₂.K
    rw [hg.K]
    simp only [NormFunctor.levelAwayFromPrime, ArithmeticGroupCohomology.prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]
    intro v
    split_ifs with hv
    · exact Subgroup.mem_top _
    · by_cases hΛ : ∃ i, v = F.Λ₂.w n i
      · obtain ⟨i, rfl⟩ := hΛ
        rw [cmp_at hg n γ P a _ i (hP1 i), (hg.off n i).2]
        exact dia_integralGLSubgroup _ (hb i).1
      · simp only [not_exists] at hΛ
        have he : localComponentGL v ((F.𝒬₂.D n).j (fun i => TameTaylorWilesSystems.diagonalPowerOnSet (F.Λ₂.π n i ^ a i * F.Λ₂.u n i ^ (b i : ℤ)) Finset.univ)) = 1 :=
          hg.emb n _ v hΛ
        rw [gq, map_mul, map_inv, map_mul, he, mul_one, hP, cmp_sc, ← map_inv, ← map_mul]
        exact hJ v hv hΛ
  · show _ ∈ Subgroup.comap _ _
    rw [Subgroup.mem_comap]
    intro i _
    rw [hg.proj, cmp_at hg n γ P a _ i (hP1 i)]
    exact PhiModuleTheory.DiagonalTwistFactorisation.dia_mem_iwahoriPowerSubgroup _ _ (hb i).1 (hb i).2
end
end LocalComponentDiagonalMembership
end Classicality
end
end
