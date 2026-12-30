import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Statements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.ScalarComposite
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.BlockCalculus
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.HermitianSplitting
section

open ChangeOfWeight Filter IsLocalRing
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
theorem monoEx_holds (h : T.MonomialModuleProperties) : CentralScalarLimit.MonoEx := by
  intro Rk l _ E L _ _ q U _ _ F Z hF hZ
  have hgood : CompleteLocalCoefficient (OE E) ((PowerSeries.constantCoeff : PowerSeries (OE E) →+* OE E) (PowerSeries.C F.ϖ)) := by
    rw [PowerSeries.constantCoeff_C]
    exact ⟨inferInstance, hF.coefficientConditions.cpl, hF.coefficientConditions.fin, hF.coefficientConditions.irr.not_isUnit, mem_nonZeroDivisors_of_ne_zero hF.coefficientConditions.irr.ne_zero⟩
  exact (h _ (OE E) _ _ (PowerSeries.C F.ϖ) LocalDataAtPrime.deg Z.C Z.𝔟 PowerSeries.constantCoeff hgood).1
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
open ArithmeticGroupCohomology (rationalToAdelicGL₅)
open NormFunctor (IwahoriPowerSubgroupPi)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CentralUnitDefs
open T UnitTorsionStatements
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  (F : UnitaryHeckeFrame l E L q U)
abbrev scE (e : Lˣ) : ArithmeticGroupCohomology.GLq L Rank.r := Matrix.GeneralLinearGroup.scalar (Fin Rank.r) e
def IsDeepRealUnit (e : Lˣ) : Prop :=
  IsCMField.complexConj L e = e ∧ ∀ n, ∃ b : Fin (q + q) → ℤ,
    rationalToAdelicGL₅ L Rank.r (scE e) * ((F.𝒬₂.D n).j fun i => TameTaylorWilesSystems.diagonalPowerOnSet (F.Λ₂.u n i ^ b i) Finset.univ)⁻¹ ∈
      (F.𝒬₂.D n).lev (IwahoriPowerSubgroupPi (F.Λ₂.w n) Rank.r (l ^ n))
def IsCentralUnitDatum (e : Lˣ) (z : ∀ v : F.Lc.dbl.V, (F.Lc.dbl.K v)ˣ) (u : F.Lc.dbl.Emb → (OE E)ˣ) : Prop :=
  (∀ g, Commute (scE e) g) ∧ (∀ g, Commute (F.PG.ι (scE e)) g) ∧ F.PG.ι (scE e) ∈ F.PG.K ∧
    (∀ y : GLLines L Rank.r, scE e • y = y) ∧ ScLim U (fun _ => F.PG.ι (scE e)) z ∧
    (∀ e', algebraMap (OE E) E (u e') = F.Lc.dbl.τ e' (z (F.Lc.dbl.pl e') : F.Lc.dbl.K (F.Lc.dbl.pl e'))) ∧
    (∀ e', u (e', true) = (u (e', false))⁻¹) ∧ (∀ k > 0, (∏ e' ∈ Finset.univ.filter (F.Lc.pl · = F.v₀), u (e', false)) ^ k ≠ 1)
end
def ExistsDeepRealUnit : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∃ (e : Lˣ) (z : ∀ v : F.Lc.dbl.V, (F.Lc.dbl.K v)ˣ)
  (u : F.Lc.dbl.Emb → (OE E)ˣ), IsDeepRealUnit F e ∧ IsCentralUnitDatum F e z u
def CentralOperatorCongrScalar : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → ∀ (e : Lˣ) z u, IsDeepRealUnit F e → IsCentralUnitDatum F e z u →
  ∃ (c : ∀ n, TensorExtensionRing (OE E) (PS E 2) (F.𝒬₂.WeylInvariantLevelRing F.I n)) (ζ : (OE E)ˣ) (r : ℕ) (g : Fin r → ConePolynomialRing F), (∀ i, g i ∈ Gen Φ 𝒢) ∧
    weightSpaceMap Φ (MvPowerSeries.C F.ϖ) ∈ Set.range g ∧ CentralAdjointLimitData l (GLLines L Rank.r) Φ.𝒳₂ F.PG (fun _ => scE e) c ∧
    ∀ i, ∃ y ∈ Ideal.span (Set.range g) ^ i, ∀ᶠ n in (U : Filter ℕ),
      (MvPolynomial.C (c n) : MvPolynomial (IxU Rank.r) _) - weightSpaceMap Φ (MvPowerSeries.C (ζ : OE E)) n - y n = 0
def ExistsDeepRealUnitOfUnitEx : Prop := UnitEx → ExistsDeepRealUnit
def CentralOperatorCongrScalarOf : Prop := CentralElementsAction → CentralOperatorCongrScalar
theorem tpCen_of (h₁ : ExistsDeepRealUnit) (h₂ : CentralOperatorCongrScalar) : RealUnitCentralScalar := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hZb 𝒢 h𝒢 o Φ hΦ
  obtain ⟨e, z, u, hd, hu⟩ := h₁ l E L q U F Z hF hZ hZb 𝒢 h𝒢
  obtain ⟨c, ζ, r, g, hg, hϖ, hc, hy⟩ := h₂ l E L q U F Z hF hZ hZb 𝒢 h𝒢 o Φ hΦ e z u hd hu
  exact ⟨scE e, c, ζ, z, u, r, g, hg, hϖ, hc, hu.2.2.2.2.1, hu.2.2.2.2.2.1, hu.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2, hy⟩
end CentralUnitDefs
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
namespace CentralUnitOperatorDefs
open T UnitTorsionStatements CentralUnitDefs
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {F : UnitaryHeckeFrame l E L q U} (Z : TwistedFamilyData F)
def IsInvariantUnitProduct (b : Fin (q + q) → ℤ) (n : ℕ) (c' : F.𝒬₂.WeylInvariantLevelRing F.I n) : Prop :=
  ∃ v : PlaceRankIndex (q + q) Rank.r → (F.𝒬₂.R F.I n)ˣ, (∀ z, (v z : F.𝒬₂.R F.I n) = 1 + F.𝒬₂.P F.I (fun _ : Fin 1 => F.ϖ) Z.c₂ n z) ∧
    InvariantRing.val _ _ c' = ((∏ z, v z ^ b z.1 : (F.𝒬₂.R F.I n)ˣ) : F.𝒬₂.R F.I n)
end
def RealUnitActsAsInvariantProd : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok → ∀ (e : Lˣ) z u, IsDeepRealUnit F e → IsCentralUnitDatum F e z u →
  ∃ (b : ℕ → Fin (q + q) → ℤ) (c' : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n), (∀ n, IsInvariantUnitProduct Z (b n) n (c' n)) ∧
    CentralAdjointLimitData l (GLLines L Rank.r) Φ.𝒳₂ F.PG (fun _ => scE e) (fun n => TensorExtensionRing.inl _ _ _ (c' n))
def InvariantProdCongrScalar : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ o (Φ : PowerSeriesCellFamily Z o), Φ.Ok →
  ∀ (b : ℕ → Fin (q + q) → ℤ) (c' : ∀ n, F.𝒬₂.WeylInvariantLevelRing F.I n), (∀ n, IsInvariantUnitProduct Z (b n) n (c' n)) →
  ∃ (ζ : (OE E)ˣ) (r : ℕ) (g : Fin r → ConePolynomialRing F), (∀ i, g i ∈ Gen Φ 𝒢) ∧ weightSpaceMap Φ (MvPowerSeries.C F.ϖ) ∈ Set.range g ∧
    ∀ i, ∃ y ∈ Ideal.span (Set.range g) ^ i, ∀ᶠ n in (U : Filter ℕ),
      (MvPolynomial.C (TensorExtensionRing.inl _ _ _ (c' n)) : MvPolynomial (IxU Rank.r) _) - weightSpaceMap Φ (MvPowerSeries.C (ζ : OE E)) n - y n = 0
def RealUnitActsAsInvariantProdOf : Prop := CentralElementsAction → RealUnitActsAsInvariantProd
theorem centralOperatorCongrScalar_of (h₁ : RealUnitActsAsInvariantProd) (h₂ : InvariantProdCongrScalar) : CentralOperatorCongrScalar := by
  intro _ l _ E L _ _ q U _ _ F Z hF hZ hZb 𝒢 h𝒢 o Φ hΦ e z u hd hu
  obtain ⟨b, c', hb, hc⟩ := h₁ l E L q U F Z hF hZ hZb 𝒢 h𝒢 o Φ hΦ e z u hd hu
  obtain ⟨ζ, r, g, hg, hϖ, hy⟩ := h₂ l E L q U F Z hF hZ hZb 𝒢 h𝒢 o Φ hΦ b c' hb
  exact ⟨fun n => TensorExtensionRing.inl _ _ _ (c' n), ζ, r, g, hg, hϖ, hc, hy⟩
theorem centralOperatorCongrScalarOf_of (h₁ : RealUnitActsAsInvariantProdOf) (h₂ : InvariantProdCongrScalar) : CentralOperatorCongrScalarOf := fun hc => centralOperatorCongrScalar_of (h₁ hc) h₂
end CentralUnitOperatorDefs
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
namespace ProductCongruenceModIdeal
theorem fst_smul {q N : ℕ} (w : NormFunctor.WQ q N) (z : PlaceRankIndex q N) : (w • z).1 = z.1 := by
  obtain ⟨i, a⟩ := z; rfl
theorem inv_prod {R : Type} [CommRing R] {Q m : ℕ} [MulSemiringAction (NormFunctor.WQ Q m) R] (v : PlaceRankIndex Q m → Rˣ) (b : Fin Q → ℤ)
    (hv : ∀ (w : NormFunctor.WQ Q m) z, w • (v z : R) = v (w • z)) (w : NormFunctor.WQ Q m) :
    w • ((∏ z, v z ^ b z.1 : Rˣ) : R) = ((∏ z, v z ^ b z.1 : Rˣ) : R) := by
  have h1 : ∀ z, Units.map (MulSemiringAction.toRingHom (NormFunctor.WQ Q m) R w).toMonoidHom (v z) = v (w • z) :=
    fun z => Units.ext (hv w z)
  show ((Units.map (MulSemiringAction.toRingHom (NormFunctor.WQ Q m) R w).toMonoidHom (∏ z, v z ^ b z.1) : Rˣ) : R) = _
  rw [map_prod]
  simp only [map_zpow, h1]
  congr 1
  exact Fintype.prod_equiv (MulAction.toPerm w) _ _ fun z => by simp [fst_smul]
theorem quo_zero {A R Γ : Type} [CommRing A] [CommRing R] [Group Γ] (C G : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (I : Ideal R)
    (h : G = C ⋙ idealQuotientRepFunctor I) (X : ModuleCat.{0} A) (x : (G.obj X).V) (r : R) (hr : r ∈ I) : r • x = 0 := by
  subst h
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (Submodule.Quotient.mk_eq_zero (I • ⊤ : Submodule R (C.obj X).V) (x := r • y)).2 (Submodule.smul_mem_smul hr trivial)
theorem prod_sub_mem {R ι : Type} [CommRing R] [Fintype ι] (I : Ideal R) (v δ : ι → Rˣ) (hv : ∀ z, (v z : R) - δ z ∈ I)
    (b : ι → ℤ) : ((∏ z, v z ^ b z : Rˣ) : R) - ((∏ z, δ z ^ b z : Rˣ) : R) ∈ I := by
  rw [← Ideal.Quotient.eq]
  have h : ∀ z, Units.map (Ideal.Quotient.mk I : R →* R ⧸ I) (v z) = Units.map (Ideal.Quotient.mk I : R →* R ⧸ I) (δ z) :=
    fun z => Units.ext (Ideal.Quotient.eq.2 (hv z))
  have h2 : Units.map (Ideal.Quotient.mk I : R →* R ⧸ I) (∏ z, v z ^ b z) =
      Units.map (Ideal.Quotient.mk I : R →* R ⧸ I) (∏ z, δ z ^ b z) := by
    simp only [map_prod, map_zpow, h]
  exact congrArg (fun x : (R ⧸ I)ˣ => (x : R ⧸ I)) h2
end ProductCongruenceModIdeal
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
namespace RealUnitInvariantAction
open ProductCongruenceModIdeal
open UnitTorsionStatements CentralUnitDefs CentralUnitOperatorDefs in
set_option maxHeartbeats 1000000 in
theorem realUnitActsAsInvariantProd_of : RealUnitActsAsInvariantProdOf := by
  intro hC _ l _ E L _ _ q U _ _ F Z hF hZ hZb 𝒢 h𝒢 o Φ hΦ e z u hd hu
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer F.ϖ).mp hF.coefficientConditions.irr
  have hl : ((l : ℕ) : OE E) ∈ F.I := by
    show _ ∈ Ideal.span {F.ϖ}
    rw [← hmax]; exact hF.coefficientConditions.pm
  choose b hb using hd.2
  have hcq := fun n => hC L Rank.r l (q + q) 1 U F.Λ₂ F.𝒬₂ F.J F.S F.ix₂ (OE E) (OE E) (F.Lc.dbl.G Rank.r)
    (IxG F.Lc.V Rank.r) F.I (fun _ => F.ϖ) Z.c₂ Z.Pk₂ F.PG F.Gl.jG (by have := hF.two; omega) hF.generalLinearData hF.lev.good hF.generalLinearAtP₂
    (fun _ => Ideal.mem_span_singleton_self _) hl n e [] 0 (b n) (by simp) (by simpa using hb n)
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
  refine ⟨b, c', fun n => ⟨v n, hv n, rfl⟩, ⟨fun n g => hu.1 g, fun n g => hu.2.1 g, fun n => hu.2.2.1, fun n y => hu.2.2.2.1 y, ?_⟩⟩
  have hmem : ∀ n, InvariantRing.val _ _ (c' n) - InvariantRing.val _ _ (c₀ n) ∈
      NormFunctor.diamondEliminationIdeal (F.𝒬₂.δ F.I n) (F.𝒬₂.P F.I (fun _ : Fin 1 => F.ϖ) Z.c₂ n) := by
    intro n
    have hc' : InvariantRing.val _ _ (c' n) = ((∏ zz, v n zz ^ b n zz.1 : (F.𝒬₂.R F.I n)ˣ) : F.𝒬₂.R F.I n) := rfl
    have hc0 : InvariantRing.val _ _ (c₀ n) = ((∏ zz, F.𝒬₂.δ F.I n zz ^ b n zz.1 : (F.𝒬₂.R F.I n)ˣ) : F.𝒬₂.R F.I n) := by
      rw [hc₀ n]
      simp only [List.map_nil, List.prod_nil, one_mul, Pi.zero_apply, zpow_zero]
    rw [hc', hc0]
    refine prod_sub_mem _ (v n) (F.𝒬₂.δ F.I n) (fun zz => ?_) (fun zz => b n zz.1)
    have h4 : (v n zz : F.𝒬₂.R F.I n) - F.𝒬₂.δ F.I n zz =
        -((F.𝒬₂.δ F.I n zz : F.𝒬₂.R F.I n) - 1 - F.𝒬₂.P F.I (fun _ : Fin 1 => F.ϖ) Z.c₂ n zz) := by
      rw [hv]; ring
    rw [h4]
    exact (Ideal.neg_mem_iff _).2 (Ideal.subset_span ⟨zz, rfl⟩)
  have key : ∀ n (X : ModuleCat.{0} (OE E)) (w : ((Z.Pk₂.𝒟.F n).obj X).V),
      c' n • ((Z.Pk₂.𝒟.F n).obj X).ρ (scE e) w = w := by
    intro n X w
    apply Z.Pk₂.hD.inj n X
    have h1 := Z.Pk₂.hD.lin n X (c₀ n) (((Z.Pk₂.𝒟.F n).obj X).ρ (scE e) w)
    have h2 := Z.Pk₂.hD.lin n X (c' n) (((Z.Pk₂.𝒟.F n).obj X).ρ (scE e) w)
    rw [hop n X w] at h1
    rw [h2]
    conv_rhs => rw [h1]
    rw [← sub_eq_zero, ← sub_smul]
    exact quo_zero _ _ _ (Z.Pk₂.hE.F n) X _ _ (hmem n)
  intro n M _ _ x
  apply (hΦ.ex₂.2.1 n _).1
  rw [hΦ.ex₂.1.lin, hΦ.ex₂.1.act]
  exact key n _ _
end RealUnitInvariantAction
end Classicality
end
end
section

namespace Classicality
theorem realUnitCentralScalarOfInputs_holds (h₁ : CentralUnitDefs.ExistsDeepRealUnitOfUnitEx) (h₃ : CentralUnitOperatorDefs.InvariantProdCongrScalar) : UnitTorsionStatements.RealUnitCentralScalarOfInputs :=
  fun hc hu => CentralUnitDefs.tpCen_of (h₁ hu) (CentralUnitOperatorDefs.centralOperatorCongrScalarOf_of RealUnitInvariantAction.realUnitActsAsInvariantProd_of h₃ hc)
end Classicality
end
section

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (rationalToAdelicGL₅ prodGL)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace RealUnitChoiceDefs
open T UnitTorsionStatements CentralUnitDefs
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  (F : UnitaryHeckeFrame l E L q U)
def IsRealLevelUnitInfiniteNorm (e : Lˣ) : Prop :=
  IsCMField.complexConj L e = e ∧ rationalToAdelicGL₅ L Rank.r (scE e) ∈ prodGL F.J ∧
    (∀ w : AdelicSymplecticBasics.Pl L, Valued.v (algebraMap L (AdelicSymplecticBasics.Fv L w) e) = 1) ∧
    ∀ k > 0, (Algebra.norm ℚ_[l] ((F.κ F.v₀).symm (algebraMap L (AdelicSymplecticBasics.Fv L (F.pv F.v₀)) e))) ^ k ≠ 1
end
def ExistsRealLevelUnit : Prop := UnitEx → ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∃ e : Lˣ, IsRealLevelUnitInfiniteNorm F e
def RealLevelUnitIsDeep : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ e : Lˣ, IsRealLevelUnitInfiniteNorm F e → IsDeepRealUnit F e
def RealLevelUnitGroupData : Prop := ForallBoundedGaloisData fun l _ E L _ _ q U _ _ F Z 𝒢 => ∀ e : Lˣ, IsRealLevelUnitInfiniteNorm F e → ∃ z u, IsCentralUnitDatum F e z u
theorem existsDeepRealUnitOfUnitEx_of (h₁ : ExistsRealLevelUnit) (h₂ : RealLevelUnitIsDeep) (h₃ : RealLevelUnitGroupData) : ExistsDeepRealUnitOfUnitEx := by
  intro hU _ l _ E L _ _ q U _ _ F Z hF hZ hZb 𝒢 h𝒢
  obtain ⟨e, he⟩ := h₁ hU l E L q U F Z hF hZ hZb 𝒢 h𝒢
  obtain ⟨z, u, hu⟩ := h₃ l E L q U F Z hF hZ hZb 𝒢 h𝒢 e he
  exact ⟨e, z, u, h₂ l E L q U F Z hF hZ hZb 𝒢 h𝒢 e he, hu⟩
end RealUnitChoiceDefs
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField
open CharactersWithLocalConditions (Fld)
open LocalLiftingRing (Cf OE)
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (rationalToAdelicGL₅ prodGL localComponentGL)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ScalarUnitMatrixComponents
open T UnitTorsionStatements CentralUnitDefs RealUnitChoiceDefs
section
set_option linter.unusedSectionVars false
variable [Rank] {L : Fld} [NumberField L] [IsCMField L]
theorem val_scE_eq_scalar (e : Lˣ) : (scE e : ArithmeticGroupCohomology.GLq L Rank.r).val = Matrix.scalar _ (e : L) := rfl
theorem scalar_commute₂ (e : Lˣ) (g : ArithmeticGroupCohomology.GLq L Rank.r) : Commute (scE e) g :=
  Units.ext ((Matrix.scalar_commute (e : L) (Commute.all _) g.val))
theorem rat_val (e : Lˣ) : (rationalToAdelicGL₅ L Rank.r (scE e)).val = Matrix.scalar _ (algebraMap L (AutomorphicRepresentationsGL.FiniteAdeles₄ L) e) := by
  refine Matrix.ext fun i j => ?_
  show algebraMap L (AutomorphicRepresentationsGL.FiniteAdeles₄ L) ((scE e : ArithmeticGroupCohomology.GLq L Rank.r).val i j) = _
  rw [val_scE_eq_scalar, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]; split_ifs <;> simp only [map_zero]
theorem rat_comm (e : Lˣ) (g : ArithmeticGroupCohomology.GLa L Rank.r) : Commute (rationalToAdelicGL₅ L Rank.r (scE e)) g :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, rat_val]; exact Matrix.scalar_commute _ (Commute.all _) g.val)
theorem algebraMap_integers_injective₂ {l : ℕ} [Fact l.Prime] (E : Cf l) : Function.Injective (algebraMap (OE E) E) :=
  fun a b h => Subtype.ext (congrArg (fun x : E => (x : AutomorphyLiftingStatement.Ql l)) h)
theorem cmp_val (e : Lˣ) (w : AdelicSymplecticBasics.Pl L) : (localComponentGL w (rationalToAdelicGL₅ L Rank.r (scE e))).val = Matrix.scalar _ (algebraMap L (AdelicSymplecticBasics.Fv L w) e) := by
  refine Matrix.ext fun i j => ?_
  show AutomorphicRepresentationsGL.ev w ((rationalToAdelicGL₅ L Rank.r (scE e)).val i j) = _
  rw [rat_val, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]; split_ifs <;> rfl
theorem inv_rat (e : Lˣ) : (rationalToAdelicGL₅ L Rank.r (scE e))⁻¹ = rationalToAdelicGL₅ L Rank.r (scE e⁻¹) := by
  rw [← map_inv]; congr 1
theorem star_inv (e : Lˣ) (he : IsCMField.complexConj L e = e) : star ((e⁻¹ : Lˣ) : L) = ((e⁻¹ : Lˣ) : L) := by
  show IsCMField.complexConj L _ = _
  rw [Units.val_inv_eq_inv_val, map_inv₀, he]
variable {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E] {Lc : LocalDataAtPrime l O E}
  {pv : Lc.V → AdelicSymplecticBasics.Pl L} {κ : ∀ v, Lc.K v ≃+* AdelicSymplecticBasics.Fv L (pv v)} (𝒢 : Glob Lc pv κ)
theorem jG_ratGL_scE_false (e : Lˣ) (v : Lc.V) : (𝒢.jG (rationalToAdelicGL₅ L Rank.r (scE e)) (v, false)).val =
    Matrix.scalar (Fin Rank.r) ((κ v).symm (algebraMap L _ (e : L))) := Matrix.ext fun i j => by
  rw [UnitaryCusps.SiegelParabolicBlockCalculus.leviComponent_false_apply, cmp_val, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  split_ifs <;> simp
theorem jG_ratGL_scE_true (e : Lˣ) (he : IsCMField.complexConj L e = e) (v : Lc.V) : (𝒢.jG (rationalToAdelicGL₅ L Rank.r (scE e)) (v, true)).val =
    Matrix.scalar (Fin Rank.r) ((κ v).symm (algebraMap L _ ((e⁻¹ : Lˣ) : L))) := Matrix.ext fun i j => by
  apply (κ v).injective
  rw [UnitaryCusps.SiegelParabolicBlockCalculus.map_leviComponent_true_apply, inv_rat, cmp_val, Matrix.scalar_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp only [if_true, RingEquiv.apply_symm_apply]
    have := AutomorphicCohomology.IntegralHermitianFactorization.cL_alg (UnitaryLift.conjPlace_conjPlace₆ (pv v)) ((e⁻¹ : Lˣ) : L)
    rw [star_inv e he] at this; exact this
  · have h' : ¬ j.rev = i.rev := fun h'' => h (Fin.rev_inj.1 h'').symm
    rw [if_neg h, if_neg h', map_zero, map_zero]
end
end ScalarUnitMatrixComponents
end Classicality
end
end
