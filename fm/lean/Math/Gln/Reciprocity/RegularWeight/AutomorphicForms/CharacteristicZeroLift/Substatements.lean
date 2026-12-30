import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ConjugatePlaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.HermitianSplitting
section
open scoped NumberField Matrix Classical TensorProduct
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (Hcs Kills powerTorsionSubmodule unitaryIsotropicSubspaces)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace LiftingSubstatements
variable [Rank]
def GenericElementSupportOffS : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S : Finset (Pl E)),
  ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn E ℓ → ∀ (J : LocalLevelFamily E)
    (a : (unitaryLevelAwayFrom (Ol p) S J).Act (WeightedShifting.HeckeRingUnitaryAwayS p (2 * Rank.r) S)), (∀ w, cP w ∈ S ↔ w ∈ S) →
    (∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S, LocOp a x.1.1 (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin (2 * Rank.r)))
      (UnitaryTraceFormula.tk x.1.1 (2 * Rank.r) x.2)) (MvPolynomial.X x)) →
    IsGen a ℓ (WeightedShifting.gen p (2 * Rank.r) S ℓ) ∧ IsSupportedAwayFrom a S
def CoefficientsContinuousFreeFinite : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (S₀ : Finset (Pl E)) (J : LocalLevelFamily E) (k r₀ : ℕ)
  (w₀ : Pl E) (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) X (lam' : unitaryCongruenceSubgroup₂ S₀ J →* Multiplicative (ZMod (p ^ k)))
  (ρ : Representation (Ol p) (unitaryCongruenceSubgroup₂ S₀ J) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k))),
  w₀ ∈ UnitaryTraceFormula.ovP E p → IsCuspidalType p k r₀ (J w₀) lam X → (∀ γ h, lam' γ = lam ⟨unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ E γ.1), h⟩) → WeightedShifting.IsARep p k lam' ρ →
  IsPadicallyContinuous p ρ ∧ Module.Free (Ol p) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) ∧ Module.Finite (Ol p) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k))
def CharacterDecompositionWeightZero : Prop := IntegralDuality.UnitarySPartExists → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime]
  (S : Finset (Pl E)) (J : LocalLevelFamily E) (ι : Ql p ≃+* ℂ) (k r₀ : ℕ) (w₀ : Pl E) (lam : J w₀ →* Multiplicative (ZMod (p ^ k))) X
  (lam' : unitaryCongruenceSubgroup₂ S J →* Multiplicative (ZMod (p ^ k))) (ρ : Representation (Ol p) (unitaryCongruenceSubgroup₂ S J) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k))),
  LevelShape p S S J → w₀ ∈ UnitaryTraceFormula.ovP E p → IsCuspidalType p k r₀ (J w₀) lam X →
  (∀ x ∈ J w₀, ∀ j, IsLocalUnitaryEmbedding w₀ j → unitaryLocalComponent (cP w₀) (j x) ∈ J (cP w₀)) →
  (∀ γ h, lam' γ = lam ⟨unitaryLocalComponent w₀ (rationalToAdelicUnitary₂ E γ.1), h⟩) → WeightedShifting.IsARep p k lam' ρ →
  ∃ (I : Type) (_ : Fintype I) (l : I → UnitaryWeight E) (L : I → Level ℂ (UUa E))
    (u : ∀ i, ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k) →ₛₗ[toC ι] ((∀ c, Fin ((l i).d c)) → ℂ)), SupercuspidalTypeDecomposition ι S ρ I l L u ∧ ∀ i, (l i).a = 0
def IsotypicEqSphericalOffS : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (S : Finset (Pl E)) (J : LocalLevelFamily E) (L : Level ℂ (UUa E)) (w : Pl E)
  (e : GLv (Fin (2 * Rank.r)) w →* UUa E) (σ : Rp (GLv (Fin (2 * Rank.r)) w)) (y : σ.Y),
  UnitaryProductLevel L S → L.K = unitaryProductLevel₂ J → (∀ v ∉ S, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * Rank.r))) → (∀ v, cP v ∈ S ↔ v ∈ S) → w ∉ S → cP w ≠ w →
  IsLocalUnitaryEmbedding w e → IsoAt L e σ y → ∀ z ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)), σ.π z y = y
def GaloisPointOfCuspForm : Prop := UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms → ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld)
  (S : Finset (Pl E)) (Pi : Cusp E (Fin (2 * Rank.r))), UnitaryTraceFormula.ovP E p ⊆ S → UnitaryTraceFormula.Coh 0 Pi → UnitaryTraceFormula.SphIn Pi → (∀ w ∉ S, (Pi.loc w).Sph) →
  ∃ x : WeightedShifting.GPt p ι E₀ (2 * Rank.r) S, ∀ (i : UnitaryTraceFormula.Ix (2 * Rank.r) S) (y : (Pi.loc i.1.1).Y),
    (∀ z ∈ SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin (2 * Rank.r)), (Pi.loc i.1.1).π z y = y) →
    (Pi.loc i.1.1).π.asAlgebraHom (zC ι (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin (2 * Rank.r)))
      (UnitaryTraceFormula.tk i.1.1 (2 * Rank.r) i.2))) y = toC ι (x.b i) • y
end LiftingSubstatements
end AutomorphicCohomology
end
end
section
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql Rep)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace EigenvalueIntegralityStatement
def FrobeniusCharpolyIntegrality : Prop := ∀ (E : Fld) [NumberField E] [IsCMField E] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (N : ℕ) (r : Rep N (Ol p))
  (w : Pl E) (s : Multiset ℂ), w ∉ UnitaryTraceFormula.ovP E p → s.card = N → (∀ v : UnitarySimilitudeShimura.Over E w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι E v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial N w s)) →
  ∀ k ≤ N, ∃ b : Ol p, ι (b : Ql p) = UnitaryTraceFormula.ev w N k s
end EigenvalueIntegralityStatement
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical TensorProduct
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (Hcs Kills powerTorsionSubmodule unitaryIsotropicSubspaces)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace ComplexLiftAssembly
open LiftingSubstatements
variable [Rank]
theorem eval2_toC_eq_zero_of_eval_eq_zero {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {S : Finset (Pl E)}
    (b : UnitaryTraceFormula.Ix (2 * Rank.r) S → Ol p) (Q : WeightedShifting.HeckeRingUnitaryAwayS p (2 * Rank.r) S) (h : MvPolynomial.eval b Q = 0) :
    MvPolynomial.eval₂ (toC ι) (fun x => toC ι (b x)) Q = 0 := by
  have := MvPolynomial.eval₂_comp_left (toC ι) (RingHom.id _) b Q
  simp only [RingHom.comp_id] at this
  rw [show (fun x => toC ι (b x)) = toC ι ∘ b from rfl, ← this]
  change toC ι (MvPolynomial.eval b Q) = 0
  rw [h, map_zero]
set_option maxHeartbeats 1000000 in
theorem liftCOf_of (hG : GenericElementSupportOffS) (hA : CoefficientsContinuousFreeFinite) (hD : CharacterDecompositionWeightZero) (hI : IsotypicEqSphericalOffS) (hP : GaloisPointOfCuspForm) : LiftCOf := by
  intro hVO hLG hGal hPart hLoc d
  obtain ⟨N₁, hN⟩ := hVO d
  obtain ⟨N₂, hN₂⟩ := hLG d
  refine ⟨N₁, ?_⟩
  intro E _ _ p _ S J₀ hcard hIQ hBs
  obtain ⟨bad₁, hb₁⟩ := hN E p S J₀ hcard hIQ hBs
  obtain ⟨bad₂, hb₂⟩ := hN₂ E p S J₀ hcard hIQ hBs
  obtain ⟨bad₃, hb₃⟩ := hG E p S
  refine ⟨bad₁ ∪ bad₂ ∪ bad₃, ?_⟩
  intro ℓ hℓ hbad hspl S₀ J hshp hJ₀ hS ι E₀ k r₀ w₀ lam X lam' ρ a hw₀ hfsp hcj hlam hrep hX
  subst hS
  have hb1 : ℓ ∉ bad₁ := fun h => hbad (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hb2 : ℓ ∉ bad₂ := fun h => hbad (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hb3 : ℓ ∉ bad₃ := fun h => hbad (Finset.mem_union_right _ h)
  have hgen := hb₃ ℓ hℓ hb3 hspl J a hshp.cj hX
  obtain ⟨hPA, hFr, hFin⟩ := hA E p S₀ J k r₀ w₀ lam X lam' ρ hw₀ hfsp hlam hrep
  have hD' := hD hPart hLoc E p S₀ J ι k r₀ w₀ lam X lam' ρ hshp hw₀ hfsp hcj hlam hrep
  obtain ⟨I, hIf, hD''⟩ := hD'
  obtain ⟨l, L, u, hdl⟩ := hD''
  obtain ⟨hdec, hl0⟩ := hdl
  have hvo := hb₁ ℓ hℓ hb1 hspl S₀ J hshp hJ₀ (WeightedShifting.HeckeRingUnitaryAwayS p (2 * Rank.r) S₀) (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) a ρ
    (WeightedShifting.gen p (2 * Rank.r) S₀ ℓ) hgen.1 hPA hFr hFin
  have hlg := hb₂ ℓ hℓ hb2 hspl S₀ J hshp hJ₀ ι (WeightedShifting.HeckeRingUnitaryAwayS p (2 * Rank.r) S₀)
    (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) a ρ (WeightedShifting.gen p (2 * Rank.r) S₀ ℓ) I l L u hgen.1 hgen.2 hPA hFr hFin hdec
  beta_reduce at hlg
  obtain ⟨m, hlg'⟩ := hlg
  obtain ⟨i, hlg''⟩ := hlg'
  obtain ⟨Pi, hlg'''⟩ := hlg''
  obtain ⟨hPi, hmain⟩ := hlg'''
  have hcoh : ∀ j, UnitaryTraceFormula.Coh 0 (Pi j) := fun j => by
    have h1 := (hPi j).1
    rwa [hl0 (i j)] at h1
  have hpt : ∀ j, ∃ x : WeightedShifting.GPt p ι E₀ (2 * Rank.r) S₀, ∀ (i' : UnitaryTraceFormula.Ix (2 * Rank.r) S₀) (y : ((Pi j).loc i'.1.1).Y),
      (∀ z ∈ SymplecticTransfer.IntegralGLSubgroup i'.1.1 (Fin (2 * Rank.r)), ((Pi j).loc i'.1.1).π z y = y) →
      ((Pi j).loc i'.1.1).π.asAlgebraHom (zC ι (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup i'.1.1 (Fin (2 * Rank.r)))
        (UnitaryTraceFormula.tk i'.1.1 (2 * Rank.r) i'.2))) y = toC ι (x.b i') • y := fun j =>
    hP hGal E p ι E₀ S₀ (Pi j) hshp.ov (hcoh j) (hPi j).2.1 (hPi j).2.2.1
  choose x hx using hpt
  refine ⟨m, x, ?_, ?_, ?_⟩
  rotate_left
  · exact hvo.2.1
  · exact hvo.2.2
  intro Q hQ y
  have h1 : ∀ x' : UnitaryTraceFormula.Ix (2 * Rank.r) S₀, x'.1.1 ∉ S₀ ∧ LocOp a x'.1.1 (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _)
      (SymplecticTransfer.IntegralGLSubgroup x'.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk x'.1.1 (2 * Rank.r) x'.2)) (MvPolynomial.X x') := fun x' => ⟨x'.1.2.1, hX x'⟩
  have h3 : ∀ j, MvPolynomial.eval₂ (toC ι) (fun x' => toC ι ((x j).b x')) Q = 0 := fun j =>
    eval2_toC_eq_zero_of_eval_eq_zero ι (x j).b Q (RingHom.mem_ker.mp ((Ideal.mem_iInf.mp hQ) j))
  have h2 : ∀ j (x' : UnitaryTraceFormula.Ix (2 * Rank.r) S₀) e (y' : ((Pi j).loc x'.1.1).Y), IsLocalUnitaryEmbedding x'.1.1 e →
      IsoAt (L (i j)) e ((Pi j).loc x'.1.1) y' → ((Pi j).loc x'.1.1).π.asAlgebraHom (zC ι (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _)
      (SymplecticTransfer.IntegralGLSubgroup x'.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk x'.1.1 (2 * Rank.r) x'.2))) y' = toC ι ((x j).b x') • y' :=
    fun j x' e y' hloc hiso => hx j x' y' (hI E S₀ J (L (i j)) x'.1.1 e _ y' (hdec.lev (i j)).1 (hdec.K (i j))
      hshp.off hshp.cj x'.1.2.1 x'.1.2.2 hloc hiso)
  have hm := hmain (UnitaryTraceFormula.Ix (2 * Rank.r) S₀) MvPolynomial.X (fun x' => x'.1.1)
    (fun x' => ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x'.1.1 (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk x'.1.1 (2 * Rank.r) x'.2))
    (fun j x' => toC ι ((x j).b x')) Q h1 h2 h3 y
  rwa [MvPolynomial.aeval_X_left_apply] at hm
end ComplexLiftAssembly
end AutomorphicCohomology
end
end
section
open scoped NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PadicCoefficientRing
variable [Rank]
theorem monic_A (p k : ℕ) [Fact p.Prime] :
    (∑ i ∈ Finset.range (p ^ k), Polynomial.X ^ i : Polynomial (Ol p)).Monic :=
  Polynomial.monic_geom_sum_X (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
theorem coefficientsContinuousFreeFinite_holds : LiftingSubstatements.CoefficientsContinuousFreeFinite := by
  intro E _ _ p _ S₀ J k r₀ w₀ lam X lam' ρ hw₀ hfsp hlam hrep
  refine ⟨?_, ?_, ?_⟩
  · intro s
    obtain ⟨r₁, hr₁⟩ := hfsp.deep
    refine ⟨r₁, fun γ hγ v => ⟨0, ?_⟩⟩
    obtain ⟨h, hl⟩ := hr₁ _ (hγ w₀ hw₀)
    have h1 : lam' γ = 1 := (hlam γ h).trans hl
    rw [hrep γ v, h1]
    simp
  · exact Module.Free.of_basis (AdjoinRoot.powerBasis' (monic_A p k)).basis
  · exact Module.Finite.of_basis (AdjoinRoot.powerBasis' (monic_A p k)).basis
end PadicCoefficientRing
end AutomorphicCohomology
end
end
section
open scoped NumberField
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (Level)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace GenericElementExistence₂
variable [Rank]
section sup
variable {E : Fld} [NumberField E] [IsCMField E] {Λ : Type} [CommRing Λ] (S : Finset (Pl E))
def Good (x : MonoidAlgebra Λ (UUa E)) : Prop := ∀ g ∈ x.coeff.support, ∀ w ∈ S, unitaryLocalComponent w g = 1
variable {S}
theorem good_add {x y : MonoidAlgebra Λ (UUa E)} (hx : Good S x) (hy : Good S y) : Good S (x + y) := by
  classical
  intro g hg w hw
  rw [MonoidAlgebra.coeff_add] at hg
  rcases Finset.mem_union.mp (Finsupp.support_add hg) with h | h
  exacts [hx g h w hw, hy g h w hw]
theorem good_mul {x y : MonoidAlgebra Λ (UUa E)} (hx : Good S x) (hy : Good S y) : Good S (x * y) := by
  classical
  intro g hg w hw
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset x y hg)
  rw [map_mul, hx a ha w hw, hy b hb w hw, mul_one]
theorem good_alg (c : Λ) : Good S (algebraMap Λ (MonoidAlgebra Λ (UUa E)) c) := by
  classical
  intro g hg w hw
  rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, MonoidAlgebra.coeff_single] at hg
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hg), map_one]
theorem good_map {w : Pl E} {j : GLv (Fin (2 * Rank.r)) w →* UUa E} (hj : IsLocalUnitaryEmbedding w j) (hw : w ∉ S)
    (hcw : cP w ∉ S) (z : MonoidAlgebra Λ (GLv (Fin (2 * Rank.r)) w)) : Good S (MonoidAlgebra.mapDomain j z) := by
  classical
  intro g hg v hv
  have hg' : g ∈ (Finsupp.mapDomain j z.coeff).support := hg
  obtain ⟨h, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hg')
  exact hj.other h v (fun e => hw (e ▸ hv)) (fun e => hcw (e ▸ hv))
end sup
section gen
variable {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] {S : Finset (Pl E)} {J : LocalLevelFamily E}
  (a : (unitaryLevelAwayFrom (Ol p) S J).Act (WeightedShifting.HeckeRingUnitaryAwayS p (2 * Rank.r) S))
theorem off_all (hcj : ∀ w, cP w ∈ S ↔ w ∈ S)
    (hX : ∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S, LocOp a x.1.1 (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin (2 * Rank.r)))
      (UnitaryTraceFormula.tk x.1.1 (2 * Rank.r) x.2)) (MvPolynomial.X x)) : IsSupportedAwayFrom a S := by
  intro t
  refine MvPolynomial.induction_on (motive := fun t => ∃ x, a.op t - x ∈ (unitaryLevelAwayFrom (Ol p) S J).ideal ∧ Good S x) t ?_ ?_ ?_
  · intro c
    refine ⟨algebraMap (Ol p) _ c, ?_, good_alg c⟩
    rw [← MvPolynomial.algebraMap_eq]
    exact a.alg c
  · intro s t hs ht
    obtain ⟨x, hx, gx⟩ := hs
    obtain ⟨y, hy, gy⟩ := ht
    refine ⟨x + y, ?_, good_add gx gy⟩
    have e : a.op (s + t) - (x + y) = (a.op (s + t) - (a.op s + a.op t)) + ((a.op s - x) + (a.op t - y)) := by abel
    rw [e]
    exact Ideal.add_mem _ (a.add s t) (Ideal.add_mem _ hx hy)
  · intro s n hs
    obtain ⟨x, hx, gx⟩ := hs
    obtain ⟨hc, j, hj, hy⟩ := hX n
    refine ⟨x * MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup n.1.1 (Fin (2 * Rank.r)))
      (UnitaryTraceFormula.tk n.1.1 (2 * Rank.r) n.2)), ?_, good_mul gx (good_map hj n.1.2.1 (fun h => n.1.2.1 ((hcj _).mp h)) _)⟩
    have hk : ∀ z ∈ (unitaryLevelAwayFrom (Ol p) S J).ideal, z * a.op (MvPolynomial.X n) ∈ (unitaryLevelAwayFrom (Ol p) S J).ideal :=
      fun z hz => a.mem _ z hz
    have e : ∀ y : MonoidAlgebra (Ol p) (UUa E), a.op (s * MvPolynomial.X n) - x * y =
        (a.op (s * MvPolynomial.X n) - a.op s * a.op (MvPolynomial.X n)) +
        ((a.op s - x) * a.op (MvPolynomial.X n) + x * (a.op (MvPolynomial.X n) - y)) := fun y => by noncomm_ring
    rw [e]
    exact Ideal.add_mem _ (a.mul _ _) (Ideal.add_mem _ (hk _ hx) (Ideal.mul_mem_left _ _ hy))
end gen
theorem not_mem_of {E : Fld} [NumberField E] (S : Finset (Pl E)) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hb : ℓ ∉ S.biUnion fun w => (Ideal.absNorm w.asIdeal).primeFactors) {w : Pl E} (hw : (ℓ : 𝓞 E) ∈ w.asIdeal) :
    w ∉ S := by
  intro hS
  apply hb
  refine Finset.mem_biUnion.mpr ⟨w, hS, Nat.mem_primeFactors.mpr ⟨hℓ, ?_, ?_⟩⟩
  · by_contra hd
    obtain ⟨u, v, huv⟩ : IsCoprime (ℓ : ℤ) (Ideal.absNorm w.asIdeal : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hℓ).mpr hd)
    have h1 : (1 : 𝓞 E) ∈ w.asIdeal := by
      have h2 := congrArg (Int.cast : ℤ → 𝓞 E) huv
      push_cast at h2
      rw [← h2]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hw) (Ideal.mul_mem_left _ _ (Ideal.absNorm_mem _))
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  · exact fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
theorem ldGen : LiftingSubstatements.GenericElementSupportOffS := by
  intro E _ _ p _ S
  refine ⟨S.biUnion fun w => (Ideal.absNorm w.asIdeal).primeFactors, ?_⟩
  intro ℓ hℓ hb hspl J a hcj hX
  refine ⟨⟨WeightedShifting.tu p (2 * Rank.r) S, rfl, fun w hw => ⟨?_, fun i h1 h2 => ?_⟩⟩, off_all a hcj hX⟩
  · simp [WeightedShifting.tu]
  · have hS := not_mem_of S hℓ hb hw
    have hc : cP w ≠ w := AutomorphicCohomology.splitC_ne _ ℓ hℓ hspl w hw
    have e : WeightedShifting.tu p (2 * Rank.r) S w i = MvPolynomial.X (⟨w, hS, hc⟩, ⟨i, by omega⟩) := by
      unfold WeightedShifting.tu
      rw [if_neg (by omega), dif_pos ⟨hS, hc, h2⟩]
    rw [e]
    exact hX (⟨w, hS, hc⟩, ⟨i, by omega⟩)
end GenericElementExistence₂
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
variable [Rank]
def LiftCW : Prop := ForAllAdmissibleData fun N₁ E _ _ p _ S₀ S J ℓ => ∀ (ι : Ql p ≃+* ℂ) (E₀ : Fld) (N : Type) [AddCommGroup N] [Module (Ol p) N]
  (a : (unitaryLevelAwayFrom (Ol p) S₀ J).Act (WeightedShifting.HeckeRingUnitaryAwayS p (2 * Rank.r) S)) (ρ : Representation (Ol p) (unitaryCongruenceSubgroup₂ S₀ J) N) (I : Type) [Fintype I]
  (l : I → UnitaryWeight E) L u, IsPadicallyContinuous p ρ → Module.Free (Ol p) N → Module.Finite (Ol p) N → SupercuspidalTypeDecomposition ι S ρ I l L u →
  (∀ x : UnitaryTraceFormula.Ix (2 * Rank.r) S, LocOp a x.1.1 (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin (2 * Rank.r)))
    (UnitaryTraceFormula.tk x.1.1 (2 * Rank.r) x.2)) (MvPolynomial.X x)) →
  ∃ (m : ℕ) (x : Fin m → WeightedShifting.GPt p ι E₀ (2 * Rank.r) S) (i : Fin m → I) (Pi : Fin m → Cusp E (Fin (2 * Rank.r))),
    (∀ j, UnitaryTraceFormula.Coh (l (i j)).a (Pi j) ∧ UnitaryTraceFormula.SphIn (Pi j) ∧ (∀ w ∉ S, ((Pi j).loc w).Sph) ∧ (∀ w, (x j).lam w = AutomorphicTensorProduct.sat ((Pi j).loc w)) ∧
      ∀ w e, cP w ≠ w → IsLocalUnitaryEmbedding w e → ∃ y, y ≠ 0 ∧ IsoAt (L (i j)) e ((Pi j).loc w) y) ∧
    (∀ Q ∈ WeightedShifting.galoisPointVanishingIdeal p ι x, ∀ y : coefficientCohomology a ρ (ιU S₀ J) (middleDegree E),
      (WeightedShifting.gen p (2 * Rank.r) S ℓ * Q) • y ∈ powerTorsionSubmodule (algebraMap (Ol p) (WeightedShifting.HeckeRingUnitaryAwayS p (2 * Rank.r) S) p) (coefficientCohomology a ρ (ιU S₀ J) (middleDegree E))) ∧
    (∀ y ∈ powerTorsionSubmodule (algebraMap (Ol p) (WeightedShifting.HeckeRingUnitaryAwayS p (2 * Rank.r) S) p) (coefficientCohomology a ρ (ιU S₀ J) (middleDegree E)), WeightedShifting.gen p (2 * Rank.r) S ℓ ^ N₁ • y = 0) ∧
    ∀ b, middleDegree E < b → ∀ y : Hcs (unitaryIsotropicSubspaces E (unitaryCongruenceSubgroup₂ S₀ J).subtype).spanDownwardFamily (coefficientModule a ρ (ιU S₀ J)) b, WeightedShifting.gen p (2 * Rank.r) S ℓ ^ N₁ • y = 0
def LiftCWOf : Prop := LatticeCoefficientVanishingStatement → LiftG → UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms → IntegralDuality.UnitarySPartExists → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → LiftCW
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
section abs
variable {Λ T Γ 𝒢 M : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup M] [Module Λ M]
structure IsInducedFunctionModule (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (κ : Representation Λ K M) (𝓜 : Rep.{0} T Γ) (ev : 𝓜.V →+ (𝒢 → M)) : Prop where
  inj : Function.Injective ev
  rng : ∀ f, f ∈ Set.range ev ↔ ∀ (k : K) g, f (g * k) = κ k⁻¹ (f g)
  act : ∀ γ x g, ev (𝓜.ρ γ x) g = ev x ((ι γ)⁻¹ * g)
  sca : ∀ (c : Λ) x, ev (algebraMap Λ T c • x) = c • ev x
def KerOp (𝓜 : Rep.{0} T Γ) (ev : 𝓜.V →+ (𝒢 → M)) (t : T) (Z : 𝒢 →₀ Module.End Λ M) : Prop :=
  ∀ x g, ev (t • x) g = Z.sum fun h A => A (ev x (g * h))
end abs
def ShK : Prop := ∀ (Λ T T' Γ 𝒢 M Y : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] [CommRing T'] [Algebra Λ T'] [Group Γ] [Group 𝒢]
  [AddCommGroup M] [Module Λ M] [MulAction Γ Y] (ι : Γ →* 𝒢) (K Kp : Subgroup 𝒢) (Γ' : Subgroup Γ) (e : 𝒢 →* 𝒢)
  (κ : Representation Λ K M) (𝓜 : Rep.{0} T Γ) ev (a : (Level.triv Λ Kp).Act T') (ρ : Representation Λ Γ' M) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y),
  IntegralDuality.SPartProjection ι K Kp Γ' e → (∀ g, ∃ γ, e (ι γ * g) ∈ K) → IsInducedFunctionModule ι K κ 𝓜 ev → (∀ k : K, e k.1 = 1 → κ k = 1) →
  (∀ (γ : Γ') (h : e (ι γ) ∈ K), ρ γ = κ ⟨_, h⟩) →
  ∃ b : 𝓜.V →+ ArithmeticGroupCohomology.Fn a M, (∀ x g, (b x).val g = ev x ((e g)⁻¹ * g)) ∧ ∀ n,
    (∃ β : groupCohomology 𝓜 n ≃+ coefficientCohomology a ρ (ι.comp Γ'.subtype) n,
      ArithmeticGroupCohomology.Induces Γ'.subtype 𝓜 (coefficientModule a ρ (ι.comp Γ'.subtype)) b n β.toAddMonoidHom ∧
      ∀ (t : T) (t' : T'), (∀ x, b (t • x) = t' • b x) → ∀ y, β (t • y) = t' • β y) ∧
    ∃ β : Hcs 𝒮 𝓜 n ≃+ Hcs (𝒮.comap Γ'.subtype id fun _ _ => rfl) (coefficientModule a ρ (ι.comp Γ'.subtype)) n,
      ∀ (t : T) (t' : T'), (∀ x, b (t • x) = t' • b x) → ∀ y, β (t • y) = t' • β y
variable [Rank]
section gd
variable {E : Fld} [NumberField E] [IsCMField E] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
structure WeightComponentContinuity (l : UnitaryWeight E) (v : Pl E) {d : ℕ} (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) : Prop where
  cmp : ∃ (P : Matrix (Fin d) (∀ c, Fin (l.d c)) ℂ) (P' : Matrix (∀ c, Fin (l.d c)) (Fin d) ℂ), P * P' = 1 ∧ P' * P = 1 ∧
    ∀ γ : UUq E, (W (unitaryLocalComponent v (rationalToAdelicUnitary₂ E γ))).map ι * P = P * l.ρ γ
  cts : ∀ s : ℕ, ∃ m, ∀ x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v (2 * Rank.r) m, ∀ a b, ‖(W x - 1) a b‖ ≤ ‖(p : Ql p)‖ ^ s
variable {Λ : Type} [CommRing Λ] [Algebra Λ (Ol p)] {M' : Type} [AddCommGroup M'] [Module Λ M']
def matrixActionEnd {d : ℕ} (A : Matrix (Fin d) (Fin d) Λ) : Module.End Λ (Fin d → M') where
  toFun x i := ∑ j, A i j • x j
  map_add' x y := by funext i; simp [Finset.sum_add_distrib]
  map_smul' c x := by funext i; simp [Finset.smul_sum, smul_smul, mul_comm]
def toQ (c : Λ) : Ql p := ((algebraMap Λ (Ol p) c : Ol p) : Ql p)
def OpV {T : Type} [CommRing T] [Algebra Λ T] {v : Pl E} {d : ℕ} (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p))
    (𝓜 : Rep.{0} T (UUq E)) (ev : 𝓜.V →+ (UUa E → Fin d → M')) (w : Pl E) (z : MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) w))
    (t : T) : Prop := (w = v ∨ w ∉ UnitaryTraceFormula.ovP E p) ∧ cP w ≠ w ∧ ∃ j, IsLocalUnitaryEmbedding w j ∧
  ∃ A : GLv (Fin (2 * Rank.r)) w → Matrix (Fin d) (Fin d) Λ,
    (∀ x ∈ z.coeff.support, (A x).map (toQ (p := p)) = z.coeff x • W (unitaryLocalComponent v (j x))) ∧
    KerOp 𝓜 ev t (∑ x ∈ z.coeff.support, Finsupp.single (j x) (matrixActionEnd (A x)))
def complexGroupAlgebraImage {G : Type} (z : MonoidAlgebra (Ql p) G) : MonoidAlgebra ℂ G := ∑ g ∈ z.coeff.support, MonoidAlgebra.single g (ι (z.coeff g))
end gd
def MaximalLevelStatement : Prop := ForAllAdmissibleData fun N₁ E _ _ p _ S₀ S J ℓ => (S₀ : Set (Pl E)) = UnitaryTraceFormula.ovP E p → ∀ (ι : Ql p ≃+* ℂ) (v w₀ : Pl E) (l : UnitaryWeight E) (d k : ℕ)
  (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (Λ M' T : Type) [CommRing Λ] [Algebra Λ (Ol p)] [AddCommGroup M']
  [Module Λ M'] [CommRing T] [Algebra Λ T] (W₀ : unitaryProductLevel₂ J →* Matrix (Fin d) (Fin d) Λ) (κ' : Representation Λ (unitaryProductLevel₂ J) M')
  (κ : Representation Λ (unitaryProductLevel₂ J) (Fin d → M')) (𝓜 : Rep.{0} T (UUq E)) ev (g : T) (X : Type) (s : X → T) (pl : X → Pl E)
  (z : ∀ x, MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) (pl x))),
  v ∈ S₀ → w₀ ∈ S₀ → w₀ ≠ v → w₀ ≠ cP v → J (cP v) = SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * Rank.r)) → Function.Injective (algebraMap Λ (Ol p)) →
  WeightComponentContinuity ι l v W → (∀ u : unitaryProductLevel₂ J, (W₀ u).map (toQ (p := p)) = W (unitaryLocalComponent v u.1)) →
  (∃ m, ∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → κ' u = 1) →
  (∀ u y, κ u y = matrixActionEnd (W₀ u) fun i => κ' u (y i)) →
  (∃ (r : ℕ) (f : M' →+ (Fin r → WeightedShifting.Ok p k)), Function.Injective f ∧ ∀ (c : Λ) y, f (c • y) = algebraMap Λ (Ol p) c • f y) →
  IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) κ 𝓜 ev →
  (∃ t : Pl E → ℕ → T, g = ∏ᶠ w ∈ {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}, WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ (t w) ∧ ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal →
    t w 0 = 1 ∧ ∀ i, 1 ≤ i → i ≤ 2 * Rank.r → OpV (Λ := Λ) W 𝓜 ev w
      (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) i)) (t w i)) →
  (∀ x, OpV (Λ := Λ) W 𝓜 ev (pl x) (z x) (s x)) →
  (∀ x, (ℓ : 𝓞 E) ∈ (pl x).asIdeal → ∃ i ≤ 2 * Rank.r,
    z x = ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (pl x) (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk (pl x) (2 * Rank.r) i)) →
  (∀ x j, IsLocalUnitaryEmbedding (pl x) j → MonoidAlgebra.mapDomain j (z x) ∈ (Level.triv (Ql p) (unitaryProductLevel₂ J)).hecke ∧ ∀ x' j', IsLocalUnitaryEmbedding (pl x') j' →
    MonoidAlgebra.mapDomain j (z x) * MonoidAlgebra.mapDomain j' (z x') - MonoidAlgebra.mapDomain j' (z x') * MonoidAlgebra.mapDomain j (z x) ∈
      (Level.triv (Ql p) (unitaryProductLevel₂ J)).ideal) →
  ∃ (m : ℕ) (Pi : Fin m → Cusp E (Fin (2 * Rank.r))),
    (∀ j, UnitaryTraceFormula.Coh l.a (Pi j) ∧ UnitaryTraceFormula.SphIn (Pi j) ∧ (∀ w ∉ S, ((Pi j).loc w).Sph) ∧
      ∀ w e, (w = v ∨ w ∉ S₀) → cP w ≠ w → IsLocalUnitaryEmbedding w e → ∃ y, y ≠ 0 ∧ IsoAt (Level.triv ℂ (unitaryProductLevel₂ J)) e ((Pi j).loc w) y) ∧
    ∀ (c : Fin m → X → ℂ) (Q : MvPolynomial X Λ),
      (∀ j x e y, IsLocalUnitaryEmbedding (pl x) e → IsoAt (Level.triv ℂ (unitaryProductLevel₂ J)) e ((Pi j).loc (pl x)) y →
        ((Pi j).loc (pl x)).π.asAlgebraHom (complexGroupAlgebraImage ι (z x)) y = c j x • y) →
      (∀ j, MvPolynomial.eval₂ ((toC ι).comp (algebraMap Λ (Ol p))) (c j) Q = 0) →
      ∀ y ∈ InteriorCohomology (unitaryIsotropicSubspaces E (MonoidHom.id _)).spanDownwardFamily 𝓜 (middleDegree E), (g ^ N₁ * MvPolynomial.aeval s Q) • y = 0
def GaloisDeterminantOfInputs : Prop := TorsionCoefficientVanishingStatement → LatticeCoefficientVanishingStatement → UnitaryCohomologyFiniteSpanning → FSEx → ShK → IntegralDuality.BaseCh → IntegralDuality.ShP → IntegralDuality.UnitarySPartExists → IntegralDuality.UnitaryGeometricData → IntegralDuality.GeometricDatumSLevel → IntegralDuality.RelativeLongExactSequence → IntegralDuality.CoefficientLongExactSequence →
  IntegralDuality.MapLaw → IntegralDuality.InteriorMapNaturality → IntegralDuality.Semi → IntegralDuality.Elem → IntegralDuality.Cmp → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → CohIso → MaximalLevelStatement
def ShapiroImplication : Prop := IntegralDuality.Elem → IntegralDuality.MapLaw → IntegralDuality.ContiguousMapsAgree → IntegralDuality.Semi → IntegralDuality.Cmp → ShK
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ol Ql)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev Level IsTorsionFreeLevel)
open IntegralDuality (Hcs InteriorCohomology unitaryIsotropicSubspaces powerTorsionSubmodule)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
def JointEigenvalueNilpotence : Prop := ∀ (K P : Type) [Field K] [IsAlgClosed K] (X V : P → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, FiniteDimensional K (V i)] (A : ∀ i, MvPolynomial (X i) K →ₐ[K] Module.End K (V i)) (D : P → ℕ) (F : Finset P)
  (Q : MvPolynomial (Σ i, X i) K), (∀ i, Module.finrank K (V i) ≤ D i) → (∀ i ∉ F, D i ≤ 1) →
  (∀ c : (Σ i, X i) → K, (∀ i, ∃ y : V i, y ≠ 0 ∧ ∀ x, A i (MvPolynomial.X x) y = c ⟨i, x⟩ • y) → MvPolynomial.eval c Q = 0) →
  Q ^ (1 + ∑ i ∈ F, (D i - 1)) ∈ ⨆ i, (RingHom.ker (A i)).map (MvPolynomial.rename (Sigma.mk i) : MvPolynomial (X i) K →ₐ[K] _)
variable [Rank]
def LiftAnnihilatorForm : Prop := ForAllAdmissibleData fun N₁ E _ _ p _ S₀ S J ℓ => ∀ (ι : Ql p ≃+* ℂ) (T N : Type) [CommRing T] [Algebra (Ol p) T] [AddCommGroup N]
  [Module (Ol p) N] (a : (unitaryLevelAwayFrom (Ol p) S₀ J).Act T) (ρ : Representation (Ol p) (unitaryCongruenceSubgroup₂ S₀ J) N) (g : T) (I : Type) [Fintype I]
  (l : I → UnitaryWeight E) L u, IsGen a ℓ g → IsSupportedAwayFrom a S₀ → IsPadicallyContinuous p ρ → Module.Free (Ol p) N → Module.Finite (Ol p) N → SupercuspidalTypeDecomposition ι S ρ I l L u →
  ∃ (m : ℕ) (i : Fin m → I) (Pi : Fin m → Cusp E (Fin (2 * Rank.r))),
    (∀ j, UnitaryTraceFormula.Coh (l (i j)).a (Pi j) ∧ UnitaryTraceFormula.SphIn (Pi j) ∧ (∀ w ∉ S, ((Pi j).loc w).Sph) ∧
      ∀ w e, cP w ≠ w → IsLocalUnitaryEmbedding w e → ∃ y, y ≠ 0 ∧ IsoAt (L (i j)) e ((Pi j).loc w) y) ∧
    ∀ Q : T, (∀ j, ∃ n : ℕ, (p : T) ^ n * Q ∈ Ideal.span {t : T | ∃ w z, w ∉ S₀ ∧ LocOp a w z t ∧ ∀ e y, IsLocalUnitaryEmbedding w e →
        IsoAt (L (i j)) e ((Pi j).loc w) y → ((Pi j).loc w).π.asAlgebraHom (zC ι z) y = 0}) →
      ∀ y : coefficientCohomology a ρ (ιU S₀ J) (middleDegree E), (g * Q) • y ∈ powerTorsionSubmodule (algebraMap (Ol p) T p) (coefficientCohomology a ρ (ιU S₀ J) (middleDegree E))
def LiftJointEigenvalues : Prop := ForAllAdmissibleData fun N₁ E _ _ p _ S₀ S J ℓ => ∀ (ι : Ql p ≃+* ℂ) (T N : Type) [CommRing T] [Algebra (Ol p) T] [AddCommGroup N]
  [Module (Ol p) N] (a : (unitaryLevelAwayFrom (Ol p) S₀ J).Act T) (ρ : Representation (Ol p) (unitaryCongruenceSubgroup₂ S₀ J) N) (g : T) (I : Type) [Fintype I]
  (l : I → UnitaryWeight E) L u, IsGen a ℓ g → IsSupportedAwayFrom a S₀ → IsPadicallyContinuous p ρ → Module.Free (Ol p) N → Module.Finite (Ol p) N → SupercuspidalTypeDecomposition ι S ρ I l L u →
  ∃ (m : ℕ) (i : Fin m → I) (Pi : Fin m → Cusp E (Fin (2 * Rank.r))),
    (∀ j, UnitaryTraceFormula.Coh (l (i j)).a (Pi j) ∧ UnitaryTraceFormula.SphIn (Pi j) ∧ (∀ w ∉ S, ((Pi j).loc w).Sph) ∧
      ∀ w e, cP w ≠ w → IsLocalUnitaryEmbedding w e → ∃ y, y ≠ 0 ∧ IsoAt (L (i j)) e ((Pi j).loc w) y) ∧
    ∀ (P : Type) (X : P → Type) (pl : P → Pl E) (s : (Σ b, X b) → T) (z : ∀ b, X b → MonoidAlgebra (Ol p) (GLv (Fin (2 * Rank.r)) (pl b)))
      (D : P → ℕ) (F : Finset P) (Q : MvPolynomial (Σ b, X b) (Ol p)), (∀ b x, pl b ∉ S₀ ∧ LocOp a (pl b) (z b x) (s ⟨b, x⟩)) →
      (∀ b ∉ F, D b ≤ 1) → (∀ j b e (n : ℕ) (y : Fin n → ((Pi j).loc (pl b)).Y), IsLocalUnitaryEmbedding (pl b) e →
        (∀ k, IsoAt (L (i j)) e ((Pi j).loc (pl b)) (y k)) → LinearIndependent ℂ y → n ≤ D b) →
      (∀ j (c : (Σ b, X b) → ℂ), (∀ b, ∃ e y, IsLocalUnitaryEmbedding (pl b) e ∧ y ≠ 0 ∧ IsoAt (L (i j)) e ((Pi j).loc (pl b)) y ∧
        ∀ x, ((Pi j).loc (pl b)).π.asAlgebraHom (zC ι (z b x)) y = c ⟨b, x⟩ • y) → MvPolynomial.eval₂ (toC ι) c Q = 0) →
      ∀ y : coefficientCohomology a ρ (ιU S₀ J) (middleDegree E), (g * MvPolynomial.aeval s Q ^ (1 + ∑ b ∈ F, (D b - 1))) • y ∈
        powerTorsionSubmodule (algebraMap (Ol p) T p) (coefficientCohomology a ρ (ιU S₀ J) (middleDegree E))
def MaximalLevelAnnihilatorForm : Prop := ForAllAdmissibleData fun N₁ E _ _ p _ S₀ S J ℓ => (S₀ : Set (Pl E)) = UnitaryTraceFormula.ovP E p → ∀ (ι : Ql p ≃+* ℂ) (v w₀ : Pl E) (l : UnitaryWeight E) (d k : ℕ)
  (W : GLv (Fin (2 * Rank.r)) v →* Matrix (Fin d) (Fin d) (Ql p)) (Λ M' T : Type) [CommRing Λ] [Algebra Λ (Ol p)] [AddCommGroup M']
  [Module Λ M'] [CommRing T] [Algebra Λ T] (W₀ : unitaryProductLevel₂ J →* Matrix (Fin d) (Fin d) Λ) (κ' : Representation Λ (unitaryProductLevel₂ J) M')
  (κ : Representation Λ (unitaryProductLevel₂ J) (Fin d → M')) (𝓜 : Rep.{0} T (UUq E)) ev (g : T) (X : Type) (s : X → T) (pl : X → Pl E)
  (z : ∀ x, MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) (pl x))),
  v ∈ S₀ → w₀ ∈ S₀ → w₀ ≠ v → w₀ ≠ cP v → J (cP v) = SymplecticTransfer.IntegralGLSubgroup (cP v) (Fin (2 * Rank.r)) → Function.Injective (algebraMap Λ (Ol p)) →
  WeightComponentContinuity ι l v W → (∀ u : unitaryProductLevel₂ J, (W₀ u).map (toQ (p := p)) = W (unitaryLocalComponent v u.1)) →
  (∃ m, ∀ u : unitaryProductLevel₂ J, (∀ w ∈ S₀, w ≠ v → w ≠ cP v → unitaryLocalComponent w u.1 ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m) → κ' u = 1) →
  (∀ u y, κ u y = matrixActionEnd (W₀ u) fun i => κ' u (y i)) →
  (∃ (r : ℕ) (f : M' →+ (Fin r → WeightedShifting.Ok p k)), Function.Injective f ∧ ∀ (c : Λ) y, f (c • y) = algebraMap Λ (Ol p) c • f y) →
  IsInducedFunctionModule (rationalToAdelicUnitary₂ E) (unitaryProductLevel₂ J) κ 𝓜 ev →
  (∃ t : Pl E → ℕ → T, g = ∏ᶠ w ∈ {w : Pl E | (ℓ : 𝓞 E) ∈ w.asIdeal}, WeightedShifting.heckeResultantGenericElement (2 * Rank.r) ℓ (t w) ∧ ∀ w : Pl E, (ℓ : 𝓞 E) ∈ w.asIdeal →
    t w 0 = 1 ∧ ∀ i, 1 ≤ i → i ≤ 2 * Rank.r → OpV (Λ := Λ) W 𝓜 ev w
      (ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk w (2 * Rank.r) i)) (t w i)) →
  (∀ x, OpV (Λ := Λ) W 𝓜 ev (pl x) (z x) (s x)) →
  (∀ x, (ℓ : 𝓞 E) ∈ (pl x).asIdeal → ∃ i ≤ 2 * Rank.r,
    z x = ArithmeticGroupCohomology.dbl (Ql p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup (pl x) (Fin (2 * Rank.r))) (UnitaryTraceFormula.tk (pl x) (2 * Rank.r) i)) →
  (∀ x j, IsLocalUnitaryEmbedding (pl x) j → MonoidAlgebra.mapDomain j (z x) ∈ (Level.triv (Ql p) (unitaryProductLevel₂ J)).hecke ∧ ∀ x' j', IsLocalUnitaryEmbedding (pl x') j' →
    MonoidAlgebra.mapDomain j (z x) * MonoidAlgebra.mapDomain j' (z x') - MonoidAlgebra.mapDomain j' (z x') * MonoidAlgebra.mapDomain j (z x) ∈
      (Level.triv (Ql p) (unitaryProductLevel₂ J)).ideal) →
  ∃ (m : ℕ) (Pi : Fin m → Cusp E (Fin (2 * Rank.r))),
    (∀ j, UnitaryTraceFormula.Coh l.a (Pi j) ∧ UnitaryTraceFormula.SphIn (Pi j) ∧ (∀ w ∉ S, ((Pi j).loc w).Sph) ∧
      ∀ w e, (w = v ∨ w ∉ S₀) → cP w ≠ w → IsLocalUnitaryEmbedding w e → ∃ y, y ≠ 0 ∧ IsoAt (Level.triv ℂ (unitaryProductLevel₂ J)) e ((Pi j).loc w) y) ∧
    ∀ (jx : ∀ x, GLv (Fin (2 * Rank.r)) (pl x) →* UUa E) (Q : MvPolynomial X Λ), (∀ x, IsLocalUnitaryEmbedding (pl x) (jx x)) →
      (∀ j, MvPolynomial.map ((algebraMap (Ol p) (Ql p)).comp (algebraMap Λ (Ol p))) Q ∈ Ideal.span {R : MvPolynomial X (Ql p) |
        ∃ w e, ∃ z' : MonoidAlgebra (Ql p) (GLv (Fin (2 * Rank.r)) w), (w = v ∨ w ∉ S₀) ∧ cP w ≠ w ∧ IsLocalUnitaryEmbedding w e ∧
          ArithmeticGroupCohomology.polyOp (fun x => MonoidAlgebra.mapDomain (jx x) (z x)) R - MonoidAlgebra.mapDomain e z' ∈ (Level.triv (Ql p) (unitaryProductLevel₂ J)).ideal ∧
          ∀ y, IsoAt (Level.triv ℂ (unitaryProductLevel₂ J)) e ((Pi j).loc w) y → ((Pi j).loc w).π.asAlgebraHom (complexGroupAlgebraImage ι z') y = 0}) →
      ∀ y ∈ InteriorCohomology (unitaryIsotropicSubspaces E (MonoidHom.id _)).spanDownwardFamily 𝓜 (middleDegree E), (g ^ N₁ * MvPolynomial.aeval s Q) • y = 0
def LiftAOf : Prop := LatticeCoefficientVanishingStatement → UnitaryCohomologyFiniteSpanning → IntegralDuality.BaseCh → IntegralDuality.ShP → IntegralDuality.UnitarySPartExists → IntegralDuality.UnitaryGeometricData → IntegralDuality.GeometricDatumSLevel → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → CohIso → LiftAnnihilatorForm
def LiftNOf : Prop := JointEigenvalueNilpotence → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → LiftAnnihilatorForm → LiftJointEigenvalues
def AnnihilatorFormOfInputs : Prop := TorsionCoefficientVanishingStatement → LatticeCoefficientVanishingStatement → UnitaryCohomologyFiniteSpanning → FSEx → ShK → IntegralDuality.BaseCh → IntegralDuality.ShP → IntegralDuality.UnitarySPartExists → IntegralDuality.UnitaryGeometricData → IntegralDuality.GeometricDatumSLevel → IntegralDuality.RelativeLongExactSequence → IntegralDuality.CoefficientLongExactSequence →
  IntegralDuality.MapLaw → IntegralDuality.InteriorMapNaturality → IntegralDuality.Semi → IntegralDuality.Elem → IntegralDuality.Cmp → IwahoriModel.VH.LocalUnitaryEmbeddingUnique → CohIso → MaximalLevelAnnihilatorForm
end AutomorphicCohomology
end
end
section
open CategoryTheory
open IntegralDuality (InvariantDownwardFamily coch dCo Hy Hrel IsCls Mor toBd homog)
open AutomorphicCohomology.CohomologyBijectionStatements AutomorphicCohomology.CocycleClassRestriction
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.ShapiroAssembly
theorem shapiro_of_cochain_bijections (hE : IntegralDuality.Elem) (hC : IntegralDuality.Cmp) (h1 : BijectiveCochainMapInducesBijection) (h2 : CoBij) (h3 : SubgroupInclusionBijective) (h4 : CoInd) : ShK := by
  intro Λ T T' Γ 𝒢 M Y _ _ _ _ _ _ _ _ _ _ ι K Kp Γ' e κ 𝓜 ev a ρ 𝒮 hS hW hI hk hρ
  obtain ⟨b, hb, hbe, hco⟩ := h4 Λ T T' Γ 𝒢 M ι K Kp Γ' e κ 𝓜 ev a ρ hS hW hI.inj hI.rng hI.act hk hρ
  refine ⟨b, hb, fun n => ⟨?_, ?_⟩⟩
  · obtain ⟨β, hβc, hβt⟩ := key (M := 𝓜) (W := coefficientModule a ρ (ι.comp Γ'.subtype)) b hbe hco hE h1 h2 h3 Unit InvariantDownwardFamily.all InvariantDownwardFamily.emp InvariantDownwardFamily.all InvariantDownwardFamily.emp (InvariantDownwardFamily.ext rfl) (InvariantDownwardFamily.ext rfl) n
    let e1 := LinearEquiv.ofBijective (toBd (Y := Unit) InvariantDownwardFamily.all 𝓜 n) (hC _ _ _ InvariantDownwardFamily.all InvariantDownwardFamily.all _ ⟨()⟩ n)
    let e2 := LinearEquiv.ofBijective (toBd (Y := Unit) InvariantDownwardFamily.all (coefficientModule a ρ (ι.comp Γ'.subtype)) n) (hC _ _ _ InvariantDownwardFamily.all InvariantDownwardFamily.all _ ⟨()⟩ n)
    refine ⟨e1.toAddEquiv.trans (β.trans e2.symm.toAddEquiv), ?_, ?_⟩
    · intro z
      refine ⟨restrictedCocycle (W := coefficientModule a ρ (ι.comp Γ'.subtype)) b hbe n z, fun γ => iCocycles_cocB_apply (W := coefficientModule a ρ (ι.comp Γ'.subtype)) b hbe n z γ, ?_⟩
      show e2.symm (β (e1 (groupCohomology.π _ n z))) = _
      rw [LinearEquiv.symm_apply_eq]
      show β (toBd InvariantDownwardFamily.all 𝓜 n (groupCohomology.π _ n z)) = toBd InvariantDownwardFamily.all _ n (groupCohomology.π _ n _)
      obtain ⟨f', hf', hv⟩ := hβc _ _ ((hE.1 _ _ _ InvariantDownwardFamily.all InvariantDownwardFamily.emp 𝓜 n).2.2.2 z)
      refine cls_uniq hE hf' ?_
      have hfe : f' = homog InvariantDownwardFamily.all (coefficientModule a ρ (ι.comp Γ'.subtype)) n
          (groupCohomology.iCocycles _ n (restrictedCocycle (W := coefficientModule a ρ (ι.comp Γ'.subtype)) b hbe n z)) := Subtype.ext (funext fun y => by
        rw [hv, IntegralDuality.homog_val, IntegralDuality.homog_val]
        split_ifs with c1 c2
        · rw [iCocycles_cocB_apply]
          show b (𝓜.ρ ((y 0).1 : Γ) _) = _
          rw [hbe]
          congr 2
        all_goals first | exact absurd trivial c2 | exact absurd trivial c1)
      rw [hfe]
      exact (hE.1 _ _ _ InvariantDownwardFamily.all InvariantDownwardFamily.emp _ n).2.2.2 _
    · intro t t' ht y
      show e2.symm (β (e1 (t • y))) = t' • e2.symm (β (e1 y))
      rw [LinearEquiv.map_smul, hβt t t' ht, LinearEquiv.map_smul]
  · obtain ⟨β, -, hβt⟩ := key (M := 𝓜) (W := coefficientModule a ρ (ι.comp Γ'.subtype)) b hbe hco hE h1 h2 h3 Y InvariantDownwardFamily.all 𝒮 InvariantDownwardFamily.all _ (InvariantDownwardFamily.ext rfl) rfl n
    exact ⟨β, hβt⟩
end AutomorphicCohomology.ShapiroAssembly
end
end
section
namespace AutomorphicCohomology
theorem shapiroImplication_holds : ShapiroImplication := fun hE hM hH _ hC =>
  ShapiroAssembly.shapiro_of_cochain_bijections hE hC (bijectiveCochainMapInducesBijection_holds hE) CochainBijection.coBij_holds (subgroupInclusionBijective_holds hM hH) CohomologyBijectionStatements.coInd_holds
end AutomorphicCohomology
end
