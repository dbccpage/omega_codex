import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GeneralLinearFaces
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Hermitian.SkewHermitianDimension
import Gln.Reciprocity.RegularWeight.RepresentationTheory.HighestWeight.AdjointCompatibility
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TensorDecompositionStatements
open scoped Matrix
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open scoped Classical
def DecAlg : Prop := ∀ [Rank] (B : ℕ), ∃ B' : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (w : Pl F) (r : ℕ) (τ : Fin r → (F →+* ℂ)) (e : Fin r → (Fv F w →+* Ql p)) (a b : Fin r → ℕ),
  Function.Injective τ → (∀ σ, OvA ι σ w ↔ σ ∈ Set.range τ) → (∀ i, IsContinuousExtensionToCompletion ι (τ i) w (e i)) → (∀ i, a i ≤ B ∧ b i ≤ B) →
  cP w ≠ w →
  ∃ (I : Type) (_ : Fintype I) (l : I → AutomorphicCohomology.UnitaryWeight F) (q : ∀ j, Matrix (∀ c, Fin ((l j).d c)) (TensorPowerIndex r a b) ℂ),
    Function.Bijective (fun (v : TensorPowerIndex r a b → ℂ) j => q j *ᵥ v) ∧
    (∀ j (γ : UUq F), q j * (tensorPowerRep w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ))).map ι = (l j).ρ γ * q j) ∧
    ∀ j σ t, |(l j).a σ t| ≤ B'
def GeometricSumRingEvaluation : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (k : ℕ), ∃ (Z : Type) (_ : Fintype Z) (ζ : Z → ℂ)
  (ev : Z → (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k) →+* ℂ)),
  (∀ z, ζ z ^ (p ^ k) = 1 ∧ ζ z ≠ 1) ∧ (∀ z c, ev z (algebraMap (Ol p) _ c) = AutomorphicCohomology.toC ι c) ∧
  (∀ z, ev z (AdjoinRoot.root _) = ζ z) ∧
  ∀ (X : Type) [Fintype X] (m : ℕ) (bs : Module.Basis (Fin m) (Ol p) (X → ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k))),
    LinearIndependent ℂ (fun j (z : Z) (x : X) => ev z (bs j x)) ∧
    Submodule.span ℂ (Set.range fun j (z : Z) (x : X) => ev z (bs j x)) = ⊤
def CharacterLevelSupercuspidalType : Prop := ∀ [Rank] (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (k r₀ : ℕ)
  (S₀ S : Finset (Pl F)) (J : AutomorphicCohomology.LocalLevelFamily F) (w₀ : Pl F) (lamc : J w₀ →* Multiplicative (ZMod (p ^ k)))
  (X : AddSubgroup (Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w₀))) (ζ : ℂ),
  AutomorphicCohomology.LevelShape p S₀ S J → w₀ ∈ S₀ → AutomorphicCohomology.IsCuspidalType (w := w₀) (n := Rank.r) p k r₀ (J w₀) lamc X →
  J (cP w₀) = SymplecticTransfer.IntegralGLSubgroup (cP w₀) (Fin (2 * Rank.r)) → ζ ^ (p ^ k) = 1 → ζ ≠ 1 →
  ∃ L : ArithmeticGroupCohomology.Level ℂ (UUa F), L.K = unitaryProductLevel₂ J ∧ AutomorphicCohomology.UnitaryProductLevel L S ∧ (∃ v ∈ S, AutomorphicCohomology.TypeAt L v) ∧
    ∀ x : L.K, ∃ h : unitaryLocalComponent w₀ x.1 ∈ J w₀, ((L.χ x : ℂˣ) : ℂ) = (ζ ^ (Multiplicative.toAdd (lamc ⟨_, h⟩)).val)⁻¹
end TensorDecompositionStatements
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CoefficientRingComplexification
open AutomorphyLiftingStatement hiding Pl
theorem geometricSumRingEvaluation_holds : TensorDecompositionStatements.GeometricSumRingEvaluation := by
  intro p _ ι k
  have hn : 0 < p ^ k := pow_pos (Fact.out : p.Prime).pos k
  refine ⟨NontrivialRootsOfUnity.nontrivialRootsOfUnity₂ (p ^ k), inferInstance, fun z => z.1, fun z => NontrivialRootsOfUnity.evalAtRootOfUnity (AutomorphicCohomology.toC ι) hn z, ?_, ?_, ?_, ?_⟩
  · intro z
    exact (NontrivialRootsOfUnity.mem_nontrivialRootsOfUnity hn).mp z.2
  · intro z c
    exact NontrivialRootsOfUnity.evalRootOfUnity_algebraMap _ hn z c
  · intro z
    exact NontrivialRootsOfUnity.evalAtRootOfUnity_root _ hn z
  · intro X _ m bs
    classical
    exact ⟨NontrivialRootsOfUnity.lin_ind _ hn bs, NontrivialRootsOfUnity.span_top _ hn bs⟩
end CoefficientRingComplexification
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace RationalRepresentationStatements
open scoped Matrix
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ reindexGL₃)
def IsRationalRepresentation {T : Type} [Fintype T] {n : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (R : (T → GL (Fin n) ℂ) →* Matrix δ δ ℂ) : Prop :=
  ∃ (m : ℕ) (P : δ → δ → MvPolynomial (T × Fin n × Fin n) ℂ), ∀ x p q,
    R x p q * (∏ t, (x t).val.det) ^ m = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (P p q)
def HasBoundedWeightBasis {T : Type} [Fintype T] {n : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (R : (T → GL (Fin n) ℂ) →* Matrix δ δ ℂ)
    (B : ℕ) : Prop :=
  ∀ p : δ, ∃ μ : T → Fin n → ℤ, (∀ t i, |μ t i| ≤ B) ∧ ∀ x : T → GL (Fin n) ℂ, (∀ t, (x t).val.IsDiag) →
    R x *ᵥ Pi.single p 1 = (∏ t, ∏ i, (x t).val i i ^ μ t i) • Pi.single p 1
def PolDec : Prop := ∀ (T : Type) [Fintype T] [DecidableEq T] (n : ℕ) (δ : Type) [Fintype δ] [DecidableEq δ]
  (R : (T → GL (Fin n) ℂ) →* Matrix δ δ ℂ) (B : ℕ), IsRationalRepresentation R → HasBoundedWeightBasis R B →
  ∃ (I : Type) (_ : Fintype I) (X : I → T → AutomorphicCohomology.HighestWeightReduction.HighestWeightModel n) (q : ∀ j, Matrix (∀ t, Fin (X j t).e) δ ℂ),
    Function.Bijective (fun (v : δ → ℂ) j => q j *ᵥ v) ∧
    (∀ j x, q j * R x = Matrix.of (fun u v => ∏ t, (X j t).ξ (x t) (u t) (v t)) * q j) ∧
    ∀ j t i, |(X j t).a i| ≤ B
def UnitaryTensorPowerRational : Prop := ∀ [Rank] (B : ℕ) (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
  (ι : Ql p ≃+* ℂ) (w : Pl F) (r : ℕ) (τ : Fin r → (F →+* ℂ)) (e : Fin r → (Fv F w →+* Ql p)) (a b : Fin r → ℕ),
  Function.Injective τ → (∀ i, IsContinuousExtensionToCompletion ι (τ i) w (e i)) → (∀ i, a i ≤ B ∧ b i ≤ B) →
  ∃ R : (AutomorphicRepresentationsGL.CP F → GL (Fin (2 * Rank.r)) ℂ) →* Matrix (TensorPowerIndex r a b) (TensorPowerIndex r a b) ℂ, IsRationalRepresentation R ∧ HasBoundedWeightBasis R (4 * B) ∧
    ∀ γ : UUq F, (tensorPowerRep w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ))).map ι =
      R (fun c => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE c) (reindexGL₃ γ.1))
end RationalRepresentationStatements
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace ConjugateBlockEntries
open scoped Matrix
open Matrix NumberField
open AdelicSymplecticBasics (Pl Fv)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent reindexGL₃ ix4)
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]
def blockSwapPerm : Equiv.Perm (Fin (2 * Rank.r)) := (ix4.symm.trans (Equiv.sumComm _ _)).trans ix4
theorem blockSwapPerm_blockIndex (a : UnitaryLift.EvenUnitaryIndex Rank.r) : blockSwapPerm (ix4 a) = ix4 a.swap := by simp [blockSwapPerm, Equiv.sumComm]
theorem reindex_val_blockIndex {A : Type} [CommRing A] (g : GL (UnitaryLift.EvenUnitaryIndex Rank.r) A) (a b : UnitaryLift.EvenUnitaryIndex Rank.r) :
    (reindexGL₃ g).val (ix4 a) (ix4 b) = g.val a b := by
  simp [reindexGL₃]
theorem cmp_val (w : Pl F) (γ : UUq F) :
    (unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ)).val = (reindexGL₃ γ.1).val.map (algebraMap F (Fv F w)) := by
  ext k l
  obtain ⟨a, rfl⟩ := ix4.surjective k
  obtain ⟨b, rfl⟩ := ix4.surjective l
  rw [Matrix.map_apply, reindex_val_blockIndex]
  simp [unitaryLocalComponent, IwahoriModel.VH.reindexGL₃, rationalToAdelicUnitary₂, UnitaryLift.mapH, UnitaryLift.unitaryGroupMap, ArithmeticGroupCohomology.localComponentGL, AutomorphicRepresentationsGL.ev_alg, AdelicSymplecticBasics.toV]
theorem inv_eq (γ : UUq F) : ((γ.1)⁻¹ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F).val = UnitaryLift.EvenFormMatrix Rank.r F * (UnitaryLift.mat γ)ᴴ * UnitaryLift.EvenFormMatrix Rank.r F := by
  have h : UnitaryLift.mat γ * UnitaryLift.EvenFormMatrix Rank.r F * (UnitaryLift.mat γ)ᴴ = UnitaryLift.EvenFormMatrix Rank.r F := γ.2
  refine (Units.inv_eq_of_mul_eq_one_right ?_)
  show UnitaryLift.mat γ * _ = 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.evenFormMatrix_mul_self]
theorem sh_ent {A : Type} [CommRing A] (M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) A) (a b : UnitaryLift.EvenUnitaryIndex Rank.r) :
    (UnitaryLift.EvenFormMatrix Rank.r A * M * UnitaryLift.EvenFormMatrix Rank.r A) a b = M a.swap b.swap := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp [UnitaryLift.EvenFormMatrix, mul_apply, Fintype.sum_sum_type, one_apply, Sum.swap]
theorem star_ent (γ : UUq F) (a b : UnitaryLift.EvenUnitaryIndex Rank.r) : star (γ.1.val a b) = ((γ.1)⁻¹ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F).val b.swap a.swap := by
  rw [inv_eq, sh_ent, Sum.swap_swap, Sum.swap_swap]
  rfl
theorem conj_val (c : AutomorphicRepresentationsGL.CP F) (γ : UUq F) (k l : Fin (2 * Rank.r)) :
    star (AutomorphicRepresentationsGL.coE c ((reindexGL₃ γ.1).val k l)) = AutomorphicRepresentationsGL.coE c (((reindexGL₃ γ.1)⁻¹).val (blockSwapPerm l) (blockSwapPerm k)) := by
  obtain ⟨a, rfl⟩ := ix4.surjective k
  obtain ⟨b, rfl⟩ := ix4.surjective l
  rw [blockSwapPerm_blockIndex, blockSwapPerm_blockIndex, ← map_inv, reindex_val_blockIndex, reindex_val_blockIndex, ← star_ent]
  exact (IsCMField.complexEmbedding_complexConj F _ _).symm
end ConjugateBlockEntries
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
namespace WeightedShifting
namespace ProductMatrixTensor

def piMat {R : Type} [CommRing R] {ι : Type} [Fintype ι] {κ : ι → Type}
    (A : ∀ i, Matrix (κ i) (κ i) R) : Matrix (∀ i, κ i) (∀ i, κ i) R :=
  fun I J => ∏ i, A i (I i) (J i)

theorem piMat_mul {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] {κ : ι → Type}
    [∀ i, Fintype (κ i)] (A B : ∀ i, Matrix (κ i) (κ i) R) :
    piMat (fun i => A i * B i) = piMat A * piMat B := by
  ext I J
  simp only [piMat, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun K _ => ?_)
  exact Finset.prod_mul_distrib

theorem piMat_one {R : Type} [CommRing R] {ι : Type} [Fintype ι] {κ : ι → Type}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] :
    piMat (fun i => (1 : Matrix (κ i) (κ i) R)) = 1 := by
  ext I J
  simp only [piMat]
  by_cases h : I = J
  · subst h
    simp
  · rw [Matrix.one_apply_ne h]
    obtain ⟨i, hi⟩ : ∃ i, I i ≠ J i := not_forall.mp (fun hc => h (funext hc))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem tens_eq {R : Type} [CommRing R] {N : ℕ} (m : ℕ) (g : Matrix (Fin N) (Fin N) R) :
    AutomorphicCohomology.tens m g = piMat (fun _ : Fin m => g) := rfl

theorem tprod_eq {R : Type} [CommRing R] {N r : ℕ} (X : Fin r → Matrix (Fin N) (Fin N) R) (a : Fin r → ℕ) :
    tprod X a = piMat (fun i => AutomorphicCohomology.tens (a i) (X i)) := rfl

end ProductMatrixTensor

theorem tensorProdMultiplicative_holds : TensorProdMultiplicative := by
  intro R _ N r X Y a
  constructor
  · rw [ProductMatrixTensor.tprod_eq, ProductMatrixTensor.tprod_eq, ProductMatrixTensor.tprod_eq, ← ProductMatrixTensor.piMat_mul]
    congr 1
    funext i
    rw [ProductMatrixTensor.tens_eq, ProductMatrixTensor.tens_eq, ProductMatrixTensor.tens_eq, ← ProductMatrixTensor.piMat_mul]
  · rw [ProductMatrixTensor.tprod_eq]
    have h : (fun i => AutomorphicCohomology.tens (a i) (1 : Matrix (Fin N) (Fin N) R)) = fun i => 1 := by
      funext i
      rw [ProductMatrixTensor.tens_eq, ProductMatrixTensor.piMat_one]
    rw [h, ProductMatrixTensor.piMat_one]

end WeightedShifting

end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace StandardDualTensor
open scoped Matrix
open Matrix NumberField
open AdelicSymplecticBasics (Pl Fv)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent reindexGL₃ ix4)
open ConjugateBlockEntries (blockSwapPerm)
def standardFactor {T : Type} {n : ℕ} (c : T) : (T → GL (Fin n) ℂ) →* Matrix (Fin n) (Fin n) ℂ :=
  (Units.coeHom _).comp (Pi.evalMonoidHom (fun _ => GL (Fin n) ℂ) c)
def dualFactor₂ {T : Type} {n : ℕ} (c : T) : (T → GL (Fin n) ℂ) →* Matrix (Fin n) (Fin n) ℂ where
  toFun x := (((x c)⁻¹ : GL (Fin n) ℂ).val)ᵀ
  map_one' := by simp
  map_mul' x y := by
    show (((x c * y c)⁻¹ : GL (Fin n) ℂ).val)ᵀ = _
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
theorem standardFactor_apply {T : Type} {n : ℕ} (c : T) (x : T → GL (Fin n) ℂ) : standardFactor c x = (x c).val := rfl
theorem dualFactor_apply {T : Type} {n : ℕ} (c : T) (x : T → GL (Fin n) ℂ) : dualFactor₂ c x = (((x c)⁻¹ : GL (Fin n) ℂ).val)ᵀ := rfl
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]
def pm : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ →* Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ blockSwapPerm.symm).toRingEquiv.toMonoidHom
theorem blockSwapMatrix_apply (M : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ) (k l : Fin (2 * Rank.r)) :
    pm M k l = M (blockSwapPerm k) (blockSwapPerm l) := by
  simp [pm, Matrix.coe_reindexAlgEquiv]
def fS {T : Type} (s : T ⊕ T) : (T → GL (Fin (2 * Rank.r)) ℂ) →* Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ :=
  Sum.elim (fun c => standardFactor c) (fun c => pm.comp (dualFactor₂ c)) s
def fD {T : Type} (s : T ⊕ T) : (T → GL (Fin (2 * Rank.r)) ℂ) →* Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) ℂ :=
  Sum.elim (fun c => dualFactor₂ c) (fun c => pm.comp (standardFactor c)) s
theorem app_mul {r : ℕ} {M : Type} [Monoid M] (f g : Fin r → M) (f' g' : Fin r → M) :
    Fin.append (fun i => f i * f' i) (fun i => g i * g' i) = fun j => Fin.append f g j * Fin.append f' g' j := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp only [Fin.append_left, Fin.append_right]
theorem app_one {r : ℕ} {M : Type} [Monoid M] : Fin.append (fun _ : Fin r => (1 : M)) (fun _ : Fin r => (1 : M)) = fun _ => 1 := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp only [Fin.append_left, Fin.append_right]
def TensorPowerProductRep {T : Type} {r : ℕ} (s : Fin r → T ⊕ T) (a b : Fin r → ℕ) :
    (T → GL (Fin (2 * Rank.r)) ℂ) →* Matrix (TensorPowerIndex r a b) (TensorPowerIndex r a b) ℂ where
  toFun x := tprod (Fin.append (fun i => fS (s i) x) (fun i => fD (s i) x)) (Fin.append a b)
  map_one' := by
    simp only [map_one]
    rw [app_one]
    exact (tensorProdMultiplicative_holds ℂ _ _ (fun _ => 1) (fun _ => 1) _).2
  map_mul' x y := by
    simp only [map_mul]
    rw [app_mul]
    exact (tensorProdMultiplicative_holds ℂ _ _ _ _ _).1
theorem tensorRep_apply_eq_tprod_append {T : Type} {r : ℕ} (s : Fin r → T ⊕ T) (a b : Fin r → ℕ) (x : T → GL (Fin (2 * Rank.r)) ℂ) :
    TensorPowerProductRep s a b x = tprod (Fin.append (fun i => fS (s i) x) (fun i => fD (s i) x)) (Fin.append a b) := rfl
end StandardDualTensor
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace MonomialCharacters
open scoped Matrix
open Matrix
open IwahoriModel (Rank)
open StandardDualTensor
open ConjugateBlockEntries (blockSwapPerm)
variable {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}
def mono (d : T → Fin n → ℂ) (μ : T → Fin n → ℤ) : ℂ := ∏ t, ∏ i, d t i ^ μ t i
theorem mono_mul (d : T → Fin n → ℂ) (hd : ∀ t i, d t i ≠ 0) (μ ν : T → Fin n → ℤ) :
    mono d μ * mono d ν = mono d (μ + ν) := by
  simp only [mono, ← Finset.prod_mul_distrib, Pi.add_apply, zpow_add₀ (hd _ _)]
theorem mono_prod {ι : Type} (s : Finset ι) (d : T → Fin n → ℂ) (hd : ∀ t i, d t i ≠ 0) (μ : ι → T → Fin n → ℤ) :
    ∏ j ∈ s, mono d (μ j) = mono d (∑ j ∈ s, μ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mono]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, mono_mul d hd]
def sg (c : T) (k : Fin n) (e : ℤ) : T → Fin n → ℤ := fun t i => if t = c ∧ i = k then e else 0
theorem monomial_single_exponent (d : T → Fin n → ℂ) (c : T) (k : Fin n) (e : ℤ) : mono d (sg c k e) = d c k ^ e := by
  rw [mono, Finset.prod_eq_single c, Finset.prod_eq_single k]
  · simp [sg]
  · intro i _ hi; simp [sg, hi]
  · simp
  · intro t _ ht; simp [sg, ht]
  · simp
theorem inv_diag (g : GL (Fin n) ℂ) (h : g.val.IsDiag) (k : Fin n) : g.val k k * ((g⁻¹ : GL (Fin n) ℂ).val k k) = 1 := by
  have e : (g * g⁻¹ : GL (Fin n) ℂ).val k k = (1 : GL (Fin n) ℂ).val k k := by rw [mul_inv_cancel]
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single k] at e
  · simpa using e
  · intro l _ hl; rw [h (Ne.symm hl), zero_mul]
  · simp
theorem inv_off (g : GL (Fin n) ℂ) (h : g.val.IsDiag) (k l : Fin n) (hkl : k ≠ l) : (g⁻¹ : GL (Fin n) ℂ).val k l = 0 := by
  have e : (g⁻¹ * g : GL (Fin n) ℂ).val k l = (1 : GL (Fin n) ℂ).val k l := by rw [inv_mul_cancel]
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single l, Units.val_one, Matrix.one_apply_ne hkl] at e
  · have hl := inv_diag g h l
    rcases mul_eq_zero.1 e with e | e
    · exact e
    · rw [e, zero_mul] at hl; exact absurd hl zero_ne_one
  · intro m _ hm; rw [h hm, mul_zero]
  · simp
theorem inv_diag_entry_of_isDiag (g : GL (Fin n) ℂ) (h : g.val.IsDiag) (k : Fin n) : (g⁻¹ : GL (Fin n) ℂ).val k k = (g.val k k)⁻¹ :=
  (eq_inv_of_mul_eq_one_right (inv_diag g h k))
theorem diag_entry_ne_zero_of_isDiag (g : GL (Fin n) ℂ) (h : g.val.IsDiag) (k : Fin n) : g.val k k ≠ 0 := fun e => by
  have := inv_diag g h k
  rw [e, zero_mul] at this
  exact zero_ne_one this
end MonomialCharacters
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace TensorDiagonalWeights
open scoped Matrix
open Matrix
open IwahoriModel (Rank)
open StandardDualTensor MonomialCharacters
open ConjugateBlockEntries (blockSwapPerm)
variable [Rank] {T : Type} [Fintype T] [DecidableEq T]
def wS (s : T ⊕ T) (k : Fin (2 * Rank.r)) : T → Fin (2 * Rank.r) → ℤ :=
  Sum.elim (fun c => sg c k 1) (fun c => sg c (blockSwapPerm k) (-1)) s
def wD (s : T ⊕ T) (k : Fin (2 * Rank.r)) : T → Fin (2 * Rank.r) → ℤ :=
  Sum.elim (fun c => sg c k (-1)) (fun c => sg c (blockSwapPerm k) 1) s
def dg (x : T → GL (Fin (2 * Rank.r)) ℂ) : T → Fin (2 * Rank.r) → ℂ := fun t i => (x t).val i i
theorem fS_off (s : T ⊕ T) (x : T → GL (Fin (2 * Rank.r)) ℂ) (hx : ∀ t, (x t).val.IsDiag) (k l : Fin (2 * Rank.r))
    (h : k ≠ l) : fS s x k l = 0 := by
  rcases s with c | c
  · exact hx c h
  · show pm (dualFactor₂ c x) k l = 0
    rw [blockSwapMatrix_apply, dualFactor_apply, Matrix.transpose_apply]
    exact inv_off _ (hx c) _ _ (fun e => h (blockSwapPerm.injective e).symm)
theorem dualSideFactor_offDiag_eq_zero (s : T ⊕ T) (x : T → GL (Fin (2 * Rank.r)) ℂ) (hx : ∀ t, (x t).val.IsDiag) (k l : Fin (2 * Rank.r))
    (h : k ≠ l) : fD s x k l = 0 := by
  rcases s with c | c
  · show dualFactor₂ c x k l = 0
    rw [dualFactor_apply, Matrix.transpose_apply]
    exact inv_off _ (hx c) _ _ (Ne.symm h)
  · show pm (standardFactor c x) k l = 0
    rw [blockSwapMatrix_apply, standardFactor_apply]
    exact hx c (fun e => h (blockSwapPerm.injective e))
theorem fS_diag (s : T ⊕ T) (x : T → GL (Fin (2 * Rank.r)) ℂ) (hx : ∀ t, (x t).val.IsDiag) (k : Fin (2 * Rank.r)) :
    fS s x k k = MonomialCharacters.mono (dg x) (wS s k) := by
  rcases s with c | c
  · rw [wS, Sum.elim_inl, monomial_single_exponent, zpow_one]; rfl
  · show pm (dualFactor₂ c x) k k = _
    rw [blockSwapMatrix_apply, dualFactor_apply, Matrix.transpose_apply, inv_diag_entry_of_isDiag _ (hx c), wS, Sum.elim_inr, monomial_single_exponent, _root_.zpow_neg_one]
    rfl
theorem dualSideFactor_diag_eq_monomial (s : T ⊕ T) (x : T → GL (Fin (2 * Rank.r)) ℂ) (hx : ∀ t, (x t).val.IsDiag) (k : Fin (2 * Rank.r)) :
    fD s x k k = MonomialCharacters.mono (dg x) (wD s k) := by
  rcases s with c | c
  · show dualFactor₂ c x k k = _
    rw [dualFactor_apply, Matrix.transpose_apply, inv_diag_entry_of_isDiag _ (hx c), wD, Sum.elim_inl, monomial_single_exponent, _root_.zpow_neg_one]
    rfl
  · show pm (standardFactor c x) k k = _
    rw [blockSwapMatrix_apply, standardFactor_apply, wD, Sum.elim_inr, monomial_single_exponent, zpow_one]
    rfl
def wA {r : ℕ} (s : Fin r → T ⊕ T) (j : Fin (r + r)) (k : Fin (2 * Rank.r)) : T → Fin (2 * Rank.r) → ℤ :=
  Fin.append (fun i => wS (s i) k) (fun i => wD (s i) k) j
theorem app_off {r : ℕ} (s : Fin r → T ⊕ T) (j : Fin (r + r)) (x : T → GL (Fin (2 * Rank.r)) ℂ)
    (hx : ∀ t, (x t).val.IsDiag) (k l : Fin (2 * Rank.r)) (h : k ≠ l) :
    Fin.append (fun i => fS (s i) x) (fun i => fD (s i) x) j k l = 0 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp only [Fin.append_left, Fin.append_right]
  · exact fS_off _ x hx k l h
  · exact dualSideFactor_offDiag_eq_zero _ x hx k l h
theorem app_diag {r : ℕ} (s : Fin r → T ⊕ T) (j : Fin (r + r)) (x : T → GL (Fin (2 * Rank.r)) ℂ)
    (hx : ∀ t, (x t).val.IsDiag) (k : Fin (2 * Rank.r)) :
    Fin.append (fun i => fS (s i) x) (fun i => fD (s i) x) j k k = MonomialCharacters.mono (dg x) (wA s j k) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp only [wA, Fin.append_left, Fin.append_right]
  · exact fS_diag _ x hx k
  · exact dualSideFactor_diag_eq_monomial _ x hx k
theorem RR_mulVec_single_of_isDiag {r : ℕ} (s : Fin r → T ⊕ T) (a b : Fin r → ℕ) (x : T → GL (Fin (2 * Rank.r)) ℂ)
    (hx : ∀ t, (x t).val.IsDiag) (p : TensorPowerIndex r a b) :
    TensorPowerProductRep s a b x *ᵥ Pi.single p 1 = MonomialCharacters.mono (dg x) (∑ j, ∑ t, wA s j (p j t)) • Pi.single p 1 := by
  have hd : ∀ t i, dg x t i ≠ 0 := fun t i => diag_entry_ne_zero_of_isDiag _ (hx t) i
  ext q
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, smul_eq_mul, tensorRep_apply_eq_tprod_append]
  simp only [tprod, AutomorphicCohomology.tens]
  by_cases hq : q = p
  · subst hq
    rw [Pi.single_eq_same, mul_one]
    simp only [app_diag s _ x hx]
    rw [Finset.prod_congr rfl (fun j _ => mono_prod _ _ hd _), mono_prod _ _ hd]
  · rw [Pi.single_eq_of_ne hq, mul_zero]
    obtain ⟨j, t, hjt⟩ : ∃ j t, q j t ≠ p j t := by
      by_contra hc
      push_neg at hc
      exact hq (funext fun j => funext fun t => hc j t)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Finset.prod_eq_zero (Finset.mem_univ t) (app_off s j x hx _ _ hjt))
end TensorDiagonalWeights
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace DeterminantPowerPolynomial
open scoped Matrix
open Matrix
variable {T : Type} [Fintype T] {n : ℕ}
def dP (t : T) : MvPolynomial (T × Fin n × Fin n) ℂ := (Matrix.of fun i j => MvPolynomial.X (t, i, j)).det
def evalMatrixEntries (x : T → GL (Fin n) ℂ) : MvPolynomial (T × Fin n × Fin n) ℂ →+* ℂ :=
  MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2)
theorem eval_mapMatrix_X_eq_val (x : T → GL (Fin n) ℂ) (t : T) :
    (evalMatrixEntries x).mapMatrix (Matrix.of fun i j => (MvPolynomial.X (t, i, j) : MvPolynomial (T × Fin n × Fin n) ℂ)) = (x t).val := by
  ext i j
  simp [evalMatrixEntries]
theorem eval_detPolynomial_eq_det (x : T → GL (Fin n) ℂ) (t : T) : evalMatrixEntries x (dP t) = (x t).val.det := by
  rw [dP, RingHom.map_det, eval_mapMatrix_X_eq_val]
def ProductOfDeterminants (x : T → GL (Fin n) ℂ) : ℂ := ∏ t, (x t).val.det
def IsPolynomialAfterDetPow (k : ℕ) (f : (T → GL (Fin n) ℂ) → ℂ) : Prop :=
  ∃ P : MvPolynomial (T × Fin n × Fin n) ℂ, ∀ x, f x * ProductOfDeterminants x ^ k = evalMatrixEntries x P
theorem isPolynomialAfterDetPow_mul {k l : ℕ} {f g : (T → GL (Fin n) ℂ) → ℂ} (hf : IsPolynomialAfterDetPow k f) (hg : IsPolynomialAfterDetPow l g) :
    IsPolynomialAfterDetPow (k + l) (fun x => f x * g x) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun x => by rw [map_mul, ← hP, ← hQ, pow_add]; ring⟩
theorem isPolynomialAfterDetPow_prod {ι : Type} (s : Finset ι) (k : ι → ℕ) (f : ι → (T → GL (Fin n) ℂ) → ℂ) (h : ∀ i ∈ s, IsPolynomialAfterDetPow (k i) (f i)) :
    IsPolynomialAfterDetPow (∑ i ∈ s, k i) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun x => by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have := isPolynomialAfterDetPow_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa [Finset.prod_insert ha] using this
theorem isPolynomialAfterDetPow_entry (c : T) (i j : Fin n) : IsPolynomialAfterDetPow 1 (fun x : T → GL (Fin n) ℂ => (x c).val i j) :=
  ⟨MvPolynomial.X (c, i, j) * ∏ t, dP t, fun x => by
    rw [map_mul, map_prod, pow_one, ProductOfDeterminants]
    simp only [eval_detPolynomial_eq_det]
    simp [evalMatrixEntries]⟩
theorem det_ne (g : GL (Fin n) ℂ) : g.val.det ≠ 0 := by
  have := (Matrix.isUnit_iff_isUnit_det g.val).1 g.isUnit
  exact this.ne_zero
theorem isPolynomialAfterDetPow_inv_entry [DecidableEq T] (c : T) (i j : Fin n) :
    IsPolynomialAfterDetPow 1 (fun x : T → GL (Fin n) ℂ => ((x c)⁻¹ : GL (Fin n) ℂ).val i j) :=
  ⟨(Matrix.of fun i j => (MvPolynomial.X (c, i, j) : MvPolynomial (T × Fin n × Fin n) ℂ)).adjugate i j *
      ∏ t ∈ Finset.univ.erase c, dP t, fun x => by
    rw [map_mul, map_prod, pow_one, ProductOfDeterminants, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
    simp only [eval_detPolynomial_eq_det]
    have e1 : evalMatrixEntries x ((Matrix.of fun i j => (MvPolynomial.X (c, i, j) : MvPolynomial (T × Fin n × Fin n) ℂ)).adjugate i j) =
        (x c).val.adjugate i j := by
      rw [← eval_mapMatrix_X_eq_val x c, ← RingHom.map_adjugate]
      rfl
    rw [e1, Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    have := det_ne (x c)
    field_simp⟩
theorem isPolynomialAfterDetPow_succ {k : ℕ} {f : (T → GL (Fin n) ℂ) → ℂ} (h : IsPolynomialAfterDetPow k f) : IsPolynomialAfterDetPow (k + 1) f := by
  obtain ⟨P, hP⟩ := h
  exact ⟨P * ∏ t, dP t, fun x => by rw [map_mul, map_prod, ← hP, pow_succ, ProductOfDeterminants]; simp only [eval_detPolynomial_eq_det]; ring⟩
end DeterminantPowerPolynomial
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace TensorRationality
open scoped Matrix
open Matrix
open IwahoriModel (Rank)
open StandardDualTensor DeterminantPowerPolynomial
variable [Rank] {T : Type} [Fintype T] [DecidableEq T]
theorem isPolynomialAfterDetPow_standardSideFactor (s : T ⊕ T) (k l : Fin (2 * Rank.r)) : IsPolynomialAfterDetPow 1 (fun x => fS s x k l) := by
  rcases s with c | c
  · exact isPolynomialAfterDetPow_entry c k l
  · show IsPolynomialAfterDetPow 1 (fun x => pm (dualFactor₂ c x) k l)
    simp only [blockSwapMatrix_apply, dualFactor_apply, Matrix.transpose_apply]
    exact isPolynomialAfterDetPow_inv_entry c _ _
theorem isPolynomialAfterDetPow_dualSideFactor (s : T ⊕ T) (k l : Fin (2 * Rank.r)) : IsPolynomialAfterDetPow 1 (fun x => fD s x k l) := by
  rcases s with c | c
  · show IsPolynomialAfterDetPow 1 (fun x => dualFactor₂ c x k l)
    simp only [dualFactor_apply, Matrix.transpose_apply]
    exact isPolynomialAfterDetPow_inv_entry c _ _
  · show IsPolynomialAfterDetPow 1 (fun x => pm (standardFactor c x) k l)
    simp only [blockSwapMatrix_apply, standardFactor_apply]
    exact isPolynomialAfterDetPow_entry c _ _
theorem isPolynomialAfterDetPow_append {r : ℕ} (s : Fin r → T ⊕ T) (j : Fin (r + r)) (k l : Fin (2 * Rank.r)) :
    IsPolynomialAfterDetPow 1 (fun x => Fin.append (fun i => fS (s i) x) (fun i => fD (s i) x) j k l) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp only [Fin.append_left, Fin.append_right]
  · exact isPolynomialAfterDetPow_standardSideFactor _ k l
  · exact isPolynomialAfterDetPow_dualSideFactor _ k l
theorem polRd {r : ℕ} (s : Fin r → T ⊕ T) (a b : Fin r → ℕ) : RationalRepresentationStatements.IsRationalRepresentation (TensorPowerProductRep s a b) := by
  have h : ∀ p q : TensorPowerIndex r a b, IsPolynomialAfterDetPow (∑ j, ∑ t : Fin (Fin.append a b j), 1) (fun x => TensorPowerProductRep s a b x p q) := fun p q =>
    isPolynomialAfterDetPow_prod Finset.univ _ _ (fun j _ => isPolynomialAfterDetPow_prod Finset.univ (fun _ => 1)
      (fun t x => Fin.append (fun i => fS (s i) x) (fun i => fD (s i) x) j (p j t) (q j t)) (fun t _ => isPolynomialAfterDetPow_append s j _ _))
  choose P hP using h
  exact ⟨_, P, fun x p q => hP p q x⟩
end TensorRationality
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace TensorReindexing
open scoped Matrix
open Matrix NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent reindexGL₃ ix4)
open ConjugateBlockEntries (blockSwapPerm)
open StandardDualTensor
theorem tprod_map {R S G : Type} [CommRing R] [CommRing S] [FunLike G R S] [RingHomClass G R S] (f : G) {N r : ℕ} (X : Fin r → Matrix (Fin N) (Fin N) R)
    (a : Fin r → ℕ) : (tprod X a).map f = tprod (fun i => (X i).map f) a := by
  ext I J
  simp [tprod, AutomorphicCohomology.tens, map_prod]
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]
theorem reix_inv_eq_inv (γ : UUq F) : reindexGL₃ (γ⁻¹).1 = (reindexGL₃ γ.1)⁻¹ := by
  rw [← map_inv]
  rfl
theorem ent_std {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (w : Pl F) (σ : F →+* ℂ) (e : Fv F w →+* Ql p)
    (h : IsContinuousExtensionToCompletion ι σ w e) (γ : UUq F) (k l : Fin (2 * Rank.r)) :
    ι (e ((unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ)).val k l)) = σ ((reindexGL₃ γ.1).val k l) := by
  rw [ConjugateBlockEntries.cmp_val, Matrix.map_apply, h.2, RingEquiv.apply_symm_apply]
theorem ent_inv {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (w : Pl F) (σ : F →+* ℂ) (e : Fv F w →+* Ql p)
    (h : IsContinuousExtensionToCompletion ι σ w e) (γ : UUq F) (k l : Fin (2 * Rank.r)) :
    ι (e (((unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ))⁻¹ : GL _ _).val k l)) = σ (((reindexGL₃ γ.1)⁻¹ : GL _ _).val k l) := by
  rw [← map_inv, ← map_inv, ent_std ι w σ e h, reix_inv_eq_inv]
theorem glmap_val (c : AutomorphicRepresentationsGL.CP F) (g : GL (Fin (2 * Rank.r)) F) (k l : Fin (2 * Rank.r)) :
    (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE c) g).val k l = AutomorphicRepresentationsGL.coE c (g.val k l) := rfl
theorem glmap_inv (c : AutomorphicRepresentationsGL.CP F) (g : GL (Fin (2 * Rank.r)) F) (k l : Fin (2 * Rank.r)) :
    ((Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE c) g)⁻¹ : GL _ ℂ).val k l = AutomorphicRepresentationsGL.coE c ((g⁻¹ : GL _ F).val k l) := by
  rw [← map_inv]; rfl
theorem star_apply (c : AutomorphicRepresentationsGL.CP F) (x : F) : ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE c) x = star (AutomorphicRepresentationsGL.coE c x) := rfl
theorem eTr (c : AutomorphicRepresentationsGL.CP F) : AutomorphicCohomology.EmbeddingBijection.eT F (.inr c) = ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE c) := rfl
theorem fS_inr (c : AutomorphicRepresentationsGL.CP F) (x : AutomorphicRepresentationsGL.CP F → GL (Fin (2 * Rank.r)) ℂ) : fS (.inr c) x = pm (dualFactor₂ c x) := rfl
theorem dualSideFactor_inr (c : AutomorphicRepresentationsGL.CP F) (x : AutomorphicRepresentationsGL.CP F → GL (Fin (2 * Rank.r)) ℂ) : fD (.inr c) x = pm (standardFactor c x) := rfl
theorem tens_eq {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (w : Pl F) {r : ℕ} (τ : Fin r → (F →+* ℂ))
    (e : Fin r → (Fv F w →+* Ql p)) (a b : Fin r → ℕ) (hex : ∀ i, IsContinuousExtensionToCompletion ι (τ i) w (e i)) (γ : UUq F) :
    (tensorPowerRep w e a b (unitaryLocalComponent w (rationalToAdelicUnitary₂ F γ))).map ι =
      TensorPowerProductRep (fun i => (AutomorphicCohomology.EmbeddingBijection.eT F).symm (τ i)) a b (fun c => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE c) (reindexGL₃ γ.1)) := by
  rw [tensorPowerRep, tprod_map, tensorRep_apply_eq_tprod_append]
  congr 1
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp only [Fin.append_left, Fin.append_right] <;> ext k l
  · rw [Matrix.map_apply, Matrix.map_apply, ent_std ι w (τ i) (e i) (hex i)]
    have ht : τ i = AutomorphicCohomology.EmbeddingBijection.eT F ((AutomorphicCohomology.EmbeddingBijection.eT F).symm (τ i)) := (Equiv.apply_symm_apply _ _).symm
    generalize (AutomorphicCohomology.EmbeddingBijection.eT F).symm (τ i) = t at ht ⊢
    rw [ht]
    rcases t with c | c
    · show AutomorphicRepresentationsGL.coE c _ = standardFactor c _ k l
      rw [standardFactor_apply, glmap_val]
    · rw [eTr, fS_inr, blockSwapMatrix_apply, dualFactor_apply, Matrix.transpose_apply, glmap_inv, star_apply, ConjugateBlockEntries.conj_val]
  · rw [Matrix.map_apply, Matrix.transpose_apply, Matrix.map_apply, ent_inv ι w (τ i) (e i) (hex i)]
    have ht : τ i = AutomorphicCohomology.EmbeddingBijection.eT F ((AutomorphicCohomology.EmbeddingBijection.eT F).symm (τ i)) := (Equiv.apply_symm_apply _ _).symm
    generalize (AutomorphicCohomology.EmbeddingBijection.eT F).symm (τ i) = t at ht ⊢
    rw [ht]
    rcases t with c | c
    · show AutomorphicRepresentationsGL.coE c _ = dualFactor₂ c _ k l
      rw [dualFactor_apply, Matrix.transpose_apply, glmap_inv]
    · rw [eTr, dualSideFactor_inr, blockSwapMatrix_apply, standardFactor_apply, glmap_val, star_apply, ← reix_inv_eq_inv, ConjugateBlockEntries.conj_val, reix_inv_eq_inv, inv_inv]
end TensorReindexing
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace TensorWeightBound
open scoped Matrix
open Matrix
open IwahoriModel (Rank)
open StandardDualTensor MonomialCharacters TensorDiagonalWeights
open ConjugateBlockEntries (blockSwapPerm)
variable [Rank] {T : Type} [Fintype T] [DecidableEq T]
def cof (s : T ⊕ T) : T := Sum.elim id id s
theorem bd_S (s : T ⊕ T) (k : Fin (2 * Rank.r)) (c : T) (i : Fin (2 * Rank.r)) :
    |wS s k c i| ≤ if cof s = c then 1 else 0 := by
  rcases s with d | d <;> by_cases h : c = d <;> simp [wS, sg, cof, h, eq_comm] <;> split_ifs <;> simp
theorem bd_D (s : T ⊕ T) (k : Fin (2 * Rank.r)) (c : T) (i : Fin (2 * Rank.r)) :
    |wD s k c i| ≤ if cof s = c then 1 else 0 := by
  rcases s with d | d <;> by_cases h : c = d <;> simp [wD, sg, cof, h, eq_comm] <;> split_ifs <;> simp
theorem bd_A {r : ℕ} (s : Fin r → T ⊕ T) (j : Fin (r + r)) (k : Fin (2 * Rank.r)) (c : T) (i : Fin (2 * Rank.r)) :
    |wA s j k c i| ≤ if cof (Fin.append s s j) = c then 1 else 0 := by
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;> simp only [wA, Fin.append_left, Fin.append_right]
  · exact bd_S _ k c i
  · exact bd_D _ k c i
theorem card_two {r : ℕ} (s : Fin r → T ⊕ T) (hs : Function.Injective s) (c : T) :
    (Finset.univ.filter fun i => cof (s i) = c).card ≤ 2 := by
  have h : (Finset.univ.filter fun i => cof (s i) = c).card ≤ ({Sum.inl c, Sum.inr c} : Finset (T ⊕ T)).card := by
    apply Finset.card_le_card_of_injOn s
    · intro i hi
      have hi' : cof (s i) = c := (Finset.mem_filter.1 hi).2
      rcases hsi : s i with d | d <;> rw [hsi] at hi' <;> simp [cof] at hi' <;> simp [hi']
    · exact hs.injOn
  exact h.trans (Finset.card_le_two)
theorem wt_bd {r : ℕ} (s : Fin r → T ⊕ T) (hs : Function.Injective s) (a b : Fin r → ℕ) (B : ℕ)
    (hab : ∀ i, a i ≤ B ∧ b i ≤ B) (p : TensorPowerIndex r a b) (c : T) (i : Fin (2 * Rank.r)) :
    |(∑ j, ∑ t, wA s j (p j t)) c i| ≤ ((4 * B : ℕ) : ℤ) := by
  simp only [Finset.sum_apply]
  have h1 : |∑ j, ∑ t, wA s j (p j t) c i| ≤ ∑ j : Fin (r + r), ((Fin.append a b j : ℕ) : ℤ) * if cof (Fin.append s s j) = c then 1 else 0 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun t _ => bd_A s j (p j t) c i).trans ?_
    simp
  refine h1.trans ?_
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have h2 : ∀ l, ((a l : ℕ) : ℤ) * (if cof (s l) = c then 1 else 0) + ((b l : ℕ) : ℤ) * (if cof (s l) = c then 1 else 0) ≤
      ((2 * B : ℕ) : ℤ) * (if cof (s l) = c then 1 else 0) := fun l => by
    split_ifs <;> push_cast <;> have := hab l <;> omega
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum fun l _ => h2 l).trans ?_
  rw [← Finset.mul_sum, Finset.sum_boole]
  have h3 := card_two s hs c
  push_cast
  have h4 : ((Finset.univ.filter fun l => cof (s l) = c).card : ℤ) ≤ 2 := by exact_mod_cast h3
  nlinarith
end TensorWeightBound
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace AlgebraicDecompositionWeights
open scoped Matrix
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ reindexGL₃)
open scoped Classical
section wts
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
def wt (X : AutomorphicRepresentationsGL.CP F → AutomorphicCohomology.HighestWeightReduction.HighestWeightModel (2 * Rank.r)) (σ : F →+* ℂ) : Fin (2 * Rank.r) → ℤ :=
  Sum.elim (fun c => (X c).a) (fun c t => -(X c).a t.rev) ((AutomorphicCohomology.EmbeddingBijection.eT F).symm σ)
theorem wt_co (X : AutomorphicRepresentationsGL.CP F → AutomorphicCohomology.HighestWeightReduction.HighestWeightModel (2 * Rank.r)) (c : AutomorphicRepresentationsGL.CP F) : wt X (AutomorphicRepresentationsGL.coE c) = (X c).a := by
  simp [wt, AutomorphicCohomology.EmbeddingBijection.eT_l]
theorem weight_conjugate_embedding (X : AutomorphicRepresentationsGL.CP F → AutomorphicCohomology.HighestWeightReduction.HighestWeightModel (2 * Rank.r)) (c : AutomorphicRepresentationsGL.CP F) :
    wt X (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE c)) = fun t => -(X c).a t.rev := by
  simp [wt, AutomorphicCohomology.EmbeddingBijection.eT_r]
theorem eT_inl (c : AutomorphicRepresentationsGL.CP F) : (AutomorphicCohomology.EmbeddingBijection.eT F) (.inl c) = AutomorphicRepresentationsGL.coE c := rfl
theorem eT_inr (c : AutomorphicRepresentationsGL.CP F) : (AutomorphicCohomology.EmbeddingBijection.eT F) (.inr c) = ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE c) := rfl
def mkW (X : AutomorphicRepresentationsGL.CP F → AutomorphicCohomology.HighestWeightReduction.HighestWeightModel (2 * Rank.r)) : AutomorphicCohomology.UnitaryWeight F where
  a := wt X
  anti σ := by
    obtain ⟨s, rfl⟩ := (AutomorphicCohomology.EmbeddingBijection.eT F).surjective σ
    rcases s with c | c
    · rw [eT_inl, wt_co]; exact (X c).anti
    · rw [eT_inr, weight_conjugate_embedding]
      intro s t h
      simp only [neg_le_neg_iff]
      exact (X c).anti (Fin.rev_le_rev.2 h)
  cj σ i := by
    obtain ⟨s, rfl⟩ := (AutomorphicCohomology.EmbeddingBijection.eT F).surjective σ
    rcases s with c | c
    · rw [eT_inl, weight_conjugate_embedding, wt_co]
    · rw [eT_inr, show ComplexEmbedding.conjugate (ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE c)) = AutomorphicRepresentationsGL.coE c from star_star _,
        weight_conjugate_embedding, wt_co]
      simp
  d c := (X c).e
  ξ c := (X c).ξ
  hw c := by rw [wt_co]; exact (X c).hw
theorem abs_weight_le_of_forall_abs_le (X : AutomorphicRepresentationsGL.CP F → AutomorphicCohomology.HighestWeightReduction.HighestWeightModel (2 * Rank.r)) (B : ℕ) (h : ∀ c i, |(X c).a i| ≤ B) (σ : F →+* ℂ)
    (t : Fin (2 * Rank.r)) : |(mkW X).a σ t| ≤ B := by
  obtain ⟨s, rfl⟩ := (AutomorphicCohomology.EmbeddingBijection.eT F).surjective σ
  rcases s with c | c
  · show |wt X _ t| ≤ _
    rw [eT_inl, wt_co]; exact h c t
  · show |wt X _ t| ≤ _
    rw [eT_inr, weight_conjugate_embedding, abs_neg]; exact h c t.rev
theorem productModel_rho_eq (X : AutomorphicRepresentationsGL.CP F → AutomorphicCohomology.HighestWeightReduction.HighestWeightModel (2 * Rank.r)) (γ : UUq F) :
    (mkW X).ρ γ = Matrix.of (fun u v => ∏ c, (X c).ξ (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE c) (reindexGL₃ γ.1)) (u c) (v c)) :=
  rfl
end wts
theorem decAlg_of (hP : RationalRepresentationStatements.PolDec) (hU : RationalRepresentationStatements.UnitaryTensorPowerRational) : TensorDecompositionStatements.DecAlg := by
  intro _ B
  refine ⟨4 * B, ?_⟩
  intro F _ _ p _ ι w r τ e a b hτ hov hex hab hw
  obtain ⟨R, hR, hW, hγ⟩ := hU B F p ι w r τ e a b hτ hex hab
  obtain ⟨I, _, X, q, hb, hi, hbd⟩ := hP (AutomorphicRepresentationsGL.CP F) (2 * Rank.r) (TensorPowerIndex r a b) R (4 * B) hR hW
  refine ⟨I, inferInstance, fun j => mkW (X j), q, hb, fun j γ => ?_, fun j σ t => abs_weight_le_of_forall_abs_le (X j) (4 * B) (hbd j) σ t⟩
  rw [hγ]
  exact hi j _
end AlgebraicDecompositionWeights
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UnitaryTensorIdentification
open IwahoriModel (Rank)
open scoped Classical
theorem uTens_holds : RationalRepresentationStatements.UnitaryTensorPowerRational := by
  intro _ B F _ _ p _ ι w r τ e a b hτ hex hab
  have hs : Function.Injective fun i => (AutomorphicCohomology.EmbeddingBijection.eT F).symm (τ i) := (AutomorphicCohomology.EmbeddingBijection.eT F).symm.injective.comp hτ
  refine ⟨StandardDualTensor.TensorPowerProductRep (fun i => (AutomorphicCohomology.EmbeddingBijection.eT F).symm (τ i)) a b, TensorRationality.polRd _ a b, fun q => ⟨_, fun c i =>
    TensorWeightBound.wt_bd _ hs a b B hab q c i, fun x hx => TensorDiagonalWeights.RR_mulVec_single_of_isDiag _ a b x hx q⟩,
    fun γ => TensorReindexing.tens_eq ι w τ e a b hex γ⟩
end UnitaryTensorIdentification
namespace AlgebraicDecompositionProof
theorem decAlg_holds (hP : RationalRepresentationStatements.PolDec) : TensorDecompositionStatements.DecAlg :=
  AlgebraicDecompositionWeights.decAlg_of hP UnitaryTensorIdentification.uTens_holds
end AlgebraicDecompositionProof
end WeightedShifting
end
end
