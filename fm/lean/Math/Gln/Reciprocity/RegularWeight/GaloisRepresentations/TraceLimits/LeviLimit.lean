import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.SplitPrime
import Gln.Functoriality.SmallRank.ClassFieldTheory.AdmissibleCharacters.Places
import Gln.Reciprocity.RegularWeight.Algebra.Patching.NilpotentTwist
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.TraceSeparation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.BorderedDeterminant
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DegreeShifting.PrecisionReduction
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Congruences.Part01
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.FirstHeckeOperator
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Congruences.FrobeniusTrace
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Congruences.Cancellation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.GenericPolynomial
import Gln.Reciprocity.RegularWeight.GroupTheory.Characters.SeparatePoints
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.SatakePowerSums
import Gln.Reciprocity.RegularWeight.Assembly.LocalGlobalCompatibility.GaloisPointsFromVanishing
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.TaylorWilesPlaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.TaylorTraceConstruction
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.GaloisDoubledMultiset
import Gln.Reciprocity.RegularWeight.GroupTheory.Characters.Division
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DegreeShifting.FrobeniusApproximation
import Gln.Reciprocity.RegularWeight.Algebra.Ultraproducts.LosLimit
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.DivisibilityFromNorms
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Congruences.LyingOver
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.GramDeterminantNorm
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.IntegralForm
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.SiegelSatakeProduct
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.IntegralDivisibility
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.HeckeReductionSmallness
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DegreeShifting.Congruences
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace VariableSupportPredicate

def VOk {ι A : Type} [CommRing A] (Q : ι → Prop) (f : MvPolynomial ι A) : Prop := ∀ v ∈ f.vars, Q v

theorem varsSatisfy_add {ι A : Type} [CommRing A] (Q : ι → Prop) {f g : MvPolynomial ι A} (hf : VOk Q f) (hg : VOk Q g) :
    VOk Q (f + g) := fun v hv => (Finset.mem_union.1 (vars_add_subset f g hv)).elim (hf v) (hg v)
theorem varsSatisfy_mul {ι A : Type} [CommRing A] (Q : ι → Prop) {f g : MvPolynomial ι A} (hf : VOk Q f) (hg : VOk Q g) :
    VOk Q (f * g) := fun v hv => (Finset.mem_union.1 (vars_mul f g hv)).elim (hf v) (hg v)
theorem varsSatisfy_C {ι A : Type} [CommRing A] (Q : ι → Prop) (c : A) : VOk Q (C c : MvPolynomial ι A) := fun v hv => by
  rw [vars_C] at hv; exact absurd hv (Finset.notMem_empty v)
theorem varsSatisfy_zero {ι A : Type} [CommRing A] (Q : ι → Prop) : VOk Q (0 : MvPolynomial ι A) := by
  simpa using varsSatisfy_C Q (0 : A)
theorem varsSatisfy_one {ι A : Type} [CommRing A] (Q : ι → Prop) : VOk Q (1 : MvPolynomial ι A) := by
  simpa using varsSatisfy_C Q (1 : A)
theorem vOk_natCast {ι A : Type} [CommRing A] (Q : ι → Prop) (c : ℕ) : VOk Q (c : MvPolynomial ι A) := by
  rw [← map_natCast (C : A →+* MvPolynomial ι A)]; exact varsSatisfy_C Q _
theorem varsSatisfy_pow {ι A : Type} [CommRing A] (Q : ι → Prop) {f : MvPolynomial ι A} (hf : VOk Q f) (n : ℕ) :
    VOk Q (f ^ n) := fun v hv => hf v (vars_pow f n hv)
theorem varsSatisfy_sum {ι A P : Type} [CommRing A] (Q : ι → Prop) (s : Finset P) (f : P → MvPolynomial ι A)
    (hf : ∀ i ∈ s, VOk Q (f i)) : VOk Q (∑ i ∈ s, f i) :=
  Finset.sum_induction f (VOk Q) (fun _ _ => varsSatisfy_add Q) (varsSatisfy_zero Q) hf
theorem varsSatisfy_prod {ι A P : Type} [CommRing A] (Q : ι → Prop) (s : Finset P) (f : P → MvPolynomial ι A)
    (hf : ∀ i ∈ s, VOk Q (f i)) : VOk Q (∏ i ∈ s, f i) :=
  Finset.prod_induction f (VOk Q) (fun _ _ => varsSatisfy_mul Q) (varsSatisfy_one Q) hf
theorem varsSatisfy_X {ι A : Type} [CommRing A] [Nontrivial A] (Q : ι → Prop) (i : ι) (h : Q i) : VOk Q (X i : MvPolynomial ι A) :=
  fun v hv => by rw [vars_X, Finset.mem_singleton] at hv; exact hv ▸ h

theorem vOk_aeval {R σ ι A : Type} [CommRing R] [CommRing A] [Algebra R A] (Q' : σ → Prop) (Q : ι → Prop)
    (f : σ → MvPolynomial ι A) (hf : ∀ i, Q' i → VOk Q (f i)) (P : MvPolynomial σ R) (hP : VOk Q' P) :
    VOk Q (aeval f P) := by
  rw [aeval_def, eval₂_eq]
  refine varsSatisfy_sum Q _ _ fun d hd => varsSatisfy_mul Q ?_ (varsSatisfy_prod Q _ _ fun i hi => varsSatisfy_pow Q (hf i (hP i ?_)) _)
  · rw [MvPolynomial.algebraMap_apply]; exact varsSatisfy_C Q _
  · exact (mem_vars i).2 ⟨d, hd, hi⟩

end VariableSupportPredicate
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace GenericElementSplitVariables
open VariableSupportPredicate

variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]

theorem varsSatisfy_sub {ι A : Type} [CommRing A] (Q : ι → Prop) {f g : MvPolynomial ι A} (hf : VOk Q f) (hg : VOk Q g) :
    VOk Q (f - g) := by
  have hs : (f - g).vars ⊆ f.vars ∪ g.vars := by
    first | exact vars_sub_subset | exact vars_sub_subset f | exact vars_sub_subset f g
  exact fun v hv => (Finset.mem_union.1 (hs hv)).elim (hf v) (hg v)

def UnitaryIndexLiesOver (ℓ N : ℕ) (S : Finset (Pl F)) (x : UnitaryTraceFormula.Ix N S) : Prop := (ℓ : 𝓞 F) ∈ x.1.1.asIdeal
def GLIndexLiesOver (ℓ n : ℕ) (S : Finset (Pl F)) (y : IxG n S) : Prop := (ℓ : 𝓞 F) ∈ y.1.1.asIdeal

theorem vOk_tu (ℓ N : ℕ) (S : Finset (Pl F)) (w : Pl F) (hw : (ℓ : 𝓞 F) ∈ w.asIdeal) (i : ℕ) :
    VOk (UnitaryIndexLiesOver ℓ N S) (tu p N S w i) := by
  unfold tu
  split_ifs with h1 h2
  · exact varsSatisfy_one _
  · exact varsSatisfy_X _ _ hw
  · exact varsSatisfy_zero _

theorem vOk_tv (ℓ n : ℕ) (S : Finset (Pl F)) (w : Pl F) (hw : (ℓ : 𝓞 F) ∈ w.asIdeal) (i : ℕ) (b : Bool) :
    VOk (GLIndexLiesOver ℓ n S) (tv p n S w i b) := by
  unfold tv
  split_ifs with h1 h2
  · exact varsSatisfy_one _
  · exact varsSatisfy_X _ _ hw
  · exact varsSatisfy_zero _

theorem varsSatisfy_unitaryIndexLiesOver_generic (ℓ N : ℕ) (S : Finset (Pl F)) : VOk (UnitaryIndexLiesOver ℓ N S) (gen p N S ℓ) := by
  unfold gen
  refine finprod_mem_induction (VOk (UnitaryIndexLiesOver ℓ N S)) (varsSatisfy_one _) (fun _ _ => varsSatisfy_mul _) fun w hw => ?_
  unfold heckeResultantGenericElement
  refine varsSatisfy_mul _ (varsSatisfy_prod _ _ _ fun i _ => varsSatisfy_sub _ (varsSatisfy_pow _ (vOk_natCast _ _) _) (varsSatisfy_one _)) ?_
  exact vOk_aeval (fun _ => True) _ _ (fun i _ => vOk_tu ℓ N S w hw i) _ (fun _ _ => trivial)

theorem vOk_satU (ℓ n : ℕ) (S : Finset (Pl F)) (j : ℤ) (P : HeckeRingUnitaryAwayS p (2 * n) S) (hP : VOk (UnitaryIndexLiesOver ℓ (2 * n) S) P) :
    VOk (GLIndexLiesOver ℓ n S) (siegelSatake p n S j P) := by
  unfold siegelSatake
  rw [AlgHom.comp_apply]
  refine vOk_aeval (GLIndexLiesOver ℓ n S) _ _ (fun x hx => varsSatisfy_mul _ (varsSatisfy_C _ _) (varsSatisfy_X _ _ hx)) _ ?_
  refine vOk_aeval (UnitaryIndexLiesOver ℓ (2 * n) S) _ _ (fun x hx => ?_) _ hP
  refine varsSatisfy_sum _ _ _ fun a _ => varsSatisfy_sum _ _ _ fun b _ => ?_
  split_ifs
  · exact varsSatisfy_mul _ (varsSatisfy_mul _ (varsSatisfy_C _ _) (vOk_tv ℓ n S _ hx a true))
      (vOk_tv ℓ n S _ ((LocalGlobalTorsion.AdmissibleCharacterExistence.natCast_mem_conjugatePlace₃ x.1.1 ℓ).2 hx) b false)
  · exact varsSatisfy_zero _

theorem varSp (hSW : FramedDeformation.ReSt.PlacesOverSplitPrimeInCM) : SatakeDivisibilityStatements.GenericLiftInvolvesSplitPlaces := by
  intro F _ _ p _ E₀ n S E ℓ j g hbase hℓ hsp hg v hv
  have hinj : Function.Injective (integersInclusion (p := p) E) := by
    intro o o' h
    apply Subtype.ext
    exact congrArg (fun z : Ol p => (z : Ql p)) h
  rw [← vars_map_of_injective g hinj, hg] at hv
  exact (hSW F E₀ ℓ v.1.1 hbase hℓ hsp (vOk_satU ℓ n S j _ (varsSatisfy_unitaryIndexLiesOver_generic ℓ (2 * n) S) v hv)).2.1

end GenericElementSplitVariables
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting

theorem bdEx_of : BdExOf := by
  intro hFL hBF m F _ _ p _ E₀ E R' g₁ a₀ c cg B j₀ hbase hBs norms_le_uniformBound hfd hrep hgram
  have h1 : ∀ a : ℕ, ∃ K₁ : ℕ, 0 < a → a < m → ∀ (S : Finset (Pl F)) (m₀ : Pl F → ℕ), OkS p S →
      (∀ v, m₀ (cP v) = m₀ v) →
      ∃ bad : Finset ℕ, ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ bad → MiddleDegreeVanishing.SplitsCompletelyIn F ℓ → ∀ (K k q : ℕ) (E' : Cf p) (hE : E ≤ E')
        (m' : Pl F → ℕ) (σ : Finset ℕ) (A : (hyperspecialAwayLevel p m S).Act (HeckeRingGLAwayS p m S))
        (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K), K₁ ≤ K →
        (∀ w ∉ UnitaryTraceFormula.ovP F p, m' w = m₀ w) → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m' w) → IsSphG p A →
        ∀ hσ : σ.Nonempty, σ.min' hσ = a → q ≤ B → IsIntegersAlgebraMap hE x → GenericElementValuationLe x ℓ j₀ cg → HeckeValuesNearTrace E₀ c (a₀ + 1) x true R' →
        ¬ KillP (SpV E₀) x (Module.annihilator (HeckeRingGLAwayS p m S) (HeckeCohomologyGL p A (cong m S m' ⊓ AutomorphicCohomology.standardParabolic F m σ) k q)) := by
    intro a
    by_cases ha : 0 < a ∧ a < m
    · obtain ⟨b, rfl⟩ : ∃ b, m = a + b := ⟨m - a, by omega⟩
      obtain ⟨K₁, hK₁⟩ := BoundaryFaceLevel.lev hFL hBF a b ha.1 (by omega) F p E₀ E R' g₁ a₀ c cg B j₀ hbase hBs norms_le_uniformBound hfd
        hrep hgram
      exact ⟨K₁, fun _ _ => hK₁⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ ha⟩
  choose f hf using h1
  refine ⟨∑ a ∈ Finset.range m, f a, fun S m₀ hS hsym => ?_⟩
  refine ⟨(Finset.range m).biUnion fun a => if h : 0 < a ∧ a < m then
    Classical.choose (hf a h.1 h.2 S m₀ hS hsym) else ∅, ?_⟩
  intro ℓ hℓ hℓb hsp K k q E' hE m' σ A x hK hm0 hm' hA hσ hσm hq hlin hgen hnear
  have ha : 0 < σ.min' hσ ∧ σ.min' hσ < m := hσm _ (σ.min'_mem hσ)
  have hnot : ℓ ∉ Classical.choose (hf (σ.min' hσ) ha.1 ha.2 S m₀ hS hsym) := by
    intro hmem
    apply hℓb
    rw [Finset.mem_biUnion]
    exact ⟨σ.min' hσ, Finset.mem_range.2 ha.2, by rw [dif_pos ha]; exact hmem⟩
  have hle : f (σ.min' hσ) ≤ K :=
    le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 ha.2)) hK
  exact Classical.choose_spec (hf (σ.min' hσ) ha.1 ha.2 S m₀ hS hsym) ℓ hℓ hnot hsp K k q E' hE m' σ A x hle hm0 hm'
    hA hσ rfl hq hlin hgen hnear

theorem faceLevi_of (hDiv : SatakeDivisibilityStatements.DivSat) (hSW : FramedDeformation.ReSt.PlacesOverSplitPrimeInCM) : FaceLeviOf :=
  FaceVariableSupport.face PrimePowerAnnihilation.pkK hDiv (GenericElementSplitVariables.varSp hSW) TruncationZeroCriterion.nilpotentProductValuationBound_holds

end WeightedShifting

end
end
section

open Matrix

noncomputable section
namespace NormFunctor.VectorizedGramMatrix
variable {R : Type} [CommRing R] {m : ℕ}

def familyCoordinateMatrix (U : Fin m × Fin m → Matrix (Fin m) (Fin m) R) : Matrix (Fin m × Fin m) (Fin m × Fin m) R :=
  Matrix.of fun x i => U i x.1 x.2

def traceFormGram (U : Fin m × Fin m → Matrix (Fin m) (Fin m) R) : Matrix (Fin m × Fin m) (Fin m × Fin m) R :=
  Matrix.of fun j i => (U j * U i).trace

theorem traceFormGram_eq_transpose_submatrix_mul (U : Fin m × Fin m → Matrix (Fin m) (Fin m) R) :
    traceFormGram U = (familyCoordinateMatrix U)ᵀ.submatrix id (Equiv.prodComm (Fin m) (Fin m)) * familyCoordinateMatrix U := by
  ext j i
  simp only [traceFormGram, familyCoordinateMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
    id, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, AdjugateTraceBilinear.tr_mul]

theorem det_traceFormGram (U : Fin m × Fin m → Matrix (Fin m) (Fin m) R) :
    (traceFormGram U).det = (Equiv.Perm.sign (Equiv.prodComm (Fin m) (Fin m)) : R) * (familyCoordinateMatrix U).det ^ 2 := by
  rw [traceFormGram_eq_transpose_submatrix_mul, Matrix.det_mul, Matrix.det_permute', Matrix.det_transpose]
  ring

theorem familyCoordinateMatrix_mul_left (A : Matrix (Fin m) (Fin m) R) (U : Fin m × Fin m → Matrix (Fin m) (Fin m) R) :
    familyCoordinateMatrix (fun i => A * U i) = Matrix.kronecker A (1 : Matrix (Fin m) (Fin m) R) * familyCoordinateMatrix U := by
  ext x i
  simp only [familyCoordinateMatrix, Matrix.kronecker, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

theorem det_traceFormGram_mul_left (A : Matrix (Fin m) (Fin m) R) (U : Fin m × Fin m → Matrix (Fin m) (Fin m) R) :
    (traceFormGram fun i => A * U i).det = A.det ^ (2 * m) * (traceFormGram U).det := by
  rw [det_traceFormGram, det_traceFormGram, familyCoordinateMatrix_mul_left, Matrix.det_mul]
  unfold Matrix.kronecker
  rw [Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one,
    Fintype.card_fin]
  ring

theorem key_one (W : Fin m × Fin m → Matrix (Fin m) (Fin m) R) (X : Matrix (Fin m) (Fin m) R) :
    (traceFormGram W).det * X.trace = AdjugateTraceBilinear.adjugateBilinear (traceFormGram W) (fun k => (X * W k).trace) (fun l => (W l).trace) := by
  have h := AdjugateTraceBilinear.keyId 1 X 1 W
  have e1 : AdjugateTraceBilinear.twistedTraceGramMatrix 1 W = traceFormGram W := by ext j i; simp [AdjugateTraceBilinear.twistedTraceGramMatrix, traceFormGram]
  have e2 : (fun j => ((1 : Matrix (Fin m) (Fin m) R) * (W j * 1)).trace) = fun l => (W l).trace := by
    funext j; simp
  rw [e1, e2, Matrix.mul_one] at h
  exact h

theorem sum_inv {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (Γ : Matrix ι ι K) (a b : ι → K) :
    ∑ k, ∑ l, a k * Γ⁻¹ k l * b l = AdjugateTraceBilinear.adjugateBilinear Γ a b / Γ.det := by
  rw [Matrix.inv_def, AdjugateTraceBilinear.adjugateBilinear, div_eq_inv_mul, Ring.inverse_eq_inv']
  simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end NormFunctor.VectorizedGramMatrix

end
end
section

open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)

noncomputable section
namespace NormFunctor.PrimePowerQuotientApproximation
variable {p : ℕ} [Fact p.Prime]

def primePowIdeal (E' : Cf p) (N : ℕ) : Ideal (OE E') := Ideal.span {(p : OE E') ^ N}

theorem cg_iff {E' : Cf p} {N : ℕ} {a b : OE E'} :
    WeightedShifting.Cg p N (a : Ql p) b ↔ Ideal.Quotient.mk (primePowIdeal E' N) a = Ideal.Quotient.mk (primePowIdeal E' N) b := by
  rw [Ideal.Quotient.eq, primePowIdeal, Ideal.mem_span_singleton]
  have hc : (((p : OE E') ^ N : OE E') : Ql p) = (p : Ql p) ^ N := by simp
  unfold WeightedShifting.Cg
  constructor
  · intro h
    apply LocalLiftingRing.dvd_of_norm
    · rw [hc]; exact pow_ne_zero _ LocalLiftingRing.l_ne
    · rw [hc, norm_pow]; simpa using h
  · intro h
    have := LocalLiftingRing.norm_of_dvd h
    rw [hc, norm_pow] at this
    simpa using this

theorem det_cg {E' : Cf p} {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι (OE E')}
    (h : ∀ i j, WeightedShifting.Cg p N (A i j : Ql p) (B i j)) : WeightedShifting.Cg p N ((A.det : OE E') : Ql p) ((B.det : OE E') : Ql p) := by
  rw [cg_iff, RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
  exact cg_iff.1 (h i j)

theorem num_cg {E' : Cf p} {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {Γ Γ' : Matrix ι ι (OE E')}
    {a a' b b' : ι → OE E'} (hΓ : ∀ i j, WeightedShifting.Cg p N (Γ i j : Ql p) (Γ' i j)) (ha : ∀ i, WeightedShifting.Cg p N (a i : Ql p) (a' i))
    (hb : ∀ i, WeightedShifting.Cg p N (b i : Ql p) (b' i)) : WeightedShifting.Cg p N ((AdjugateTraceBilinear.adjugateBilinear Γ a b : OE E') : Ql p) ((AdjugateTraceBilinear.adjugateBilinear Γ' a' b' : OE E') : Ql p) := by
  rw [cg_iff, AdjugateTraceBilinear.num_map, AdjugateTraceBilinear.num_map]
  congr 1
  · ext i j
    simp only [Matrix.map_apply]
    exact cg_iff.1 (hΓ i j)
  · funext i
    exact cg_iff.1 (ha i)
  · funext i
    exact cg_iff.1 (hb i)

theorem norm_prime_pos₄ : 0 < ‖(p : Ql p)‖ := norm_pos_iff.2 LocalLiftingRing.l_ne

theorem le_norm_prime_pow_sub_of_mul_le {x : ℝ} {a d N : ℕ} (had : a ≤ d) (hdN : d ≤ N) (h : x * ‖(p : Ql p)‖ ^ a ≤ ‖(p : Ql p)‖ ^ N) :
    x ≤ ‖(p : Ql p)‖ ^ (N - d) := by
  have hq := (norm_prime_pos₄ (p := p))
  have h1 : ‖(p : Ql p)‖ ^ N = ‖(p : Ql p)‖ ^ (N - d) * ‖(p : Ql p)‖ ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hdN]
  have h2 : ‖(p : Ql p)‖ ^ d ≤ ‖(p : Ql p)‖ ^ a := pow_le_pow_of_le_one hq.le LocalLiftingRing.norm_l.le had
  have h3 : x * ‖(p : Ql p)‖ ^ a ≤ ‖(p : Ql p)‖ ^ (N - d) * ‖(p : Ql p)‖ ^ a := by
    rw [h1] at h
    exact h.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hq.le _))
  exact le_of_mul_le_mul_right h3 (pow_pos hq _)

theorem det_keep {x y : Ql p} {a N : ℕ} (haN : a < N) (hx : ‖(p : Ql p)‖ ^ a ≤ ‖x‖) (hxy : ‖x - y‖ ≤ ‖(p : Ql p)‖ ^ N) :
    ‖(p : Ql p)‖ ^ a ≤ ‖y‖ := by
  have hlt : ‖(p : Ql p)‖ ^ N < ‖(p : Ql p)‖ ^ a := pow_lt_pow_right_of_lt_one₀ norm_prime_pos₄ LocalLiftingRing.norm_l haN
  have h1 : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
    calc ‖x‖ = ‖(x - y) + y‖ := by ring_nf
      _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _
  by_contra hc
  push Not at hc
  exact absurd hx (not_le.2 (h1.trans_lt (max_lt (hxy.trans_lt hlt) hc)))

theorem norm_div_sub_le_of_approx {DF DT NF NT X : Ql p} {a d N : ℕ} (haN : a < N) (had : a ≤ d) (hdN : d ≤ N) (hX : ‖X‖ ≤ 1)
    (hT : ‖(p : Ql p)‖ ^ a ≤ ‖DT‖) (hD : ‖DF - DT‖ ≤ ‖(p : Ql p)‖ ^ N) (hN : ‖NF - NT‖ ≤ ‖(p : Ql p)‖ ^ N)
    (hid : DT * X = NT) : ‖(p : Ql p)‖ ^ a ≤ ‖DF‖ ∧ ‖NF / DF - X‖ ≤ ‖(p : Ql p)‖ ^ (N - d) := by
  have hF : ‖(p : Ql p)‖ ^ a ≤ ‖DF‖ := det_keep haN hT (by rw [norm_sub_rev]; exact hD)
  have hF0 : DF ≠ 0 := fun h => by
    rw [h, norm_zero] at hF; exact absurd hF (not_le.2 (pow_pos norm_prime_pos₄ _))
  refine ⟨hF, le_norm_prime_pow_sub_of_mul_le had hdN ?_⟩
  have e1 : (NF / DF - X) * DF = (NF - NT) + (DT - DF) * X := by
    rw [← hid, sub_mul, div_mul_cancel₀ _ hF0]; ring
  have h1 : ‖(NF - NT) + (DT - DF) * X‖ ≤ ‖(p : Ql p)‖ ^ N := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hN ?_)
    rw [norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_right (norm_nonneg _) hX).trans hD
  calc ‖NF / DF - X‖ * ‖(p : Ql p)‖ ^ a ≤ ‖NF / DF - X‖ * ‖DF‖ := mul_le_mul_of_nonneg_left hF (norm_nonneg _)
    _ = ‖(NF - NT) + (DT - DF) * X‖ := by rw [← norm_mul, e1]
    _ ≤ _ := h1

theorem norm_div_sub_div_mul_pow_le {DF NF NF' : Ql p} {a K : ℕ} (hF : ‖(p : Ql p)‖ ^ a ≤ ‖DF‖) (hN : ‖NF - NF'‖ ≤ ‖(p : Ql p)‖ ^ K) :
    ‖NF / DF - NF' / DF‖ * ‖(p : Ql p)‖ ^ a ≤ ‖(p : Ql p)‖ ^ K := by
  have hF0 : DF ≠ 0 := fun h => by
    rw [h, norm_zero] at hF; exact absurd hF (not_le.2 (pow_pos norm_prime_pos₄ _))
  calc ‖NF / DF - NF' / DF‖ * ‖(p : Ql p)‖ ^ a ≤ ‖NF / DF - NF' / DF‖ * ‖DF‖ :=
        mul_le_mul_of_nonneg_left hF (norm_nonneg _)
    _ = ‖NF - NF'‖ := by rw [← norm_mul, ← sub_div, div_mul_cancel₀ _ hF0]
    _ ≤ _ := hN

end NormFunctor.PrimePowerQuotientApproximation

end
end
section

open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting.TraceSeparationStatements

noncomputable section
namespace NormFunctor.IntegersExtensionDetNorm
variable {p : ℕ} [Fact p.Prime] {H : Type} [Group H] {m : ℕ} {E E' : Cf p}

theorem integers_mono₂ (hE : E ≤ E') : OE E ≤ OE E' := fun x hx =>
  LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE (LocalLiftingRing.mem_coefficientRing_iff.1 hx).1, (LocalLiftingRing.mem_coefficientRing_iff.1 hx).2⟩

def integersInclusionOfLe (hE : E ≤ E') : OE E →+* OE E' := Subring.inclusion (integers_mono₂ hE)

def repExtendIntegers (hE : E ≤ E') (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (y : H) : Matrix (Fin m) (Fin m) (OE E') :=
  (R' y).map (integersInclusionOfLe hE)

theorem rho_mul (hE : E ≤ E') (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (x y : H) :
    repExtendIntegers hE R' (x * y) = repExtendIntegers hE R' x * repExtendIntegers hE R' y := by
  simp only [repExtendIntegers, map_mul, Matrix.map_mul]

theorem rho_one (hE : E ≤ E') (R' : H →* Matrix (Fin m) (Fin m) (OE E)) : repExtendIntegers hE R' 1 = 1 := by
  simp only [repExtendIntegers, map_one]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem tr_rho (hE : E ≤ E') (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (y : H) :
    (((repExtendIntegers hE R' y).trace : OE E') : Ql p) = (((R' y).trace : OE E) : Ql p) := by
  simp [repExtendIntegers, Matrix.trace, integersInclusionOfLe]

def toIntegersApply (E' : Cf p) (f : H → Ql p) (y : H) : OE E' := toO E' (f y)

theorem coe_toIntegersApply {f : H → Ql p} {y : H} (h : f y ∈ OE E') : ((toIntegersApply E' f y : OE E') : Ql p) = f y := by
  simp [toIntegersApply, toO, h]

def functionGramMatrix (E' : Cf p) (f : H → Ql p) (σ : H) (g : Fin m × Fin m → H) : Matrix (Fin m × Fin m) (Fin m × Fin m) (OE E') :=
  Matrix.of fun l k => toIntegersApply E' f (σ * g l * (σ * g k))

def functionRowVector (E' : Cf p) (f : H → Ql p) (σ : H) (g : Fin m × Fin m → H) (x : H) : Fin m × Fin m → OE E' :=
  fun k => toIntegersApply E' f (x * (σ * g k))

def functionColumnVector (E' : Cf p) (f : H → Ql p) (σ : H) (g : Fin m × Fin m → H) : Fin m × Fin m → OE E' :=
  fun l => toIntegersApply E' f (σ * g l)

def gramTr (hE : E ≤ E') (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (σ : H) (g : Fin m × Fin m → H) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) (OE E') :=
  VectorizedGramMatrix.traceFormGram fun i => repExtendIntegers hE R' σ * repExtendIntegers hE R' (g i)

def traceRowVector (hE : E ≤ E') (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (σ : H) (g : Fin m × Fin m → H) (x : H) :
    Fin m × Fin m → OE E' :=
  fun k => (repExtendIntegers hE R' x * (repExtendIntegers hE R' σ * repExtendIntegers hE R' (g k))).trace

def traceColumnVector (hE : E ≤ E') (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (σ : H) (g : Fin m × Fin m → H) :
    Fin m × Fin m → OE E' :=
  fun l => (repExtendIntegers hE R' σ * repExtendIntegers hE R' (g l)).trace

theorem key_T (hE : E ≤ E') (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (σ : H) (g : Fin m × Fin m → H) (x : H) :
    (gramTr hE R' σ g).det * (repExtendIntegers hE R' x).trace = AdjugateTraceBilinear.adjugateBilinear (gramTr hE R' σ g) (traceRowVector hE R' σ g x) (traceColumnVector hE R' σ g) :=
  VectorizedGramMatrix.key_one _ _

theorem coe_gramTr_apply (hE : E ≤ E') (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (σ : H) (g : Fin m × Fin m → H) (l k) :
    ((gramTr hE R' σ g l k : OE E') : Ql p) = (((R' (σ * g l * (σ * g k))).trace : OE E) : Ql p) := by
  rw [← tr_rho hE, rho_mul, rho_mul, rho_mul]
  rfl

theorem aT_val (hE : E ≤ E') (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (σ : H) (g : Fin m × Fin m → H) (x : H) (k) :
    ((traceRowVector hE R' σ g x k : OE E') : Ql p) = (((R' (x * (σ * g k))).trace : OE E) : Ql p) := by
  rw [← tr_rho hE, rho_mul, rho_mul]
  rfl

theorem coe_traceColumnVector (hE : E ≤ E') (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (σ : H) (g : Fin m × Fin m → H) (l) :
    ((traceColumnVector hE R' σ g l : OE E') : Ql p) = (((R' (σ * g l)).trace : OE E) : Ql p) := by
  rw [← tr_rho hE, rho_mul]
  rfl

theorem norm_det_rho (hE : E ≤ E') (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (σ : H) :
    ‖(((repExtendIntegers hE R' σ).det : OE E') : Ql p)‖ = 1 := by
  have h1 : (repExtendIntegers hE R' σ).det * (repExtendIntegers hE R' σ⁻¹).det = 1 := by
    rw [← Matrix.det_mul, ← rho_mul, mul_inv_cancel, rho_one, Matrix.det_one]
  have h2 := congrArg (fun z : OE E' => ‖(z : Ql p)‖) h1
  simp only [Subring.coe_mul, norm_mul, Subring.coe_one, norm_one] at h2
  have a1 := LocalLiftingRing.nle ((repExtendIntegers hE R' σ).det)
  have a2 := LocalLiftingRing.nle ((repExtendIntegers hE R' σ⁻¹).det)
  have a3 := norm_nonneg (((repExtendIntegers hE R' σ⁻¹).det : OE E') : Ql p)
  have a4 := mul_le_mul_of_nonneg_left a2 (norm_nonneg (((repExtendIntegers hE R' σ).det : OE E') : Ql p))
  exact le_antisymm a1 (by nlinarith)

theorem gram_val (hE : E ≤ E') (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (g : Fin m × Fin m → H) :
    (((VectorizedGramMatrix.traceFormGram fun i => repExtendIntegers hE R' (g i)).det : OE E') : Ql p) =
      (Matrix.of fun k l => (((R' (g k * g l)).trace : OE E) : Ql p)).det := by
  rw [show (((VectorizedGramMatrix.traceFormGram fun i => repExtendIntegers hE R' (g i)).det : OE E') : Ql p) =
    (OE E').subtype (VectorizedGramMatrix.traceFormGram fun i => repExtendIntegers hE R' (g i)).det from rfl, RingHom.map_det]
  congr 1
  ext k l
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ← tr_rho hE, rho_mul]
  rfl

theorem norm_det_T (hE : E ≤ E') (R' : H →* Matrix (Fin m) (Fin m) (OE E)) (σ : H) (g : Fin m × Fin m → H)
    {a₀ : ℕ} (hG : WeightedShifting.GramDetValuationLe R' a₀ g) : ‖(p : Ql p)‖ ^ a₀ ≤ ‖(((gramTr hE R' σ g).det : OE E') : Ql p)‖ := by
  rw [gramTr, VectorizedGramMatrix.det_traceFormGram_mul_left, Subring.coe_mul, Subring.coe_pow, norm_mul, norm_pow, norm_det_rho, one_pow, one_mul,
    gram_val]
  exact hG

theorem ext_eq {f : H → Ql p} {σ x : H} {g : Fin m × Fin m → H} (h1 : ∀ l k, f (σ * g l * (σ * g k)) ∈ OE E')
    (h2 : ∀ k, f (x * (σ * g k)) ∈ OE E') (h3 : ∀ l, f (σ * g l) ∈ OE E') :
    ext f σ g x = ((AdjugateTraceBilinear.adjugateBilinear (functionGramMatrix E' f σ g) (functionRowVector E' f σ g x) (functionColumnVector E' f σ g) : OE E') : Ql p) /
      ((functionGramMatrix E' f σ g).det : OE E') := by
  rw [ext]
  refine (VectorizedGramMatrix.sum_inv _ (fun k => f (x * (σ * g k))) (fun l => f (σ * g l))).trans ?_
  have e1 : gram f σ g = (OE E').subtype.mapMatrix (functionGramMatrix E' f σ g) := by
    ext l k; simp [gram, functionGramMatrix, coe_toIntegersApply (h1 l k)]
  have e2 : (fun k => f (x * (σ * g k))) = (OE E').subtype ∘ functionRowVector E' f σ g x := by
    funext k; simp [functionRowVector, coe_toIntegersApply (h2 k)]
  have e3 : (fun l => f (σ * g l)) = (OE E').subtype ∘ functionColumnVector E' f σ g := by
    funext l; simp [functionColumnVector, coe_toIntegersApply (h3 l)]
  rw [e1, e2, e3, ← RingHom.map_det, RingHom.mapMatrix_apply, ← AdjugateTraceBilinear.num_map]
  rfl

end NormFunctor.IntegersExtensionDetNorm

end
end
section

open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting.TraceSeparationStatements

noncomputable section
namespace NormFunctor.CharacterNoncongruence

theorem inW_sq {p : ℕ} [Fact p.Prime] {H : Type} [Group H] {m c : ℕ} {s : H →* ℤ_[p]ˣ} {σ : H}
    {g : Fin m × Fin m → H} (hσσ : IsNotCongruentOneModPow c s (σ * σ)) (hg : ∀ k, s (g k) = 1) (l k : Fin m × Fin m) :
    IsNotCongruentOneModPow c s (σ * g l * (σ * g k)) := by
  unfold IsNotCongruentOneModPow at *
  rwa [WeightedShifting.CharacterSquareKernel.sQ_mul, WeightedShifting.CharacterSquareKernel.sQ_mul, WeightedShifting.CharacterSquareKernel.sQ_mul, WeightedShifting.CharacterSquareKernel.sQ_ker s (hg l),
    WeightedShifting.CharacterSquareKernel.sQ_ker s (hg k), mul_one, ← WeightedShifting.CharacterSquareKernel.sQ_mul]

theorem inW_one {p : ℕ} [Fact p.Prime] {H : Type} [Group H] {m c : ℕ} {s : H →* ℤ_[p]ˣ} {σ : H}
    {g : Fin m × Fin m → H} (hσ : IsNotCongruentOneModPow c s σ) (hg : ∀ k, s (g k) = 1) (l : Fin m × Fin m) : IsNotCongruentOneModPow c s (σ * g l) := by
  unfold IsNotCongruentOneModPow at *
  rwa [WeightedShifting.CharacterSquareKernel.sQ_mul, WeightedShifting.CharacterSquareKernel.sQ_ker s (hg l), mul_one]

theorem cg_refl {p : ℕ} [Fact p.Prime] (K : ℕ) (x : Ql p) : WeightedShifting.Cg p K x x := by
  unfold WeightedShifting.Cg
  rw [sub_self, norm_zero]
  positivity

end NormFunctor.CharacterNoncongruence

namespace WeightedShifting

theorem traceSeparation_holds : TraceSeparationStatements.TraceGramExtension := by
  intro p _ m a₀ hm
  refine ⟨a₀ + 1, ?_⟩
  intro H _ c E s σ R' g hσ hσσ hg hG N K E' hE hd f hf
  have w1 := NormFunctor.CharacterNoncongruence.inW_sq hσσ hg
  have w2 := NormFunctor.CharacterNoncongruence.inW_one hσ hg
  have w3 : ∀ x, ¬ IsNotCongruentOneModPow c s x → ∀ k, IsNotCongruentOneModPow c s (x * (σ * g k)) := fun x hx k =>
    (WeightedShifting.CharacterSquareKernel.sqA_holds p H c s σ hσ).2.1 x (g k) hx (hg k)
  have hT := NormFunctor.IntegersExtensionDetNorm.norm_det_T hE R' σ g hG
  have hD : Cg p N (((NormFunctor.IntegersExtensionDetNorm.functionGramMatrix E' f σ g).det : OE E') : Ql p) (((NormFunctor.IntegersExtensionDetNorm.gramTr hE R' σ g).det : OE E') : Ql p) :=
    NormFunctor.PrimePowerQuotientApproximation.det_cg fun l k => by
      rw [NormFunctor.IntegersExtensionDetNorm.coe_gramTr_apply]
      simp only [NormFunctor.IntegersExtensionDetNorm.functionGramMatrix, Matrix.of_apply]
      rw [NormFunctor.IntegersExtensionDetNorm.coe_toIntegersApply (hf _ (w1 l k)).1]
      exact (hf _ (w1 l k)).2
  have hDF : ‖(p : Ql p)‖ ^ a₀ ≤ ‖(((NormFunctor.IntegersExtensionDetNorm.functionGramMatrix E' f σ g).det : OE E') : Ql p)‖ :=
    NormFunctor.PrimePowerQuotientApproximation.det_keep (N := N) (by omega) hT (by rw [norm_sub_rev]; exact hD)
  have P1 : ∀ x, ¬ IsNotCongruentOneModPow c s x → ext f σ g x ∈ OE E' ∧
      Cg p (N - (a₀ + 1)) (ext f σ g x) (((R' x).trace : OE E) : Ql p) := by
    intro x hx
    have he := NormFunctor.IntegersExtensionDetNorm.ext_eq (E' := E') (x := x) (fun l k => (hf _ (w1 l k)).1) (fun k => (hf _ (w3 x hx k)).1)
      (fun l => (hf _ (w2 l)).1)
    have hN : Cg p N ((NormFunctor.AdjugateTraceBilinear.adjugateBilinear (NormFunctor.IntegersExtensionDetNorm.functionGramMatrix E' f σ g) (NormFunctor.IntegersExtensionDetNorm.functionRowVector E' f σ g x) (NormFunctor.IntegersExtensionDetNorm.functionColumnVector E' f σ g) : OE E') : Ql p)
        ((NormFunctor.AdjugateTraceBilinear.adjugateBilinear (NormFunctor.IntegersExtensionDetNorm.gramTr hE R' σ g) (NormFunctor.IntegersExtensionDetNorm.traceRowVector hE R' σ g x) (NormFunctor.IntegersExtensionDetNorm.traceColumnVector hE R' σ g) : OE E') : Ql p) := by
      refine NormFunctor.PrimePowerQuotientApproximation.num_cg (fun l k => ?_) (fun k => ?_) (fun l => ?_)
      · rw [NormFunctor.IntegersExtensionDetNorm.coe_gramTr_apply]
        simp only [NormFunctor.IntegersExtensionDetNorm.functionGramMatrix, Matrix.of_apply]
        rw [NormFunctor.IntegersExtensionDetNorm.coe_toIntegersApply (hf _ (w1 l k)).1]
        exact (hf _ (w1 l k)).2
      · rw [NormFunctor.IntegersExtensionDetNorm.aT_val]
        simp only [NormFunctor.IntegersExtensionDetNorm.functionRowVector]
        rw [NormFunctor.IntegersExtensionDetNorm.coe_toIntegersApply (hf _ (w3 x hx k)).1]
        exact (hf _ (w3 x hx k)).2
      · rw [NormFunctor.IntegersExtensionDetNorm.coe_traceColumnVector]
        simp only [NormFunctor.IntegersExtensionDetNorm.functionColumnVector]
        rw [NormFunctor.IntegersExtensionDetNorm.coe_toIntegersApply (hf _ (w2 l)).1]
        exact (hf _ (w2 l)).2
    have hid := congrArg (fun z : OE E' => (z : Ql p)) (NormFunctor.IntegersExtensionDetNorm.key_T hE R' σ g x)
    simp only [Subring.coe_mul] at hid
    rw [NormFunctor.IntegersExtensionDetNorm.tr_rho] at hid
    have hX := LocalLiftingRing.nle ((R' x).trace)
    obtain ⟨-, h2⟩ := NormFunctor.PrimePowerQuotientApproximation.norm_div_sub_le_of_approx (a := a₀) (d := a₀ + 1) (N := N) (by omega) (by omega) hd hX hT hD hN hid
    rw [he]
    refine ⟨LocalLiftingRing.mem_coefficientRing_iff.2 ⟨div_mem (LocalLiftingRing.mem_coefficientRing_iff.1 (Subtype.prop _)).1 (LocalLiftingRing.mem_coefficientRing_iff.1 (Subtype.prop _)).1, ?_⟩, h2⟩
    calc _ = ‖(((NormFunctor.AdjugateTraceBilinear.adjugateBilinear (NormFunctor.IntegersExtensionDetNorm.functionGramMatrix E' f σ g) (NormFunctor.IntegersExtensionDetNorm.functionRowVector E' f σ g x) (NormFunctor.IntegersExtensionDetNorm.functionColumnVector E' f σ g) : OE E') : Ql p) /
            ((NormFunctor.IntegersExtensionDetNorm.functionGramMatrix E' f σ g).det : OE E') - (((R' x).trace : OE E) : Ql p)) + (((R' x).trace : OE E) : Ql p)‖ := by
          rw [sub_add_cancel]
      _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le (h2.trans (pow_le_one₀ (norm_nonneg _) LocalLiftingRing.norm_l.le)) hX
  refine ⟨P1, fun x x' hx hx' hK => ?_⟩
  by_cases hdK : a₀ + 1 ≤ K
  · rw [NormFunctor.IntegersExtensionDetNorm.ext_eq (E' := E') (x := x) (fun l k => (hf _ (w1 l k)).1) (fun k => (hf _ (w3 x hx k)).1)
      (fun l => (hf _ (w2 l)).1), NormFunctor.IntegersExtensionDetNorm.ext_eq (E' := E') (x := x') (fun l k => (hf _ (w1 l k)).1)
      (fun k => (hf _ (w3 x' hx' k)).1) (fun l => (hf _ (w2 l)).1)]
    have hNN : Cg p K ((NormFunctor.AdjugateTraceBilinear.adjugateBilinear (NormFunctor.IntegersExtensionDetNorm.functionGramMatrix E' f σ g) (NormFunctor.IntegersExtensionDetNorm.functionRowVector E' f σ g x) (NormFunctor.IntegersExtensionDetNorm.functionColumnVector E' f σ g) : OE E') : Ql p)
        ((NormFunctor.AdjugateTraceBilinear.adjugateBilinear (NormFunctor.IntegersExtensionDetNorm.functionGramMatrix E' f σ g) (NormFunctor.IntegersExtensionDetNorm.functionRowVector E' f σ g x') (NormFunctor.IntegersExtensionDetNorm.functionColumnVector E' f σ g) : OE E') : Ql p) := by
      refine NormFunctor.PrimePowerQuotientApproximation.num_cg (fun l k => NormFunctor.CharacterNoncongruence.cg_refl _ _) (fun k => ?_) (fun l => NormFunctor.CharacterNoncongruence.cg_refl _ _)
      simp only [NormFunctor.IntegersExtensionDetNorm.functionRowVector]
      rw [NormFunctor.IntegersExtensionDetNorm.coe_toIntegersApply (hf _ (w3 x hx k)).1, NormFunctor.IntegersExtensionDetNorm.coe_toIntegersApply (hf _ (w3 x' hx' k)).1]
      exact hK k
    exact NormFunctor.PrimePowerQuotientApproximation.le_norm_prime_pow_sub_of_mul_le (by omega) hdK (NormFunctor.PrimePowerQuotientApproximation.norm_div_sub_div_mul_pow_le hDF hNN)
  · have h0 : K - (a₀ + 1) = 0 := by omega
    unfold Cg
    rw [h0, pow_zero]
    have i1 := (LocalLiftingRing.mem_coefficientRing_iff.1 (P1 x hx).1).2
    have i2 := (LocalLiftingRing.mem_coefficientRing_iff.1 (P1 x' hx').1).2
    calc ‖ext f σ g x - ext f σ g x'‖ = ‖ext f σ g x + -ext f σ g x'‖ := by rw [sub_eq_add_neg]
      _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le i1 (by rw [norm_neg]; exact i2)

end WeightedShifting

end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.ModuleCongruence

variable {A : Type} [CommRing A]

def CongruentModSmul {M : Type} [AddCommGroup M] [Module A M] (π : A) (x y : M) : Prop := ∃ z, x - y = π • z

section cong
variable {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] {π : A}

theorem congruentModSmul_refl (x : M) : CongruentModSmul π x x := ⟨0, by simp⟩

theorem congruentModSmul_of_eq {x y : M} (h : x = y) : CongruentModSmul π x y := h ▸ congruentModSmul_refl x

theorem CongruentModSmul.symm {x y : M} (h : CongruentModSmul π x y) : CongruentModSmul π y x := by
  obtain ⟨z, hz⟩ := h
  exact ⟨-z, by rw [smul_neg, ← hz]; abel⟩

theorem CongruentModSmul.trans {x y w : M} (h1 : CongruentModSmul π x y) (h2 : CongruentModSmul π y w) : CongruentModSmul π x w := by
  obtain ⟨z1, h1⟩ := h1
  obtain ⟨z2, h2⟩ := h2
  exact ⟨z1 + z2, by rw [smul_add, ← h1, ← h2]; abel⟩

theorem CongruentModSmul.map {x y : M} (f : M →ₗ[A] N) (h : CongruentModSmul π x y) : CongruentModSmul π (f x) (f y) := by
  obtain ⟨z, hz⟩ := h
  exact ⟨f z, by rw [← map_sub, hz, map_smul]⟩

theorem CongruentModSmul.add {x y x' y' : M} (h : CongruentModSmul π x y) (h' : CongruentModSmul π x' y') : CongruentModSmul π (x + x') (y + y') := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz'⟩ := h'
  exact ⟨z + z', by rw [smul_add, ← hz, ← hz']; abel⟩

theorem congruentModSmul_iff_sub_zero {x y : M} : CongruentModSmul π x y ↔ CongruentModSmul π (x - y) 0 := by
  simp only [CongruentModSmul, sub_zero]

theorem congruentModSmul_smul_zero (z : M) : CongruentModSmul π (π • z) 0 := ⟨z, by simp⟩

theorem isNilpotent_of_cg (hπ : IsNilpotent π) (T : Module.End A M) (hT : ∀ x, CongruentModSmul π (T x) 0) :
    IsNilpotent T := by
  obtain ⟨n, hn⟩ := hπ
  have key : ∀ k : ℕ, ∀ x, ∃ z, (T ^ k) x = π ^ k • z := by
    intro k
    induction k with
    | zero => intro x; exact ⟨x, by simp⟩
    | succ k ih =>
      intro x
      obtain ⟨z, hz⟩ := ih x
      obtain ⟨w, hw⟩ := hT z
      refine ⟨w, ?_⟩
      rw [sub_zero] at hw
      rw [pow_succ', Module.End.mul_apply, hz, map_smul, hw, smul_smul, pow_succ]
  refine ⟨n, LinearMap.ext fun x => ?_⟩
  obtain ⟨z, hz⟩ := key n x
  rw [hz, hn, zero_smul, LinearMap.zero_apply]

theorem isUnit_of_cg (hπ : IsNilpotent π) (T : Module.End A M) (hT : ∀ x, CongruentModSmul π (T x) x) : IsUnit T := by
  have h := (isNilpotent_of_cg hπ (T - 1) fun x => by
    rw [LinearMap.sub_apply, Module.End.one_apply]; exact congruentModSmul_iff_sub_zero.mp (hT x)).isUnit_add_one
  simpa using h

end cong

section mat
variable {m : ℕ} {π : A}

theorem entrywiseCongruent_of_congruentModSmul {X Y : Matrix (Fin m) (Fin m) A} (h : CongruentModSmul π X Y) : WeightedShifting.MCg π X Y := by
  obtain ⟨z, hz⟩ := h
  intro i j
  refine ⟨z i j, ?_⟩
  have := congrFun (congrFun hz i) j
  simpa using this

theorem congruentModSmul_of_entrywiseCongruent {X Y : Matrix (Fin m) (Fin m) A} (h : WeightedShifting.MCg π X Y) : CongruentModSmul π X Y := by
  refine ⟨Matrix.of fun i j => Classical.choose (h i j), ?_⟩
  ext i j
  simpa using Classical.choose_spec (h i j)

theorem dvd_sub_apply_of_congruentModSmul {v w : Fin m → A} (h : CongruentModSmul π v w) (i : Fin m) : π ∣ v i - w i := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z i, ?_⟩
  have := congrFun hz i
  simpa using this

theorem eq_trace (i₀ : Fin m) (f : Matrix (Fin m) (Fin m) A →ₗ[A] A) (hf : ∀ U V, f (U * V) = f (V * U))
    (U : Matrix (Fin m) (Fin m) A) : f U = f (Matrix.single i₀ i₀ 1) * U.trace := by
  have hs : ∀ i j, f (Matrix.single i j 1) = if i = j then f (Matrix.single i₀ i₀ 1) else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      have e : Matrix.single i i (1 : A) = Matrix.single i i₀ 1 * Matrix.single i₀ i 1 := by
        rw [Matrix.single_mul_single_same, one_mul]
      rw [e, hf, Matrix.single_mul_single_same, one_mul]
    · have e : Matrix.single i j (1 : A) = Matrix.single i j 1 * Matrix.single j j 1 := by
        rw [Matrix.single_mul_single_same, mul_one]
      rw [e, hf, Matrix.single_mul_single_of_ne (h := Ne.symm hij), map_zero]
  have h1 : ∀ i j, f (Matrix.single i j (U i j)) = U i j * f (Matrix.single i j 1) := by
    intro i j
    rw [show Matrix.single i j (U i j) = U i j • Matrix.single i j 1 by rw [Matrix.smul_single, smul_eq_mul, mul_one],
      map_smul, smul_eq_mul]
  conv_lhs => rw [Matrix.matrix_eq_sum_single U]
  rw [map_sum, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_eq_single i (fun j _ hj => by rw [h1, hs, if_neg (Ne.symm hj), mul_zero]) (by simp),
    h1, hs, if_pos rfl, mul_comm, Matrix.diag]

end mat
end NormFunctor.ModuleCongruence
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.ColumnMatrixCongruence
open NormFunctor.ModuleCongruence

variable {A : Type} [CommRing A] {m : ℕ}

def singleColumnMatrix (i₀ : Fin m) : (Fin m → A) →ₗ[A] Matrix (Fin m) (Fin m) A where
  toFun v := Matrix.of fun i j => if j = i₀ then v i else 0
  map_add' v w := by
    ext i j; simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' c v := by
    ext i j; simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

def columnLinearMap (i₀ : Fin m) : Matrix (Fin m) (Fin m) A →ₗ[A] (Fin m → A) where
  toFun Y i := Y i i₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem columnLinearMap_apply (i₀ : Fin m) (Y : Matrix (Fin m) (Fin m) A) (i : Fin m) : columnLinearMap i₀ Y i = Y i i₀ := rfl

@[simp] theorem singleColumnMatrix_apply (i₀ : Fin m) (v : Fin m → A) (i j : Fin m) :
    singleColumnMatrix i₀ v i j = if j = i₀ then v i else 0 := rfl

theorem columnLinearMap_singleColumnMatrix (i₀ : Fin m) (v : Fin m → A) : columnLinearMap i₀ (singleColumnMatrix i₀ v) = v := by
  ext i; simp

theorem singleColumnMatrix_columnLinearMap (i₀ : Fin m) (Y : Matrix (Fin m) (Fin m) A) :
    singleColumnMatrix i₀ (columnLinearMap i₀ Y) = Y * Matrix.single i₀ i₀ 1 := by
  ext i j
  simp only [singleColumnMatrix_apply, columnLinearMap_apply, Matrix.mul_apply, Matrix.single_apply]
  split_ifs with h
  · subst h; simp
  · symm; refine Finset.sum_eq_zero fun k _ => ?_; simp [Ne.symm h]

theorem columnLinearMap_mul_single (i₀ : Fin m) (Y : Matrix (Fin m) (Fin m) A) :
    columnLinearMap i₀ (Y * Matrix.single i₀ i₀ 1) = columnLinearMap i₀ Y := by
  rw [← singleColumnMatrix_columnLinearMap, columnLinearMap_singleColumnMatrix]

theorem singleColumnMatrix_mul_single (i₀ : Fin m) (v : Fin m → A) : singleColumnMatrix i₀ v * Matrix.single i₀ i₀ 1 = singleColumnMatrix i₀ v := by
  rw [← singleColumnMatrix_columnLinearMap, columnLinearMap_singleColumnMatrix]

theorem columnLinearMap_mul_singleColumnMatrix (i₀ : Fin m) (X : Matrix (Fin m) (Fin m) A) (v : Fin m → A) :
    columnLinearMap i₀ (X * singleColumnMatrix i₀ v) = X.mulVec v := by
  ext i
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem comm_aeval {R : Type} [Ring R] (B q : R) (h : q * B = B * q) (P : Polynomial ℤ) :
    Polynomial.aeval q P * B = B * Polynomial.aeval q P := by
  refine Polynomial.induction_on P (fun c => ?_) (fun p r hp hr => ?_) (fun n c hn => ?_)
  · rw [Polynomial.aeval_C]; exact Algebra.commutes c B
  · rw [map_add, add_mul, mul_add, hp, hr]
  · rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, mul_assoc, h, ← mul_assoc, hn, mul_assoc]

section data
variable {H : Type} [Group H] {i₀ : Fin m} {π d : A} {a : H → A} {co : H → Matrix (Fin m) (Fin m) A}
  {Λ : Matrix (Fin m) (Fin m) A →ₗ[A] Module.End A (Matrix (Fin m) (Fin m) A)}
  {Q : Module.End A (Matrix (Fin m) (Fin m) A)} {lam : Matrix (Fin m) (Fin m) A →ₗ[A] A}

theorem q_cg (hR : WeightedShifting.DeformedRegularRepresentation i₀ π d a co Λ Q lam) (Y : Matrix (Fin m) (Fin m) A) :
    CongruentModSmul π (Q Y) (Y * Matrix.single i₀ i₀ 1) := congruentModSmul_of_entrywiseCongruent (hR.rgt Y)

theorem congruentModSmul_mul_self_sub_apply_zero (hR : WeightedShifting.DeformedRegularRepresentation i₀ π d a co Λ Q lam) (Y : Matrix (Fin m) (Fin m) A) : CongruentModSmul π ((Q * Q - Q) Y) 0 := by
  rw [LinearMap.sub_apply, Module.End.mul_apply, ← congruentModSmul_iff_sub_zero]
  have h1 := q_cg hR (Q Y)
  have h2 := (q_cg hR Y).map (LinearMap.mulRight A (Matrix.single i₀ i₀ (1 : A)))
  rw [LinearMap.mulRight_apply, LinearMap.mulRight_apply, mul_assoc, Matrix.single_mul_single_same, one_mul] at h2
  exact h1.trans (h2.trans (q_cg hR Y).symm)

theorem exists_eps (hπ : IsNilpotent π) (hR : WeightedShifting.DeformedRegularRepresentation i₀ π d a co Λ Q lam) :
    ∃ ε : Module.End A (Matrix (Fin m) (Fin m) A), ε * ε = ε ∧ (∀ x, ε * Λ (co x) = Λ (co x) * ε) ∧
      ∀ Y, CongruentModSmul π (ε Y) (Y * Matrix.single i₀ i₀ 1) := by
  obtain ⟨n, hn⟩ := isNilpotent_of_cg hπ (Q * Q - Q) (congruentModSmul_mul_self_sub_apply_zero hR)
  obtain ⟨P, P2, h1, h2⟩ := WeightedShifting.IdempotentLifting.idemLift_holds _ Q n hn
  refine ⟨Polynomial.aeval Q P, h1, fun x => comm_aeval _ _ (hR.mulCommRegular x) P, fun Y => ?_⟩
  have e : Polynomial.aeval Q P Y = Q Y + (Q * Q - Q) (Polynomial.aeval Q P2 Y) := by
    rw [← Module.End.mul_apply (Q * Q - Q), ← h2, LinearMap.sub_apply]; abel
  rw [e]
  simpa using (q_cg hR Y).add (congruentModSmul_mul_self_sub_apply_zero hR (Polynomial.aeval Q P2 Y))

end data

section beta
variable {π : A} {i₀ : Fin m} {ε : Module.End A (Matrix (Fin m) (Fin m) A)}

def columnEndomorphism (i₀ : Fin m) (ε : Module.End A (Matrix (Fin m) (Fin m) A)) : Module.End A (Fin m → A) :=
  columnLinearMap i₀ ∘ₗ ε ∘ₗ singleColumnMatrix i₀

theorem cgM_gG (hε : ∀ Y, CongruentModSmul π (ε Y) (Y * Matrix.single i₀ i₀ 1)) (v : Fin m → A) : CongruentModSmul π (columnEndomorphism i₀ ε v) v := by
  have := (hε (singleColumnMatrix i₀ v)).map (columnLinearMap i₀)
  rw [columnLinearMap_mul_single, columnLinearMap_singleColumnMatrix] at this
  exact this

theorem exists_beta (hπ : IsNilpotent π) (hε1 : ε * ε = ε) (hε : ∀ Y, CongruentModSmul π (ε Y) (Y * Matrix.single i₀ i₀ 1)) :
    ∃ β : (Fin m → A) →ₗ[A] Matrix (Fin m) (Fin m) A, columnLinearMap i₀ ∘ₗ β = LinearMap.id ∧ ε ∘ₗ β = β ∧
      (∀ v, CongruentModSmul π (β v) (singleColumnMatrix i₀ v)) ∧ ∀ Y, β (columnLinearMap i₀ (ε Y)) = ε Y := by
  obtain ⟨u, hu⟩ := isUnit_of_cg hπ (columnEndomorphism i₀ ε) (cgM_gG hε)
  set Gi : Module.End A (Fin m → A) := ↑u⁻¹ with hGi_def
  have hGGi : ∀ v, columnEndomorphism i₀ ε (Gi v) = v := by
    intro v
    rw [← Module.End.mul_apply, ← hu, hGi_def, Units.mul_inv, Module.End.one_apply]
  have hGi : ∀ v, CongruentModSmul π (Gi v) v := by
    intro v
    have h := (cgM_gG hε (Gi v)).symm
    rwa [hGGi] at h
  have hεε : ∀ Y, ε (ε Y) = ε Y := fun Y => by rw [← Module.End.mul_apply, hε1]
  let β : (Fin m → A) →ₗ[A] Matrix (Fin m) (Fin m) A := ε ∘ₗ singleColumnMatrix i₀ ∘ₗ Gi
  have hγβ : ∀ v, columnLinearMap i₀ (β v) = v := fun v => hGGi v
  have hεβ : ∀ v, ε (β v) = β v := fun v => hεε _
  have hβ : ∀ v, CongruentModSmul π (β v) (singleColumnMatrix i₀ v) := fun v =>
    (hε _).trans ((congruentModSmul_of_eq (singleColumnMatrix_mul_single _ _)).trans ((hGi v).map (singleColumnMatrix i₀)))
  refine ⟨β, LinearMap.ext hγβ, LinearMap.ext hεβ, hβ, ?_⟩
  let T : Module.End A (Matrix (Fin m) (Fin m) A) := ε - β ∘ₗ columnLinearMap i₀ ∘ₗ ε
  have hT : ∀ Y, T Y = ε Y - β (columnLinearMap i₀ (ε Y)) := fun Y => rfl
  have hTT : IsIdempotentElem T := by
    refine LinearMap.ext fun Y => ?_
    rw [Module.End.mul_apply, hT, hT, map_sub, map_sub, hεε, hεβ, map_sub, hγβ, sub_self, sub_zero]
  have hTn : IsNilpotent T := by
    refine isNilpotent_of_cg hπ T fun Y => ?_
    rw [hT, ← congruentModSmul_iff_sub_zero]
    have h1 := hβ (columnLinearMap i₀ (ε Y))
    rw [singleColumnMatrix_columnLinearMap] at h1
    have h2 := (hε Y).map (singleColumnMatrix i₀ ∘ₗ columnLinearMap i₀)
    simp only [LinearMap.comp_apply, columnLinearMap_mul_single, singleColumnMatrix_columnLinearMap] at h2
    exact (h1.trans (h2.trans (hε Y).symm)).symm
  intro Y
  have := congrArg (fun F : Module.End A (Matrix (Fin m) (Fin m) A) => F Y) (hTT.eq_zero_of_isNilpotent hTn)
  simp only [hT, LinearMap.zero_apply, sub_eq_zero] at this
  exact this.symm

end beta
end NormFunctor.ColumnMatrixCongruence
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.EndomorphismSandwich
open NormFunctor.ModuleCongruence NormFunctor.ColumnMatrixCongruence

variable {A : Type} [CommRing A]

def endSandwichMap {M P : Type} [AddCommGroup M] [Module A M] [AddCommGroup P] [Module A P] (g : M →ₗ[A] P)
    (b : P →ₗ[A] M) : Module.End A M →ₗ[A] Module.End A P where
  toFun F := g ∘ₗ F ∘ₗ b
  map_add' F F' := LinearMap.ext fun v => by simp
  map_smul' c F := LinearMap.ext fun v => by simp

theorem main : WeightedShifting.RegLift := by
  intro A H _ _ m i₀ π d a co Λ Q lam hπ hR ha ha1
  obtain ⟨ε, hε1, hεc, hε⟩ := exists_eps hπ hR
  obtain ⟨β, hγβ, hεβ, hβ, hkey⟩ := exists_beta hπ hε1 hε
  let Φ : Matrix (Fin m) (Fin m) A →ₗ[A] Matrix (Fin m) (Fin m) A :=
    LinearMap.toMatrix'.toLinearMap ∘ₗ endSandwichMap (columnLinearMap i₀) β ∘ₗ Λ
  have hΦ : ∀ X, Φ X = LinearMap.toMatrix' (columnLinearMap i₀ ∘ₗ Λ X ∘ₗ β) := fun X => rfl
  have hw : ∀ y v, β (columnLinearMap i₀ (Λ (co y) (β v))) = Λ (co y) (β v) := by
    intro y v
    have e1 : ε (Λ (co y) (β v)) = Λ (co y) (β v) := by
      rw [← Module.End.mul_apply, hεc y, Module.End.mul_apply]
      exact congrArg _ (LinearMap.congr_fun hεβ v)
    rw [← e1, hkey]
  have hmul : ∀ x y, Φ (co (x * y)) = Φ (co x) * Φ (co y) := by
    intro x y
    rw [hΦ, hΦ, hΦ, ← LinearMap.toMatrix'_comp]
    congr 1
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply]
    rw [hw, hR.mul, Module.End.mul_apply]
  have hone : Φ (co 1) = 1 := by
    rw [hΦ, hR.one, Module.End.one_eq_id, LinearMap.id_comp, hγβ, LinearMap.toMatrix'_id]
  let ρ : H →* Matrix (Fin m) (Fin m) A := { toFun := fun x => Φ (co x), map_one' := hone, map_mul' := hmul }
  have hρ : ∀ x, ρ x = Φ (co x) := fun x => rfl
  have hv : ∀ X w, CongruentModSmul π (columnLinearMap i₀ (Λ X (β w))) (X.mulVec w) := by
    intro X w
    have h1 := ((hβ w).map (Λ X)).map (columnLinearMap i₀)
    have h2 := (congruentModSmul_of_entrywiseCongruent (hR.lft X (singleColumnMatrix i₀ w))).map (columnLinearMap i₀)
    rw [columnLinearMap_mul_singleColumnMatrix] at h2
    exact h1.trans h2
  have hΦc : ∀ X, WeightedShifting.MCg π (Φ X) X := by
    intro X i j
    rw [hΦ, LinearMap.toMatrix'_apply]
    have := dvd_sub_apply_of_congruentModSmul (hv X (Pi.single j 1)) i
    simpa [Matrix.mulVec_single_one] using this
  have hΦc' : ∀ X, CongruentModSmul π (Φ X) X := fun X => congruentModSmul_of_entrywiseCongruent (hΦc X)
  obtain ⟨uΦ, huΦ⟩ := isUnit_of_cg hπ Φ hΦc'
  set Ψ : Module.End A (Matrix (Fin m) (Fin m) A) := ↑uΦ⁻¹ with hΨ_def
  have hΨΦ : ∀ X, Ψ (Φ X) = X := by
    intro X
    change (Ψ * Φ) X = X
    rw [← huΦ, hΨ_def, Units.inv_mul, Module.End.one_apply]
  have hΦΨ : ∀ U, Φ (Ψ U) = U := by
    intro U
    change (Φ * Ψ) U = U
    rw [← huΦ, hΨ_def, Units.mul_inv, Module.End.one_apply]
  let lm : Matrix (Fin m) (Fin m) A →ₗ[A] A := lam ∘ₗ Ψ
  have hlm : ∀ x, lm (ρ x) = a x := by
    intro x
    change lam (Ψ (Φ (co x))) = a x
    rw [hΨΦ, hR.val]
  let S : Submodule A (Matrix (Fin m) (Fin m) A) := Submodule.span A (Set.range ρ)
  have hdS : ∀ U, d • U ∈ S := by
    intro U
    obtain ⟨y, hy⟩ := hR.spn (Ψ U)
    have e : d • U = Φ (y.sum fun h b => b • co h) := by rw [hy, map_smul, hΦΨ]
    rw [e, Finsupp.sum, map_sum]
    exact Submodule.sum_mem _ fun h _ => by
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)
  have hgen : ∀ x, ∀ V ∈ S, lm (ρ x * V) = lm (V * ρ x) := by
    intro x V hV
    induction hV using Submodule.span_induction with
    | mem V hV => obtain ⟨y, rfl⟩ := hV; rw [← map_mul, ← map_mul, hlm, hlm, ha]
    | zero => simp
    | add V W _ _ hV hW => rw [mul_add, add_mul, map_add, map_add, hV, hW]
    | smul c V _ hV => rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, hV]
  have hsym : ∀ U ∈ S, ∀ V ∈ S, lm (U * V) = lm (V * U) := by
    intro U hU V hV
    induction hU using Submodule.span_induction with
    | mem U hU => obtain ⟨x, rfl⟩ := hU; exact hgen x V hV
    | zero => simp
    | add U W _ _ hU hW => rw [add_mul, mul_add, map_add, map_add, hU, hW]
    | smul c U _ hU => rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, hU]
  let f : Matrix (Fin m) (Fin m) A →ₗ[A] A := (d ^ 2) • lm
  have hfdef : ∀ U, f U = d ^ 2 * lm U := fun U => rfl
  have e2 : ∀ U V : Matrix (Fin m) (Fin m) A, f (U * V) = lm ((d • U) * (d • V)) := by
    intro U V
    rw [hfdef, smul_mul_smul_comm, map_smul, smul_eq_mul, sq]
  have hf : ∀ U V, f (U * V) = f (V * U) := by
    intro U V
    rw [e2, e2, hsym _ (hdS U) _ (hdS V)]
  refine ⟨Φ, ρ, hρ, hΦc, fun x => ?_⟩
  have h1 := eq_trace i₀ f hf (ρ x)
  rw [hfdef (ρ x), hlm] at h1
  have h2 := eq_trace i₀ f hf 1
  have hl1 : lm 1 = m := by
    have := hlm 1
    rw [map_one] at this
    rw [this, ha1]
  rw [hfdef 1, hl1, Matrix.trace_one, Fintype.card_fin] at h2
  linear_combination (-(m : A)) * h1 + (ρ x).trace * h2

end NormFunctor.EndomorphismSandwich
end
end
section
namespace WeightedShifting

theorem regLift_holds : RegLift := NormFunctor.EndomorphismSandwich.main

theorem defMatUOf_holds : DefMatUOf := fun hL hB => NormFunctor.MatricesFromTraceReduction.defMatU hL hB

end WeightedShifting
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TwistedUnitarySatake
open ProductHeckeRing
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
theorem twTw (n : ℕ) (S : Finset (Pl F)) (j k : ℤ) : (tw p n S j).comp (tw p n S k) = tw p n S (j + k) := by
  refine MvPolynomial.algHom_ext fun x => ?_
  simp only [tw, AlgHom.comp_apply, aeval_X, map_mul, aeval_C, algebraMap_eq]
  rw [← mul_assoc, ← C_mul, ← Units.val_mul, ← zpow_add]
  congr 4
  split_ifs <;> ring
theorem unitarySatake_eq_twist_comp (n : ℕ) (S : Finset (Pl F)) (k : ℤ) : siegelSatake p n S k = (tw p n S k).comp (siegelSatake p n S 0) := by
  simp only [siegelSatake, ← AlgHom.comp_assoc, twTw, add_zero]
theorem twSatU (n : ℕ) (S : Finset (Pl F)) (j k : ℤ) : (tw p n S j).comp (siegelSatake p n S k) = siegelSatake p n S (j + k) := by
  simp only [siegelSatake, ← AlgHom.comp_assoc, twTw]
theorem twist_heckeVariable (n : ℕ) (S : Finset (Pl F)) (j : ℤ) (w : Pl F) (i : ℕ) (b : Bool) :
    tw p n S j (tv p n S w i b) = C (((qu p w) ^ (if b then j * (i : ℕ) else -(j * (i : ℕ))) : (Ol p)ˣ) : Ol p) * tv p n S w i b := by
  unfold tv
  by_cases h0 : i = 0
  · subst h0; simp
  by_cases h1 : w ∉ S ∧ cP w ≠ w ∧ i ≤ n
  · simp only [if_neg h0, dif_pos h1]; simp [tw]
  · simp only [if_neg h0, dif_neg h1]; simp
def tT (a b : ℕ) (S : Finset (Pl F)) (j : ℤ) : LeviHeckeRing p a b S →ₐ[Ol p] LeviHeckeRing p a b S :=
  aeval (Sum.elim (fun i => rename Sum.inl (tw p a S j (X i))) fun i => rename Sum.inr (tw p b S j (X i)))
theorem tT_inl (a b : ℕ) (S : Finset (Pl F)) (j : ℤ) (g : HeckeRingGLAwayS p a S) :
    tT p a b S j (rename Sum.inl g) = rename Sum.inl (tw p a S j g) := by
  have : (tT p a b S j).comp (rename Sum.inl) = (rename Sum.inl).comp (tw p a S j) := by
    refine MvPolynomial.algHom_ext fun x => ?_
    simp [tT]
  exact congrArg (fun f : HeckeRingGLAwayS p a S →ₐ[Ol p] LeviHeckeRing p a b S => f g) this
theorem tT_inr (a b : ℕ) (S : Finset (Pl F)) (j : ℤ) (g : HeckeRingGLAwayS p b S) :
    tT p a b S j (rename Sum.inr g) = rename Sum.inr (tw p b S j g) := by
  have : (tT p a b S j).comp (rename Sum.inr) = (rename Sum.inr).comp (tw p b S j) := by
    refine MvPolynomial.algHom_ext fun x => ?_
    simp [tT]
  exact congrArg (fun f : HeckeRingGLAwayS p b S →ₐ[Ol p] LeviHeckeRing p a b S => f g) this
theorem productSatake_rename_inl (a b : ℕ) (S : Finset (Pl F)) (j₁ j₂ : ℤ) (g : HeckeRingUnitaryAwayS p (2 * a) S) :
    sU p a b S j₁ j₂ (rename Sum.inl g) = rename Sum.inl (siegelSatake p a S j₁ g) := by
  have : (sU p a b S j₁ j₂).comp (rename Sum.inl) = (rename Sum.inl).comp (siegelSatake p a S j₁) := by
    refine MvPolynomial.algHom_ext fun x => ?_
    simp [sU]
  exact congrArg (fun f : HeckeRingUnitaryAwayS p (2 * a) S →ₐ[Ol p] LeviHeckeRing p a b S => f g) this
theorem productSatake_rename_inr (a b : ℕ) (S : Finset (Pl F)) (j₁ j₂ : ℤ) (g : HeckeRingUnitaryAwayS p (2 * b) S) :
    sU p a b S j₁ j₂ (rename Sum.inr g) = rename Sum.inr (siegelSatake p b S j₂ g) := by
  have : (sU p a b S j₁ j₂).comp (rename Sum.inr) = (rename Sum.inr).comp (siegelSatake p b S j₂) := by
    refine MvPolynomial.algHom_ext fun x => ?_
    simp [sU]
  exact congrArg (fun f : HeckeRingUnitaryAwayS p (2 * b) S →ₐ[Ol p] LeviHeckeRing p a b S => f g) this
end TwistedUnitarySatake
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TwistedLeviSatake
open ProductHeckeRing TwistedUnitarySatake
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
theorem twSatU_apply (n : ℕ) (S : Finset (Pl F)) (j k : ℤ) (g : HeckeRingUnitaryAwayS p (2 * n) S) :
    tw p n S j (siegelSatake p n S k g) = siegelSatake p n S (j + k) g := by
  rw [← twSatU p n S j k, AlgHom.comp_apply]
theorem qsplit (w : Pl F) (s : Bool) (j : ℤ) {i m k : ℕ} (h : i + m = k) :
    ((qu p w) ^ (if s then j * (k : ℤ) else -(j * (k : ℤ))) : (Ol p)ˣ) =
      (qu p w) ^ (if s then j * (i : ℤ) else -(j * (i : ℤ))) * (qu p w) ^ (if s then j * (m : ℤ) else -(j * (m : ℤ))) := by
  rw [← zpow_add]; congr 1
  subst h; push_cast
  split_ifs <;> ring
theorem leviSatake_comp_twist (a b : ℕ) (S : Finset (Pl F)) (j : ℤ) :
    (parabolicSatake p a b S).comp (tw p (a + b) S j) = (tT p a b S j).comp (parabolicSatake p a b S) := by
  refine MvPolynomial.algHom_ext fun x => ?_
  obtain ⟨w, ⟨k, hk⟩, s⟩ := x
  simp only [AlgHom.comp_apply, tw, aeval_X, map_mul, aeval_C, algebraMap_eq]
  simp only [parabolicSatake, aeval_X, aeval_C, algebraMap_eq, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
  by_cases h : i + m = k
  · rw [if_pos h]
    simp only [map_mul, tT_inl, tT_inr, twist_heckeVariable, algHom_C, rename_C]
    rw [qsplit p w.1 s j h, Units.val_mul, C_mul]
    simp only [MvPolynomial.algebraMap_eq]
    ring
  · rw [if_neg h, map_zero, mul_zero]
theorem key (a b : ℕ) (S : Finset (Pl F)) (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (m : ℤ) (g : HeckeRingUnitaryAwayS p (2 * (a + b)) S) :
    parabolicSatake p a b S (siegelSatake p (a + b) S m g) = tT p a b S m (sU p a b S b 0 (dlt p a b S g)) := by
  have h1 := congrArg (fun f : HeckeRingGLAwayS p (a + b) S →ₐ[Ol p] LeviHeckeRing p a b S => f (siegelSatake p (a + b) S 0 g)) (leviSatake_comp_twist p a b S m)
  have h2 := congrArg (fun f : HeckeRingUnitaryAwayS p (2 * (a + b)) S →ₐ[Ol p] LeviHeckeRing p a b S => f g) (HeckePolynomialProduct.heckeProd F p a b S hS)
  simp only [AlgHom.comp_apply] at h1 h2
  rw [unitarySatake_eq_twist_comp p (a + b) S m, AlgHom.comp_apply, h1, h2]
end TwistedLeviSatake
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SatakeExpansion
open ProductHeckeRing TwistedUnitarySatake TwistedLeviSatake
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
theorem expand (a b : ℕ) (S : Finset (Pl F)) (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (ℓ : ℕ) (c : HeckeRingUnitaryProduct p a b S)
    (hc : dlt p a b S (gen p (2 * (a + b)) S ℓ) = c * (rename Sum.inl (gen p (2 * a) S ℓ) * rename Sum.inr (gen p (2 * b) S ℓ)))
    (m : ℤ) : parabolicSatake p a b S (siegelSatake p (a + b) S m (gen p (2 * (a + b)) S ℓ)) =
      tT p a b S m (sU p a b S b 0 c) * (rename Sum.inl (siegelSatake p a S (m + b) (gen p (2 * a) S ℓ)) *
        rename Sum.inr (siegelSatake p b S m (gen p (2 * b) S ℓ))) := by
  rw [key p a b S hS m, hc, map_mul, map_mul, map_mul, map_mul, productSatake_rename_inl, productSatake_rename_inr, tT_inl, tT_inr,
    twSatU_apply, twSatU_apply, add_zero]
end SatakeExpansion
namespace SatakeDivisibilityStatements
open ProductHeckeRing TwistedUnitarySatake SatakeExpansion
theorem divSat_holds : DivSat := by
  intro F _ _ p _ a b S ℓ j ha hb hS hl hsp
  obtain ⟨c, hc⟩ := GenericElementDivisibility.genDiv F p a b S ℓ ha hb hS.1 hS.2 hl hsp
  refine ⟨⟨tT p a b S (j - b) (sU p a b S b 0 c) * rename Sum.inr (siegelSatake p b S (j - b) (gen p (2 * b) S ℓ)), ?_⟩,
    ⟨tT p a b S j (sU p a b S b 0 c) * rename Sum.inl (siegelSatake p a S (j + b) (gen p (2 * a) S ℓ)), ?_⟩⟩
  · rw [expand p a b S hS.1 ℓ c hc, sub_add_cancel]; ring
  · rw [expand p a b S hS.1 ℓ c hc]; ring
end SatakeDivisibilityStatements
end WeightedShifting
end
end
section
namespace AutomorphicCohomology

theorem cyclotomicTwistDirectSum_holds : WeightedShifting.CyclotomicTwistDirectSumReduction := NRCRjG.cyclotomicTwistDirectSum_of fldPt_holds denseD_holds tauR_holds satOne_holds

end AutomorphicCohomology
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace VariableEvaluationMembership
open ShiftedPolynomialCoefficients LinearFactorTrace

abbrev RelationVariables (F : Fld) (q m : ℕ) : Type := Gal F ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1))

section defs
variable {F : Fld} {p : ℕ} [Fact p.Prime] {q m : ℕ}

def vT (i : Fin q) (s : Fin m) : MvPolynomial (RelationVariables F q m) ℤ_[p] := X (Sum.inr (Sum.inr (Sum.inl (i, s))))

def vB (i : Fin q) (k : Fin (m + 1)) : MvPolynomial (RelationVariables F q m) ℤ_[p] := X (Sum.inr (Sum.inr (Sum.inr (i, k))))

def fB (qq : ℤ_[p]) (i : Fin q) (k : Fin (m + 1)) : MvPolynomial (RelationVariables F q m) ℤ_[p] :=
  C ((-1) ^ (k : ℕ) * qq ^ ((k : ℕ) * ((k : ℕ) - 1) / 2)) * vB i k

def constantCoeffRelation (i : Fin q) : MvPolynomial (RelationVariables F q m) ℤ_[p] := vB i 0 - 1

def qT (qq : ℤ_[p]) (i : Fin q) (h : Gal F) (k : ℕ) : MvPolynomial (RelationVariables F q m) ℤ_[p] :=
  (∏ s, vT i s) ^ k * X (Sum.inl h) -
    ∑ s, C ((qq ^ (2 * m - 1)) ^ k) * ∏ s' ∈ Finset.univ.erase s, vT i s' ^ k -
    (∏ s, vT i s) ^ k * (companionMatrix₂ m (hm (fB qq i)) ^ k).trace

end defs

theorem companionMatrix_map₂ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (m : ℕ) (P : Polynomial R) :
    (companionMatrix₂ m P).map φ = companionMatrix₂ m (P.map φ) := by
  ext i j
  simp only [companionMatrix₂, Matrix.map_apply, Matrix.of_apply, Polynomial.coeff_map]
  split_ifs <;> simp

theorem trR {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ} (N : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    φ ((N ^ k).trace) = ((N.map φ) ^ k).trace := by
  show _ = (φ.mapMatrix N ^ k).trace
  rw [← map_pow]
  simp [Matrix.trace, map_sum]

theorem gen_pow {n : ℕ} {F : Fld} {p : ℕ} [Fact p.Prime] (r : Rep n (Ol p)) (hr : IsHom (Gal F) r) (g : G)
    (hg : g ∈ Gal F) (k : ℕ) : (AutomorphyLiftingStatement.gen r (g ^ k)).val = (AutomorphyLiftingStatement.gen r g).val ^ k := by
  have h1 : r 1 = 1 := by
    have := hr 1 (Gal F).one_mem 1 (Gal F).one_mem
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  have hp : ∀ k : ℕ, r (g ^ k) = r g ^ k := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ, hr _ ((Gal F).pow_mem hg k) _ hg, ih, pow_succ]
  simp only [AutomorphyLiftingStatement.gen, hp k, map_pow, Units.val_pow_eq_pow_val]

def fv {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {q m : ℕ} (R : Rep (2 * m) (Ol p))
    (δ t : Fin q × Fin m → Ol p) (b2 : Fin q × Fin (m + 1) → Ol p) : RelationVariables F q m → Ql p :=
  Sum.elim (fun g : Gal F => (AutomorphyLiftingStatement.gen R g).val.trace) (Sum.elim (fun z => ((δ z : Ol p) : Ql p))
    (Sum.elim (fun z => ((t z : Ol p) : Ql p)) fun z => ((b2 z : Ol p) : Ql p)))

theorem mem_eval {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld}
    {q m Ew : ℕ} {S : Finset (Pl F)} {w : Fin q → Pl F} {φ τ : Fin q → G} (Xp : TaylorWilesGaloisPoint p ι E₀ (2 * m) q m Ew S w φ τ)
    (i : Fin q) (c : G) (hc : AutomorphicRepresentationsGL.IsCx c) (hg : c * (φ i)⁻¹ * c ∈ Gal F)
    (hξ : xiQ (fun i => ((Ideal.absNorm (w i).asIdeal : ℕ) : Ol p)) Xp.t i ≠ 0)
    (hcr : crossQ Ew (fun i => qu p (w i)) Xp.t Xp.b2 i ≠ 0) :
    aeval (fv Xp.r Xp.δ Xp.t Xp.b2) (constantCoeffRelation (F := F) (p := p) (m := m) i) = 0 ∧
    ∀ k : ℕ, aeval (fv Xp.r Xp.δ Xp.t Xp.b2)
      (qT ((Ideal.absNorm (w i).asIdeal : ℕ) : ℤ_[p]) i ((⟨_, hg⟩ : Gal F) ^ k) k) = 0 := by
  obtain ⟨β, -, -, h3, -, -⟩ := Xp.shape i hξ hcr
  have hc3 := h3 c hc
  set M := (AutomorphyLiftingStatement.gen Xp.r (c * (φ i)⁻¹ * c)).val with hM
  set tt : Fin m → Ql p := fun s => ((Xp.t (i, s) : Ol p) : Ql p) with htt
  have ht : ∀ s, tt s ≠ 0 := fun s h0 => (Xp.unit (i, s)).ne_zero (Subtype.ext h0)
  set ff : Fin (m + 1) → Ql p := fun k => (-1) ^ (k : ℕ) * ((Ideal.absNorm (w i).asIdeal : ℕ) : Ql p) ^
    ((k : ℕ) * ((k : ℕ) - 1) / 2) * ((Xp.b2 (i, k) : Ol p) : Ql p) with hff
  have hsh : Polynomial.C (∏ s, tt s) * M.charpoly = (∏ s, (Polynomial.C (tt s) * Polynomial.X -
      Polynomial.C (((Ideal.absNorm (w i).asIdeal : ℕ) : Ql p) ^ (2 * m - 1)))) * sh ff := hc3
  constructor
  · have h0 := f0_eq M tt ht _ ff hsh
    simp only [hff, Fin.val_zero, pow_zero, one_mul, zero_mul, Nat.zero_div] at h0
    simp [constantCoeffRelation, vB, fv, h0]
  · intro k
    have hk := tr_mul ι M tt ht _ ff hsh k
    have hr : IsHom (Gal F) Xp.r := Xp.at'.1.1
    have hgk : (AutomorphyLiftingStatement.gen Xp.r ((((⟨_, hg⟩ : Gal F) ^ k : Gal F)) : G)).val = M ^ k := by
      rw [SubgroupClass.coe_pow]; exact gen_pow Xp.r hr _ hg k
    have htr : aeval (fv Xp.r Xp.δ Xp.t Xp.b2)
        ((companionMatrix₂ m (hm (fB (F := F) ((Ideal.absNorm (w i).asIdeal : ℕ) : ℤ_[p]) i)) ^ k).trace) =
        (companionMatrix₂ m (hm ff) ^ k).trace := by
      rw [show aeval (fv Xp.r Xp.δ Xp.t Xp.b2)
        ((companionMatrix₂ m (hm (fB (F := F) ((Ideal.absNorm (w i).asIdeal : ℕ) : ℤ_[p]) i)) ^ k).trace) =
        (aeval (fv Xp.r Xp.δ Xp.t Xp.b2)).toRingHom
        ((companionMatrix₂ m (hm (fB (F := F) ((Ideal.absNorm (w i).asIdeal : ℕ) : ℤ_[p]) i)) ^ k).trace) from rfl,
        trR, companionMatrix_map₂, coefficientPolynomial_map]
      congr 3
      exact congrArg hm (funext fun k' => by simp [fB, vB, fv, hff])
    simp only [qT, map_sub, map_mul, map_pow, map_prod, map_sum, aeval_X, aeval_C, htr]
    simp only [vT, fv, aeval_X, Sum.elim_inl, Sum.elim_inr, hgk]
    rw [← htt] at hk
    simp only [map_natCast] at hk ⊢
    rw [hk]
    ring

end VariableEvaluationMembership
end AutomorphicCohomology
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open WeightedShifting
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PowerHomomorphism
open ShiftedPolynomialCoefficients VariableEvaluationMembership

theorem pow_hom {M : Type} [Monoid M] {F : Fld} (f : G → M) (hf : IsHom (Gal F) f) (h1 : f 1 = 1) (g : G)
    (hg : g ∈ Gal F) (k : ℕ) : f (g ^ k) = f g ^ k := by
  induction k with
  | zero => simpa using h1
  | succ k ih => rw [pow_succ, hf _ ((Gal F).pow_mem hg k) _ hg, ih, pow_succ]

end PowerHomomorphism

open ShiftedPolynomialCoefficients VariableEvaluationMembership PowerHomomorphism PadicScalarCancellation TwistCharacterConstancy in
theorem auxLocalGlobal_clause_four_of_transfer (hG : NRCRkSt.GenT) : NRCRkSt.LGqD := by
  intro hT hN p _ m cΞ a hm0
  obtain ⟨e, v, hv, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (pow_ne_zero (m + m) (Nat.factorial_ne_zero (m + m))) p (Fact.out : p.Prime).ne_one
  refine ⟨cΞ + e, ?_⟩
  intro F _ _ ι E₀ χ S q Ew w φ τ Pq c K E E' hE x J _ Xq j ρ ρ₂ κ t δ b2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
    H13 H14 H15 H16 H17 H18 H19 L hL i
  have hφ : φ i ∈ Gal F := (H7 i).2.2.1.1
  have hg : c * (φ i)⁻¹ * c ∈ Gal F := H6 _ ((Gal F).inv_mem hφ)
  set g := c * (φ i)⁻¹ * c with hgdef
  set K' := K - cΞ with hK'
  have hKK : K' ≤ K := Nat.sub_le K cΞ
  set r1 := truncationReduction₂ E' hKK with hr1
  have hsurj : ∀ y : FramedDeformation.Trc E' K, ∃ o : OE E', NormFunctor.mkT E' K o = y := fun y => Ideal.Quotient.mk_surjective y
  let u : Gal F → OE E' := fun h => Classical.choose (hsurj ((ρ h).trace * (κ h ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) +
    (ρ₂ h).trace * (κ h ^ (-j) : (FramedDeformation.Trc E' K)ˣ)))
  have hu : ∀ h : Gal F, NormFunctor.mkT E' K (u h) = (ρ h).trace * (κ h ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) +
      (ρ₂ h).trace * (κ h ^ (-j) : (FramedDeformation.Trc E' K)ˣ) := fun h => Classical.choose_spec (hsurj _)
  set fo : RelationVariables F q m → OE E' := Sum.elim u (Sum.elim δ (Sum.elim t b2)) with hfo
  have hfx : (Sum.elim (fun g : Gal F => ((u g : OE E') : Ql p)) (Sum.elim (fun z => ((δ z : OE E') : Ql p))
      (Sum.elim (fun z => ((t z : OE E') : Ql p)) fun z => ((b2 z : OE E') : Ql p)))) =
      fun v => ((fo v : OE E') : Ql p) := by
    funext v; rcases v with v | v | v | v <;> rfl
  have hX : ∀ Q : MvPolynomial (RelationVariables F q m) ℤ_[p], (∀ y, xiQ (fun i => ((Ideal.absNorm (w i).asIdeal : ℕ) : Ol p)) (Xq y).t i ≠ 0 →
      crossQ Ew (fun i => qu p (w i)) (Xq y).t (Xq y).b2 i ≠ 0 → aeval (fv (Xq y).r (Xq y).δ (Xq y).t (Xq y).b2) Q = 0) →
      eval₂Hom (th E' K') (fun v => NormFunctor.mkT E' K' (fo v)) Q = 0 := by
    intro Q hQ
    have := hG hT p m cΞ a hm0 F ι E₀ χ S q Ew w φ τ Pq c K E E' hE x J Xq j ρ ρ₂ κ t δ b2 H1 H2 H3 H4 H5 H6 H7 H8
      H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 i Q hQ u hu
    rw [hfx] at this
    exact TruncatedEvaluationTransfer.eval_truncation_eq_zero_of_congr E' K' fo Q this
  have hq1 : (Ideal.absNorm (w i).asIdeal : FramedDeformation.Trc E' K') = 1 := by
    have := congrArg r1 (H7 i).2.2.2.2
    rwa [map_natCast, map_one] at this
  have hth : th E' K' ((Ideal.absNorm (w i).asIdeal : ℕ) : ℤ_[p]) = 1 := by rw [map_natCast]; exact hq1
  have hb0 : NormFunctor.mkT E' K' (b2 (i, 0)) = 1 := by
    have := hX (constantCoeffRelation i) (fun y h1 h2 => (mem_eval (Xq y) i c H5 hg h1 h2).1)
    simpa [constantCoeffRelation, vB, hfo, sub_eq_zero] using this
  have hχ : th E' K ((χ g : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    rw [hgdef, H3.cx c H5, H3.frob (w i) (Pq i) (φ i) (H7 i).1 (H7 i).2.1 (H7 i).2.2.1, map_natCast]
    exact (H7 i).2.2.2.2
  have hκ : ∀ k : ℕ, κ (g ^ k) = 1 := TruncatedEvaluationTransfer.kap_one χ κ H10.hk g hχ
  have hρ := pow_hom ρ H10.h1.1 H10.h1.2.1 g hg
  have hρ₂ := pow_hom ρ₂ H10.h2.1 H10.h2.2.1 g hg
  set tt : Fin m → FramedDeformation.Trc E' K' := fun s => NormFunctor.mkT E' K' (t (i, s)) with htt
  set bb : Fin (m + 1) → FramedDeformation.Trc E' K' := fun k => NormFunctor.mkT E' K' (b2 (i, k)) with hbb
  have htr : ∀ k, (∏ s, tt s) ^ k * ((((ρ g).map r1) ^ k).trace + (((ρ₂ g).map r1) ^ k).trace) =
      ∑ s, ∏ s' ∈ Finset.univ.erase s, tt s' ^ k +
        (∏ s, tt s) ^ k * (companionMatrix₂ m (hm (fun k : Fin (m + 1) => (-1) ^ (k : ℕ) * bb k)) ^ k).trace := by
    intro k
    have h0 := hX (qT ((Ideal.absNorm (w i).asIdeal : ℕ) : ℤ_[p]) i ((⟨g, hg⟩ : Gal F) ^ k) k)
      (fun y h1 h2 => (mem_eval (Xq y) i c H5 hg h1 h2).2 k)
    have hut : NormFunctor.mkT E' K' (u ((⟨g, hg⟩ : Gal F) ^ k)) =
        (((ρ g).map r1) ^ k).trace + (((ρ₂ g).map r1) ^ k).trace := by
      rw [← TruncatedRingCancellation.truncationReduction_apply_mk E' hKK, hu, SubgroupClass.coe_pow]
      simp only [hκ k, one_zpow, Units.val_one, mul_one, hρ k, hρ₂ k, map_add]
      rw [trR, trR]
    have htrc : eval₂Hom (th E' K') (fun v => NormFunctor.mkT E' K' (fo v))
        ((companionMatrix₂ m (hm (fB (F := F) ((Ideal.absNorm (w i).asIdeal : ℕ) : ℤ_[p]) i)) ^ k).trace) =
        (companionMatrix₂ m (hm (fun k : Fin (m + 1) => (-1) ^ (k : ℕ) * bb k)) ^ k).trace := by
      rw [trR, companionMatrix_map₂, coefficientPolynomial_map]
      congr 3
      exact congrArg hm (funext fun k' => by simp [fB, vB, hfo, hq1, hbb])
    simp only [qT, map_sub, map_mul, map_pow, map_prod, map_sum, eval₂Hom_X', eval₂Hom_C, htrc] at h0
    simp only [vT, hfo, eval₂Hom_X', Sum.elim_inl, Sum.elim_inr, hut, hth, one_pow, one_mul] at h0
    rw [sub_sub, sub_eq_zero] at h0
    exact h0
  have hbz : ∃ A B : Polynomial (FramedDeformation.Trc E' K'), A * ∏ s, (Polynomial.C (tt s) * Polynomial.X - 1) +
      B * ((ρ g).map r1).charpoly = 1 := by
    obtain ⟨A, B, hAB⟩ := H19 i
    refine ⟨A.map r1, B.map r1, ?_⟩
    have hpr : (∏ s, (Polynomial.C (NormFunctor.mkT E' K (t (i, s))) * Polynomial.X - 1)).map r1 =
        ∏ s, (Polynomial.C (tt s) * Polynomial.X - 1) := by
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun s _ => ?_
      simp [htt, hr1, TruncatedRingCancellation.truncationReduction_apply_mk]
    have := congrArg (Polynomial.map r1) hAB
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hpr, ← Matrix.charpoly_map,
      Polynomial.map_one] at this
    exact this
  have hunit : ∀ s, IsUnit (tt s) := fun s => (H13 (i, s)).map _
  have hfin := TruncatedCharpolyIdentity.fin_alg hN E' K' e v hv hn ((ρ g).map r1) ((ρ₂ g).map r1) tt hunit bb hb0
    (fun k _ _ => htr k) hbz
  have hle : K - L ≤ K' - e := by omega
  have h4 := congrArg (Polynomial.map (truncationReduction₂ E' hle)) hfin
  rw [Matrix.charpoly_map, Polynomial.map_map, Polynomial.map_map, hr1, TruncatedRingCancellation.truncationReduction_comp₂, TruncatedRingCancellation.truncationReduction_comp₂] at h4
  rw [h4, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [hbb, TruncatedRingCancellation.truncationReduction_apply_mk]

theorem auxLocalGlobal_clause_four : NRCRkSt.LGqD := auxLocalGlobal_clause_four_of_transfer genT_holds

end AutomorphicCohomology

end
end
section
noncomputable section
namespace AutomorphicCohomology

theorem auxLocalGlobal_clause_one : NRCRkSt.LGqA := NRCRkD.lGqA_of genT_holds

theorem auxLocalGlobal_clause_two : NRCRkSt.LGqB := NRCRlMain.lGqB_of genT_holds auxLocalGlobal_clause_one (lGqC_holds genT_holds)

theorem AuxiliaryLocalGlobalReduction.lGq_of_D (hD : NRCRkSt.LGqD) : WeightedShifting.LocalGlobalTaylorWilesReduction :=
  NRCRkSt.localGlobalTaylorWilesReduction_of auxLocalGlobal_clause_one auxLocalGlobal_clause_two (lGqC_holds genT_holds) hD

theorem lGq_holds : WeightedShifting.LocalGlobalTaylorWilesReduction := AuxiliaryLocalGlobalReduction.lGq_of_D auxLocalGlobal_clause_four

end AutomorphicCohomology
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace ResidueCardInfiniteOrder
open WeightedShifting IntegralUnitClassValue SatakeImageFirstHeckeOperator UnitValueAevalHom CharacterClassAtFrobenius GaloisPointApproximation TwistedTraceThreeTermRelation TraceIdentitiesInvariance IntegerInclusionInjective ClassMapValue PowerSumNonvanishing

theorem q_ge (F : Fld) [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {χ : G →* ℤ_[p]ˣ} (w : Pl F) (φ : G)
    (hq : chO χ φ⁻¹ = (Ideal.absNorm w.asIdeal : Ol p)) : 2 ≤ Ideal.absNorm w.asIdeal := by
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun h => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by
    intro h
    have hu : chO χ φ⁻¹ * chO χ φ = 1 := by rw [← chO_mul, inv_mul_cancel, chO_one]
    rw [hq, h, Nat.cast_zero, zero_mul] at hu
    exact zero_ne_one hu
  omega

theorem inf_ord {p : ℕ} [Fact p.Prime] {χ : G →* ℤ_[p]ˣ} (g : G) (q : ℕ) (hq : chO χ g = (q : Ol p)) (h2 : 2 ≤ q) :
    ∀ m : ℕ, 0 < m → χ g ^ m ≠ 1 := by
  intro m hm h
  have h1 : chO χ g ^ m = 1 := by
    unfold chO; rw [← map_pow, ← Units.val_pow_eq_pow_val, h]; simp
  rw [hq] at h1
  have h3 : (((q ^ m : ℕ) : Ol p) : Ql p) = 1 := by rw [Nat.cast_pow, h1]; rfl
  have h4 : ((q ^ m : ℕ) : Ql p) = 1 := by simpa using h3
  have h5 : q ^ m = 1 := by exact_mod_cast h4
  have h6 : 1 < q ^ m := Nat.one_lt_pow (by omega) (by omega)
  omega
end ResidueCardInfiniteOrder

open WeightedShifting IntegralUnitClassValue SatakeImageFirstHeckeOperator UnitValueAevalHom CharacterClassAtFrobenius GaloisPointApproximation TwistedTraceThreeTermRelation TraceIdentitiesInvariance IntegerInclusionInjective ClassMapValue PowerSumNonvanishing ResidueCardInfiniteOrder in
theorem blkOfOf : WeightedShifting.BlkOfOf := by
  intro hF hL hA a W e F _ _ p _ ι E₀ χ c j₀ S U _ E k J hJ Xf B y s ha haW h0 hC hχ hS hU hs hP
  letI := hJ
  obtain ⟨w₀, P₀, φ₀, hw₀, -, -, -, -, hP₀, hφ₀, -⟩ := hF F E₀ ⊥ (S 0) 1 h0 inferInstance (one_mem _)
  have hq₀ := chO_frobenius_inv hχ (prime_notMem_asIdeal_of_notMem₂ (hS 0) hw₀) hP₀ hφ₀
  have h2 := q_ge F w₀ φ₀ hq₀
  obtain ⟨Mp, u, v, hMp, hu, hv, hu0, hv0, hpow⟩ := WeightedShifting.limit_power_sums_holds a W F p ι E₀ χ j₀ S U E k J hJ Xf B y ha haW h0
    hχ hS hU hP φ₀⁻¹ (inv_mem hφ₀.1) (inf_ord _ _ hq₀ h2)
  let Mf : ℤ → ℕ → Fld := fun j n => (hA (2 * a) F p ι E₀ (S n) (J n j) (Xf n j) (k n) (by omega)).choose
  have hMf1 : ∀ j n, FiniteDimensional ℚ (Mf j n) := fun j n =>
    (hA (2 * a) F p ι E₀ (S n) (J n j) (Xf n j) (k n) (by omega)).choose_spec.1
  have hMf : ∀ j, ApproximatingFieldsProperty Xf k E₀ j (Mf j) := fun j n =>
    (hA (2 * a) F p ι E₀ (S n) (J n j) (Xf n j) (k n) (by omega)).choose_spec.2
  let Mc : ℕ → Fld := fun n => (hχ.lc n).choose
  have hMc1 : ∀ n, FiniteDimensional ℚ (Mc n) := fun n => (hχ.lc n).choose_spec.1
  have hMc : ∀ n, ∀ g ∈ Gal (Mc n), Cg p n (sQ χ g) 1 := fun n => (hχ.lc n).choose_spec.2
  let N : ℕ → Fld := fun n => (⨆ i ∈ Finset.range (2 * a + 2), Mf (j₀ + i) n) ⊔ Mc n ⊔ Mp n
  have hNf : ∀ n, FiniteDimensional ℚ (N n) := fun n => by
    letI := fun i : ℕ => hMf1 (j₀ + i) n
    letI := hMc1 n
    letI := hMp n
    exact inferInstance
  have hNA : ∀ n (i : ℕ), i ≤ 2 * a + 1 → Gal (N n) ≤ Gal (Mf (j₀ + i) n) := fun n i hi =>
    IntermediateField.fixingSubgroup_le (le_trans (le_biSup (fun i : ℕ => Mf (j₀ + i) n)
      (Finset.mem_range.2 (by omega))) (le_trans le_sup_left le_sup_left))
  have hNc : ∀ n, Gal (N n) ≤ Gal (Mc n) := fun n =>
    IntermediateField.fixingSubgroup_le (le_trans le_sup_right le_sup_left)
  have hNp : ∀ n, Gal (N n) ≤ Gal (Mp n) := fun n => IntermediateField.fixingSubgroup_le le_sup_right
  refine ⟨N, tt hL hU hP ha h0 hS hF N hNf χ e, PositiveHeckePart hL hU hP ha h0 hS hF N hNf χ e s, hNf,
    ⟨fun i hi => idZ_tt hL hU hP ha h0 hS hF N hNf hA Mf hMf hNA haW χ e i hi,
      fun i hi g => tt_three hL hU hP ha h0 hS hF N hNf hχ Mc hMc hNc hs e i g,
      fun i hi g δ hδ => tt_inv hL hU hP ha h0 hS hF N hNf hA Mf hMf hNA haW Mc hMc hNc e i hi g δ hδ,
      phi_cl hL hU hP ha h0 hS hF N hNf hχ hs c e,
      pw hL hU hP ha h0 hS hF N hNf hχ Mc hMc hNc hs e φ₀⁻¹ (inv_mem hφ₀.1) _ hq₀ h2 Mp hNp u v hu hv hu0 hv0 hpow⟩,
    fun w P φ f h => positiveHeckePart_frobenius_inv hL hU hP ha h0 hS hF N hNf hA Mf hMf hNA haW hχ Mc hMc hNc hs c e w P φ f h⟩
end IntegralDuality

end
end
section
set_option linter.unusedVariables false
namespace WeightedShifting
theorem cycEx_main : CycEx := cycEx_holds
theorem liftingTheExponentResidueCard_main : LiftingTheExponentResidueCard := liftingTheExponentResidueCard_holds
theorem finOne_final : FinOne := finOne_of galoisClosureOfFinitePoints_holds frobAp_holds frobeniusPowerNormPolynomial_holds
theorem sepLim_final : SepLim :=
  sepLim_of (seqRepH_of taylorZ_holds ultraO_holds) ultraO_holds div_holds sepW_holds traceSeparation_holds
    (ultralimitSeparationAlongUltrafilter_of (seqRepH_of taylorZ_holds ultraO_holds) ultraO_holds div_holds sepW_holds traceSeparation_holds IntegralDuality.losUniformVanishing_holds IntegralDuality.gramDim)
theorem defMat_final : DefMat := defMat_holds (defMatUOf_holds regLift_holds regularDataOfReproducingFormula_holds)
theorem lGp_final : LGp := lGp_of glue_holds galTOf_holds frobAp_holds finOne_final sepLim_final defMat_final newtonPowerSumsCharpolyWithLoss_holds
theorem lGb_final : LGb := lGb_of frobAp_holds finOne_final
theorem lGq_final : LGq := AutomorphicCohomology.lGq_holds (AutomorphicCohomology.cyclotomicTwistDirectSum_holds galoisClosureOfFinitePoints_holds frobAp_holds) newtonPowerSumsCharpolyWithLoss_holds
theorem pairRes_final : PairRes := pairRes_holds
theorem pairSep_final : PairSep := pairSep_holds
theorem trEq_final : TrEq := trEq_of frobAp_holds cycEx_holds
theorem faceLevi_final (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van) : FaceLevi :=
  faceLevi_of SatakeDivisibilityStatements.divSat_holds FramedDeformation.PlacesOverSplitPrime.placesOverSplitPrimeInCM_main (tGn_van hV) parKillG_main twK_main actG_holds
structure BlockDecompositionHypothesis : Prop where
  blkOf : BlkOf
theorem lGp_main (h : BlockDecompositionHypothesis) : LGp := lGp_final
theorem lGb_main (h : BlockDecompositionHypothesis) : LGb := lGb_final
theorem lGq_main (h : BlockDecompositionHypothesis) : LGq := lGq_final
theorem pairRes_main (h : BlockDecompositionHypothesis) : PairRes := pairRes_final
theorem pairSep_main (h : BlockDecompositionHypothesis) : PairSep := pairSep_final
theorem trEq_main (h : BlockDecompositionHypothesis) : TrEq := trEq_final
theorem finOne_main (h : BlockDecompositionHypothesis) : FinOne := finOne_final
theorem leviLim_main (h : BlockDecompositionHypothesis) : LeviLim :=
  leviLim_of (limTrOf_holds leviSatakeLyingOver_holds h.blkOf) frobAp_holds cycEx_holds taylorZ_holds ultraO_holds div_holds multisetEqOfPowerSumsEq_holds
theorem faceLevi_van (h : BlockDecompositionHypothesis) (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van) : FaceLevi := faceLevi_final hV
theorem bdEx_van (h : BlockDecompositionHypothesis) (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van) : BdEx :=
  bdEx_of (faceLevi_final hV) (bdF_of IntegralDuality.gramDim frobAp_holds cycEx_holds ultraO_holds (leviLim_main h))
theorem symmetricBoundaryPoint_of_vanishing (h : BlockDecompositionHypothesis) (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van) : SymmetricBoundaryPoint :=
  bdPtS_of (trLim_holds core_holds) frobAp_holds cycEx_holds IntegralDuality.losUniformVanishing_holds traceEqOfEqOffCharacterKernel_holds (leviLim_main h) (faceLevi_final hV)
theorem blockDecompositionHypothesis_holds : BlockDecompositionHypothesis := ⟨IntegralDuality.blkOfOf frobAp_holds IntegralDuality.losUniformVanishing_holds galoisValueApproximation_holds⟩
theorem leviLim_final : LeviLim := leviLim_main blockDecompositionHypothesis_holds
end WeightedShifting
end
