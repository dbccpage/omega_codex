import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.ProPIwahori
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FunctionComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.SplitComponents
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.IwahoriDimension
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.LocalComponents
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Main
section
open scoped NumberField Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TorsionColonIdealSaturation
theorem crSat : IwahoriLiftingStatements.NatEqUnitMulPrimePow := by
  intro p _ n hn
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p (Fact.out : p.Prime).one_lt.ne'
  obtain ⟨u, hu⟩ := TameTaylorWilesSystems.A2.isUnit_natCast_of_not_dvd₂ (l := p) hm
  exact ⟨u, a, by rw [hu]; push_cast; ring⟩
section colon
variable {T H : Type} [CommRing T] [AddCommGroup H] [Module T H]
def colon (g : T) (P : Submodule T H) : Ideal T where
  carrier := {t | ∀ y : H, (g * t) • y ∈ P}
  add_mem' := fun ha hb y => by rw [mul_add, add_smul]; exact P.add_mem (ha y) (hb y)
  zero_mem' := fun y => by rw [mul_zero, zero_smul]; exact P.zero_mem
  smul_mem' := fun c t ht y => by
    rw [smul_eq_mul, mul_left_comm, mul_smul]; exact P.smul_mem c (ht y)
theorem sat_mem {p : ℕ} [Fact p.Prime] [Algebra (Ol p) T] (g : T) (n : ℕ) (t : T) (hn : n ≠ 0)
    (h : (n : T) * t ∈ colon g (IntegralDuality.powerTorsionSubmodule (algebraMap (Ol p) T p) H)) :
    t ∈ colon g (IntegralDuality.powerTorsionSubmodule (algebraMap (Ol p) T p) H) := by
  obtain ⟨u, a, hu⟩ := crSat p n hn
  intro y
  obtain ⟨k, hk⟩ := h y
  refine ⟨k + a, ?_⟩
  have e : (n : T) = algebraMap (Ol p) T (u : Ol p) * algebraMap (Ol p) T p ^ a := by
    rw [← map_natCast (algebraMap (Ol p) T), hu, map_mul, map_pow]
  have hu1 : algebraMap (Ol p) T ((u⁻¹ : (Ol p)ˣ) : Ol p) * algebraMap (Ol p) T (u : Ol p) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have h2 : algebraMap (Ol p) T ((u⁻¹ : (Ol p)ˣ) : Ol p) • (algebraMap (Ol p) T p ^ k • (g * ((n : T) * t)) • y) = 0 := by
    rw [hk, smul_zero]
  rw [smul_smul, smul_smul] at h2
  rw [smul_smul]
  rw [← h2, e]
  congr 1
  linear_combination (-(algebraMap (Ol p) T p ^ (k + a) * (g * t))) * hu1
theorem mul_smul_mem_torsion_of_mem_pow {p : ℕ} [Fact p.Prime] [Algebra (Ol p) T] (g : T) (I : Ideal T) (M : ℕ)
    (h : ∀ Q ∈ I, ∀ y : H, (g * Q ^ M) • y ∈ IntegralDuality.powerTorsionSubmodule (algebraMap (Ol p) T p) H) :
    ∀ Q ∈ I ^ M, ∀ y : H, (g * Q) • y ∈ IntegralDuality.powerTorsionSubmodule (algebraMap (Ol p) T p) H :=
  fun Q hQ => polZ_holds T I (colon g (IntegralDuality.powerTorsionSubmodule (algebraMap (Ol p) T p) H)) M (fun n t hn ht => sat_mem g n t hn ht) h hQ
end colon
theorem eig_finite {V : Type} [AddCommGroup V] [Module ℂ V] (A : Module.End ℂ V) (P : V → Prop) (D : ℕ)
    (hD : ∀ (n : ℕ) (y : Fin n → V), (∀ k, P (y k)) → LinearIndependent ℂ y → n ≤ D) :
    {c : ℂ | ∃ y, P y ∧ y ≠ 0 ∧ A y = c • y}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (D + 1)
  have hy : ∀ c : ((t : Set ℂ)), ∃ y, P y ∧ y ≠ 0 ∧ A y = (c : ℂ) • y := fun c => ht c.2
  choose y hP hne hA using hy
  have hli : LinearIndependent ℂ y :=
    Module.End.eigenvectors_linearIndependent A (t : Set ℂ) y fun c =>
      Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (hA c), hne c⟩
  have e : Fin (D + 1) ≃ ((t : Set ℂ)) := (Fintype.equivFinOfCardEq (by simp [hc])).symm
  have := hD (D + 1) (y ∘ e) (fun k => hP _) (hli.comp e e.injective)
  omega
end TorsionColonIdealSaturation
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace HeckeVariableReindexing
section transport
variable [IwahoriModel.Rank]
theorem reindex_finCongr_rfl_eq_self {E : Type} [Field E] [NumberField E] (w : Pl E) (m : ℕ) (g : GL (Fin (m + m)) (Fv E w)) :
    (Units.mapEquiv (Matrix.reindexAlgEquiv ℤ (Fv E w) (finCongr (rfl : m + m = m + m))).toMulEquiv) g = g :=
  Units.ext (by ext i j; simp [Matrix.coe_reindexAlgEquiv])
theorem card_le_factorial_of_parahoric_fixed (hD : ParahoricDimensionStatement.ParahoricDimension) {E : Fld} [NumberField E] (w : Pl E) (M : ℕ) :
    ∀ (n : ℕ) (h : n = IwahoriModel.Rank.r + IwahoriModel.Rank.r) (ρ : Rp (GLv (Fin n) w)), ρ.Good → ∀ (k : ℕ) (y : Fin k → ρ.Y),
    (∀ i g, InParQ w IwahoriModel.Rank.r M ((Units.mapEquiv (Matrix.reindexAlgEquiv ℤ (Fv E w) (finCongr h)).toMulEquiv) g) →
      ρ.π g (y i) = y i) → LinearIndependent ℂ y → k ≤ (IwahoriModel.Rank.r + IwahoriModel.Rank.r).factorial := by
  intro n h
  subst h
  intro ρ hg k y hy hl
  exact hD E w _ M ρ IwahoriModel.Rank.pos hg k y (fun i g hg' => hy i g (by
    convert hg' using 1
    exact Units.ext (by ext a b; simp [Matrix.coe_reindexAlgEquiv]))) hl
theorem mem_integralGL_of_reindex_mem {E : Type} [Field E] [NumberField E] (w : Pl E) :
    ∀ (n : ℕ) (h : n = IwahoriModel.Rank.r + IwahoriModel.Rank.r) (g : GL (Fin n) (Fv E w)),
    (Units.mapEquiv (Matrix.reindexAlgEquiv ℤ (Fv E w) (finCongr h)).toMulEquiv) g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (IwahoriModel.Rank.r + IwahoriModel.Rank.r)) →
      g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  intro n h
  subst h
  intro g hg
  rwa [reindex_finCongr_rfl_eq_self w] at hg
end transport
section zc
variable {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
theorem map_dbl {H : Type} [Group H] (K : Subgroup H) (t : H) :
    MonoidAlgebra.mapRingHom H (AutomorphicCohomology.toC ι) (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id H) K t) = ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id H) K t := by
  unfold ArithmeticGroupCohomology.dbl
  by_cases hf : (MulAction.orbit K ((t : H ⧸ K))).Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [MonoidAlgebra.mapRingHom_single, map_one]
  · rw [finsum_mem_eq_zero_of_infinite, finsum_mem_eq_zero_of_infinite, map_zero]
    · refine Set.Infinite.mono (fun c hc => ⟨hc, ?_⟩) hf
      simp
    · refine Set.Infinite.mono (fun c hc => ⟨hc, ?_⟩) hf
      simp
theorem zC_doubleCoset {H : Type} [Group H] (K : Subgroup H) (t : H) :
    AutomorphicCohomology.zC ι (ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id H) K t) = ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id H) K t := by
  rw [AutomorphicCohomology.ComplexBaseChangeFlat.complexTransport_eq_mapRingHom, map_dbl]
theorem zC_single_one {H : Type} [Group H] (t : H) :
    AutomorphicCohomology.zC ι (MonoidAlgebra.single t (1 : Ol p)) = MonoidAlgebra.single t 1 := by
  rw [AutomorphicCohomology.ComplexBaseChangeFlat.complexTransport_eq_mapRingHom, MonoidAlgebra.mapRingHom_single, map_one]
theorem toComplex_units_zpow (u : (Ol p)ˣ) (z : ℤ) : AutomorphicCohomology.toC ι ((u ^ z : (Ol p)ˣ) : Ol p) = (AutomorphicCohomology.toC ι (u : Ol p)) ^ z := by
  have h := map_zpow (Units.map (AutomorphicCohomology.toC ι).toMonoidHom) u z
  calc AutomorphicCohomology.toC ι ((u ^ z : (Ol p)ˣ) : Ol p) = ((Units.map (AutomorphicCohomology.toC ι).toMonoidHom (u ^ z) : ℂˣ) : ℂ) := rfl
    _ = (((Units.map (AutomorphicCohomology.toC ι).toMonoidHom u) ^ z : ℂˣ) : ℂ) := by rw [h]
    _ = _ := Units.val_zpow_eq_zpow_val _ _
end zc
end HeckeVariableReindexing
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LocalHeckePolynomialEval
variable [IwahoriModel.Rank] {E : Fld} [NumberField E] [IsCMField E]
abbrev SplitPlacesOff₂ (S : Finset (Pl E)) : Type := {v : Pl E // v ∉ S ∧ cP v ≠ v}
def TaylorWilesPlaceVariables (S : Finset (Pl E)) (q : ℕ) : SplitPlacesOff₂ S ⊕ Fin q → Type
  | Sum.inl _ => Fin (2 * IwahoriModel.Rank.r + 1)
  | Sum.inr _ => Fin IwahoriModel.Rank.r ⊕ Fin IwahoriModel.Rank.r ⊕ Fin (IwahoriModel.Rank.r + 1)
def placeOfSplitOrTaylorWiles {S : Finset (Pl E)} {q : ℕ} (w : Fin q → Pl E) : SplitPlacesOff₂ S ⊕ Fin q → Pl E
  | Sum.inl v => v.1
  | Sum.inr i => w i
abbrev UnitaryTaylorWilesVariables (S : Finset (Pl E)) (q : ℕ) : Type :=
  UnitaryTraceFormula.Ix (2 * IwahoriModel.Rank.r) S ⊕ (Fin q × Fin IwahoriModel.Rank.r) ⊕ (Fin q × Fin IwahoriModel.Rank.r) ⊕ (Fin q × Fin (IwahoriModel.Rank.r + 1))
def eW {S : Finset (Pl E)} {q : ℕ} : (Σ b, TaylorWilesPlaceVariables S q b) → UnitaryTaylorWilesVariables S q
  | ⟨Sum.inl v, k⟩ => Sum.inl (v, k)
  | ⟨Sum.inr i, Sum.inl s⟩ => Sum.inr (Sum.inl (i, s))
  | ⟨Sum.inr i, Sum.inr (Sum.inl s)⟩ => Sum.inr (Sum.inr (Sum.inl (i, s)))
  | ⟨Sum.inr i, Sum.inr (Sum.inr k)⟩ => Sum.inr (Sum.inr (Sum.inr (i, k)))
def fW {S : Finset (Pl E)} {q : ℕ} : UnitaryTaylorWilesVariables S q → Σ b, TaylorWilesPlaceVariables S q b
  | Sum.inl x => ⟨Sum.inl x.1, x.2⟩
  | Sum.inr (Sum.inl z) => ⟨Sum.inr z.1, Sum.inl z.2⟩
  | Sum.inr (Sum.inr (Sum.inl z)) => ⟨Sum.inr z.1, Sum.inr (Sum.inl z.2)⟩
  | Sum.inr (Sum.inr (Sum.inr z)) => ⟨Sum.inr z.1, Sum.inr (Sum.inr z.2)⟩
theorem eW_fW_eq_self {S : Finset (Pl E)} {q : ℕ} (x : UnitaryTaylorWilesVariables S q) : eW (fW x) = x := by
  rcases x with x | z | z | z <;> rfl
def zW (p : ℕ) [Fact p.Prime] {S : Finset (Pl E)} {q : ℕ} (w : Fin q → Pl E) (ϖ u : ∀ i, (Fv E (w i))ˣ) (J : AutomorphicCohomology.LocalLevelFamily E) :
    ∀ b, TaylorWilesPlaceVariables S q b → MonoidAlgebra (Ol p) (GLv (Fin (2 * IwahoriModel.Rank.r)) (placeOfSplitOrTaylorWiles w b))
  | Sum.inl v, k => ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin (2 * IwahoriModel.Rank.r)))
      (UnitaryTraceFormula.tk v.1 (2 * IwahoriModel.Rank.r) ((show Fin (2 * IwahoriModel.Rank.r + 1) from k) : ℕ))
  | Sum.inr i, Sum.inl s => MonoidAlgebra.single (reFin.symm (AutomorphicCohomology.blockDiagonalGL IwahoriModel.Rank.r IwahoriModel.Rank.r (TameTaylorWilesSystems.diagonalPowerOnSet (u i) {s}, 1))) 1
  | Sum.inr i, Sum.inr (Sum.inl s) => ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (J (w i))
      (reFin.symm (AutomorphicCohomology.blockDiagonalGL IwahoriModel.Rank.r IwahoriModel.Rank.r (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ i) (TameTaylorWilesSystems.firstS IwahoriModel.Rank.r ((s : ℕ) + 1)), 1)))
  | Sum.inr i, Sum.inr (Sum.inr k) => ArithmeticGroupCohomology.dbl (Ol p) (MonoidHom.id _) (J (w i))
      (reFin.symm (AutomorphicCohomology.blockDiagonalGL IwahoriModel.Rank.r IwahoriModel.Rank.r (1, (UnitaryTraceFormula.tk (w i) IwahoriModel.Rank.r (k : ℕ))⁻¹)))
def TaylorWilesPlaceDimensionBound {S : Finset (Pl E)} {q : ℕ} : SplitPlacesOff₂ S ⊕ Fin q → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => (2 * IwahoriModel.Rank.r).factorial
def TaylorWilesPlaceIndices (S : Finset (Pl E)) (q : ℕ) : Finset (SplitPlacesOff₂ S ⊕ Fin q) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
theorem sum_taylorWilesPlaceDimensionBound (S : Finset (Pl E)) (q : ℕ) :
    1 + ∑ b ∈ TaylorWilesPlaceIndices S q, (TaylorWilesPlaceDimensionBound b - 1) = 1 + q * ((2 * IwahoriModel.Rank.r).factorial - 1) := by
  simp [TaylorWilesPlaceIndices, TaylorWilesPlaceDimensionBound, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
theorem aeval_rename_taylorWilesPlaceVariables {p : ℕ} [Fact p.Prime] (S : Finset (Pl E)) (q : ℕ) (Q : MvPolynomial (UnitaryTaylorWilesVariables S q) (Ol p)) :
    MvPolynomial.aeval (fun σ : Σ b, TaylorWilesPlaceVariables S q b => (X (eW σ) : MvPolynomial (UnitaryTaylorWilesVariables S q) (Ol p))) (rename fW Q) = Q := by
  rw [MvPolynomial.aeval_rename]
  have : ((fun σ : Σ b, TaylorWilesPlaceVariables S q b => (X (eW σ) : MvPolynomial (UnitaryTaylorWilesVariables S q) (Ol p))) ∘ fW) = X := by
    funext x; simp [eW_fW_eq_self]
  rw [this, MvPolynomial.aeval_X_left_apply]
end LocalHeckePolynomialEval
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TaylorWilesEigenvalueFiniteness
section uu
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
theorem eval_uOperatorVar {N q m : ℕ} {S : Finset (Pl F)}
    (cc : UnitaryTraceFormula.Ix N S ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1)) → ℂ) (i : Fin q) (k : ℕ) :
    MvPolynomial.eval₂ (AutomorphicCohomology.toC ι) cc (uOperatorVar p N q m S i k) = uOperatorEigenvalue (fun s => cc (Sum.inr (Sum.inr (Sum.inl (i, s))))) k := by
  unfold uOperatorVar uOperatorEigenvalue
  split_ifs <;> simp
theorem eval_taylorWiles_heckeVariables {N q m E : ℕ} {S : Finset (Pl F)} (w : Fin q → Pl F)
    (cc : UnitaryTraceFormula.Ix N S ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1)) → ℂ)
    (hq : ∀ i, AutomorphicCohomology.toC ι ((qu p (w i) : (Ol p)ˣ) : Ol p) = (Ideal.absNorm (w i).asIdeal : ℂ)) :
    MvPolynomial.eval₂ (AutomorphicCohomology.toC ι) cc (uU p N q m E S w) = ∏ i, localFactorComplex (Ideal.absNorm (w i).asIdeal : ℂ) m E
      (fun s => cc (Sum.inr (Sum.inr (Sum.inl (i, s))))) (fun k => cc (Sum.inr (Sum.inr (Sum.inr (i, k))))) := by
  unfold uU localFactorComplex
  simp only [MvPolynomial.eval₂_prod, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_sub, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, apply_ite (MvPolynomial.eval₂ (AutomorphicCohomology.toC ι) cc),
    MvPolynomial.eval₂_one, MvPolynomial.eval₂_neg, eval_uOperatorVar, map_mul, map_pow, map_neg, map_one, hq, HeckeVariableReindexing.toComplex_units_zpow]
end uu
section fin
variable [IwahoriModel.Rank] {F : Fld} [NumberField F] [IsCMField F]
theorem finite_parahoric_eigenvalues (w : Pl F) (K : Subgroup (GLv (Fin (2 * IwahoriModel.Rank.r)) w)) (ϖ u : (Fv F w)ˣ)
    (ρ : Rp (GLv (Fin (2 * IwahoriModel.Rank.r)) w)) (D : ℕ)
    (hD : ∀ (n : ℕ) (y : Fin n → ρ.Y), (∀ k, ∀ g ∈ K, ρ.π g (y k) = y k) → LinearIndependent ℂ y → n ≤ D) :
    {c : (Fin IwahoriModel.Rank.r → ℂ) × (Fin IwahoriModel.Rank.r → ℂ) × (Fin (IwahoriModel.Rank.r + 1) → ℂ) |
      ∃ y, IsParahoricEigenvector w K ϖ u ρ y c.1 c.2.1 c.2.2}.Finite := by
  have h1 := Set.Finite.pi (ι := Fin IwahoriModel.Rank.r) (fun s => TorsionColonIdealSaturation.eig_finite
    (ρ.π (reFin.symm (AutomorphicCohomology.blockDiagonalGL IwahoriModel.Rank.r IwahoriModel.Rank.r (TameTaylorWilesSystems.diagonalPowerOnSet u {s}, 1)))) (fun y => ∀ g ∈ K, ρ.π g y = y) D hD)
  have h2 := Set.Finite.pi (ι := Fin IwahoriModel.Rank.r) (fun s : Fin IwahoriModel.Rank.r => TorsionColonIdealSaturation.eig_finite
    (ρ.π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) K
      (reFin.symm (AutomorphicCohomology.blockDiagonalGL IwahoriModel.Rank.r IwahoriModel.Rank.r (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS IwahoriModel.Rank.r ((s : ℕ) + 1)), 1)))))
    (fun y => ∀ g ∈ K, ρ.π g y = y) D hD)
  have h3 := Set.Finite.pi (ι := Fin (IwahoriModel.Rank.r + 1)) (fun k : Fin (IwahoriModel.Rank.r + 1) => TorsionColonIdealSaturation.eig_finite
    (ρ.π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) K
      (reFin.symm (AutomorphicCohomology.blockDiagonalGL IwahoriModel.Rank.r IwahoriModel.Rank.r (1, (UnitaryTraceFormula.tk w IwahoriModel.Rank.r k)⁻¹)))))
    (fun y => ∀ g ∈ K, ρ.π g y = y) D hD)
  refine (h1.prod (h2.prod h3)).subset ?_
  rintro ⟨cδ, cU, cB⟩ ⟨y, hy⟩
  refine ⟨Set.mem_univ_pi.2 fun s => ⟨y, hy.fix, hy.ne, hy.diagonalEigenvalue s⟩, Set.mem_univ_pi.2 fun s => ⟨y, hy.fix, hy.ne, hy.up s⟩,
    Set.mem_univ_pi.2 fun k => ⟨y, hy.fix, hy.ne, hy.two k⟩⟩
end fin
end TaylorWilesEigenvalueFiniteness
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open IwahoriModel.VH (UUa IsLocalUnitaryEmbedding unitaryLocalComponent unitaryProductLevel₂)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace VanishingIdealInclusion
variable [IwahoriModel.Rank] {E : Fld} [NumberField E] [IsCMField E]
abbrev Tr : Type := (Fin IwahoriModel.Rank.r → ℂ) × (Fin IwahoriModel.Rank.r → ℂ) × (Fin (IwahoriModel.Rank.r + 1) → ℂ)
def cSet {q : ℕ} (Eg : ℕ) (w : Fin q → Pl E) (ϖ u : ∀ i, (Fv E (w i))ˣ) (J : AutomorphicCohomology.LocalLevelFamily E)
    (Pi : AutomorphicRepresentationsGL.Cusp E (Fin (2 * IwahoriModel.Rank.r))) : Set (Fin q → Tr) :=
  {cw | ∀ i, (∃ y, IsParahoricEigenvector (w i) (J (w i)) (ϖ i) (u i) (Pi.loc (w i)) y (cw i).1 (cw i).2.1 (cw i).2.2) ∧
    localFactorComplex (Ideal.absNorm (w i).asIdeal : ℂ) IwahoriModel.Rank.r Eg (cw i).2.1 (cw i).2.2 ≠ 0}
theorem cSet_finite (hDim : ParahoricDimensionStatement.ParahoricDimension) {q M : ℕ} (Eg : ℕ) (w : Fin q → Pl E) (ϖ u : ∀ i, (Fv E (w i))ˣ) (J : AutomorphicCohomology.LocalLevelFamily E)
    (Pi : AutomorphicRepresentationsGL.Cusp E (Fin (2 * IwahoriModel.Rank.r))) (hJ : ∀ i g, g ∈ J (w i) ↔ InParQ (w i) IwahoriModel.Rank.r M (reFin g)) :
    (cSet Eg w ϖ u J Pi).Finite := by
  have hD : ∀ i (n : ℕ) (y : Fin n → (Pi.loc (w i)).Y), (∀ k, ∀ g ∈ J (w i), (Pi.loc (w i)).π g (y k) = y k) →
      LinearIndependent ℂ y → n ≤ (2 * IwahoriModel.Rank.r).factorial := fun i n y hy hl => by
    have := HeckeVariableReindexing.card_le_factorial_of_parahoric_fixed hDim (w i) M _ (two_mul _) (Pi.loc (w i)) (LocalHarmonicAnalysis.locAll.1 E _ Pi (w i)).1.1 n y
      (fun k g hg => hy k g ((hJ i g).2 hg)) hl
    rwa [← two_mul] at this
  exact (Set.Finite.pi fun i => TaylorWilesEigenvalueFiniteness.finite_parahoric_eigenvalues (w i) (J (w i)) (ϖ i) (u i) (Pi.loc (w i)) _ (hD i)).subset
    fun cw h => Set.mem_univ_pi.2 fun i => (h i).1
def Fam {q m : ℕ} (Eg : ℕ) (w : Fin q → Pl E) (ϖ u : ∀ i, (Fv E (w i))ˣ) (J : AutomorphicCohomology.LocalLevelFamily E)
    (Pi : Fin m → AutomorphicRepresentationsGL.Cusp E (Fin (2 * IwahoriModel.Rank.r))) : Type := Σ j : Fin m, ↥(cSet Eg w ϖ u J (Pi j))
theorem fam_finite (hDim : ParahoricDimensionStatement.ParahoricDimension) {q M m : ℕ} (Eg : ℕ) (w : Fin q → Pl E) (ϖ u : ∀ i, (Fv E (w i))ˣ) (J : AutomorphicCohomology.LocalLevelFamily E)
    (Pi : Fin m → AutomorphicRepresentationsGL.Cusp E (Fin (2 * IwahoriModel.Rank.r))) (hJ : ∀ i g, g ∈ J (w i) ↔ InParQ (w i) IwahoriModel.Rank.r M (reFin g)) :
    Finite (Fam Eg w ϖ u J Pi) := by
  haveI : ∀ j, Finite ↥(cSet Eg w ϖ u J (Pi j)) := fun j => (cSet_finite hDim Eg w ϖ u J (Pi j) hJ).to_subtype
  unfold Fam
  infer_instance
theorem eval_toComplex_eq_zero {σ : Type} {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (b : σ → Ol p) (Q : MvPolynomial σ (Ol p))
    (h : MvPolynomial.eval b Q = 0) : MvPolynomial.eval₂ (AutomorphicCohomology.toC ι) (fun x => AutomorphicCohomology.toC ι (b x)) Q = 0 := by
  have := MvPolynomial.eval₂_comp_left (AutomorphicCohomology.toC ι) (RingHom.id _) b Q
  simp only [RingHom.comp_id] at this
  rw [show (fun x => AutomorphicCohomology.toC ι (b x)) = AutomorphicCohomology.toC ι ∘ b from rfl, ← this]
  change AutomorphicCohomology.toC ι (MvPolynomial.eval b Q) = 0
  rw [h, map_zero]
def mkPt {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {q Eg : ℕ} {S : Finset (Pl E)} {w : Fin q → Pl E}
    {φ τ : Fin q → G} (x : GPt p ι E₀ (2 * IwahoriModel.Rank.r) S) (t δ : Fin q → Fin IwahoriModel.Rank.r → Ol p)
    (b2 : Fin q → Fin (IwahoriModel.Rank.r + 1) → Ol p) (hu : ∀ i s, IsUnit (t i s))
    (hs : ∀ i, ShapeAt p (w i) (φ i) (τ i) x.r (t i) (δ i) (b2 i)) :
    TaylorWilesGaloisPoint p ι E₀ (2 * IwahoriModel.Rank.r) q IwahoriModel.Rank.r Eg S w φ τ where
  toGPt := x
  t := fun z => t z.1 z.2
  δ := fun z => δ z.1 z.2
  b2 := fun z => b2 z.1 z.2
  unit := fun z => hu z.1 z.2
  shape := fun i _ _ => hs i
theorem absNorm_two (v : Pl E) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega
theorem conjPlace_mem_iff {S : Finset (Pl E)} (hS : ∀ v ∈ S, cP v ≠ v ∧ cP v ∈ S) (v : Pl E) : cP v ∈ S ↔ v ∈ S :=
  ⟨fun h => by have := (hS _ h).2; rwa [UnitaryLift.conjPlace_conjPlace₆] at this, fun h => (hS v h).2⟩
theorem fix_tw (hIso : IwahoriLiftingStatements.IsotypicVectorsLevelFixed) {q M : ℕ} {S₀ : Finset (Pl E)} {w : Fin q → Pl E} {J : AutomorphicCohomology.LocalLevelFamily E}
    (L : ArithmeticGroupCohomology.Level ℂ (UUa E)) (hK : L.K = unitaryProductLevel₂ J) (hχ : ∀ k : L.K, (∀ u ∈ S₀, unitaryLocalComponent u k.1 = 1) → L.χ k = 1)
    (hcj : ∀ v, cP v ∈ S₀ ↔ v ∈ S₀) (i : Fin q) (hw : w i ∉ S₀) (hc : cP (w i) ≠ w i) (hr : cP (w i) ∉ Set.range w)
    (hJ1 : ∀ g, g ∈ J (w i) ↔ InParQ (w i) IwahoriModel.Rank.r M (reFin g))
    (hJ2 : ∀ v, v ∉ S₀ → v ∉ Set.range w → J v = SymplecticTransfer.IntegralGLSubgroup v (Fin (2 * IwahoriModel.Rank.r)))
    (e : GLv (Fin (2 * IwahoriModel.Rank.r)) (w i) →* UUa E) (he : IsLocalUnitaryEmbedding (w i) e) (σ : Rp (GLv (Fin (2 * IwahoriModel.Rank.r)) (w i)))
    (y : σ.Y) (hy : AutomorphicCohomology.IsoAt L e σ y) : ∀ z ∈ J (w i), σ.π z y = y := by
  have hc0 : cP (w i) ∉ S₀ := fun h => hw ((hcj _).1 h)
  refine hIso E S₀ J L (w i) e σ y hK hχ hw hc0 hc (fun z hz => ?_) he hy
  rw [hJ2 _ hc0 hr]
  apply AutomorphicCohomology.SplitPairComponents.component_conjPlace_mem_integralGL
  rw [he.self]
  exact HeckeVariableReindexing.mem_integralGL_of_reindex_mem (w i) _ (two_mul _) z ((hJ1 z).1 hz).1
theorem scaledVanishingIdeal_le {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {n q E : ℕ}
    {S : Finset (Pl F)} {w : Fin q → Pl F} {φ τ : Fin q → G} {J : Type} (x : J → TaylorWilesGaloisPoint p ι E₀ (2 * n) q n E S w φ τ) :
    scaledVanishingIdeal x ≤ vanishingIdealTaylorWiles x ∧ scaledVanishingIdeal x ≤ Ideal.span {uU p (2 * n) q n E S w} := ⟨Ideal.mul_le_right, Ideal.mul_le_left⟩
theorem eval_mul_uU_eq_zero {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {N q m Eg : ℕ}
    {S : Finset (Pl F)} (w : Fin q → Pl F)
    (hq : ∀ i, AutomorphicCohomology.toC ι ((qu p (w i) : (Ol p)ˣ) : Ol p) = (Ideal.absNorm (w i).asIdeal : ℂ))
    (c : UnitaryTraceFormula.Ix N S ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin m) ⊕ (Fin q × Fin (m + 1)) → ℂ) (R : HeckeRingUnitaryTaylorWiles p N q m S) (i : Fin q)
    (hi : localFactorComplex (Ideal.absNorm (w i).asIdeal : ℂ) m Eg (fun s => c (Sum.inr (Sum.inr (Sum.inl (i, s)))))
      (fun k => c (Sum.inr (Sum.inr (Sum.inr (i, k))))) = 0) :
    MvPolynomial.eval₂ (AutomorphicCohomology.toC ι) c (R * uU p N q m Eg S w) = 0 := by
  rw [MvPolynomial.eval₂_mul, TaylorWilesEigenvalueFiniteness.eval_taylorWiles_heckeVariables ι w c hq]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) hi)
end VanishingIdealInclusion
end WeightedShifting
end
end
section
open scoped NumberField Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace TaylorWilesGaloisPointLift
open LocalHeckePolynomialEval VanishingIdealInclusion
set_option maxHeartbeats 4000000 in
theorem parahoricGaloisLift_of_hypotheses : ParahoricDimensionStatement.ParahoricDimension → ParahoricEigenvectorLocalData → QPt → GenericElementAndOperatorSupport₂ → (∀ [IwahoriModel.Rank], IwahoriLiftingStatements.DecompositionForSubsetOfPlaces) → (∀ [IwahoriModel.Rank], IwahoriLiftingStatements.IsotypicVectorsLevelFixed) →
    (∀ [IwahoriModel.Rank], IwahoriLiftingStatements.SphericalVectorsAtMostLine) → UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms → IntegralDuality.UnitarySPartExists → ∀ [IwahoriModel.Rank], IwahoriModel.VH.LocalUnitaryEmbeddingUnique → AutomorphicCohomology.CommutingOperatorsNilpotent.EigensystemLiftSplitPlaces → ParahoricGaloisLift := by
  intro hDim hLoc hPt hGen hDec hIso hProjectiveLineFourPlaces hGal hPart _ hyp208 hN d
  obtain ⟨N₁, hN1⟩ := hN d
  refine ⟨N₁, ?_⟩
  intro E _ _ p _ S J₀ hcard hIQ hBs
  obtain ⟨bad₁, hb₁⟩ := hN1 E p S J₀ hcard hIQ hBs
  obtain ⟨bad₂, hb₂⟩ := hGen E p S
  refine ⟨bad₁ ∪ bad₂, ?_⟩
  intro ℓ hℓ hbad hspl S₀ J hshp hJ₀ q M Eg w ϖ u Pq φ τ hS hTW hJQ hEg ι E₀ k r₀ w₀ lam X' lam' ρ a hBase hw₀ hfsp hcj
    hlam hrep hop
  subst hS
  have hb1 : ℓ ∉ bad₁ := fun h => hbad (Finset.mem_union_left _ h)
  have hb2 : ℓ ∉ bad₂ := fun h => hbad (Finset.mem_union_right _ h)
  have hgen := hb₂ ℓ hℓ hb2 hspl S₀ q w ϖ u J a hIQ rfl (fun i => (hTW.off i).1) hshp.cj hop
  obtain ⟨hPA, hFr, hFin⟩ := AutomorphicCohomology.MonicAnnihilatingPolynomial.coefficientsContinuousFreeFinite_holds₂ E p S₀ J k r₀ w₀ lam X' lam' ρ hw₀ hfsp hlam hrep
  obtain ⟨I, _, l, L, u', hdec, hl0⟩ :=
    hDec hPart hyp208 E p S₀ (addTaylorWilesPlaces S₀ w) J ι k r₀ w₀ lam X' lam' ρ hshp hw₀ hfsp hcj hlam hrep
  obtain ⟨m, i, Pi, hPi, hmain⟩ := hb₁ ℓ hℓ hb1 hspl S₀ J hshp hJ₀ ι (HeckeRingUnitaryTaylorWiles p (2 * IwahoriModel.Rank.r) q IwahoriModel.Rank.r (addTaylorWilesPlaces S₀ w))
    (ArithmeticGroupCohomology.GeometricSumRing (Ol p) (p ^ k)) a ρ (genericElementTaylorWiles p (addTaylorWilesPlaces S₀ w) q ℓ) I l L u' hgen.1 hgen.2 hPA hFr hFin hdec
  have hcoh : ∀ j, UnitaryTraceFormula.Coh 0 (Pi j) := fun j => by
    have h1 := (hPi j).1
    rwa [hl0 (i j)] at h1
  have hov : UnitaryTraceFormula.ovP E p ⊆ ↑(addTaylorWilesPlaces S₀ w) := fun v hv => hshp.sub (hshp.ov hv)
  choose x hx using fun j => hPt hGal E p ι E₀ (addTaylorWilesPlaces S₀ w) (Pi j) hov (hcoh j) (hPi j).2.2.1
  have hnov : ∀ i', w i' ∉ UnitaryTraceFormula.ovP E p := fun i' h => (hTW.off i').1 (hshp.ov h)
  have hqC : ∀ i', AutomorphicCohomology.toC ι ((qu p (w i') : (Ol p)ˣ) : Ol p) = (Ideal.absNorm (w i').asIdeal : ℂ) := fun i' => by
    rw [ResidueCardCoefficient.val_normUnit_eq_absNorm (w i') (hnov i'), map_natCast]
  have hMpos : ∀ i', 0 < M := fun i' =>
    Nat.pos_of_dvd_of_pos (hTW.auxiliaryLocalDatum₂ i').dvd (by have := absNorm_two (w i'); omega)
  have hNpos : 0 < 2 * IwahoriModel.Rank.r := by have := IwahoriModel.Rank.pos; omega
  haveI := fam_finite hDim Eg w ϖ u J Pi hJQ.1
  choose T D2 B2 hT hD2 hB2 hU2 hSh using fun (σ : Fam Eg w ϖ u J Pi) (i' : Fin q) =>
    hLoc E p ι (Pi σ.1) (x σ.1).r (w i') (Pq i') (φ i') (τ i') M Eg (ϖ i') (u i') (J (w i')) (σ.2.2 i').1.choose
      (σ.2.1 i').1 (σ.2.1 i').2.1 (σ.2.1 i').2.2 hBs.1.1 (hx σ.1).2.1 (hx σ.1).2.2.1 (hx σ.1).2.2.2.1
      (hx σ.1).2.2.2.2.1 (hx σ.1).2.2.2.2.2.1 (hTW.off i').2.1 (hnov i') (hMpos i') (hTW.auxiliaryLocalDatum₂ i') (hTW.gal i').1
      (hTW.gal i').2.1 (hTW.gal i').2.2.1 (hTW.gal i').2.2.2.1 (hTW.gal i').2.2.2.2 (hJQ.1 i') (by omega)
      (σ.2.2 i').1.choose_spec (σ.2.2 i').2
  let pt : Fam Eg w ϖ u J Pi → TaylorWilesGaloisPoint p ι E₀ (2 * IwahoriModel.Rank.r) q IwahoriModel.Rank.r Eg (addTaylorWilesPlaces S₀ w) w φ τ :=
    fun σ => mkPt (x σ.1) (T σ) (D2 σ) (B2 σ) (hT σ) (hSh σ)
  let eq := Finite.equivFin (Fam Eg w ϖ u J Pi)
  refine ⟨Nat.card (Fam Eg w ϖ u J Pi), fun n => pt (eq.symm n), fun n => (hx _).2.2.2.2.2.2, ?_⟩
  refine TorsionColonIdealSaturation.mul_smul_mem_torsion_of_mem_pow (genericElementTaylorWiles p (addTaylorWilesPlaces S₀ w) q ℓ) (scaledVanishingIdeal fun n => pt (eq.symm n)) _ ?_
  intro Q hQ Y
  rw [← aeval_rename_taylorWilesPlaceVariables (addTaylorWilesPlaces S₀ w) q Q, ← sum_taylorWilesPlaceDimensionBound (addTaylorWilesPlaces S₀ w) q]
  refine hmain (SplitPlacesOff₂ (addTaylorWilesPlaces S₀ w) ⊕ Fin q) (TaylorWilesPlaceVariables (addTaylorWilesPlaces S₀ w) q) (placeOfSplitOrTaylorWiles w) (fun σ => X (eW σ)) (zW p w ϖ u J) TaylorWilesPlaceDimensionBound
    (TaylorWilesPlaceIndices (addTaylorWilesPlaces S₀ w) q) (rename fW Q) ?_ ?_ ?_ ?_ ?_ Y
  · intro b y
    rcases b with v | i'
    · exact ⟨fun h => v.2.1 (by unfold addTaylorWilesPlaces; exact Finset.mem_union_left _ (Finset.mem_union_left _ h)), hop.1 (v, y)⟩
    · rcases y with s | s | s
      · exact ⟨(hTW.off i').1, hop.2.1 (i', s)⟩
      · exact ⟨(hTW.off i').1, hop.2.2.1 (i', s)⟩
      · exact ⟨(hTW.off i').1, hop.2.2.2 (i', s)⟩
  · intro b hb
    rcases b with v | i'
    · exact le_rfl
    · exact absurd (Finset.mem_map_of_mem _ (Finset.mem_univ i')) hb
  · intro b
    rcases b with v | i'
    · exact v.2.2
    · exact (hTW.off i').2.1
  · intro j b e n y he hiso hli
    rcases b with v | i'
    · have hf : ∀ k', ∀ z ∈ SymplecticTransfer.IntegralGLSubgroup v.1 (Fin (2 * IwahoriModel.Rank.r)), ((Pi j).loc v.1).π z (y k') = y k' := fun k' =>
        AutomorphicCohomology.TypeVectorSphericalPoint.ldIso_holds E (addTaylorWilesPlaces S₀ w) J (L (i j)) v.1 e _ (y k') (hdec.lev (i j)).1 (hdec.K (i j)) hshp.off
          (conjPlace_mem_iff hshp.split) v.2.1 v.2.2 he (hiso k')
      exact hProjectiveLineFourPlaces E v.1 (2 * IwahoriModel.Rank.r) _ hNpos (LocalHarmonicAnalysis.locAll.1 E _ (Pi j) v.1).1.1 n y hf hli
    · have hf := fun k' => fix_tw hIso (L (i j)) (hdec.K (i j)) (hdec.off (i j)) hshp.cj i' (hTW.off i').1
        (hTW.off i').2.1 (hTW.off i').2.2 (hJQ.1 i') hJQ.2 e he _ (y k') (hiso k')
      have := HeckeVariableReindexing.card_le_factorial_of_parahoric_fixed hDim (w i') M _ (two_mul _) ((Pi j).loc (w i')) (LocalHarmonicAnalysis.locAll.1 E _ (Pi j) (w i')).1.1 n y
        (fun k' g hg => hf k' g ((hJQ.1 i' g).2 hg)) hli
      rwa [← two_mul] at this
  · intro j c hc
    rw [MvPolynomial.eval₂_rename]
    have hQI : Q ∈ vanishingIdealTaylorWiles (fun n => pt (eq.symm n)) := (scaledVanishingIdeal_le _).1 hQ
    have hQU := (scaledVanishingIdeal_le (fun n => pt (eq.symm n))).2 hQ
    by_cases htr : ∀ i', localFactorComplex (Ideal.absNorm (w i').asIdeal : ℂ) IwahoriModel.Rank.r Eg
        (fun s => (c ∘ fW) (Sum.inr (Sum.inr (Sum.inl (i', s))))) (fun k' => (c ∘ fW) (Sum.inr (Sum.inr (Sum.inr (i', k'))))) ≠ 0
    · let cw : Fin q → Tr := fun i' => (fun s => (c ∘ fW) (Sum.inr (Sum.inl (i', s))),
        fun s => (c ∘ fW) (Sum.inr (Sum.inr (Sum.inl (i', s)))), fun k' => (c ∘ fW) (Sum.inr (Sum.inr (Sum.inr (i', k')))))
      have hcw : cw ∈ cSet Eg w ϖ u J (Pi j) := fun i' => by
        obtain ⟨e, y, he, hy0, hiso, hev⟩ := hc (Sum.inr i')
        refine ⟨⟨y, ⟨hy0, fix_tw hIso (L (i j)) (hdec.K (i j)) (hdec.off (i j)) hshp.cj i' (hTW.off i').1
          (hTW.off i').2.1 (hTW.off i').2.2 (hJQ.1 i') hJQ.2 e he _ y hiso, fun s => ?_, fun s => ?_, fun k' => ?_⟩⟩, htr i'⟩
        · have h1 := hev (Sum.inl s)
          simp only [zW, HeckeVariableReindexing.zC_single_one] at h1
          rw [Representation.asAlgebraHom_single, one_smul] at h1
          exact h1
        · have h1 := hev (Sum.inr (Sum.inl s))
          simp only [zW, placeOfSplitOrTaylorWiles] at h1
          exact (congrArg (fun z => ((Pi j).loc (w i')).π.asAlgebraHom z y) (HeckeVariableReindexing.zC_doubleCoset ι _ _)).symm.trans h1
        · have h1 := hev (Sum.inr (Sum.inr k'))
          simp only [zW, placeOfSplitOrTaylorWiles] at h1
          exact (congrArg (fun z => ((Pi j).loc (w i')).π.asAlgebraHom z y) (HeckeVariableReindexing.zC_doubleCoset ι _ _)).symm.trans h1
      let σ : Fam Eg w ϖ u J Pi := ⟨j, cw, hcw⟩
      have hev0 := (Ideal.mem_iInf.1 hQI) (eq σ)
      simp only [RingHom.mem_ker, Equiv.symm_apply_apply] at hev0
      have hcc : (c ∘ fW) = fun v => AutomorphicCohomology.toC ι ((pt σ).evQ v) := by
        funext v
        rcases v with v | z | z | z
        · obtain ⟨e, y, he, hy0, hiso, hev⟩ := hc (Sum.inl v.1)
          have hfix : ∀ z ∈ SymplecticTransfer.IntegralGLSubgroup v.1.1 (Fin (2 * IwahoriModel.Rank.r)), ((Pi j).loc v.1.1).π z y = y :=
            AutomorphicCohomology.TypeVectorSphericalPoint.ldIso_holds E (addTaylorWilesPlaces S₀ w) J (L (i j)) v.1.1 e _ y (hdec.lev (i j)).1 (hdec.K (i j)) hshp.off
              (conjPlace_mem_iff hshp.split) v.1.2.1 v.1.2.2 he hiso
          have h1 := hev v.2
          have h2 := (hx j).1 v y hfix
          exact smul_left_injective ℂ hy0 (h1.symm.trans h2)
        · exact (hD2 σ z.1 z.2).symm
        · exact (hU2 σ z.1 z.2).symm
        · exact (hB2 σ z.1 z.2).symm
      rw [hcc]
      exact eval_toComplex_eq_zero ι _ Q hev0
    · push_neg at htr
      obtain ⟨i', hi'⟩ := htr
      obtain ⟨R, hR⟩ := Ideal.mem_span_singleton'.1 hQU
      rw [← hR]
      exact eval_mul_uU_eq_zero ι w hqC _ R i' hi'
end TaylorWilesGaloisPointLift
end WeightedShifting
end
end
section
noncomputable section
namespace WeightedShifting
theorem parahoricGaloisLift_implication_holds : ParahoricDimensionStatement.ParahoricDimension → ParahoricEigenvectorLocalData → QPt → GenericElementAndOperatorSupport₂ → (∀ [IwahoriModel.Rank], IwahoriLiftingStatements.DecompositionForSubsetOfPlaces) → (∀ [IwahoriModel.Rank], IwahoriLiftingStatements.IsotypicVectorsLevelFixed) →
    (∀ [IwahoriModel.Rank], IwahoriLiftingStatements.SphericalVectorsAtMostLine) → UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms → IntegralDuality.UnitarySPartExists → ∀ [IwahoriModel.Rank], IwahoriModel.VH.LocalUnitaryEmbeddingUnique → AutomorphicCohomology.CommutingOperatorsNilpotent.EigensystemLiftSplitPlaces → ParahoricGaloisLift := TaylorWilesGaloisPointLift.parahoricGaloisLift_of_hypotheses
theorem parahoricLiftOfInputs_holds : ParahoricLiftOfInputs := fun hD => parahoricGaloisLift_implication_holds (fun E _ => hD E)
end WeightedShifting
end
end
