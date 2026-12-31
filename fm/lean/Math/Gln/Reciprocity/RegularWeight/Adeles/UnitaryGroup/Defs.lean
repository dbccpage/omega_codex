import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.StarRingDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Reciprocity.RegularWeight.Adeles.UnitaryGroup.Rank
set_option linter.unusedSectionVars false
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace IwahoriModel.VH
variable [Rank]
open _root_.ArithmeticGroupCohomology (GLa GLq IsLev Level PGa PGq alg_star localComponentGL cochains coh localToAdelicGL localToAdelicPGL prodGL prodSubgroupPGL rationalToAdelicGL₅ rationalToAdelicPGL)
variable (E : Type) [Field E] [NumberField E]
variable [IsCMField E]
abbrev UUq : Type := UnitaryLift.EvenUnitaryGroup Rank.r E
abbrev UUa : Type := UnitaryLift.EvenUnitaryGroup Rank.r (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
def rationalToAdelicUnitary₂ : UUq E →* UUa E := UnitaryLift.mapH (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (alg_star E)
variable {E}
def ix4 : UnitaryLift.EvenUnitaryIndex Rank.r ≃ Fin (2 * Rank.r) :=
  ((Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv).trans (finCongr (two_mul _).symm)
def reindexGL₃ {A : Type} [CommRing A] : GL (UnitaryLift.EvenUnitaryIndex Rank.r) A ≃* GL (Fin (2 * Rank.r)) A :=
  Units.mapEquiv (reindexAlgEquiv ℤ A ix4).toMulEquiv
def unitaryLocalComponent (w : Pl E) : UUa E →* GL (Fin (2 * Rank.r)) (Fv E w) :=
  reindexGL₃.toMonoidHom.comp ((localComponentGL w).comp (Subgroup.subtype _))
structure IsLocalUnitaryEmbedding (w : Pl E) (j : GL (Fin (2 * Rank.r)) (Fv E w) →* UUa E) : Prop where
  self : ∀ g, unitaryLocalComponent w (j g) = g
  other : ∀ g u, u ≠ w → u ≠ UnitaryLift.cP w → unitaryLocalComponent u (j g) = 1
def LocalUnitaryEmbeddingUnique : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E), UnitaryLift.cP w ≠ w →
  ∃! j, IsLocalUnitaryEmbedding w j
def unitaryProductLevel₂ (J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))) : Subgroup (UUa E) := ⨅ w, (J w).comap (unitaryLocalComponent w)
def siegel (A : Type) [CommRing A] [StarRing A] : Subgroup (UnitaryLift.EvenUnitaryGroup Rank.r A) where
  carrier := {g | (UnitaryLift.mat g).toBlocks₂₁ = 0}
  one_mem' := by ext i j; simp [UnitaryLift.mat, toBlocks₂₁]
  mul_mem' {a b} ha hb := by
    ext i j
    have ha' : ∀ k, UnitaryLift.mat a (.inr i) (.inl k) = 0 := fun k => congrFun (congrFun ha i) k
    have hb' : ∀ k, UnitaryLift.mat b (.inr k) (.inl j) = 0 := fun k => congrFun (congrFun hb k) j
    show (UnitaryLift.mat a * UnitaryLift.mat b) (.inr i) (.inl j) = 0
    simp [mul_apply, Fintype.sum_sum_type, ha', hb']
  inv_mem' {a} ha := by
    have h : UnitaryLift.mat a * UnitaryLift.EvenFormMatrix Rank.r A * (UnitaryLift.mat a)ᴴ = UnitaryLift.EvenFormMatrix Rank.r A := a.2
    have e : UnitaryLift.mat a⁻¹ = UnitaryLift.EvenFormMatrix Rank.r A * (UnitaryLift.mat a)ᴴ * UnitaryLift.EvenFormMatrix Rank.r A := by
      refine (Units.inv_eq_of_mul_eq_one_right ?_)
      show UnitaryLift.mat a * _ = 1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.evenFormMatrix_mul_self]
    ext i j
    have ha' : UnitaryLift.mat a (.inr j) (.inl i) = 0 := congrFun (congrFun ha j) i
    show UnitaryLift.mat a⁻¹ (.inr i) (.inl j) = 0
    rw [e]
    simp [UnitaryLift.EvenFormMatrix, mul_apply, Fintype.sum_sum_type, one_apply, ha']
abbrev resSiegel {S T : Type} [CommRing S] [CommRing T] [Algebra S T] {L : Level S (UUa E)} (a : L.Act T)
    (N : Type) [AddCommGroup N] [Module S N] (n : ℕ) :
    coh a N (rationalToAdelicUnitary₂ E) n ⟶ coh a N ((rationalToAdelicUnitary₂ E).comp (siegel E).subtype) n :=
  groupCohomology.map (siegel E).subtype (CategoryTheory.CategoryStruct.id _) n
end IwahoriModel.VH
