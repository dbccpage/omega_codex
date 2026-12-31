import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Transfer.SymmetricPowerStatements
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.CompatibilityFromGenericity
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.ParahoricGenericity
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.GenericityAwayFromP
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

def GenericForClass (k : RegularReciprocity.St.Kind) (𝒞 : RegularReciprocity.Cls) : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (F : Fld) (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p)
  (ρ : DworkFamily.St.Rep p n) (x : WeilDeligneTheory.Pt), RegularReciprocity.IsCMNumberField₂ F → (∀ z : Qb, z ^ (2 * p) = 1 → z ∈ F) → 2 ≤ n → RegularReciprocity.St.RegGeom k F μ ρ →
  RegularReciprocity.St.IrrInf F ρ → 𝒞 p n ι μ F ρ → x.k = F → (p : Zb) ∉ x.P → PhiModuleTheory.N.HasNoCyclotomicTwistIntertwiner x fun g => (ρ g).val
def GenericSymmetricClass : Prop := GenericForClass .pcr RegularReciprocity.clsSym
def GenericForLattices (k : RegularReciprocity.St.Kind) (𝒞 : RegularReciprocity.Cls) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p) (K : Fld)
  (ρ : DworkFamily.St.Rep p n) (r : Rep n (Ol p)) (P : Ideal Zb), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → RegularReciprocity.St.RegGeom k K μ ρ → RegularReciprocity.St.IrrInf K ρ →
  𝒞 p n ι μ K ρ → IsRep (Gal K) r → RegularReciprocity.St.Iso K ρ (gen r) → P.IsMaximal → (p : Zb) ∉ P → NormFunctor.IsGenericAt K P r
def LiftGeneric : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (μ μ' : HodgeTateWeightFamily p)
  (R R' : Rep n (Ol p)) (π' : Cusp K (Fin n)) (P₀ : Ideal Zb), 1 < n → Fd K → ContainsTwoPRootsOfUnity p K → IsRep (Gal K) R → AutomorphyLifting.UnrAe K R →
  IsAttachedToUnitaryCuspForm False K ι (AutomorphyLifting.E.hf n) μ' R' π' → IsSphericalOverP p π' → (∀ g ∈ Gal K, red R g = red R' g) → RegularElementsSpan₂ K R R' →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq K P R R' ∧ IsPotentiallyGenericAt K P R') →
  IsPotCrystallineWithWeights K μ R → DworkFamily.IsRegularHodgeTate n μ → IsPotCrystallineWithWeights K μ' R' → IsBreakFreeDiagonalisable R → IsBreakFreeDiagonalisable R' → P₀.IsMaximal → (p : Zb) ∉ P₀ → NormFunctor.IsGenericAt K P₀ R

end DeRhamReciprocity.GenericityAwayFromP
end
end
section

open scoped Matrix Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField

noncomputable section
namespace DeRhamReciprocity.GenericityAwayFromP.GenericityDescent
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
variable {p n m : ℕ} [Fact p.Prime]

theorem gal_anti {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := fun _ hg =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (h hx)

theorem isGenericAt_of_le {K L : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} (le : K ≤ L) (h : NormFunctor.IsGenericAt L P r) : NormFunctor.IsGenericAt K P r :=
  fun T hT => h T fun g hg => hT g ⟨hg.1, gal_anti le hg.2⟩

theorem generic_tensor_eq_reindex_kronecker (r : Rep n (Ol p)) (w : Rep m (Ol p)) (g : G) : (gen (tn r w) g).val =
    Matrix.reindex finProdFinEquiv finProdFinEquiv ((gen r g).val ⊗ₖ (gen w g).val) := by
  ext i j
  simp [gen, tn, Matrix.kroneckerMap_apply]
  rfl

theorem isGenericAt_left_of_tensor {K : Fld} {P : Ideal Zb} {r : Rep n (Ol p)} {w : Rep m (Ol p)} (hm : 0 < m)
    (h : NormFunctor.IsGenericAt K P (tn r w)) : NormFunctor.IsGenericAt K P r := by
  intro T hT
  have key := h (Matrix.reindex finProdFinEquiv finProdFinEquiv (T ⊗ₖ (1 : Matrix (Fin m) (Fin m) (Ql p)))) fun g hg => by
    rw [generic_tensor_eq_reindex_kronecker]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hT g hg, one_mul, mul_one, Matrix.smul_kronecker]
    rfl
  ext i j
  have := congrFun (congrFun key (finProdFinEquiv (i, ⟨0, hm⟩))) (finProdFinEquiv (j, ⟨0, hm⟩))
  simpa [Matrix.kroneckerMap_apply] using this

theorem local_generic_of_isGenericAt {K : Fld} {ρ : DworkFamily.St.Rep p n} {r : Rep n (Ol p)} (x : WeilDeligneTheory.Pt) (le : x.k ≤ K)
    (iso : RegularReciprocity.St.Iso K ρ (gen r)) (h : NormFunctor.IsGenericAt K x.P r) : PhiModuleTheory.N.HasNoCyclotomicTwistIntertwiner x fun g => (ρ g).val := by
  obtain ⟨X, hX⟩ := iso
  intro T hT
  have key := h (X.val * T * X⁻¹.val) fun g hg => by
    have e := hT g ⟨hg.1, gal_anti le hg.2⟩
    rw [hX g hg.2]
    simp only [Units.val_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]
    rw [← Matrix.mul_assoc T, e]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have : T = X⁻¹.val * (X.val * T * X⁻¹.val) * X.val := by
    simp only [Matrix.mul_assoc, Units.inv_mul, Units.inv_mul_cancel_left, Matrix.mul_one]
  rw [this, key, Matrix.mul_zero, Matrix.zero_mul]

theorem isGenericAt_of_iso {K : Fld} {P : Ideal Zb} {r s : Rep n (Ol p)} (iso : Iso (Gal K) (gen r) (gen s)) (h : NormFunctor.IsGenericAt K P s) :
    NormFunctor.IsGenericAt K P r := by
  obtain ⟨X, hX⟩ := iso
  intro T hT
  have key := h (X.val * T * X⁻¹.val) fun g hg => by
    have e := hT g hg
    rw [hX g hg.2]
    simp only [Units.val_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]
    rw [← Matrix.mul_assoc T, e]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have : T = X⁻¹.val * (X.val * T * X⁻¹.val) * X.val := by
    simp only [Matrix.mul_assoc, Units.inv_mul, Units.inv_mul_cancel_left, Matrix.mul_one]
  rw [this, key, Matrix.mul_zero, Matrix.zero_mul]

end DeRhamReciprocity.GenericityAwayFromP.GenericityDescent
end
end
