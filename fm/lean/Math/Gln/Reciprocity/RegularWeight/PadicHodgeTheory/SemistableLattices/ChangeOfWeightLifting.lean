import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.TensorWithLattice
import Gln.Reciprocity.RegularWeight.Families.Monodromy.WeightsAndCMType
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.LatticeDatum
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.BlockCurves
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.BlockCombinatorics
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace SemistableCompatibility
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity
variable {p : ℕ} [Fact p.Prime]
def TwoCl {n₀ : ℕ} (m G : ℕ) (a : PadicHodge.Γ p → Fin n₀ → ℤ) : Prop := ∀ γ, ∃ S : Finset (Fin n₀), 2 * S.card = n₀ ∧
  (∀ x y, (x ∈ S ↔ y ∈ S) → |a γ x - a γ y| + 4 * n₀ * m < G) ∧ ∀ x ∈ S, ∀ y ∉ S, a γ x + m * G < a γ y
def IsClusteredCrystallineTuple {n₀ : ℕ} (H : Subgroup (PadicHodge.Γ p)) (m G : ℕ) (χ : Fin n₀ → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ) : Prop :=
  ∃ a : PadicHodge.Γ p → Fin n₀ → ℤ, PhiModuleTheory.P.Chr H χ a ∧ PadicHodge.IsIntegralRepOn H (PadicHodge.dgL χ) ∧ (∀ γ, Function.Injective (a γ)) ∧
    (∀ k, 0 < k → k < n₀ → ¬ PhiModuleTheory.P.Brk a k) ∧ TwoCl m G a
def StBase {n₀ m : ℕ} (R' R : Rep (n₀ * m) (Ol p)) : Prop := ∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal →
  (p : Zb) ∈ P → PadicHodge.Ind j P → ∃ (H : Subgroup (PadicHodge.Γ p)) (C : PadicHodge.LRep p m) (J : Matrix (Fin m) (Fin m) ℤ) (G : ℕ)
    (χ χ' : Fin n₀ → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ), IsRealisedByMonodromyDatum H C J G ∧ IsClusteredCrystallineTuple H m G χ ∧ IsClusteredCrystallineTuple H m G χ' ∧
    ∀ τ τ', IsTensorOn Set.univ (PadicHodge.dgL χ) C τ → IsTensorOn Set.univ (PadicHodge.dgL χ') C τ' →
      OrbitConnected (reindexedKronecker₂ 1 J) (PadicHodge.localPullbackRep j R) τ ∧ OrbitConnected (reindexedKronecker₂ 1 J) (PadicHodge.localPullbackRep j R') τ'
namespace T
def LiftingWithMonodromyAtP : Prop := ∀ (p n₀ m : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K] (μ μ' : HodgeTateWeightFamily p)
  (R R' : Rep (n₀ * m) (Ol p)) (π' : Cusp K (Fin (n₀ * m))), 1 < n₀ * m → Fd K → ContainsTwoPRootsOfUnity p K → IsAvoidField K Y → IsRep (Gal K) R →
  AutomorphyLifting.UnrAe K R → IsAttachedToUnitaryCuspForm False K ι (AutomorphyLifting.E.hf (n₀ * m)) μ' R' π' → (∀ g ∈ Gal K, red R g = red R' g) → RegularElementsSpan₂ K R R' →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → MonEq K P R R' ∧ IsPotentiallyGenericAt K P R') →
  DrW K μ R → DworkFamily.IsRegularHodgeTate (n₀ * m) μ → DrW K μ' R' →
  (∀ (P : Ideal Zb) (j : Qb →+* Ql p), P.IsMaximal → (p : Zb) ∈ P → PadicHodge.Ind j P →
    ∃ H w, IsWeilDelignePure ι w H (PadicHodge.localPullbackRep j R')) → StBase R' R →
  ∃ (L : Fld) (_ : NumberField L) (e : ℤ) (π : Cusp L (Fin (n₀ * m))), Ext K L Y ∧ IsAttachedToUnitaryCuspForm False L ι e μ R π
end T
end SemistableCompatibility
end
end
section

open scoped TensorProduct Matrix Classical
open PadicHodge Polynomial

namespace SemistableCompatibility.T
variable (p : ℕ) [Fact p.Prime]
def HodgeCocharacterZariskiStable : Prop := ∀ (n : ℕ) (H U V : Subgroup (Γ p)) (ρ : LRep p n) (δ : Γ p) (a : Fin n → ℤ) (A : GL (Fin n) ℂ_[p])
  (f : MvPolynomial (Option (Fin n × Fin n)) ℂ_[p]), IsRepL H ρ → U ≤ H → IsOpen (U : Set (Γ p)) →
  IsOpen (V : Set (Γ p)) →
  (∀ g ∈ V, (ρ g).val.map (W.cI δ) * A.val.map (σC g) * Matrix.diagonal (fun l => G.eC g ^ a l) = A.val) →
  (∀ m, ∃ x : Qp p, f.coeff m = W.cI δ x) →
  (∀ g ∈ U, MvPolynomial.eval (fun o => o.elim (G.eC g : ℂ_[p]) fun q => W.cI δ ((ρ g).val q.1 q.2)) f = 0) →
  ∀ z : ℂ_[p]ˣ, MvPolynomial.eval (fun o => o.elim (z : ℂ_[p])
    fun q => (A.val * Matrix.diagonal (fun l => ((z ^ (-a l) : ℂ_[p]ˣ) : ℂ_[p])) * A⁻¹.val) q.1 q.2) f = 0
def GenericEigenvalueElement : Prop := ∀ (S : Type) [Fintype S] (I : S → Type) [∀ s, Fintype (I s)] (m : S → ℕ) (H U : Subgroup (Γ p))
  (χ : ∀ s, I s → Γ p → (Qp p)ˣ) (C : ∀ s, LRep p (m s)) (δ : S → Γ p) (a : ∀ s, I s → ℤ) (w : ∀ s, Fin (m s) → ℤ)
  (E₀ : ℕ), U ≤ H → IsOpen (U : Set (Γ p)) →
  (∀ s, IsRepL H (C s) ∧ W.HasWeightEigenbasis₂ (C s) (δ s) (w s) ∧ ∀ i, IsRepL H (dgL fun _ : Fin 1 => χ s i) ∧
    W.HasWeightEigenbasis₂ (dgL fun _ : Fin 1 => χ s i) (δ s) fun _ => a s i) →
  (∀ s i j (e : ℤ), |e| ≤ E₀ → (i ≠ j ∨ e ≠ 0) → ∀ U' : Subgroup (Γ p), IsOpen (U' : Set (Γ p)) →
    ∃ g ∈ U', g ∈ H ∧ χ s i g ≠ epsL g ^ e * χ s j g) →
  (∀ s i j (e : ℤ) l l', |e| ≤ E₀ → l ≠ l' → a s i + w s l ≠ a s j + w s l' - e) →
  ∃ g ∈ U, ∀ s, ∃ γ : Fin (m s) → Qp p, (C s g).val.charpoly = ∏ l, (X - Polynomial.C (γ l)) ∧
    ∀ i j l l' (e : ℤ), |e| ≤ E₀ → (i ≠ j ∨ l ≠ l' ∨ e ≠ 0) →
      (χ s i g : Qp p) * γ l ≠ ((epsL g ^ e * χ s j g : (Qp p)ˣ) : Qp p) * γ l'
def PureTensorProduct : Prop := ∀ ι w w' n n' (H : Subgroup (Γ p)) (ρ : LRep p n) (ρ' : LRep p n') τ, IsTensorOn H ρ ρ' τ →
  IsWeilDelignePure ι w H ρ → IsWeilDelignePure ι w' H ρ' → IsWeilDelignePure ι (w + w') H τ
end SemistableCompatibility.T
end
section

namespace SemistableCompatibility.D
variable (p : ℕ) [Fact p.Prime]
theorem triangularCurve_holds : T.ExistsCurvesFromDiagonalDatum p := _root_.SemistableCompatibility.triCur _root_.SemistableCompatibility.smoothElementsInWittProduct_holds
theorem triangularCommonPoint_holds : T.ExistsCommonModuleCurves p := _root_.SemistableCompatibility.triHub (triangularCurve_holds p) (galT p) (A.exponentialLaws_holds p) (A.logCocycleLaws_holds p)
theorem exists_crystalline_tensor_link : T.BaseL3 p := baseL3_of_existsCommonModuleCurves p (triangularCommonPoint_holds p)
end SemistableCompatibility.D

end
