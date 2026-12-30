import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.ChangeOfWeight
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.ComparisonLemmas
section

open NormFunctor (ratioNormIdeal diamondEliminationIdeal)
open Classicality NormFunctor.NormSubfunctorInclusion CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open scoped Classical

noncomputable section
namespace NormFunctor.NormFunctorExactStatement

def DExAll : Prop := ∀ (l : ℕ) [Fact l.Prime] (h : ℕ), ∃ n₀ : ℕ → ℕ, ∀ (E : Cf l), FiniteDimensional ℚ_[l] E →
  ∀ (A : Type) [CommRing A] [Algebra (OE E) A] (J : Ideal A) (η : Fin h → A) (F : Type) [Field F] [NumberField F]
    (q m : ℕ) (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData F l q U) (ℋ Γ Z : Type) [Group ℋ] [Group Γ] [MulAction ℋ Z] [MulAction Γ Z]
    [SMulCommClass Γ ℋ Z] (𝒬 : GlobalLevelData Λ m ℋ) (𝒞 : PrimeToPFunctor A Γ U (𝒬.R J))
    (e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)) (hC : IsC 𝒬 J Γ Z 𝒞 e)
    (c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ (OE E) q m) (hg : HeckeValueSums.Good 𝒬 J)
    (hN : ∀ n, ratioNormIdeal (l ^ n) (𝒬.δ J n) ≤ diamondEliminationIdeal (𝒬.δ J n) (𝒬.P J η c n)),
    (∀ a, η a ∈ J) → (∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ A o ∈ J) → Eqv c → 𝒬.Tame Z →
    ∀ n, Λ.κ n ≠ 0 → n₀ (Λ.κ n) ≤ n → NormEx hC hg hN n

end NormFunctor.NormFunctorExactStatement

end
end
section

open NormFunctor (GQ MaximalCompactAtQ IwahoriPowerSubgroupPi fixedVectors₂ diamondElementPi piQ permElementPi HyperspecialFactorData WQ ratioNormIdeal diamondEliminationIdeal)
open Classicality CategoryTheory
open scoped Classical

noncomputable section
namespace NormFunctor.FiniteQuotientModuleComparison
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ}
  {ℋ : Type} [Group ℋ] {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {Γ Z : Type} [Group Γ] [MulAction ℋ Z]
  [MulAction Γ Z] {𝒞 : PrimeToPFunctor A Γ U (𝒬.R J)} {e : ∀ n (X : ModuleCat.{0} A), ((𝒞.F n).obj X).V →+ (Z → CoefficientReduction Λ J n X)}
  {n : ℕ} {A0 : Type} [CommRing A0] (θ : A0 →+* A ⧸ J ^ Λ.κ n)

def quotientFiniteModule (X : ModuleCat.{0} A) [Finite X] : ChangeOfWeight.FiniteCoefficientModule A0 Unit where
  X := CoefficientReduction Λ J n X
  md := Module.compHom (CoefficientReduction Λ J n X) θ
  fin := Finite.of_surjective _ (Submodule.mkQ_surjective (J ^ Λ.κ n • ⊤ : Submodule A X))
  act := 1

theorem smul_def (X : ModuleCat.{0} A) [Finite X] (c : A0) (v : (quotientFiniteModule θ X).X) :
    (show CoefficientReduction Λ J n X from c • v) = θ c • (show CoefficientReduction Λ J n X from v) := rfl

def quoEq (X : ModuleCat.{0} A) [Finite X] :
    ((quotientFiniteModule θ X).X ⧸ ((⊥ : Ideal A0) • ⊤ : Submodule A0 (quotientFiniteModule θ X).X)) ≃+ CoefficientReduction Λ J n X :=
  (Submodule.quotEquivOfEqBot _ (Submodule.bot_smul _)).toAddEquiv

theorem quoEq_symm (X : ModuleCat.{0} A) [Finite X] (v : CoefficientReduction Λ J n X) :
    (quoEq θ X).symm v = Submodule.Quotient.mk (show (quotientFiniteModule θ X).X from v) := rfl

variable (hC : IsC 𝒬 J Γ Z 𝒞 e)

def iwahoriPowerLevelFunction (X : ModuleCat.{0} A) [Finite X] (x : ((𝒞.F n).obj X).V) : NormFunctor.HSetFunctionStatements.fnLev (𝒬.D n) Z (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n))
    ((quotientFiniteModule θ X).X ⧸ ((⊥ : Ideal A0) • ⊤ : Submodule A0 (quotientFiniteModule θ X).X)) :=
  ⟨fun z => (quoEq θ X).symm (e n X x z), fun k hk z => by
    show (quoEq θ X).symm (e n X x (k • z)) = (quoEq θ X).symm (e n X x z)
    rw [(hC.rng n X _).1 ⟨x, rfl⟩ k hk z]⟩

variable (L₀ : ChangeOfWeight.FunctorialTaylorWilesLevel A0 (LevelLaurentRing (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n)) (A0 ⧸ (⊥ : Ideal A0)) (PlaceRankIndex q m) (NormFunctor.WQ q m) Unit Unit Unit
    Unit 1 (Ideal.Quotient.mk ⊥) (algebraMap _ _) (l ^ n) (laurentDeltaUnit (A0 ⧸ (⊥ : Ideal A0)) q m (l ^ n)))
  (e₀ : ∀ X : ChangeOfWeight.FiniteCoefficientModule A0 Unit, (L₀.C₁ X).X 0 ≃+ NormFunctor.HSetFunctionStatements.fnLev (𝒬.D n) Z (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n))
    (X.X ⧸ ((⊥ : Ideal A0) • ⊤ : Submodule A0 X.X)))

def degreeZeroComparison (X : ModuleCat.{0} A) [Finite X] : ((𝒞.F n).obj X).V →+ (L₀.C₁ (quotientFiniteModule θ X)).X 0 :=
  AddMonoidHom.mk' (fun x => (e₀ (quotientFiniteModule θ X)).symm (iwahoriPowerLevelFunction θ hC X x)) fun x y => by
    rw [← map_add]; congr 1; apply Subtype.ext; funext z
    show (quoEq θ X).symm (e n X (x + y) z) = (quoEq θ X).symm (e n X x z) + (quoEq θ X).symm (e n X y z)
    rw [map_add, Pi.add_apply, map_add]

theorem degreeZeroComparison_val (X : ModuleCat.{0} A) [Finite X] (x : ((𝒞.F n).obj X).V) (z : Z) :
    ((e₀ (quotientFiniteModule θ X)) (degreeZeroComparison θ hC L₀ e₀ X x)).1 z = (quoEq θ X).symm (e n X x z) := by
  simp only [degreeZeroComparison, AddMonoidHom.mk'_apply, AddEquiv.apply_symm_apply]; rfl

theorem degreeZeroComparison_injective (X : ModuleCat.{0} A) [Finite X] : Function.Injective (degreeZeroComparison θ hC L₀ e₀ X) := fun x y h =>
  hC.inj n X (funext fun z => (quoEq θ X).symm.injective (by rw [← degreeZeroComparison_val θ hC L₀ e₀, ← degreeZeroComparison_val θ hC L₀ e₀, h]))

theorem psiX_surjective (X : ModuleCat.{0} A) [Finite X] : Function.Surjective (degreeZeroComparison θ hC L₀ e₀ X) := fun v => by
  set g := e₀ (quotientFiniteModule θ X) v
  obtain ⟨x, hx⟩ := (hC.rng n X fun z => quoEq θ X (g.1 z)).2 fun k hk z => by
    show quoEq θ X (g.1 (k • z)) = quoEq θ X (g.1 z)
    rw [g.2 k hk z]
  refine ⟨x, (e₀ (quotientFiniteModule θ X)).injective (Subtype.ext (funext fun z => ?_))⟩
  rw [degreeZeroComparison_val, hx]
  exact (quoEq θ X).symm_apply_apply _

def degreeZeroComparisonEquiv (X : ModuleCat.{0} A) [Finite X] : ((𝒞.F n).obj X).V ≃+ (L₀.C₁ (quotientFiniteModule θ X)).X 0 :=
  AddEquiv.ofBijective (degreeZeroComparison θ hC L₀ e₀ X) ⟨degreeZeroComparison_injective θ hC L₀ e₀ X, psiX_surjective θ hC L₀ e₀ X⟩

theorem degreeZeroComparisonEquiv_apply (X : ModuleCat.{0} A) [Finite X] (x : ((𝒞.F n).obj X).V) :
    degreeZeroComparisonEquiv θ hC L₀ e₀ X x = degreeZeroComparison θ hC L₀ e₀ X x := rfl

end NormFunctor.FiniteQuotientModuleComparison

end
end
