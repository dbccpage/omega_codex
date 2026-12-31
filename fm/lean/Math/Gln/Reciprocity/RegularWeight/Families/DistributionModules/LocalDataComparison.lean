import Gln.Reciprocity.RegularWeight.Families.DistributionModules.AnalyticKernels
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.Defs

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.GoodLowerTriangular IsLocalRing

structure LocalDataDictionary {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
    (O' : Subring E) (LB : LocalDataAtP O') (LC : Classicality.LocalDataAtPrime p O E) : Type 1 where
  oe : O ≃+* O'
  coe_integerMap_eq_algebraMap : ∀ x, ((oe x : O') : E) = algebraMap O E x
  op : LB.Op ≃+* ∀ v, LC.Ov v
  op_ϖ : ∀ v, (op LB.ϖp v : LC.K v) = LC.ϖ v
  em : LB.Emb ≃ LC.Emb
  τ_eq : ∀ e x, ((LB.τ e x : O') : E) = LC.τ (em e) (op x (LC.pl (em e)))
  φ : LB.IwahoriTorusMonoid →* LC.IwahoriDominantMonoid LB.m
  φ_eq : ∀ δ v i j, ((φ δ : LC.G LB.m) v).val i j = (op ((δ : LB.IntegralMatrix₂) i j) v : LC.K v)

def RadDOf : Prop := ∀ (p : ℕ) [Fact p.Prime] (O E : Type) [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  (O' : Subring E) [IsLocalRing O'] (LB : LocalDataAtP O') (LC : Classicality.LocalDataAtPrime p O E) (D : LocalDataDictionary O' LB LC) (s : ℕ)
  (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra O A] [Algebra O' A] (ϖ₀ : O) (ϖ : A)
  (β η : LC.Emb → Fin LB.m → ℤ) (C : ℕ)
  (𝔞 : Classicality.MonoidActionMatrices (PowerSeries O) (LC.IwahoriDominantMonoid LB.m) (LC.MonomialExponent LB.m) (PowerSeries.C ϖ₀) Classicality.LocalDataAtPrime.deg C)
  (W : LB.IntegralMatrix₂ → Pt LB s Finset.univ → Matrix Unit Unit A)
  (K : LB.IwahoriTorusMonoid → CosetMonomialIndex LB s Finset.univ × Unit → CosetMonomialIndex LB s Finset.univ × Unit → A)
  (M : ProfiniteCoefficientModule A LB.IwahoriTorusMonoid) (ε : M.X ≃ₗ[A] (CosetMonomialIndex LB s Finset.univ × Unit → A)) (M₀ : ProfiniteCoefficientModule A (LC.IwahoriDominantMonoid LB.m)),
  Hyp LB s → (∀ x, algebraMap O' A (D.oe x) = algebraMap O A x) → algebraMap O A ϖ₀ = ϖ →
  (∀ e, D.oe ϖ₀ ∣ LB.τ e LB.ϖp) → ϖ ∈ maximalIdeal A → ϖ ≠ 0 → IsAdicComplete (Ideal.span {ϖ}) A →
  (∀ γ ∈ LB.IwahoriTorusMonoid, ∀ (q : Pt LB s Finset.univ) (u : ↥(Finset.univ : Finset LB.Emb) → Fin LB.m → O'ˣ)
    (k : ↥(Finset.univ : Finset LB.Emb) → Fin LB.m → ℕ),
    (∀ e i, lowB γ q e i i = ((u e i : O') : E) * ((LB.τ e LB.ϖp : O') : E) ^ k e i) →
    W γ q () () = algebraMap O' A ((∏ e, ∏ i, u e i ^ β (D.em e) i : O'ˣ) : O')) →
  Classicality.LocalDataAtPrime.Pts β η 𝔞 →
  Ker A LB.IwahoriTorusMonoid ϖ (maximalIdeal A) A (CosetMonomialIndex LB s Finset.univ × Unit) (fun jb => monomialWeightedDegree₂ LB s Finset.univ jb.1) K →
  (∀ γ : LB.IwahoriTorusMonoid, Repr (algebraMap A A ϖ) (cosetMonomialValue LB s Finset.univ A) (ptAct γ.1) (W γ.1) (K γ)) →
  IsDistributionModule ϖ (maximalIdeal A) (fun jb => monomialWeightedDegree₂ LB s Finset.univ jb.1) K M ε →
  Classicality.IsMono 𝔞 ((algebraMap O A).comp PowerSeries.constantCoeff) Set.univ M₀ →
  Classicality.FactorsThroughEquivariantly (⟨LB.t0, LB.t0_mem⟩ ^ s : LB.IwahoriTorusMonoid) M (Classicality.resP D.φ M₀)

end PhiModuleTheory.D
