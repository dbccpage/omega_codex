import Gln.Results.Clauses.AutomorphicForms.Transfer.Statement

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Transfer
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (CF Isob dualI twI cf)
open BaseChangeAndInduction (pE ipI cjI twistOrbitSum ov)

def St_fin : Prop := ForAll fun k K _ _ h => ∀ (A : Isob k) (B : Isob K),
  (TemperedFin A → TemperedFin B → (∀ (P : Ideal (𝓞 Qb)) c, ∀ σ ∈ WW K P, finiteParameterCharacter B P σ c = finiteParameterCharacter A P σ c) →
    ∀ v w, PlaceLiesOver₆ h v w → finiteParameter (ptV K w) B = resP (ptV k v) (ptV K w) (mv (ptV k v) (ptV K w)) (finiteParameter (ptV k v) A)) ∧
  (TemperedFin A → TemperedFin B → (∀ (P : Ideal (𝓞 Qb)) c, ∀ σ ∈ WW k P, finiteParameterCharacter A P σ c = ∑ᶠ t : Emb k K, finiteParameterCharacter B ((t.out : GQ)⁻¹ • P) ((t.out : GQ)⁻¹ * σ * t.out) c) →
    ∀ v, finiteParameter (ptV k v) A = indFin h (fun w => finiteParameter (ptV K w) B) v) ∧
  ((∀ v w, PlaceLiesOver₆ h v w → finiteParameter (ptV K w) B = resP (ptV k v) (ptV K w) (mv (ptV k v) (ptV K w)) (finiteParameter (ptV k v) A)) → AutomorphicTensorProduct.WBC h A B) ∧
  ((∀ v, finiteParameter (ptV k v) A = indFin h (fun w => finiteParameter (ptV K w) B) v) → AutomorphicTensorProduct.IsWeakAutomorphicInduction h B A) ∧ ∀ A', AutomorphicTensorProduct.IsWeakAutomorphicInduction h B A → AutomorphicTensorProduct.IsWeakAutomorphicInduction h B A' → A = A'
def St_inf : Prop := Embeddings ∧ ForAll fun k K _ _ h => ∀ (A : Isob k) (B : Isob K),
  ((∀ (e : Qb →+* ℂ) u, characterOnComplexUnits B (along e 1 K) u = characterOnComplexUnits A (along e 1 k) u ∧ (ComplexEmbedding.IsReal (along e 1 K) → characterOnNontrivialCoset B (along e 1 K) u = characterOnNontrivialCoset A (along e 1 k) u)) →
    (∀ (v : RP k) (w : RP K), w.1.comap (incl h) = v.1 → realParameter B w = realParameter A v) ∧ ∀ τ : K →+* ℂ, pE B τ = pE A (τ.comp (incl h))) ∧
  ((∀ (e : Qb →+* ℂ) u, characterOnComplexUnits A (along e 1 k) u = ∑ᶠ t : Emb k K, characterOnComplexUnits B (along e t.out K) u ∧ characterOnNontrivialCoset A (along e 1 k) u = ∑ᶠ t : Emb k K, characterOnNontrivialCoset B (along e t.out K) u) →
    (∀ v : RP k, realParameter A v = ∑ w : RP K with w.1.comap (incl h) = v.1, realParameter B w + ∑ w : CP K with w.1.comap (incl h) = v.1, weilInductionComplexReal (complexParameter B w)) ∧
      ∀ τ : k →+* ℂ, pE A τ = ∑ τ' : K →+* ℂ with τ'.comp (incl h) = τ, pE B τ') ∧
  (IsInduction h B A → shifts A = shifts B ∧ epsInf A = I ^ (Nat.card {w : CP K // (w.1.comap (incl h)).IsReal} * AutomorphicTensorProduct.rank B) * epsInf B)
structure TransferHypotheses (D : Datum) : Prop where
  laws : D.IsLanglands
  bc : BaseChange
  ai : Induction
  grp : TransferOnLanglandsGroup D
  frob : Reciprocity
  cusp : CuspidalityCriterion
def St_global : Prop := Lift.GrandRiemann → ∀ D : Datum, D.IsLanglands → GlobalParameters D
def St_mackey : Prop := ∀ D, TransferHypotheses D → Mackey
def St_descent : Prop := ∀ D, TransferHypotheses D → Galois → Cyclic → Descent

end MainClauses.ArithmeticGeometry.Transfer
