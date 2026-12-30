import Gln.Results.AllFields.LHomomorphisms.ExamplesStatement
import Gln.Results.Clauses.LFunctions.Growth.Statement

set_option autoImplicit false

open NumberField Filter Matrix Complex Kronecker
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.TensorInduction₂
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (Isob dualI twI)
open BaseChangeAndInduction (cjI)
open Ex MulAction

section
variable {k K : Fld}
abbrev Cycles (K : Fld) (σ : Gal k) : Type := orbitRel.Quotient (Subgroup.zpowers σ) (Emb k K)
def length {σ : Gal k} (q : Cycles K σ) : ℕ := Function.minimalPeriod (σ • ·) q.out
def sign (K : Fld) (ε : ℤˣ) (σ : GQ) : ℂ := if σ ∈ Gal K then 1 else ((ε : ℤ) : ℂ)
variable [NumberField k] [NumberField K]
variable (k) in
def IsTensorInduction (ε : ℤˣ) (B : Isob K) (Y : Isob k) : Prop := ∃ (s n m : ℕ) (f : Fin s → Isob K) (x : Fin s → ℝ) (e : (Σ i, Fin (AutomorphicTensorProduct.rank (f i))) ≃ Fin n)
  (β : ComplexLGroup k (fun _ => K) (fun i => AutomorphicTensorProduct.rank (f i)) →* RestrictionOfScalarsLGroup k K n) (r : RestrictionOfScalarsLGroup k K n →* GL (Fin m) ℂ), (∀ i, AutomorphicTensorProduct.Unit (f i)) ∧ B = ∑ i, (f i).map (normTwist (x i)) ∧
  (∀ a, (β a).right = a.right ∧ ∀ t, ((β a).left 0 t).val = reindex e e (blockDiagonal' fun i => (a.left i t).val)) ∧ IsAsai r 0 ε ∧ IsComplexLift (E := fun _ => K) f x (r.comp β) Y
def IsProductOf : List (Isob K) → Isob K → Prop
  | [], Z => Z = {normPower K 0}
  | A :: l, Z => ∃ W, IsProductOf l W ∧ IsProduct A W Z
end

def IsTensorInduced {H G R : Type} [Group H] [Group G] [Field R] {n m : ℕ} (res : H →* G) (ρ : H →* GL (Fin n) R) (τ : G →* GL (Fin m) R) : Prop :=
  ∃ e : (G ⧸ res.range → Fin n) ≃ Fin m, ∀ g p q, (τ g).val (e p) (e q) = ∏ᶠ x, Function.extend res (fun s => (ρ s).val (p x) (q (g⁻¹ • x))) 0 (x.out⁻¹ * g * (g⁻¹ • x).out)

def Character : Prop := ForFamilies fun k _ _ E _ _ => ∀ n i ε m (r : ComplexLGroup k E n →* GL (Fin m) ℂ), IsAsai r i ε →
  ∀ a, (r a).val.trace = sign (E i) ε a.right * ∏ᶠ q : Cycles (E i) a.right, ((a ^ length q).left i q.out).val.trace

def Lifts : Prop := Transfer.ForAll fun k K _ _ h => ∀ (ε : ℤˣ) (B : Isob K), (ε = 1 ∨ k.relfinrank K = 2 → ∃! Y, IsTensorInduction k ε B Y) ∧
  (∀ (x : ℝ) Y, AutomorphicTensorProduct.Unit B → (IsTensorInduction k ε (B.map (normTwist x)) Y ↔ IsAsaiLift k ε B x Y)) ∧ ∀ Y, IsTensorInduction k ε B Y →
    AutomorphicTensorProduct.rank Y = AutomorphicTensorProduct.rank B ^ k.relfinrank K ∧ (AutomorphicTensorProduct.Unit B → AutomorphicTensorProduct.Unit Y) ∧ (∀ x : ℝ, IsTensorInduction k ε (B.map (normTwist x)) (Y.map (normTwist (k.relfinrank K * x : ℝ)))) ∧
    (∀ (P : Ideal (𝓞 Qb)) (σ : Gal k) c, P.IsMaximal → (σ : GQ) ∈ WW k P → characterAt Y P σ c = sign K ε σ *
      ∏ᶠ q : Cycles K σ, characterAt B ((q.out.out : GQ)⁻¹ • P) ((q.out.out : GQ)⁻¹ * σ ^ length q * q.out.out) (c ^ length q)) ∧
    (∀ ε' B' Y' Z, ε * ε' = 1 ∨ k.relfinrank K = 2 → IsTensorInduction k ε' B' Y' → IsProduct B B' Z → ∀ W, IsTensorInduction k (ε * ε') Z W ↔ IsProduct Y Y' W) ∧
    ∀ (N : Fld) [NumberField N] (i : K ≤ N) X, GalOver k N → Transfer.IsBaseChange i B X →
      let P (a : Fin (k.relfinrank K) → Gal k) (θ : Fin (k.relfinrank K) → N ≃+* N) := (Function.Bijective fun j => (a j : Emb k K)) ∧ ∀ j y, (θ j y : Qb) = (a j : GQ)⁻¹ y
      (∃ a θ, P a θ) ∧ ∀ a θ, P a θ → ∀ Z, Transfer.IsBaseChange (h.trans i) Y Z ↔ IsProductOf (List.ofFn fun j => cjI (θ j) X) Z

def AfterTransfers : Prop := ForFamilies fun k _ _ E _ _ => ∀ n i ε m (r : ComplexLGroup k E n →* GL (Fin m) ℂ), IsAsai r i ε →
  ForTransfers fun f x v B => ∀ Y, IsComplexLift f x (r.comp v) Y ↔ IsTensorInduction k ε (B i) Y

def Galois : Prop := ForPairs fun {K} _ j {ℓ} {n} _ σ ρ B => ∀ (k : Fld) [NumberField k] (c : Qb ≃ₐ[k] AlgebraicClosure k) (h : k ≤ K), (∃ res, IsRestriction h res) ∧ ∀ res, IsRestriction h res →
  (∃ τ : FunctorialOperations.Rep k ℓ (n ^ k.relfinrank K), IsTensorInduced res ρ τ) ∧ ∀ (m : ℕ) (τ : FunctorialOperations.Rep k ℓ m), IsTensorInduced res ρ τ → (∀ Y, Corresponds c σ τ Y ↔ IsTensorInduction k 1 B Y) ∧
    ∀ e : Qb →+* PadicAlgCl ℓ, let P (a : Emb k K → Fin n → ℤ) := ∀ t, Weights j ρ (e.comp ((t.out : GQ) : Qb →+* Qb)) (Finset.univ.val.map (a t))
      (∃ a, P a) ∧ ∀ a, P a → Weights c τ e (∑ᶠ p : Emb k K → Fin n, {∑ᶠ t, a t (p t)})

def Result : Prop := Ex.Result ∧ Growth.AllSums ∧ Character ∧ Lifts ∧ AfterTransfers ∧ Galois

end MainClauses.ArithmeticGeometry.Rest.TensorInduction₂
