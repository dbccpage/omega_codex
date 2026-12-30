import Gln.Results.AllFields.LGroups.Statement
import Gln.Results.Clauses.LFunctions.Growth.Statement

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.Hom
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob dualI)

section
variable {k : Fld} {s s' m : ℕ} {E : Fin s → Fld} {E' : Fin s' → Fld} {n : Fin s → ℕ} {n' : Fin s' → ℕ} (u : ComplexLGroup k E n →* ComplexLGroup k E' n')
def IsOver : Prop := ∀ a, (u a).right = a.right
def IsPolynomial : Prop := (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k, (g : GQ) ∈ Gal N → (u ⟨1, g⟩).left = 1) ∧ ∀ j t p q,
  (fun a : ComplexDualGroup k E n => ((u ⟨a, 1⟩).left j t).val p q) ∈ Algebra.adjoin ℂ {φ | ∃ i t b c, (φ = fun a : ComplexDualGroup k E n => (a i t).val b c) ∨ φ = fun a => (a i t)⁻¹.val b c}
def IsAnalytic : Prop := (Continuous fun a : ComplexDualGroup k E n × Gal k => (u ⟨a.1, a.2⟩).left) ∧ ∀ j t p q, ∃ φ : (∀ i, Emb k (E i) → Fin (n i) → Fin (n i) → ℂ) → ℂ,
  ∀ a : ComplexDualGroup k E n, DifferentiableAt ℂ φ (fun i t => (a i t).val) ∧ ((u ⟨a, 1⟩).left j t).val p q = φ fun i t => (a i t).val
def IsDualConjugate {X : Type} (a b : X → ComplexLGroup k E n) : Prop := ∃ c : ComplexLGroup k E n, c.right = 1 ∧ ∀ g, b g = c * a g * c⁻¹
def IsGraph (r : ComplexLGroup k E n →* GL (Fin m) ℂ) (u : ComplexLGroup k E n →* ComplexLGroup k (fun _ : Fin 1 => k) fun _ => m) : Prop := IsOver u ∧ ∀ a, (u a).left 0 (1 : Gal k) = r a
end

def Over (k : Fld) (P : ∀ {s : ℕ} (E : Fin s → Fld) [∀ i, NumberField (E i)], (∀ i, k ≤ E i) → Prop) : Prop :=
  ∀ (s : ℕ) (E : Fin s → Fld) [∀ i, NumberField (E i)] (h : ∀ i, k ≤ E i), P E h

def Criterion : Prop := ForFamilies fun k _ _ E _ _ => Over k fun E' _ _ => ∀ n n' (u : ComplexLGroup k E n →* ComplexLGroup k E' n'),
  (IsLHomomorphism u ↔ IsOver u ∧ IsPolynomial u) ∧ (IsLHomomorphism u ↔ IsOver u ∧ IsAnalytic u) ∧
  (IsLHomomorphism u ↔ IsOver u ∧ ∀ j m (r : _ →* GL (Fin m) ℂ), IsInducedStandard r j → IsAlgebraicLGroupRep (r.comp u)) ∧
  Over k fun E'' _ _ => ∀ n'' (u' : _ →* ComplexLGroup k E'' n''), IsLHomomorphism u → IsLHomomorphism u' → IsLHomomorphism (u'.comp u)

def ForTransfersInto (k : Fld) [NumberField k] {s' : ℕ} (E' : Fin s' → Fld) [∀ i, NumberField (E' i)] (n' : Fin s' → ℕ)
    (P : ∀ {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] (f : ∀ i, Isob (E i)) (_ : Fin s → ℝ),
      (ComplexLGroup k E (fun i => AutomorphicTensorProduct.rank (f i)) →* ComplexLGroup k E' n') → (∀ j, Isob (E' j)) → Prop) : Prop :=
  Over k fun E _ _ => ∀ (f : ∀ i, Isob (E i)) x u A, (∀ i, AutomorphicTensorProduct.Unit (f i)) → IsLHomomorphism u → IsTransfer f x u A → P f x u A

def Conjugacy : Prop := ForFamilies fun k _ _ E _ _ => ∀ n, ForTransfersInto k E n fun f x u A => ForTransfersInto k E n fun f' x' u' A' =>
  (∀ l : Lift.Parameters k f, (∃ l' : Lift.Parameters k f', l'.e = l.e) ∧ ∀ l' : Lift.Parameters k f',
    (A = A' → (∀ v, IsDualConjugate (u ∘ normTwistFinite x l v) (u' ∘ normTwistFinite x' l' v)) ∧ (∀ w, l'.e w = l.e w → IsDualConjugate (u ∘ normTwistComplex x l w) (u' ∘ normTwistComplex x' l' w)) ∧
      ∀ w : RP k, l'.e w.1 = l.e w.1 → IsDualConjugate (u ∘ Sum.elim (normTwistComplex x l w.1) (normTwistReal x l w)) (u' ∘ Sum.elim (normTwistComplex x' l' w.1) (normTwistReal x' l' w))) ∧
    ((∀ᶠ v in cofinite, IsDualConjugate (u ∘ normTwistFinite x l v) (u' ∘ normTwistFinite x' l' v)) → A = A')) ∧
  ∀ D : Datum, D.IsLanglands → ∀ φ φ', Transfer.IsGlobal D k f φ → Transfer.IsGlobal D k f' φ' → x = 0 → x' = 0 → (A = A' ↔ IsDualConjugate (u ∘ compact ∘ φ) (u' ∘ compact ∘ φ'))

def Composition : Prop := ForFamilies fun k _ _ E _ _ =>
  (∀ n, ForTransfersInto k E n fun f x u A => ForTransfersInto k E n fun f' x' u' A' => A = A' →
    (Over k fun E' _ _ => ∀ n' (w : _ →* ComplexLGroup k E' n') B, IsLHomomorphism w → (IsTransfer f' x' (w.comp u') B ↔ IsTransfer f x (w.comp u) B)) ∧
    ∀ m (r : _ →* GL (Fin m) ℂ) Y, IsAlgebraicLGroupRep r → (IsComplexLift f' x' (r.comp u') Y ↔ IsComplexLift f x (r.comp u) Y)) ∧
  ∀ (g : ∀ j, Isob (E j)) (y : _ → ℝ), (∀ j, AutomorphicTensorProduct.Unit (g j)) →
    (ForTransfersInto k E (fun j => AutomorphicTensorProduct.rank (g j)) fun f x u A => (A = fun j => (g j).map (normTwist (y j))) →
      (Over k fun E' _ _ => ∀ n' (w : _ →* ComplexLGroup k E' n') B, IsLHomomorphism w → (IsTransfer g y w B ↔ IsTransfer f x (w.comp u) B)) ∧
      ∀ m (r : _ →* GL (Fin m) ℂ) Y, IsAlgebraicLGroupRep r → (IsComplexLift g y r Y ↔ IsComplexLift f x (r.comp u) Y)) ∧
    ∀ m m' (r : _ →* GL (Fin m) ℂ) (r' : GL (Fin m) ℂ →* GL (Fin m') ℂ) (Y : Isob k), IsAlgebraicLGroupRep r → IsAlgebraic r' → IsComplexLift g y r Y →
      IsAlgebraicLGroupRep (r'.comp r) ∧ ∀ Z, IsLift r' Y Z ↔ IsComplexLift g y (r'.comp r) Z

def Lifts : Prop := ForFamilies fun k _ _ E _ _ => ∀ m,
  (∀ n, (∀ r : ComplexLGroup k E n →* GL (Fin m) ℂ, ∃! u, IsGraph r u) ∧ (∀ u, IsOver u → ∃! r : ComplexLGroup k E n →* GL (Fin m) ℂ, IsGraph r u) ∧
    ∀ (r : ComplexLGroup k E n →* GL (Fin m) ℂ) u, IsGraph r u → (IsLHomomorphism u ↔ IsAlgebraicLGroupRep r)) ∧
  ∀ (f : ∀ i, Isob (E i)) x (r : _ →* GL (Fin m) ℂ) (Y : Isob k), (∀ i, AutomorphicTensorProduct.Unit (f i)) → IsAlgebraicLGroupRep r →
    (∀ u, IsGraph r u → (IsTransfer f x u (fun _ => Y) ↔ IsComplexLift f x r Y)) ∧
    ∀ l : Lift.Parameters k f, IsComplexLift f x r Y ↔ ∀ᶠ v in cofinite, ∀ g, (r (normTwistFinite x l v g)).val.trace = characterAt Y (ptV k v).P g.1 g.2

def Entries : Prop := ForFamilies fun k _ _ E _ h => ∀ n, ForTransfersInto k E n fun f x u A => ∀ j,
  (∀ m (r : _ →* GL (Fin m) ℂ) Y, IsInducedStandard r j → (IsComplexLift f x (r.comp u) Y ↔ Transfer.IsInduction (h j) (A j) Y)) ∧
  ∀ (l : Lift.Parameters k f) (B : Isob (E j)), B = A j ↔ ∀ᶠ v in cofinite, ∀ (t : Gal k) g, (t : GQ)⁻¹ * g.1 * t ∈ Gal (E j) →
    ((u (normTwistFinite x l v g)).left j t).val.trace = characterAt B ((t : GQ)⁻¹ • (ptV k v).P) ((t : GQ)⁻¹ * g.1 * t) g.2

def Weights : Prop := ForFamilies fun k _ _ E _ _ => ∀ n, ForTransfersInto k E n fun f x u A =>
  (∀ j, (∃ (d : ℕ) (Y : Fin d → Isob (E j)) (y : Fin d → ℝ), A j = ∑ c, (Y c).map (normTwist (y c)) ∧
      (∀ z, ((u (central x z)).left j (1 : Gal k)).val.trace = ∑ c, AutomorphicTensorProduct.rank (Y c) * exp (z * y c)) ∧
      ∀ c, AutomorphicTensorProduct.Unit (Y c) ∧ Riemann ((Y c).map (normTwist (y c))) (y c) (poles (Y c))) ∧
    ∃ Ξ F Ξ' F', Growth.IsContinuation (A j) Ξ F ∧ Growth.IsContinuation (dualI (A j)) Ξ' F' ∧ ∀ z, Ξ z = epsilon (A j) z * Ξ' (1 - z)) ∧
  (x = 0 → (∀ z, u (central x z) = central 0 z) ∧ ∀ j, Riemann (A j) 0 (poles (A j))) ∧
  ∀ y, (∀ z, u (central x z) = central y z) → ∃ g, IsTransfer f 0 u g ∧
    ∀ j, AutomorphicTensorProduct.Unit (g j) ∧ AutomorphicTensorProduct.rank (g j) = n j ∧ A j = (g j).map (normTwist (y j)) ∧ Riemann (A j) (y j) (poles (g j))

def Result : Prop := Words ∧ LGroupsMainTheorem ∧ Criterion ∧ Conjugacy ∧ Composition ∧ Lifts ∧ Entries ∧ Weights

end MainClauses.ArithmeticGeometry.Rest.Hom
