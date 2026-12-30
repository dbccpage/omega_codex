import Gln.Results.AllFields.LGroups.Statement
import Gln.Results.Clauses.Statements.Definitions.ChosenObjects

set_option autoImplicit false

open NumberField Filter Matrix Complex Kronecker
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.Ex
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (Isob dualI twI)
open BaseChangeAndInduction (cjI)

abbrev RestrictionOfScalarsLGroup (k K : Fld) (m : ℕ) : Type := ComplexLGroup k (fun _ : Fin 1 => K) fun _ => m

section
variable {k K L : Fld}
def above (h : k ≤ K) (t : Emb k K) (y : Emb K L) : Emb k L := (t.out * Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti h) y.out : Gal k)
def cocycle (σ : Gal k) (t : Emb k K) : Gal K := ⟨(t.out⁻¹ * (σ * (σ⁻¹ • t).out) : Gal k), (QuotientGroup.eq (s := (Gal K).subgroupOf (Gal k))).1
  (t.out_eq.trans ((smul_inv_smul σ t).symm.trans (congrArg (fun y : Emb k K => σ • y) (σ⁻¹ • t).out_eq.symm)))⟩
variable [NumberField k] [NumberField K] {s m : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] {n : Fin s → ℕ}
def ForTransfers (P : ∀ {s₀ : ℕ} {E₀ : Fin s₀ → Fld} [∀ i, NumberField (E₀ i)] (f : ∀ i, Isob (E₀ i)) (_ : Fin s₀ → ℝ),
    (ComplexLGroup k E₀ (fun i => AutomorphicTensorProduct.rank (f i)) →* ComplexLGroup k E n) → (∀ i, Isob (E i)) → Prop) : Prop :=
  ∀ (s₀ : ℕ) (E₀ : Fin s₀ → Fld) [∀ i, NumberField (E₀ i)] (f : ∀ i, Isob (E₀ i)) x v B, (∀ i, k ≤ E₀ i ∧ AutomorphicTensorProduct.Unit (f i)) → IsLHomomorphism v → IsTransfer f x v B → P f x v B
def Example (M : ComplexLGroup k E n → Gal k → LocalLanglandsTheory.Mat m) (R : (∀ i, Isob (E i)) → Isob K → Prop) : Prop := ∃ u : ComplexLGroup k E n →* RestrictionOfScalarsLGroup k K m,
  IsLHomomorphism u ∧ (∀ a (t : Gal k), ((u a).left 0 t).val = M a t) ∧ ForTransfers fun f x v B => IsLHomomorphism (u.comp v) ∧ ∀ Y, IsTransfer f x (u.comp v) (fun _ => Y) ↔ R B Y
end

def BaseChange : Prop := ForFamilies fun k _ _ E _ _ => ∀ n i, (Example (k := k) (E := E) (n := n) (fun a t => (a.left i t).val) fun B Y => Y = B i) ∧
  ∀ (K : Fld) [NumberField K] (h : E i ≤ K), Example (k := k) (n := n) (fun a t => (a.left i t).val) fun B => Transfer.IsBaseChange h (B i)

def Induction : Prop := ForFamilies fun k _ _ E _ _ => ∀ n i (K : Fld) [NumberField K] (h : k ≤ K) (h' : K ≤ E i),
  Nonempty (Emb K (E i) × Fin (n i) ≃ Fin (n i * K.relfinrank (E i))) ∧ ∀ m (e : Emb K (E i) × Fin (n i) ≃ Fin m),
    Example (n := n) (fun a t => reindex e e (of fun p q => if a.right • above h (a.right⁻¹ • t) q.1 = above h t p.1 then (a.left i (above h t p.1)).val p.2 q.2 else 0))
      fun B => Transfer.IsInduction h' (B i)

def Representations : Prop := ForFamilies fun k _ _ E _ _ => ∀ n i,
  (∀ m (r : GL (Fin (n i)) ℂ →* GL (Fin m) ℂ), IsAlgebraic r → Example (k := k) (E := E) (n := n) (fun a t => (r (a.left i t)).val) fun B => IsLift r (B i)) ∧
  (Example (k := k) (E := E) (n := n) (fun a t => (a.left i t)⁻¹.valᵀ) fun B Y => Y = dualI (B i)) ∧
  ∀ χ : Gal (E i) →* ℂˣ, IsOpen (χ.ker : Set (Gal (E i))) → (∃ η, IsArt χ η) ∧ ∀ η, IsArt χ η →
    Example (k := k) (n := n) (fun a t => (χ (cocycle a.right t) : ℂ) • (a.left i t).val) fun B Y => Y = twI η (B i)

def SumsAndProducts : Prop := Transfer.ForAll fun k K _ _ _ => ∀ (s : ℕ) (n : Fin s → ℕ), Nonempty ((Σ i, Fin (n i)) ≃ Fin (∑ i, n i)) ∧
  (∀ m (e : (Σ i, Fin (n i)) ≃ Fin m), Example (k := k) (E := fun _ => K) (n := n) (fun a t => reindex e e (blockDiagonal' fun i => (a.left i t).val)) fun B Y => Y = ∑ i, B i) ∧
  ∀ i j, Example (k := k) (E := fun _ => K) (n := n) (fun a t => reindex finProdFinEquiv finProdFinEquiv ((a.left i t).val ⊗ₖ (a.left j t).val)) fun B => IsProduct (B i) (B j)

def Products : Prop := ForFamilies fun k _ _ E _ _ => ∀ n (s' : ℕ) (E' : Fin s' → Fld) [∀ j, NumberField (E' j)] (n' : Fin s' → ℕ) (u : ∀ j, ComplexLGroup k E n →* RestrictionOfScalarsLGroup k (E' j) (n' j)),
  (∀ j, k ≤ E' j ∧ IsLHomomorphism (u j)) → ∃ w : ComplexLGroup k E n →* ComplexLGroup k E' n', IsLHomomorphism w ∧ (∀ a j, (w a).left j = (u j a).left 0) ∧
    ForTransfers fun f x v _ => ∀ A, IsTransfer f x (w.comp v) A ↔ ∀ j, IsTransfer f x ((u j).comp v) fun _ => A j

def TransferFromLevi : Prop := ForFamilies fun k _ s E _ _ => ∀ B : ∀ j, Isob (E j), ∃ (s₀ : ℕ) (b : Fin s₀ → Fin s) (f : ∀ i, Isob (E (b i))) (x : Fin s₀ → ℝ)
  (v : ComplexLGroup k (fun i => E (b i)) (fun i => AutomorphicTensorProduct.rank (f i)) →* ComplexLGroup k E fun j => AutomorphicTensorProduct.rank (B j)),
  (∀ i, AutomorphicTensorProduct.Unit (f i) ∧ (f i).card = 1 ∧ (f i).map (normTwist (x i)) ≤ B (b i)) ∧ IsLHomomorphism v ∧ IsTransfer f x v B ∧
  ∀ j, ∃ e : (Σ i : {i // b i = j}, Fin (AutomorphicTensorProduct.rank (f i))) ≃ Fin (AutomorphicTensorProduct.rank (B j)), ∀ a (t : Gal k),
    ((v a).left j t).val = reindex e e (blockDiagonal' fun i : {i // b i = j} => (a.left i t).val)

def Result : Prop := Words ∧ LGroupsMainTheorem ∧ BaseChange ∧ Induction ∧ Representations ∧ SumsAndProducts ∧ Products ∧ TransferFromLevi

end MainClauses.ArithmeticGeometry.Rest.Ex
