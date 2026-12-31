import Gln.Results.Clauses.AutomorphicForms.Functoriality.Statement
import Gln.Results.Clauses.LFunctions.Growth.Statement

set_option autoImplicit false

open NumberField Filter Matrix Complex

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob dualI twI)
open MainClauses.ArithmeticGeometry.FunctorialOperations (ComplexWeilDeligne Rep IsComplexWeilDeligneOf Weights Corresponds IsLocalReciprocityFinite IsProduct IsLift IsAlgebraic HasDegree IsWeilDeligneTensor IsWeilDeligneDual IsWeilDeligneRestriction IsWeilDeligneComposite)

section
variable {G E : Type} [Group G] [Field E] {n n' : ℕ} (ρ : G →* GL (Fin n) E)
def IsSemisimplification (ρ' : G →* GL (Fin n) E) : Prop := IsSemisimple ρ' ∧ ∀ g, (ρ' g).val.charpoly = (ρ g).val.charpoly
def IsSum (ρ' : G →* GL (Fin n') E) (τ : G →* GL (Fin (n + n')) E) : Prop :=
  ∀ g, (τ g).val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks (ρ g).val 0 0 (ρ' g).val)
end

section
variable {F : Fld} [NumberField F] (i : Qb ≃ₐ[F] AlgebraicClosure F) {ℓ n : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (ρ : Rep F ℓ n) (A : Isob F)
abbrev PureOf (w : ℤ) : Prop := IsPure σ (ρ.comp i.autCongr.toMonoidHom) w

structure IsPair : Prop where
  geometric : IsGeometric ρ
  weak : MainClauses.ArithmeticGeometry.Matches σ ρ A
  semisimplification : (∃ ρ', IsSemisimplification ρ ρ') ∧ ∀ ρ', IsSemisimplification ρ ρ' → Corresponds i σ ρ' A ∧ ∀ e h, Weights i ρ e h ↔ Weights i ρ' e h
  weil : ∀ v, (∃ V, IsComplexWeilDeligneOf i σ ρ v V) ∧ ∀ V, IsComplexWeilDeligneOf i σ ρ v V → ch V.ρ = chP (ptV F v) (finiteParameter (ptV F v) A)
  parameter : ∀ᶠ v in cofinite, ∀ V, IsComplexWeilDeligneOf i σ ρ v V → V.par = finiteParameter (ptV F v) A
  euler : ∀ V : ∀ v, ComplexWeilDeligne (ptV F v) n, (∀ v, IsComplexWeilDeligneOf i σ ρ v (V v)) → (∀ᶠ v in cofinite, (V v).InverseLFactor₂ = localLFactorInv A v) ∧ ∃ L : ℂ → ℂ, MeromorphicOn L Set.univ ∧
    ∀ s : ℂ, (∀ x ∈ Growth.exponents A, 1 - x < s.re) → HasProd (fun v => ((V v).InverseLFactor₂ s)⁻¹) (L s)
  pure : ∀ w : ℤ, (PureOf i σ ρ w ↔ Growth.exponents A ⊆ {-(w : ℝ) / 2}) ∧ (PureOf i σ ρ w → IsExact σ (ρ.comp i.autCongr.toMonoidHom) A (fun _ => w) ∧
    ∃ m D D' Λ Λ', IsTateMultiplicity ρ w m ∧ IsFunctionalEquation σ (ρ.comp i.autCongr.toMonoidHom) w m D D' Λ Λ')

def ReciprocityDirectSums : Prop := ∀ (n' : ℕ) (ρ' : Rep F ℓ n') B, IsPair i σ ρ' B → (∃ τ, IsSum ρ ρ' τ) ∧
  (∀ τ, IsSum ρ ρ' τ → IsGeometric τ ∧ ∀ g, (τ g).val.charpoly = (ρ g).val.charpoly * (ρ' g).val.charpoly) ∧
  ∀ τ : Rep F ℓ (n + n'), IsGeometric τ → (∀ g, (τ g).val.charpoly = (ρ g).val.charpoly * (ρ' g).val.charpoly) → IsPair i σ τ (A + B) ∧
    (∀ e h h', Weights i ρ e h → Weights i ρ' e h' → Weights i τ e (h + h')) ∧ ∀ w, PureOf i σ ρ w → PureOf i σ ρ' w → PureOf i σ τ w ∧
      ∀ v V V' U, IsComplexWeilDeligneOf i σ ρ v V → IsComplexWeilDeligneOf i σ ρ' v V' → IsComplexWeilDeligneOf i σ τ v U → U.par = V.par + V'.par
def Subquotient : Prop := ∀ (m : ℕ) (τ : Rep F ℓ m), IsSubquotient τ ρ → ∃ B ≤ A, IsPair i σ τ B ∧ (∀ e h h', Weights i ρ e h → Weights i τ e h' → h' ≤ h) ∧
  ∀ w, PureOf i σ ρ w → PureOf i σ τ w ∧ ∀ v V U, IsComplexWeilDeligneOf i σ ρ v V → IsComplexWeilDeligneOf i σ τ v U → U.par ≤ V.par
def Tensor : Prop := ∀ (n' : ℕ) (ρ' : Rep F ℓ n') B, IsPair i σ ρ' B → (∃ τ, IsTensor ρ ρ' τ) ∧ ∀ τ, IsTensor ρ ρ' τ → IsGeometric τ ∧
  (∀ Y, IsPair i σ τ Y ↔ IsProduct A B Y) ∧ (∀ e h h', Weights i ρ e h → Weights i ρ' e h' → Weights i τ e (h.bind fun a => h'.map (a + ·))) ∧
  ∀ w w', PureOf i σ ρ w → PureOf i σ ρ' w' → PureOf i σ τ (w + w') ∧
    ∀ v V V' U, IsComplexWeilDeligneOf i σ ρ v V → IsComplexWeilDeligneOf i σ ρ' v V' → IsComplexWeilDeligneOf i σ τ v U → ∃ T, IsWeilDeligneTensor V V' T ∧ U.par = T.par
def DualIsContragredient : Prop := IsPair i σ (dual ρ) (dualI A) ∧ (∀ e h, Weights i ρ e h → Weights i (dual ρ) e (h.map Neg.neg)) ∧
  ∀ w, PureOf i σ ρ w → PureOf i σ (dual ρ) (-w) ∧ ∀ v V U, IsComplexWeilDeligneOf i σ ρ v V → IsComplexWeilDeligneOf i σ (dual ρ) v U → ∃ T, IsWeilDeligneDual V T ∧ U.par = T.par
def Twist : Prop := (∀ χ : Rep F ℓ 1, IsGeometric χ → ∃ η : Hecke F, Corresponds i σ χ (isobaricOfHecke η) ∧ ∃ τ : Rep F ℓ n, (∀ g, (τ g).val = (χ g).val 0 0 • (ρ g).val) ∧
    IsPair i σ τ (twI η A) ∧ ∀ w w', PureOf i σ ρ w → PureOf i σ χ w' → PureOf i σ τ (w + w')) ∧
  ∀ j : ℤ, ∃ τ : Rep F ℓ n, (∀ g, (τ g).val = tateCharacter F ℓ j g • (ρ g).val) ∧ IsPair i σ τ (A.map (normTwist (-j))) ∧ ∀ w, PureOf i σ ρ w → PureOf i σ τ (w + 2 * j)
def Restriction : Prop := ∀ (K : Fld) [NumberField K] (j : Qb ≃ₐ[K] AlgebraicClosure K) (h : F ≤ K), (∃ res, IsRestriction h res) ∧ ∀ res, IsRestriction h res →
  IsGeometric (ρ.comp res) ∧ (∀ B, IsPair j σ (ρ.comp res) B ↔ Transfer.IsBaseChange h A B) ∧ (∀ e a, Weights i ρ e a → Weights j (ρ.comp res) e a) ∧
  ∀ u, PureOf i σ ρ u → PureOf j σ (ρ.comp res) u ∧ ∀ v w V U, PlaceLiesOver₆ h v w → IsComplexWeilDeligneOf i σ ρ v V → IsComplexWeilDeligneOf j σ (ρ.comp res) w U →
    ∃ T : ComplexWeilDeligne (ptV K w) n, IsWeilDeligneRestriction (mv (ptV F v) (ptV K w)) V T ∧ U.par = T.par
def Induction : Prop := ∀ (k : Fld) [NumberField k] (j : Qb ≃ₐ[k] AlgebraicClosure k) (h : k ≤ F), (∃ res, IsRestriction h res) ∧ ∀ res, IsRestriction h res →
  (∃ (m : ℕ) (τ : Rep k ℓ m), IsInduced res ρ τ) ∧ ∀ (m : ℕ) (τ : Rep k ℓ m), IsInduced res ρ τ → m = n * k.relfinrank F ∧ IsGeometric τ ∧
    (∀ B, IsPair j σ τ B ↔ Transfer.IsInduction h A B) ∧
    (∀ (e : Qb →+* PadicAlgCl ℓ) (a : Emb k F → Multiset ℤ), (∀ t, Weights i ρ (e.comp ((t.out : GQ) : Qb →+* Qb)) (a t)) → Weights j τ e (∑ᶠ t, a t)) ∧
    ∀ u, PureOf i σ ρ u → PureOf j σ τ u ∧
      ∀ v U (V : ∀ w, ComplexWeilDeligne (ptV F w) n), (∀ w, IsComplexWeilDeligneOf i σ ρ w (V w)) → IsComplexWeilDeligneOf j σ τ v U → U.par = indFin h (fun w => (V w).par) v
def Composite : Prop := ∀ (m : ℕ) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ), IsAlgebraic r →
  ∃ τ : Rep F ℓ m, (∀ g, GeneralLinearGroup.map σ.toRingHom (τ g) = r (GeneralLinearGroup.map σ.toRingHom (ρ g))) ∧ IsGeometric τ ∧
    (∀ Y, IsPair i σ τ Y ↔ IsLift r A Y) ∧
    (∀ e (a : Fin n → ℤ) h, Weights i ρ e (Finset.univ.val.map a) → Weights i τ e h →
      ∀ (z : ℂˣ) g, g.val = diagonal (fun b => (z : ℂ) ^ a b) → (r g).val.trace = (h.map fun b => (z : ℂ) ^ b).sum) ∧
    ∀ w d, PureOf i σ ρ w → HasDegree r d → PureOf i σ τ (d * w) ∧ ∀ v V U, IsComplexWeilDeligneOf i σ ρ v V → IsComplexWeilDeligneOf i σ τ v U → ∃ T, IsWeilDeligneComposite r V T ∧ U.par = T.par
end

def Existence : Prop := ∀ (F : Fld) [NumberField F] (i : Qb ≃ₐ[F] AlgebraicClosure F) (ℓ n : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (ρ : Rep F ℓ n),
  IsGeometric ρ → (∃! A, IsPair i σ ρ A) ∧ ∀ A, IsPair i σ ρ A ↔ MainClauses.ArithmeticGeometry.Matches σ ρ A

def Operations : Prop := ∀ (F : Fld) [NumberField F] (i : Qb ≃ₐ[F] AlgebraicClosure F) (ℓ n : ℕ) [Fact ℓ.Prime] σ (ρ : Rep F ℓ n) A, IsPair i σ ρ A →
  ReciprocityDirectSums i σ ρ A ∧ Subquotient i σ ρ A ∧ Tensor i σ ρ A ∧ DualIsContragredient i σ ρ A ∧ Twist i σ ρ A ∧ Restriction i σ ρ A ∧ Induction i σ ρ A ∧ Composite i σ ρ A

def Result : Prop := Words ∧ MainClauses.ArithmeticGeometry.FunctorialOperations.ExactOperations ∧ MainClauses.ArithmeticGeometry.FunctorialOperations.ExactLifts ∧ Growth.Exponents ∧ Growth.AllSums ∧ Existence ∧ Operations

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
