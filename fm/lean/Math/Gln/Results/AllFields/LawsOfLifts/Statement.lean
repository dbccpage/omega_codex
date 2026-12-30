import Gln.Results.AllFields.BlockLifts.Statement
import Gln.Results.AllFields.TensorInduction.Statement
import Gln.Results.AllFields.LHomomorphisms.Statement
import Gln.Results.AllFields.WeilDeligneOperations.SubquotientsStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CentralCharacter02

set_option autoImplicit false

open NumberField Filter Matrix Complex Kronecker
open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.LawsOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob dualI twI satI)
open BlockLifts (Splitting IsBlockEmbedding ForSplit)
open Rest.Hom (Over)
open Rest.TensorInduction₂ (IsTensorInduction IsTensorInduced)
open Rest.WeilDeligneOperations₂ (IsWeilDeligneSum)

section
variable {k : Fld} {s m : ℕ} {E : Fin s → Fld} {n n' : Fin s → ℕ} (r : ComplexLGroup k E n →* GL (Fin m) ℂ)
variable (k E) in
def entrywise (u : ∀ i, GL (Fin (n i)) ℂ →* GL (Fin (n' i)) ℂ) : ComplexLGroup k E n →* ComplexLGroup k E n' where
  toFun a := ⟨fun i t => u i (a.left i t), a.right⟩
  map_one' := SemidirectProduct.ext (funext₂ fun i _ => map_one (u i)) rfl
  map_mul' _ _ := SemidirectProduct.ext (funext₂ fun i _ => map_mul (u i) _ _) rfl
def HasDegrees (d : Fin s → ℤ) : Prop := ∀ (z : Fin s → ℂˣ) (a : ComplexDualGroup k E n), (∀ i t, (a i t).val = (z i : ℂ) • 1) → (r ⟨a, 1⟩).val = (∏ i, (z i : ℂ) ^ d i) • 1
def IsShapiro {K : Fld} (r' : ComplexLGroup K E n →* GL (Fin m) ℂ) (u : ComplexLGroup k E n →* ComplexLGroup k (fun _ : Fin 1 => K) fun _ => m) : Prop := (∀ a, (u a).right = a.right) ∧
  ∀ a (a' : ComplexLGroup K E n), (a.right : GQ) = a'.right → (∀ i (t : Gal k) (t' : Gal K), (t : GQ) = t' → a.left i t = a'.left i t') → (u a).left 0 (1 : Gal k) = r' a'
variable [NumberField k] [∀ i, NumberField (E i)] (h : ∀ i, k ≤ E i) (A : ∀ i, Isob (E i))
def IsLiftAlongRepresentation (Y : Isob k) : Prop := (∀ i, AutomorphicTensorProduct.rank (A i) = n i) ∧ ∀ S : Splitting k A n, IsComplexLift S.f S.x (r.comp S.β) Y
def IsTransferAlongLHomomorphism {s' : ℕ} {E' : Fin s' → Fld} [∀ j, NumberField (E' j)] {n' : Fin s' → ℕ} (u : ComplexLGroup k E n →* ComplexLGroup k E' n') (B : ∀ j, Isob (E' j)) : Prop :=
  (∀ i, AutomorphicTensorProduct.rank (A i) = n i) ∧ ∀ S : Splitting k A n, IsTransfer S.f S.x (u.comp S.β) B
def IsSatake (v : AutomorphicTensorProduct.Pl k) (a : ComplexLGroup k E n) : Prop := (a.right : GQ) ∈ WW k (ptV k v).P ∧ deg k (ptV k v).P a.right = -1 ∧
  ∀ i (t : Gal k) w, (ptV (E i) w).P = (t : GQ)⁻¹ • (ptV k v).P → ((a ^ AutomorphicTensorProduct.fd (h i) w).left i t).val.charpoly.roots = satI (A i) w
end

def AlmostAll : Prop := ForFamilies fun k _ s E _ h =>
  (∀ f (x : Fin s → ℝ) m (r : _ →* GL (Fin m) ℂ) Y, (∀ i, AutomorphicTensorProduct.Unit (f i)) → IsAlgebraicLGroupRep r → (IsLiftAlongRepresentation r (fun i => (f i).map (normTwist (x i))) Y ↔ IsComplexLift (k := k) (E := E) f x r Y)) ∧
  ∀ (A : ∀ i, Isob (E i)) n, (∀ i, AutomorphicTensorProduct.rank (A i) = n i) →
    (∀ᶠ v in cofinite, (∀ (S : Splitting k A n) l g, deg k (ptV k v).P g.1 = -1 → IsSatake h A v (S.β (normTwistFinite S.x l v g))) ∧ (∃ a : ComplexLGroup k E n, IsSatake h A v a) ∧
      ∀ g : Gal k, (g : GQ) ∈ WW k (ptV k v).P → deg k (ptV k v).P g = -1 → ∃ a : ComplexLGroup k E n, a.right = g ∧ IsSatake h A v a) ∧
    ∀ m (r : ComplexLGroup k E n →* GL (Fin m) ℂ), IsAlgebraicLGroupRep r → (∃! Y, IsLiftAlongRepresentation r A Y) ∧ ∀ Y,
      (IsLiftAlongRepresentation r A Y → AutomorphicTensorProduct.rank Y = m ∧ ∀ᶠ v in cofinite, ∀ a, IsSatake h A v a → (r a).val.charpoly.roots = satI Y v) ∧
      ((∀ᶠ v in cofinite, ∃ a, IsSatake h A v a ∧ (r a).val.charpoly.roots = satI Y v) → IsLiftAlongRepresentation r A Y)

def Transfers : Prop := ForFamilies fun k _ _ E _ h => Over k fun E' _ h' => ∀ (A : ∀ i, Isob (E i)) n n' (u : ComplexLGroup k E n →* ComplexLGroup k E' n'), (∀ i, AutomorphicTensorProduct.rank (A i) = n i) → IsLHomomorphism u →
  (∃! B, IsTransferAlongLHomomorphism A u B) ∧ ∀ B, ((∀ᶠ v in cofinite, ∃ a, IsSatake h A v a ∧ IsSatake h' B v (u a)) → IsTransferAlongLHomomorphism A u B) ∧
    (IsTransferAlongLHomomorphism A u B → (∀ j, AutomorphicTensorProduct.rank (B j) = n' j) ∧ (∀ᶠ v in cofinite, ∀ a, IsSatake h A v a → IsSatake h' B v (u a)) ∧
      (∀ m (r : _ →* GL (Fin m) ℂ) Y, IsAlgebraicLGroupRep r → (IsLiftAlongRepresentation (r.comp u) A Y ↔ IsLiftAlongRepresentation r B Y)) ∧
      Over k fun E'' _ _ => ∀ n'' (w : _ →* ComplexLGroup k E'' n'') C, IsLHomomorphism w → (IsTransferAlongLHomomorphism A (w.comp u) C ↔ IsTransferAlongLHomomorphism B w C))

def Operations : Prop := ForFamilies fun k _ _ E _ _ => ∀ (A : ∀ i, Isob (E i)) n,
  (∀ m (r : ComplexLGroup k E n →* GL (Fin m) ℂ) Y, IsAlgebraicLGroupRep r → IsLiftAlongRepresentation r A Y → IsAlgebraicLGroupRep (dual r) ∧ IsLiftAlongRepresentation (dual r) A (dualI Y) ∧
    (∀ l (r' : GL (Fin m) ℂ →* GL (Fin l) ℂ), FunctorialOperations.IsAlgebraic r' → IsAlgebraicLGroupRep (r'.comp r) ∧ ∀ Z, IsLift r' Y Z ↔ IsLiftAlongRepresentation (r'.comp r) A Z) ∧
    ∀ m' (r' : ComplexLGroup k E n →* GL (Fin m') ℂ) Y', IsAlgebraicLGroupRep r' → IsLiftAlongRepresentation r' A Y' →
      (∃ t, IsTensor r r' t) ∧ (∃ t : _ →* GL (Fin (m + m')) ℂ, IsAlgebraicLGroupRep t ∧ ∀ g, (t g).val.charpoly = (r g).val.charpoly * (r' g).val.charpoly) ∧
      (∀ t, IsTensor r r' t → IsAlgebraicLGroupRep t ∧ ∀ Z, IsLiftAlongRepresentation t A Z ↔ IsProduct Y Y' Z) ∧
      ∀ l (t : _ →* GL (Fin l) ℂ), IsAlgebraicLGroupRep t → (∀ g, (t g).val.charpoly = (r g).val.charpoly * (r' g).val.charpoly) → IsLiftAlongRepresentation t A (Y + Y')) ∧
  ∀ (n' : _ → ℕ) (u : ∀ i, GL (Fin (n i)) ℂ →* GL (Fin (n' i)) ℂ), (∀ i, AutomorphicTensorProduct.rank (A i) = n i ∧ FunctorialOperations.IsAlgebraic (u i)) →
    IsLHomomorphism (entrywise k E u) ∧ ∀ A', IsTransferAlongLHomomorphism A (entrywise k E u) A' ↔ ∀ i, IsLift (u i) (A i) (A' i)

def Induction : Prop := ForFamilies fun k _ _ E _ h => ∀ (A : ∀ i, Isob (E i)) n m (ι : ComplexLGroup k E n →* GL (Fin m) ℂ) i X, (∀ i, AutomorphicTensorProduct.rank (A i) = n i) → IsInducedStandard ι i →
  (IsLiftAlongRepresentation ι A X ↔ Transfer.IsInduction (h i) (A i) X) ∧
  (Transfer.IsInduction (h i) (A i) X → ∀ l (r : GL (Fin m) ℂ →* GL (Fin l) ℂ) Z, FunctorialOperations.IsAlgebraic r → (IsLift r X Z ↔ IsLiftAlongRepresentation (r.comp ι) A Z))

def Stages : Prop := ForFamilies fun K _ _ E _ _ => ∀ (k : Fld) [NumberField k] (h : k ≤ K) n m (r' : ComplexLGroup K E n →* GL (Fin m) ℂ), IsAlgebraicLGroupRep r' →
  (∃ u : ComplexLGroup k E n →* _, IsShapiro r' u) ∧ ∀ u : ComplexLGroup k E n →* _, IsShapiro r' u → IsLHomomorphism u ∧ ∀ A Y, (IsTransferAlongLHomomorphism A u (fun _ => Y) ↔ IsLiftAlongRepresentation r' A Y) ∧
    ∀ l (ι : _ →* GL (Fin l) ℂ) Z, IsLiftAlongRepresentation r' A Y → IsInducedStandard ι 0 → (IsLiftAlongRepresentation (ι.comp u) A Z ↔ Transfer.IsInduction h Y Z)

def Blocks : Prop := (ForFamilies fun k _ s E _ _ => ∀ (t : ℕ) (p : Fin t → Fin s) n' n (β : ComplexLGroup k (fun j => E (p j)) n' →* ComplexLGroup k E n) (A : ∀ j, Isob (E (p j))),
    IsBlockEmbedding p β → (∀ j, AutomorphicTensorProduct.rank (A j) = n' j) → IsLHomomorphism β ∧ IsTransferAlongLHomomorphism A β (∑ j, Pi.single (p j) (A j)) ∧
      ∀ m (r : _ →* GL (Fin m) ℂ) Y, IsAlgebraicLGroupRep r → (IsLiftAlongRepresentation (r.comp β) A Y ↔ IsLiftAlongRepresentation r (∑ j, Pi.single (p j) (A j)) Y)) ∧
  ∀ (k : Fld) [NumberField k] (s N m : ℕ) n (β : ComplexLGroup k (fun _ : Fin s => k) n →* GL (Fin N) ℂ) (A : Fin s → Isob k) (r : GL (Fin N) ℂ →* GL (Fin m) ℂ) Y,
    IsStandard β → (∀ i, AutomorphicTensorProduct.rank (A i) = n i) → FunctorialOperations.IsAlgebraic r → (IsLiftAlongRepresentation (r.comp β) A Y ↔ IsLift r (∑ i, A i) Y)

def IsBranching {n n' m c : ℕ} (r : GL (Fin (n + n')) ℂ →* GL (Fin m) ℂ) {p q : Fin c → ℕ} (a : ∀ j, GL (Fin n) ℂ →* GL (Fin (p j)) ℂ) (b : ∀ j, GL (Fin n') ℂ →* GL (Fin (q j)) ℂ) : Prop :=
  (∀ j, FunctorialOperations.IsAlgebraic (a j) ∧ FunctorialOperations.IsAlgebraic (b j)) ∧
  ∀ g g' G, G.val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks g.val 0 0 g'.val) → (r G).val.charpoly = ∏ j, ((a j g).val ⊗ₖ (b j g').val).charpoly

def Branching : Prop := ∀ (n n' m : ℕ) (r : GL (Fin (n + n')) ℂ →* GL (Fin m) ℂ), FunctorialOperations.IsAlgebraic r → (∃ (c : ℕ) (p q : Fin c → ℕ) (a : _) (b : _), IsBranching r (p := p) (q := q) a b) ∧
  ∀ (c : ℕ) (p q : Fin c → ℕ) a b, IsBranching r (p := p) (q := q) a b → ∀ (k : Fld) [NumberField k] (A A' : Isob k) (X X' Z : Fin c → Isob k), AutomorphicTensorProduct.rank A = n → AutomorphicTensorProduct.rank A' = n' →
    (∀ j, IsLift (a j) A (X j) ∧ IsLift (b j) A' (X' j) ∧ IsProduct (X j) (X' j) (Z j)) → IsLift r (A + A') (∑ j, Z j)

def IsLiftAlongRepWith (P : ∀ {n m : ℕ}, (GL (Fin n) ℂ →* GL (Fin m) ℂ) → Prop) {k : Fld} [NumberField k] (A Y : Isob k) : Prop :=
  ∃ (m : ℕ) (r : GL (Fin (AutomorphicTensorProduct.rank A)) ℂ →* GL (Fin m) ℂ), P r ∧ IsLift r A Y

def IsExponential (P : ℕ → ∀ {n m : ℕ}, (GL (Fin n) ℂ →* GL (Fin m) ℂ) → Prop) : Prop := ∀ (k : Fld) [NumberField k] (d : ℕ) (A : Isob k), (∃! Y, IsLiftAlongRepWith (P d) A Y) ∧
  ∀ (A' : Isob k) (X X' Z : ℕ → Isob k), (∀ j, IsLiftAlongRepWith (P j) A (X j) ∧ IsLiftAlongRepWith (P j) A' (X' j) ∧ IsProduct (X j) (X' (d - j)) (Z j)) →
    IsLiftAlongRepWith (P d) (A + A') (∑ j ∈ Finset.range (d + 1), Z j)

def Powers : Prop := (IsExponential fun d _ _ => IsSymmetricPower d) ∧ (IsExponential fun d _ _ => IsExteriorPower d) ∧
  ∀ (k : Fld) [NumberField k] (A : Isob k), (∃! Y, IsLiftAlongRepWith IsAdjoint A Y) ∧ ∀ A' X X' Z : Isob k, A ≠ 0 → A' ≠ 0 → IsLiftAlongRepWith IsAdjoint A X → IsLiftAlongRepWith IsAdjoint A' X' →
    IsProduct A (dualI A') Z → IsLiftAlongRepWith IsAdjoint (A + A') (normPower k 0 ::ₘ (X + X' + Z + dualI Z))

def IsSumOf {G : Type} [Group G] {m c : ℕ} (r : G →* GL (Fin m) ℂ) {p : Fin c → ℕ} (a : ∀ j, G →* GL (Fin (p j)) ℂ) : Prop := ∀ g, (r g).val.charpoly = ∏ j, (a j g).val.charpoly

def Twists : Prop := ∀ (n m : ℕ) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ), FunctorialOperations.IsAlgebraic r →
  (∃ (c : ℕ) (p : Fin c → ℕ) (a : _) (d : Fin c → ℤ), IsSumOf r (p := p) a ∧ ∀ j, FunctorialOperations.IsAlgebraic (a j) ∧ HasDegree (a j) (d j)) ∧
  ∀ (c : ℕ) (p : Fin c → ℕ) a (d : Fin c → ℤ), IsSumOf r (p := p) a → (∀ j, FunctorialOperations.IsAlgebraic (a j) ∧ HasDegree (a j) (d j)) →
    ∀ (k : Fld) [NumberField k] (A : Isob k) (X : Fin c → Isob k), AutomorphicTensorProduct.rank A = n → (∀ j, IsLift (a j) A (X j)) →
      (∀ η : Hecke k, IsLift r (twI η A) (∑ j, twI (η.pow (d j)) (X j))) ∧ ∀ z : ℂ, IsLift r (A.map (normTwist z)) (∑ j, (X j).map (normTwist (d j * z)))

def LiftsRespectTwists : Prop := ForFamilies fun k _ s E _ h => (∀ (ξ : Hecke k) i, ∃ η : Hecke (E i), Transfer.IsBaseChange (h i) (isobaricOfHecke ξ) (isobaricOfHecke η)) ∧
  (∀ (ξ : Fin s → Hecke k) (d : Fin s → ℤ), ∃ ζ : Hecke k, ζ.χ = ∏ i, (ξ i).χ ^ d i) ∧ ∀ n m (r : ComplexLGroup k E n →* GL (Fin m) ℂ), IsAlgebraicLGroupRep r →
  (∃ (c : ℕ) (p : Fin c → ℕ) (a : _) (d : Fin c → Fin s → ℤ), IsSumOf r (p := p) a ∧ ∀ j, IsAlgebraicLGroupRep (a j) ∧ HasDegrees (a j) (d j)) ∧
  ∀ (c : ℕ) (p : Fin c → ℕ) a (d : Fin c → Fin s → ℤ), IsSumOf r (p := p) a → (∀ j, IsAlgebraicLGroupRep (a j) ∧ HasDegrees (a j) (d j)) →
    ∀ A (X : Fin c → Isob k), (∀ i, AutomorphicTensorProduct.rank (A i) = n i) → (∀ j, IsLiftAlongRepresentation (a j) A (X j)) →
      (∀ (ξ : Fin s → Hecke k) (η : ∀ i, Hecke (E i)) (ζ : Fin c → Hecke k), (∀ i, Transfer.IsBaseChange (h i) (isobaricOfHecke (ξ i)) (isobaricOfHecke (η i))) → (∀ j, (ζ j).χ = ∏ i, (ξ i).χ ^ d j i) →
        IsLiftAlongRepresentation r (fun i => twI (η i) (A i)) (∑ j, twI (ζ j) (X j))) ∧
      ∀ z : Fin s → ℂ, IsLiftAlongRepresentation r (fun i => (A i).map (normTwist (z i))) (∑ j, (X j).map (normTwist (∑ i, d j i * z i)))

def TensorLifts : Prop := (ForFamilies fun k _ _ E _ _ => ∀ A n m (r : ComplexLGroup k E n →* GL (Fin m) ℂ) i ε Y, (∀ i, AutomorphicTensorProduct.rank (A i) = n i) → IsAsai r i ε → (IsLiftAlongRepresentation r A Y ↔ IsTensorInduction k ε (A i) Y)) ∧
  Transfer.ForAll fun k K _ _ h => ∀ ε (B : Isob K) Y, IsTensorInduction k ε B Y →
    IsTensorInduction k ε (dualI B) (dualI Y) ∧ ∀ η : Hecke K, IsTensorInduction k ε (twI η B) (twI (BaseChangeAndInduction.CharacterGammaInduction.rs h η) Y)

def IsAsaiInduced {H G R : Type} [Group H] [Group G] [Field R] {n m : ℕ} (res : H →* G) (ε : ℤˣ) (τ : H →* GL (Fin n) R) (T : G →* GL (Fin m) R) : Prop :=
  ∃ T₀, IsTensorInduced res τ T₀ ∧ ∀ g, (T g).val = (if g ∈ res.range then 1 else ((ε : ℤ) : R)) • (T₀ g).val

section
variable {F : Fld} [NumberField F] (i : Qb ≃ₐ[F] AlgebraicClosure F) {ℓ n : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (ρ : FunctorialOperations.Rep F ℓ n) (A : Isob F)
abbrev HasWeight (w : ℤ) : Prop := IsExact σ (ρ.comp i.autCongr.toMonoidHom) A fun _ => w
def HasFactors : Prop := IsFiniteFactors σ (ρ.comp i.autCongr.toMonoidHom) (localLFactorInv A) (localEpsilonFactor A) ∧
  ∀ w : ℤ, HasWeight i σ ρ A w → ∃ D D' Λ Λ', let m := A.count (normPower F (-(w / 2)))
    IsTateMultiplicity ρ w m ∧ IsFunctionalEquation σ (ρ.comp i.autCongr.toMonoidHom) w m D D' Λ Λ' ∧
    D.linv = localLFactorInv A ∧ D.eps = localEpsilonFactor A ∧ (∀ z, (D.gamma w z)⁻¹ = inverseArchimedeanLFactor A z) ∧ D.epsilon w = epsilon A ∧ IsEntireCompletedLFunction A (-(w / 2)) (Multiset.replicate m 0) Λ
def DirectSum : Prop := ∀ (n' : ℕ) (ρ' : FunctorialOperations.Rep F ℓ n') B, Corresponds i σ ρ' B →
  ∃ τ, Rest.WeilDeligneOperations₂.IsSum ρ ρ' τ ∧ Corresponds i σ τ (A + B) ∧
    (∀ v V V' U, IsComplexWeilDeligneOf i σ ρ v V → IsComplexWeilDeligneOf i σ ρ' v V' → IsComplexWeilDeligneOf i σ τ v U → ∃ T, IsWeilDeligneSum V V' T ∧ U.Iso T) ∧ ∀ e a a', Weights i ρ e a → Weights i ρ' e a' → Weights i τ e (a + a')
def TensorInduction : Prop := ∀ (k : Fld) [NumberField k] (c : Qb ≃ₐ[k] AlgebraicClosure k) (h : k ≤ F) res (ε : ℤˣ), IsRestriction h res → ε = 1 ∨ k.relfinrank F = 2 →
  (∃ (m : ℕ) (T : FunctorialOperations.Rep k ℓ m), IsAsaiInduced res ε ρ T) ∧ ∀ (m : ℕ) (T : FunctorialOperations.Rep k ℓ m), IsAsaiInduced res ε ρ T → m = n ^ k.relfinrank F ∧
    (∀ Y, (Corresponds c σ T Y ↔ IsTensorInduction k ε A Y) ∧ (IsTensorInduction k ε A Y → HasFactors c σ T Y ∧ ∀ w, HasWeight i σ ρ A w → HasWeight c σ T Y (k.relfinrank F * w))) ∧
    ∀ (e : Qb →+* PadicAlgCl ℓ) (a : Emb k F → Fin n → ℤ), (∀ t, Weights i ρ (e.comp ((t.out : GQ) : Qb →+* Qb)) (Finset.univ.val.map (a t))) →
      Weights c T e (∑ᶠ p : Emb k F → Fin n, {∑ᶠ t, a t (p t)})
def CompositeFactors : Prop := ∀ (m : ℕ) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) (τ : FunctorialOperations.Rep F ℓ m) Y, FunctorialOperations.IsAlgebraic r →
  (∀ g, GeneralLinearGroup.map σ.toRingHom (τ g) = r (GeneralLinearGroup.map σ.toRingHom (ρ g))) → IsLift r A Y → HasFactors i σ τ Y ∧
    ∀ v V T, IsComplexWeilDeligneOf i σ ρ v V → IsWeilDeligneComposite r V T → localLFactorInv Y v = T.InverseLFactor₂ ∧ localEpsilonFactor Y v = WeilDeligneRep₂.eps (ptV F v) T (psi (ptV F v))
end

def Factors : Prop := ForAdic fun {k} _ {s} {ℓ} _ {E} _ c j σ => ∀ A n (ρ : Admissible (PadicAlgCl ℓ) k E n) m (r : ComplexLGroup k E n →* GL (Fin m) ℂ) Y, IsAttached j σ ρ A → IsAlgebraicLGroupRep r →
  (Corresponds c σ (composite c σ ρ r) Y ↔ IsLiftAlongRepresentation r A Y) ∧ (IsLiftAlongRepresentation r A Y → HasFactors c σ (composite c σ ρ r) Y ∧
    ∀ τ (w d : Fin s → ℤ), HasEntries j ρ τ → (∀ i, HasWeight (j i) σ (τ i) (A i) (w i)) → HasDegrees r d → HasWeight c σ (composite c σ ρ r) Y (∑ i, d i * w i))

def AdicTransfers : Prop := ForAdic fun {k} _ _ {ℓ} _ {E} _ _ j σ => Over k fun E' _ _ => ∀ A n n' (ρ : Admissible (PadicAlgCl ℓ) k E n) (u : _ →* ComplexLGroup k E' n') j', IsAttached j σ ρ A → IsLHomomorphism u →
  ∃ ρ' : Admissible (PadicAlgCl ℓ) k E' n', (∀ g, toComplex σ.toRingHom (ρ'.1 g) = u (toComplex σ.toRingHom (ρ.1 g))) ∧ ∀ B, IsAttached j' σ ρ' B ↔ IsTransferAlongLHomomorphism A u B

def Conjugation : Prop := ForSplit fun {k} _ _ _ _ _ _ _ σ _ _ S ρ => ∀ (l : Lift.Parameters k S.f) (w : RP k),
  ∃ a : ComplexLGroup .., a.right = 1 ∧ toComplex σ.toRingHom (ρ.1 (l.J w).right) = a * S.β (compact (l.J w) * central S.x (Real.pi * I)) * a⁻¹

def Laws : Prop := AlmostAll ∧ Transfers ∧ Operations ∧ Induction ∧ Stages ∧ Blocks ∧ Branching ∧ Powers ∧ Twists ∧ LiftsRespectTwists ∧ TensorLifts ∧
  ForPairs DirectSum ∧ ForPairs TensorInduction ∧ ForPairs CompositeFactors ∧ Factors ∧ AdicTransfers ∧ Conjugation

def Result : Prop := Laws ∧ Rest.Hom.Result ∧ Rest.TensorInduction₂.Result ∧ Rest.WeilDeligneOperations₂.WeilDeligneOperationsAwayFromEll

end SectionsAndComplements.Close.LawsOfLifts
