import Gln.Results.Clauses.AutomorphicForms.Functoriality.PropertiesStatement

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob dualI twI)
open BaseChangeAndInduction (cjI ov)

section
variable (R : Type) [Field R] (k : Fld) {s : ℕ} (E : Fin s → Fld) (n : Fin s → ℕ)
abbrev DualOver : Type := ∀ i, Emb k (E i) → GL (Fin (n i)) R
def permuteOver : Gal k →* MulAut (DualOver R k E n) where
  toFun σ := ⟨⟨fun U i x => U i (σ⁻¹ • x), fun U i x => U i (σ • x), fun U => by funext i x; simp, fun U => by funext i x; simp⟩, fun _ _ => rfl⟩
  map_one' := by ext U i x; simp
  map_mul' _ _ := by ext U i x; simp [mul_smul]
abbrev LGroupOver : Type := DualOver R k E n ⋊[permuteOver R k E n] Gal k
abbrev Admissible : Type := {ρ : Gal k →* LGroupOver R k E n // ∀ g, (ρ g).right = g}
variable {R k E n} {m : ℕ} (r : ComplexLGroup k E n →* GL (Fin m) ℂ)
def IsConjugate (ρ ρ' : Admissible R k E n) : Prop := ∃ a : LGroupOver R k E n, a.right = 1 ∧ ∀ g, ρ'.1 g = a * ρ.1 g * a⁻¹
def toComplex (σ : R →+* ℂ) : LGroupOver R k E n →* ComplexLGroup k E n where
  toFun a := ⟨fun i t => GeneralLinearGroup.map σ (a.left i t), a.right⟩
  map_one' := SemidirectProduct.ext (funext₂ fun _ _ => map_one (GeneralLinearGroup.map σ)) rfl
  map_mul' _ _ := SemidirectProduct.ext (funext₂ fun _ _ => map_mul (GeneralLinearGroup.map σ) _ _) rfl
def IsAlgebraicLGroupRep : Prop := (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k, (g : GQ) ∈ Gal N → r ⟨1, g⟩ = 1) ∧
  ∀ p q, (fun a : ComplexDualGroup k E n => (r ⟨a, 1⟩).val p q) ∈ Algebra.adjoin ℂ {φ | ∃ i t b c, (φ = fun a : ComplexDualGroup k E n => (a i t).val b c) ∨ φ = fun a => (a i t)⁻¹.val b c}
variable (i : Fin s)
def IsInducedStandard : Prop := ∃ e : Emb k (E i) × Fin (n i) ≃ Fin m, ∀ a t u p q, (r a).val (e (t, p)) (e (u, q)) = if a.right • u = t then (a.left i t).val p q else 0
def IsAsai (ε : ℤˣ) : Prop := ∃ e : (Emb k (E i) → Fin (n i)) ≃ Fin m, ∀ a p q,
  (r a).val (e p) (e q) = (if (a.right : GQ) ∈ Gal (E i) then 1 else ((ε : ℤ) : ℂ)) * ∏ᶠ t, (a.left i t).val (p t) (q (a.right⁻¹ • t))
end

def ForFamilies (P : ∀ (k : Fld) [NumberField k] {s : ℕ} (E : Fin s → Fld) [∀ i, NumberField (E i)], (∀ i, k ≤ E i) → Prop) : Prop :=
  ∀ (k : Fld) [NumberField k] (s : ℕ) (E : Fin s → Fld) [∀ i, NumberField (E i)] (h : ∀ i, k ≤ E i), P k E h

def Algebraic : Prop := ForFamilies fun k _ _ E _ _ => ∀ n m (r : ComplexLGroup k E n →* GL (Fin m) ℂ), IsAlgebraicLGroupRep r ↔ IsHolomorphic r

def Representations : Prop := ForFamilies fun k _ _ E _ _ => ∀ n i, let d := k.relfinrank (E i)
  (∃ r : ComplexLGroup k E n →* GL (Fin (n i * d)) ℂ, IsInducedStandard r i) ∧ (∀ ε, ε = 1 ∨ d = 2 → ∃ r : ComplexLGroup k E n →* GL (Fin (n i ^ d)) ℂ, IsAsai r i ε) ∧
  ∀ m (r : ComplexLGroup k E n →* GL (Fin m) ℂ),
    (IsInducedStandard r i → m = n i * d ∧ IsAlgebraicLGroupRep r ∧ (∀ x z, (r (central x z)).val = exp (z * x i) • 1) ∧
      ∀ a, (r a).val.trace = ∑ᶠ t, if a.right • t = t then (a.left i t).val.trace else 0) ∧
    ∀ ε, IsAsai r i ε → m = n i ^ d ∧ IsAlgebraicLGroupRep r ∧ (∀ x z, (r (central x z)).val = exp (z * (d * x i : ℝ)) • 1) ∧ ∀ a,
      ((∀ t : Emb k (E i), a.right • t = t) → (r a).val.trace = ∏ᶠ t, (a.left i t).val.trace) ∧
      (d = 2 → (a.right : GQ) ∉ Gal (E i) → (r a).val.trace = (ε : ℤ) * ((a * a).left i (1 : Gal k)).val.trace)

def gal {F : Fld} (c : Qb ≃ₐ[F] AlgebraicClosure F) : Gal(AlgebraicClosure F/F) ≃* Gal F := c.autCongr.symm.trans F.fixingSubgroupEquiv.symm

section
variable {k : Fld} [NumberField k] {s m ℓ : ℕ} [Fact ℓ.Prime] {E : Fin s → Fld} [∀ i, NumberField (E i)] {n : Fin s → ℕ}
  (c : Qb ≃ₐ[k] AlgebraicClosure k) (j : ∀ i, Qb ≃ₐ[E i] AlgebraicClosure (E i)) (σ : PadicAlgCl ℓ ≃+* ℂ) (ρ : Admissible (PadicAlgCl ℓ) k E n)
def HasEntries (τ : ∀ i, Rep (E i) ℓ (n i)) : Prop := ∀ i g (γ : Gal k), (γ : GQ) = gal (j i) g → τ i g = (ρ.1 γ).left i (1 : Gal k)
def composite (r : ComplexLGroup k E n →* GL (Fin m) ℂ) : Rep k ℓ m :=
  (GeneralLinearGroup.map σ.symm.toRingHom).comp (r.comp ((toComplex σ.toRingHom).comp (ρ.1.comp (gal c).toMonoidHom)))
def IsGeometricLGroupGaloisRep : Prop := ∀ m (r : ComplexLGroup k E n →* GL (Fin m) ℂ), IsAlgebraicLGroupRep r → IsGeometric (composite c σ ρ r) ∧ IsSemisimple (composite c σ ρ r)
def IsAttached (A : ∀ i, Isob (E i)) : Prop := ∃ τ, HasEntries j ρ τ ∧ ∀ i, Corresponds (j i) σ (τ i) (A i)
end

def ForAdic (P : ∀ {k : Fld} [NumberField k] {s ℓ : ℕ} [Fact ℓ.Prime] {E : Fin s → Fld} [∀ i, NumberField (E i)] (_ : Qb ≃ₐ[k] AlgebraicClosure k)
    (_ : ∀ i, Qb ≃ₐ[E i] AlgebraicClosure (E i)), (PadicAlgCl ℓ ≃+* ℂ) → Prop) : Prop :=
  ForFamilies fun k _ _ E _ _ => ∀ (ℓ : ℕ) [Fact ℓ.Prime] (c : Qb ≃ₐ[k] AlgebraicClosure k) (j : ∀ i, Qb ≃ₐ[E i] AlgebraicClosure (E i)) (σ : PadicAlgCl ℓ ≃+* ℂ), P c j σ

def Shapiro : Prop := ForAdic fun {k} _ _ {ℓ} _ {E} _ _ j _ => ∀ n, (∀ τ, ∃ ρ : Admissible (PadicAlgCl ℓ) k E n, HasEntries j ρ τ) ∧
  ∀ ρ : Admissible (PadicAlgCl ℓ) k E n, (∃! τ, HasEntries j ρ τ) ∧ ∀ τ, HasEntries j ρ τ → ((Continuous fun g => (ρ.1 g).left) ↔ ∀ i, Continuous (τ i)) ∧
    ∀ ρ' τ', HasEntries j ρ' τ' → (IsConjugate ρ ρ' ↔ ∀ i, ReciprocityAllWeights.GaloisAwayFromEll.Isomorphic (τ i) (τ' i))

def Geometric : Prop := ForAdic fun {k} _ _ {ℓ} _ {E} _ c j σ => ∀ n (ρ : Admissible (PadicAlgCl ℓ) k E n) τ, HasEntries j ρ τ →
  (IsGeometricLGroupGaloisRep c σ ρ ↔ ∀ i, IsGeometric (τ i) ∧ IsSemisimple (τ i))

def BuzzardGee : Prop := ForAdic fun {k} _ _ {ℓ} _ {E} _ c j σ => ∀ n,
  (∀ A : ∀ i, Isob (E i), (∀ i, IsLAlgebraic (A i) ∧ AutomorphicTensorProduct.rank (A i) = n i) → ∃ ρ : Admissible (PadicAlgCl ℓ) k E n, IsAttached j σ ρ A) ∧
  ∀ ρ : Admissible (PadicAlgCl ℓ) k E n, (IsGeometricLGroupGaloisRep c σ ρ → ∃! A, IsAttached j σ ρ A) ∧ ∀ A, IsAttached j σ ρ A →
    (Continuous fun g => (ρ.1 g).left) ∧ IsGeometricLGroupGaloisRep c σ ρ ∧ (∀ ρ', IsAttached j σ ρ' A ↔ IsConjugate ρ ρ') ∧
    ∀ m (r : ComplexLGroup k E n →* GL (Fin m) ℂ), IsAlgebraicLGroupRep r → ∃! Y, Corresponds c σ (composite c σ ρ r) Y

def ForAttached (P : ∀ {k : Fld} [NumberField k] {s ℓ : ℕ} [Fact ℓ.Prime] {E : Fin s → Fld} [∀ i, NumberField (E i)] (_ : Qb ≃ₐ[k] AlgebraicClosure k) (_ : PadicAlgCl ℓ ≃+* ℂ)
    (f : ∀ i, Isob (E i)) (_ : Fin s → ℝ), (Admissible (PadicAlgCl ℓ) k E fun i => AutomorphicTensorProduct.rank (f i)) → Prop) : Prop :=
  ForAdic fun c j σ => ∀ f (x : _ → ℝ) ρ, (∀ i, AutomorphicTensorProduct.Unit (f i)) → IsAttached j σ ρ (fun i => (f i).map (normTwist (x i))) → P c σ f x ρ

def Satake : Prop := ForAttached fun {k} _ _ _ _ _ _ _ σ f x ρ => ∀ᶠ v in cofinite, (∀ g : Gal k, (g : GQ) ∈ LocalInertiaGroup k (ptV k v).P → (ρ.1 g).left = 1) ∧
  ∀ l : Lift.Parameters k f, ∃ a : ComplexLGroup .., a.right = 1 ∧ ∀ g, toComplex σ.toRingHom (ρ.1 (l.fin v g).right) = a * normTwistFinite x l v g * a⁻¹

def Functorial : Prop := ForAttached fun c σ f x ρ => ∀ m (r : _ →* GL (Fin m) ℂ), IsAlgebraicLGroupRep r →
  (∀ Y, Corresponds c σ (composite c σ ρ r) Y ↔ IsComplexLift f x r Y) ∧ (IsIrreducible r → ∃ w : ℤ, ∀ z, (r (central x z)).val = exp (-(z * w / 2)) • 1) ∧
  ∀ (w : ℤ) Y, (∀ z, (r (central x z)).val = exp (-(z * w / 2)) • 1) → IsComplexLift f x r Y → IsExact σ ((composite c σ ρ r).comp c.autCongr.toMonoidHom) Y fun _ => w

def Serre : Prop := ForPairs fun {F} _ i _ _ _ σ ρ A => IsFiniteFactors σ (ρ.comp i.autCongr.toMonoidHom) (localLFactorInv A) (localEpsilonFactor A) ∧
  ∀ w : ℤ, IsExact σ (ρ.comp i.autCongr.toMonoidHom) A (fun _ => w) → ∃ D D' Λ Λ', let m := A.count (normPower F (-(w / 2)))
    IsTateMultiplicity ρ w m ∧ IsFunctionalEquation σ (ρ.comp i.autCongr.toMonoidHom) w m D D' Λ Λ' ∧
    D.linv = localLFactorInv A ∧ D.eps = localEpsilonFactor A ∧ (∀ z, (D.gamma w z)⁻¹ = inverseArchimedeanLFactor A z) ∧ D.epsilon w = epsilon A ∧ IsEntireCompletedLFunction A (-(w / 2)) (Multiset.replicate m 0) Λ

section
variable {k K : Fld} [NumberField k] [NumberField K]
variable (k) in
def IsAsaiLift (ε : ℤˣ) (B : Isob K) (x : ℝ) (Y : Isob k) : Prop :=
  ∃ (m : ℕ) (r : _ →* GL (Fin m) ℂ), IsAsai r 0 ε ∧ IsComplexLift (E := fun _ : Fin 1 => K) (fun _ => B) (fun _ => x) r Y
def HasSign (D : Datum) (K : Fld) {n : ℕ} (ρ : D.Z → LocalLanglandsTheory.Mat n) (y : D.Z) (ε : ℤˣ) : Prop :=
  ∃ J : LocalLanglandsTheory.Mat n, IsUnit J ∧ (∀ g, D.H (inc K) g → (ρ g)ᵀ * J * ρ (y * g * y⁻¹) = J) ∧ Jᵀ = (ε : ℤ) • (J * ρ (y * y))
end

def Inductions : Prop := (ForFamilies fun _ _ _ _ _ h => ∀ f x m (r : _ →* GL (Fin m) ℂ) i, (∀ i, AutomorphicTensorProduct.Unit (f i)) → IsInducedStandard r i →
    ∀ Y, IsComplexLift f x r Y ↔ Transfer.IsInduction (h i) ((f i).map (normTwist (x i))) Y) ∧
  Transfer.ForAll fun k K _ _ _ => ∀ (ε : ℤˣ) (B : Isob K), AutomorphicTensorProduct.Unit B → ε = 1 ∨ k.relfinrank K = 2 → ∃ Y₀, AutomorphicTensorProduct.Unit Y₀ ∧ AutomorphicTensorProduct.rank Y₀ = AutomorphicTensorProduct.rank B ^ k.relfinrank K ∧
    ∀ x : ℝ, (∀ Y, IsAsaiLift k ε B x Y ↔ Y = Y₀.map (normTwist (k.relfinrank K * x : ℝ))) ∧ Riemann (Y₀.map (normTwist (k.relfinrank K * x : ℝ))) (k.relfinrank K * x) (poles Y₀)

def AsaiLifts : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] s θ η (C : CycExt k K 2 s θ η), k.relfinrank K = 2 ∧
  ∀ (B Z : Isob K) (Y : ℤˣ → Isob k), AutomorphicTensorProduct.Unit B → IsProduct B (cjI θ B) Z → (∀ ε, IsAsaiLift k ε B 0 (Y ε)) →
  Y (-1) = twI η (Y 1) ∧ (∀ ε, Transfer.IsBaseChange C.le (Y ε) Z) ∧ Transfer.IsInduction C.le Z (Y 1 + Y (-1)) ∧
  (∀ v z, ∏ w ∈ ov C.le v, ParameterLFactorInv (tensorParameterFinite B (cjI θ B) w) z = localLFactorInv (Y 1) v z * localLFactorInv (Y (-1)) v z) ∧ pairArchimedeanLFactorInv B (cjI θ B) = inverseArchimedeanLFactor (Y 1) * inverseArchimedeanLFactor (Y (-1)) ∧
  epsilon Z = epsilon (Y 1) * epsilon (Y (-1)) ∧ poles Z = poles (Y 1) + poles (Y (-1)) ∧
  (∀ ε (P : Ideal (𝓞 Qb)) u, ∀ g ∈ WW k P, finiteParameterCharacter (Y ε) P g u = if g ∈ Gal K then finiteParameterCharacter B P g u * finiteParameterCharacter B (s⁻¹ • P) (s⁻¹ * g * s) u else (ε : ℤ) * finiteParameterCharacter B P (g * g) (u * u)) ∧
  ∀ π, B = {π} → (∀ τ : ℝ, (poles (Y 1)).count τ + (poles (Y (-1))).count τ = if cjI θ B = {normTwist (-(τ * I)) (contragredient π)} then 1 else 0) ∧
    ∀ D : Datum, D.IsLanglands → ∀ n (ρ : D.Z → LocalLanglandsTheory.Mat n) y ε, D.IsRep (inc K) ρ → Compatible B D ρ → D.gal y = s → (0 ∈ poles (Y ε) ↔ HasSign D K ρ y ε)

def IsSquare {n m : ℕ} (ε : ℤˣ) (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) : Prop := if ε = 1 then IsSymmetricPower 2 r else IsExteriorPower 2 r

def Squares : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (A : Isob k), AutomorphicTensorProduct.rank A = n →
  (∀ m (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) X, 0 < n → IsAdjoint r → IsLift r A X → IsProduct A (dualI A) (normPower k 0 ::ₘ X) ∧ (AutomorphicTensorProduct.Unit A → (A.card = 1 ↔ 0 ∉ poles X))) ∧
  ∀ (m : ℤˣ → ℕ) (r : ∀ ε, GL (Fin n) ℂ →* GL (Fin (m ε)) ℂ) (Y : ℤˣ → Isob k), (∀ ε, IsSquare ε (r ε) ∧ IsLift (r ε) A (Y ε)) → IsProduct A A (Y 1 + Y (-1)) ∧
    (∀ v, ParameterLFactorInv (tensorParameterFinite A A v) = localLFactorInv (Y 1) v * localLFactorInv (Y (-1)) v ∧ epsPsi (ptV k v) (psi (ptV k v)) (tensorParameterFinite A A v) = localEpsilonFactor (Y 1) v * localEpsilonFactor (Y (-1)) v) ∧
    pairArchimedeanLFactorInv A A = inverseArchimedeanLFactor (Y 1) * inverseArchimedeanLFactor (Y (-1)) ∧ pairEpsInf A A = epsInf (Y 1) * epsInf (Y (-1)) ∧ ∀ π, A = {π} →
    (π.f.Unitary → (∀ τ : ℝ, (poles (Y 1)).count τ + (poles (Y (-1))).count τ = if π = normTwist (-(τ * I)) (contragredient π) then 1 else 0) ∧ (0 ∈ poles (Y (-1)) → Even n) ∧
      ∀ D : Datum, D.IsLanglands → ∀ (ρ : D.Z → LocalLanglandsTheory.Mat n) ε, D.IsRep (inc k) ρ → Compatible A D ρ → (0 ∈ poles (Y ε) ↔ HasSign D k ρ 1 ε)) ∧
    ∀ (c : Qb ≃ₐ[k] AlgebraicClosure k) (ℓ : ℕ) [Fact ℓ.Prime] σ (ρ : Rep k ℓ n) (a : ℤ) ε, Corresponds c σ ρ A → (normPower k (-a) ∈ Y ε ↔
      ∃ J, IsUnit J ∧ Jᵀ = (ε : ℤ) • J ∧ ∀ g, (ρ g).valᵀ * J * (ρ g).val = tateCharacter k ℓ a g • J)

def LGroupGaloisRepresentationsTheorem : Prop := OperationsAndLiftsProperties ∧ Transfers ∧ FunctionalEquation ∧ Algebraic ∧ Representations ∧ Shapiro ∧ Geometric ∧ BuzzardGee ∧ Satake ∧ Functorial ∧ Serre ∧ Inductions ∧ AsaiLifts ∧ Squares

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
