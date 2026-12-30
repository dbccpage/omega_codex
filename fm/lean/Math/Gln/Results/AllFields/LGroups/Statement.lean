import Gln.Results.Clauses.GaloisRepresentations.LGroup.Statement

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob dualI twI cf satI)
open BaseChangeAndInduction (pE cjI ov)

section
variable {k : Fld} [NumberField k] {s s' : ℕ} {E : Fin s → Fld} {E' : Fin s' → Fld} [∀ i, NumberField (E i)] [∀ i, NumberField (E' i)] {n : Fin s → ℕ} {n' : Fin s' → ℕ}
def IsLHomomorphism (u : ComplexLGroup k E n →* ComplexLGroup k E' n') : Prop := (∀ a, (u a).right = a.right) ∧ ∀ m (r : _ →* GL (Fin m) ℂ), IsAlgebraicLGroupRep r → IsAlgebraicLGroupRep (r.comp u)
def IsTransfer (f : ∀ i, Isob (E i)) (x : Fin s → ℝ) (u : ComplexLGroup k E (fun i => AutomorphicTensorProduct.rank (f i)) →* ComplexLGroup k E' n') (A : ∀ i, Isob (E' i)) : Prop :=
  ∀ (l : Lift.Parameters k f) i (t : Gal k),
    (∀ v g, (t : GQ)⁻¹ * g.1 * t ∈ Gal (E' i) → ((u (normTwistFinite x l v g)).left i t).val.trace = characterAt (A i) ((t : GQ)⁻¹ • (ptV k v).P) ((t : GQ)⁻¹ * g.1 * t) g.2) ∧
    (∀ w z, (t : GQ)⁻¹ * (l.J w).right * t ∈ Gal (E' i) → ((u (normTwistReal x l w z)).left i t).val.trace = characterOnNontrivialCoset (A i) (along (l.e w.1) t (E' i)) z) ∧
    ∀ w z, ((u (normTwistComplex x l w z)).left i t).val.trace = characterOnComplexUnits (A i) (along (l.e w) t (E' i)) z
def matrixAt (c : Qb ≃ₐ[k] AlgebraicClosure k) {ℓ m : ℕ} [Fact ℓ.Prime] (ρ : FunctorialOperations.Rep k ℓ m) (g : GQ) : Matrix (Fin m) (Fin m) (PadicAlgCl ℓ) :=
  if h : g ∈ Gal k then (ρ ((gal c).symm ⟨g, h⟩)).val else 0
end

def LHomomorphismFunctoriality : Prop := ForFamilies fun k _ _ E _ _ => ∀ (f : ∀ i, Isob (E i)) (x : _ → ℝ), (∀ i, AutomorphicTensorProduct.Unit (f i)) →
  (IsLHomomorphism (MonoidHom.id (ComplexLGroup k E fun i => AutomorphicTensorProduct.rank (f i))) ∧ IsTransfer (k := k) f x (MonoidHom.id _) fun i => (f i).map (normTwist (x i))) ∧
  ∀ (s' : ℕ) (E' : Fin s' → Fld) [∀ i, NumberField (E' i)] n' (u : _ →* ComplexLGroup k E' n'), (∀ i, k ≤ E' i) → IsLHomomorphism u →
    (∃! A, IsTransfer f x u A) ∧ ∀ A, IsTransfer f x u A → ∀ i, AutomorphicTensorProduct.rank (A i) = n' i ∧ (x = 0 → AutomorphicTensorProduct.Unit (A i))

def ReciprocityCommutesLHomomorphisms : Prop := ForAttached fun {k} _ _ {ℓ} _ _ _ c σ f x ρ => ∀ (s' : ℕ) (E' : Fin s' → Fld) [∀ i, NumberField (E' i)] n' (u : _ →* ComplexLGroup k E' n') j, (∀ i, k ≤ E' i) → IsLHomomorphism u →
  ∃ ρ' : Admissible (PadicAlgCl ℓ) k E' n', (∀ g, toComplex σ.toRingHom (ρ'.1 g) = u (toComplex σ.toRingHom (ρ.1 g))) ∧ (∀ A, IsAttached j σ ρ' A ↔ IsTransfer f x u A) ∧
    ∀ m (r : _ →* GL (Fin m) ℂ) Y, IsAlgebraicLGroupRep r → (Corresponds c σ (composite c σ ρ' r) Y ↔ IsComplexLift f x (r.comp u) Y)

def Conjugation : Prop := ForAttached fun {k} _ _ _ _ _ _ _ σ f x ρ => ∀ (l : Lift.Parameters k f) (w : RP k),
  ∃ a : ComplexLGroup .., a.right = 1 ∧ toComplex σ.toRingHom (ρ.1 (l.J w).right) = a * (compact (l.J w) * central x (Real.pi * I)) * a⁻¹

def HodgeTateCocharacter : Prop := ForAdic fun {k} _ _ {ℓ} _ {E} _ c j σ => ∀ (f : ∀ i, Isob (E i)) (x : _ → ℝ) (ρ : Admissible (PadicAlgCl ℓ) k E fun i => AutomorphicTensorProduct.rank (f i)) τ (e : Qb →+* PadicAlgCl ℓ),
  (∀ i, AutomorphicTensorProduct.Unit (f i)) → HasEntries j ρ τ → (∀ i, Corresponds (j i) σ (τ i) ((f i).map (normTwist (x i)))) →
  let P (a : ∀ i, Emb k (E i) → Fin (AutomorphicTensorProduct.rank (f i)) → ℤ) := ∀ i (t : Gal k), Weights (j i) (τ i) (e.comp ((t : GQ) : Qb →+* Qb)) (Finset.univ.val.map (a i t))
  (∃ a, P a) ∧ ∀ a m (r : _ →* GL (Fin m) ℂ) h, P a → IsAlgebraicLGroupRep r → Weights c (composite c σ ρ r) e h →
    ∀ (z : ℂˣ) g, (∀ i t, (g i t).val = diagonal fun b => (z : ℂ) ^ a i t b) → (r ⟨g, 1⟩).val.trace = (h.map fun b => (z : ℂ) ^ b).sum

def ForSquares (P : ∀ {k : Fld} [NumberField k], CF k → (ℤˣ → Isob k) → Prop) : Prop := ∀ (k : Fld) [NumberField k] (π : CF k) (m : ℤˣ → ℕ)
  (r : ∀ ε, GL (Fin π.rk) ℂ →* GL (Fin (m ε)) ℂ) (Y : ℤˣ → Isob k), (∀ ε, IsSquare ε (r ε) ∧ IsLift (r ε) {π} (Y ε)) → P π Y

def Multipliers : Prop := (ForSquares fun {k} _ π Y => ∀ χ : Hecke k,
    ((Y 1).count (cf χ.cusp one_pos) + (Y (-1)).count (cf χ.cusp one_pos) = if {π} = twI χ (dualI {π}) then 1 else 0) ∧
    ∀ c (ℓ : ℕ) [Fact ℓ.Prime] σ (ρ : FunctorialOperations.Rep k ℓ π.rk) (μ : FunctorialOperations.Rep k ℓ 1) ε, Corresponds c σ ρ {π} → Corresponds c σ μ (isobaricOfHecke χ) →
      (cf χ.cusp one_pos ∈ Y ε ↔ ∃ J, IsUnit J ∧ Jᵀ = (ε : ℤ) • J ∧ ∀ g, (ρ g).valᵀ * J * (ρ g).val = (μ g).val.det • J)) ∧
  ∀ (k K : Fld) [NumberField k] [NumberField K] s θ η, CycExt k K 2 s θ η → ∀ (π : CF K) (x : ℝ) ε Y (χ : Hecke k) c j (ℓ : ℕ) [Fact ℓ.Prime] σ (τ : FunctorialOperations.Rep K ℓ π.rk) (μ : FunctorialOperations.Rep k ℓ 1),
    π.f.Unitary → IsAsaiLift k ε {π} x Y → Corresponds j σ τ {normTwist x π} → Corresponds c σ μ (isobaricOfHecke χ) → (cf χ.cusp one_pos ∈ Y ↔ ∃ J, IsUnit J ∧
      (∀ g ∈ Gal K, (matrixAt j τ g)ᵀ * J * matrixAt j τ (s * g * s⁻¹) = (matrixAt c μ g).det • J) ∧ (matrixAt c μ s).det • Jᵀ = (ε : ℤ) • (J * matrixAt j τ (s * s)))

def Signs : Prop := (ForSquares fun π Y => π.f.Unitary → ∀ ε τ (l : ℤ), 0 ∈ poles (Y ε) → ComplexEmbedding.IsReal τ → Odd ((pE {π} τ).count (l, 0)) → ε = l.negOnePow) ∧
  ∀ (k K : Fld) [NumberField k] [NumberField K] s θ η (C : CycExt k K 2 s θ η) (π : CF K) ε Y (τ : K →+* ℂ) (l : ℤ), π.f.Unitary → IsAsaiLift k ε {π} 0 Y → 0 ∈ poles Y →
    ComplexEmbedding.IsReal (τ.comp (incl C.le)) → ¬ ComplexEmbedding.IsReal τ → Odd ((pE {π} τ).count (l, 0)) → ε = l.negOnePow

def AsaiFactors : Prop := Transfer.ForAll fun k K _ _ h => k.relfinrank K = 2 → (∃ s θ η, CycExt k K 2 s θ η) ∧ ∀ (B : Isob K) ε Y, AutomorphicTensorProduct.Unit B → IsAsaiLift k ε B 0 Y →
  ∀ᶠ v in cofinite, let q : ℂ := Ideal.absNorm v.asIdeal
    (∃ w w', w ≠ w' ∧ ov h v = {w, w'} ∧ ∀ z, localLFactorInv Y v z = ((satI B w ×ˢ satI B w').map fun a => 1 - a.1 * a.2 * q ^ (-z)).prod) ∨
    ∃ (w : _) (α : Fin (AutomorphicTensorProduct.rank B) → ℂ), ov h v = {w} ∧ satI B w = Finset.univ.val.map α ∧
      ∀ z, localLFactorInv Y v z = (∏ a, (1 - (ε : ℤ) * α a * q ^ (-z))) * ∏ a, ∏ b with a < b, (1 - α a * α b * q ^ (-(2 * z)))

def LGroupsMainTheorem : Prop := LGroupGaloisRepresentationsTheorem ∧ LHomomorphismFunctoriality ∧ ReciprocityCommutesLHomomorphisms ∧ Conjugation ∧ HodgeTateCocharacter ∧ Multipliers ∧ Signs ∧ AsaiFactors

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
