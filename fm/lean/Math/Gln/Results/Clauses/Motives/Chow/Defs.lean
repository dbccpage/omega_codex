import Gln.Results.Clauses.Motives.Projectors.Defs
import Gln.Reciprocity.AllWeights.Schemes.Bertini.HomogeneousCoordinates
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Product

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.Chow

abbrev H (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) (i : ℕ) : Type := (EtaleCohomologyTheory.W ℓ).H X i

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Z : Scheme.{0}}

def cupInt {i j : ℕ} (k : ℕ) (h : i + j = k) : EtaleCohomologyTheory.IntegralAdicCohomology ℓ X i →ₗ[ℤ_[ℓ]] EtaleCohomologyTheory.IntegralAdicCohomology ℓ X j →ₗ[ℤ_[ℓ]] EtaleCohomologyTheory.IntegralAdicCohomology ℓ X k :=
  LinearMap.mk₂ ℤ_[ℓ]
    (fun x y => ⟨fun n => EtaleCohomologyTheory.mulN k h (x.1 n) (y.1 n), fun n m e => by rw [EtaleCohomologyTheory.red_mul, x.2 n m e, y.2 n m e]⟩)
    (fun x x' y => Subtype.ext (funext fun n => LinearMap.congr_fun (map_add (EtaleCohomologyTheory.mulN k h) (x.1 n) (x'.1 n)) (y.1 n)))
    (fun c x y => Subtype.ext (funext fun n => LinearMap.congr_fun (map_smul (EtaleCohomologyTheory.mulN k h) c (x.1 n)) (y.1 n)))
    (fun x y y' => Subtype.ext (funext fun n => map_add (EtaleCohomologyTheory.mulN k h (x.1 n)) (y.1 n) (y'.1 n)))
    (fun c x y => Subtype.ext (funext fun n => map_smul (EtaleCohomologyTheory.mulN k h (x.1 n)) c (y.1 n)))

def adicCupProduct {i j : ℕ} (k : ℕ) (h : i + j = k) : H ℓ X i →ₗ[ℚ_[ℓ]] H ℓ X j →ₗ[ℚ_[ℓ]] H ℓ X k :=
  show EtaleCohomologyTheory.RationalAdicCohomology ℓ X i →ₗ[ℚ_[ℓ]] EtaleCohomologyTheory.RationalAdicCohomology ℓ X j →ₗ[ℚ_[ℓ]] EtaleCohomologyTheory.RationalAdicCohomology ℓ X k from TensorProduct.curry
    ((TensorProduct.lift (cupInt k h)).baseChange ℚ_[ℓ] ∘ₗ (AlgebraTensorModule.distribBaseChange ℤ_[ℓ] ℚ_[ℓ] _ _).symm.toLinearMap)

def IsProjective {R : Type} [CommRing R] (z : Z ⟶ Spec (.of R)) : Prop :=
  ∃ (n : ℕ) (e : Z ⟶ Space R n), IsClosedImmersion e ∧ e ≫ Space.π R n = z

def IsPure (d : ℕ) {R : Type} [CommRing R] (z : Z ⟶ Spec (.of R)) : Prop :=
  IsProjective z ∧ ∃ U : Z.Opens, Dense (U : Set Z) ∧ SmoothOfRelativeDimension d (U.ι ≫ z)

variable {κ : Type} [Field κ]

def HasDegree {d : ℕ} (φ : Z ⟶ Space κ d) (m : ℕ) : Prop :=
  ∃ V : (Space κ d).Opens, Nonempty V ∧ IsFinite (φ ∣_ V) ∧ Etale (φ ∣_ V) ∧
    ∀ p : Spec (.of κ) ⟶ Space κ d, p ≫ Space.π κ d = 𝟙 _ → Set.range p ⊆ V → Nat.card {x : Spec (.of κ) ⟶ Z // x ≫ φ = p} = m

def IsTrace {d : ℕ} (z : Z ⟶ Spec (.of κ)) (t : H ℓ Z (2 * d) →ₗ[ℚ_[ℓ]] H ℓ (Space κ d) (2 * d)) : Prop :=
  ∀ φ : Z ⟶ Space κ d, φ ≫ Space.π κ d = z → ∀ m, HasDegree φ m → ∀ x, t ((EtaleCohomologyTheory.W ℓ).pull φ (2 * d) x) = (m : ℚ_[ℓ]) • x

variable (ℓ)

def primeTrace (d : ℕ) (z : Z ⟶ Spec (.of κ)) : H ℓ Z (2 * d) →ₗ[ℚ_[ℓ]] H ℓ (Space κ d) (2 * d) := Classical.epsilon (IsTrace z)

abbrev component (C : irreducibleComponents Z) :=
  (Scheme.IdealSheafData.vanishingIdeal (X := Z) ⟨C.1, isClosed_of_mem_irreducibleComponents C.1 C.2⟩).subschemeι

def trace (d : ℕ) (z : Z ⟶ Spec (.of κ)) : H ℓ Z (2 * d) →ₗ[ℚ_[ℓ]] H ℓ (Space κ d) (2 * d) :=
  ∑ᶠ C : irreducibleComponents Z, primeTrace ℓ d (component C ≫ z) ∘ₗ (EtaleCohomologyTheory.W ℓ).pull (component C) (2 * d)

variable {ℓ} in
def IsGysin (d : ℕ) (f : X ⟶ Spec (.of κ)) (b : Z ⟶ X) {i : ℕ} (G : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ X i) : Prop :=
  ∀ (j : ℕ) (h : i + j = 2 * d) x y, trace ℓ d f (adicCupProduct _ h (G x) y) = trace ℓ d (b ≫ f) (adicCupProduct _ h x ((EtaleCohomologyTheory.W ℓ).pull b j y))

def gysin (d : ℕ) (f : X ⟶ Spec (.of κ)) (b : Z ⟶ X) (i : ℕ) : H ℓ Z i →ₗ[ℚ_[ℓ]] H ℓ X i := Classical.epsilon (IsGysin d f b)

variable {k : CharactersWithLocalConditions.Fld}

structure Correspondence (d : ℕ) (f : X ⟶ Spec (.of k)) where
  Z : Scheme.{0}
  g : Z ⟶ Spec (.of k)
  a : Z ⟶ X
  b : Z ⟶ X
  ha : a ≫ f = g
  hb : b ≫ f = g
  pure : IsPure d g

def Correspondence.act {d : ℕ} {f : X ⟶ Spec (.of k)} (i : ℕ) (c : Correspondence d f) : Module.End ℚ_[ℓ] (Projector.Cohomology f ℓ i) :=
  gysin ℓ d (Limits.pullback.snd f _) (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) c.b c.hb) i ∘ₗ (EtaleCohomologyTheory.W ℓ).pull (UnitarySimilitudeShimura.bcMap (algebraMap k CharactersWithLocalConditions.Qb) c.a c.ha) i

end MainClauses.ArithmeticGeometry.Chow
