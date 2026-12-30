import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.TwistDefs

noncomputable section

open TensorProduct

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def SamePoints {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') : Prop :=
  ∀ (A : Type) [CommRing A] [IsAdicComplete (Ideal.span {(p : A)}) A], (∀ x : A, (p : A) * x = 0 → x = 0) →
    Function.Bijective fun y : R' →+* A => y.comp φ

variable (p) in
def NearFinite {R₀ R : Type} [CommRing R₀] [CommRing R] (f : R₀ →+* R) : Prop :=
  f.FiniteType ∧ ((Ideal.Quotient.mk (Ideal.span {(p : R)})).comp f).Finite ∧
    ∃ w : R, ((algebraMap R (Localization.Away ((p : R) * (1 + p * w)))).comp f).Etale

def Splits {R₀ R : Type} [CommRing R₀] [CommRing R] (f : R₀ →+* R) : Prop :=
  ∃ π : R →+ R₀, π 1 = 1 ∧ ∀ a x, π (f a * x) = a * π x

variable (p) in
structure FiniteEtale (R₀ R : Type) [CommRing R₀] [CommRing R] [Algebra R₀ R] : Prop where
  noeth : IsNoetherianRing R₀
  fin : Module.Finite R₀ R
  et : Algebra.Etale R₀ (Localization.Away (p : R))

def HasSections (A : Type) [CommRing A] : Prop := ∀ (S : Type) [CommRing S] [Algebra A S] [Algebra.Etale A S],
  Function.Surjective (PrimeSpectrum.comap (algebraMap A S)) → Nonempty (S →ₐ[A] A)

variable (p) in
structure Closed (A : Type) [CommRing A] : Prop where
  tf : ∀ x : A, (p : A) * x = 0 → x = 0
  ic : IsIntegrallyClosedIn A (Localization.Away (p : A))
  sec : HasSections (Localization.Away (p : A))

variable (p) in
structure Valuative (A : Type) [CommRing A] : Prop where
  tf : ∀ x : A, (p : A) * x = 0 → x = 0
  td : ∀ (f g : A) (k : ℕ), g ∣ (p : A) ^ k → ∃ e, IsIdempotentElem e ∧ g ∣ e * f ∧ f ∣ (1 - e) * g
  jac : ∀ a : A, IsUnit (1 + p * a)

variable {R₀ A A' A'' : Type} [CommRing R₀] [CommRing A] [CommRing A'] [CommRing A''] (R : Type) [CommRing R] [Algebra R₀ R]

variable (p) in
def Via (_ : R₀ →+* A) : Type := Localization.Away (p : A)

instance (y : R₀ →+* A) : CommRing (Via p y) := inferInstanceAs (CommRing (Localization.Away (p : A)))
instance (y : R₀ →+* A) : Algebra A (Via p y) := inferInstanceAs (Algebra A (Localization.Away (p : A)))
instance (y : R₀ →+* A) : IsLocalization.Away (p : A) (Via p y) := Localization.isLocalization
instance Via.alg (y : R₀ →+* A) : Algebra R₀ (Via p y) := ((algebraMap A (Via p y)).comp y).toAlgebra

variable (p) in
def Gen (y : R₀ →+* A) : Type := Via p y ⊗[R₀] R

instance (y : R₀ →+* A) : CommRing (Gen p R y) :=
  inferInstanceAs (CommRing (Via p y ⊗[R₀] R))
instance (y : R₀ →+* A) : Algebra (Via p y) (Gen p R y) :=
  inferInstanceAs (Algebra (Via p y) (Via p y ⊗[R₀] R))
instance (y : R₀ →+* A) : Algebra A (Gen p R y) := ((algebraMap (Via p y) (Gen p R y)).comp (algebraMap A (Via p y))).toAlgebra
instance (y : R₀ →+* A) : IsScalarTower A (Via p y) (Gen p R y) := .of_algebraMap_eq fun _ => rfl

variable (p) in
def Gen.r (y : R₀ →+* A) : R →+* Gen p R y :=
  (Algebra.TensorProduct.includeRight : R →ₐ[R₀] Via p y ⊗[R₀] R).toRingHom

theorem Gen.r_alg (y : R₀ →+* A) (a : R₀) : Gen.r p R y (algebraMap R₀ R a) = algebraMap A (Gen p R y) (y a) :=
  (Algebra.TensorProduct.includeRight : R →ₐ[R₀] Via p y ⊗[R₀] R).commutes a

variable (p) in
def Hull (y : R₀ →+* A) : Type := integralClosure A (Gen p R y)

instance (y : R₀ →+* A) : CommRing (Hull p R y) := inferInstanceAs (CommRing (integralClosure A (Gen p R y)))
instance (y : R₀ →+* A) : Algebra A (Hull p R y) := inferInstanceAs (Algebra A (integralClosure A (Gen p R y)))

variable (p) in
def Hull.val (y : R₀ →+* A) : Hull p R y →ₐ[A] Gen p R y := (integralClosure A (Gen p R y)).val

variable (p) in
def Hull.r [Module.Finite R₀ R] (y : R₀ →+* A) : R →+* Hull p R y :=
  (Gen.r p R y).codRestrict (integralClosure A (Gen p R y)) fun x =>
    (Algebra.IsIntegral.isIntegral (R := R₀) x).map_of_comp_eq y (Gen.r p R y) (RingHom.ext fun a => (Gen.r_alg R y a).symm)

variable (p) in
def Hull.IsMap [Module.Finite R₀ R] {y : R₀ →+* A} {y' : R₀ →+* A'} (g : A →+* A') (b : Hull p R y →+* Hull p R y') : Prop :=
  (∀ a, b (algebraMap A _ a) = algebraMap A' _ (g a)) ∧ ∀ x, b (Hull.r p R y x) = Hull.r p R y' x

variable (p R₀) in
structure Trace [Module.Finite R₀ R] where
  t : ∀ {A : Type} [CommRing A] (_ : Closed p A) (y : R₀ →+* A), Hull p R y →ₗ[A] A
  nat : ∀ {A A' : Type} [CommRing A] [CommRing A'] (h : Closed p A) (h' : Closed p A') {y : R₀ →+* A} {y' : R₀ →+* A'} (g : A →+* A')
    (b : Hull p R y →+* Hull p R y'), g.comp y = y' → Hull.IsMap p R g b → ∀ x, t h' y' (b x) = g (t h y x)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
