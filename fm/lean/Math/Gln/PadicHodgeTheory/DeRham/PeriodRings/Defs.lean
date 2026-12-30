import Mathlib

noncomputable section

namespace DeRhamLocal

open Polynomial

variable (p : ℕ) [Fact p.Prime]

abbrev PadicAlgClIntegers₃ : Type := integralClosure ℤ_[p] (PadicAlgCl p)

abbrev PadicAbsoluteGaloisGroup₃ : Type := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p

instance factNotIsUnit : Fact (¬ IsUnit (p : PadicAlgClIntegers₃ p)) := ⟨fun h => by
  have : FaithfulSMul ℤ_[p] (PadicAlgClIntegers₃ p) := (faithfulSMul_iff_algebraMap_injective ..).2 fun a b e =>
    Subtype.val_injective ((algebraMap ℚ_[p] (PadicAlgCl p)).injective (congrArg Subtype.val e))
  exact PadicInt.p_nonunit (isUnit_of_map_unit (algebraMap ℤ_[p] (PadicAlgClIntegers₃ p)) _ (by simpa using h))⟩

abbrev Flat : Type := PreTilt (PadicAlgClIntegers₃ p) p

abbrev Ainf : Type := WittVector p (Flat p)

def kerTheta : Ideal (Ainf p) := ⨅ n, RingHom.ker (WittVector.fontaineThetaModPPow (PadicAlgClIntegers₃ p) p n)

abbrev AinfP : Type := Localization.Away (p : Ainf p)

def kerThetaP : Ideal (AinfP p) := (kerTheta p).map (algebraMap _ _)

abbrev DeRhamPeriodRingPlus : Type := AdicCompletion (kerThetaP p) (AinfP p)

def filOne : Ideal (DeRhamPeriodRingPlus p) := RingHom.ker (AdicCompletion.evalₐ (kerThetaP p) 1)

def iota : Ainf p →+* DeRhamPeriodRingPlus p := (algebraMap (AinfP p) (DeRhamPeriodRingPlus p)).comp (algebraMap (Ainf p) (AinfP p))

def zW : ℤ_[p] →+* Ainf p :=
  (WittVector.map (ZMod.castHom (dvd_refl p) (Flat p))).comp (WittVector.equiv p).symm.toRingHom

def modMap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : ModP R p →+* ModP S p :=
  Ideal.quotientMap (Ideal.span {(p : S)}) f (by
    rw [Ideal.span_le]; rintro _ rfl
    simp)

def inertia : Subgroup (PadicAbsoluteGaloisGroup₃ p) := (Ideal.span {(p : PadicAlgClIntegers₃ p)}).radical.inertia (PadicAbsoluteGaloisGroup₃ p)

variable {p}

def flatMap (g : PadicAbsoluteGaloisGroup₃ p) : Flat p →+* Flat p :=
  Perfection.map p (modMap p (MulSemiringAction.toRingHom (PadicAbsoluteGaloisGroup₃ p) (PadicAlgClIntegers₃ p) g))

def IsLift (g : PadicAbsoluteGaloisGroup₃ p) (φ : DeRhamPeriodRingPlus p →+* DeRhamPeriodRingPlus p) : Prop :=
  ∀ a, φ (iota p a) = iota p (WittVector.map (flatMap g) a)

def HasWeightsIn {d : Type} [Fintype d] [DecidableEq d] (ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]) (w : ℕ) : Prop :=
  ∃ (M N : Matrix d d (DeRhamPeriodRingPlus p)) (t : DeRhamPeriodRingPlus p), filOne p = Ideal.span {t} ∧ M * N = t ^ w • 1 ∧
    ∀ g φ, IsLift g φ → (ρ g).map ((iota p).comp (zW p)) * M.map φ = M

def intAlg (L : IntermediateField ℚ_[p] (PadicAlgCl p)) : Subalgebra ℤ_[p] (PadicAlgClIntegers₃ p) :=
  (L.toSubalgebra.restrictScalars ℤ_[p]).comap (integralClosure ℤ_[p] (PadicAlgCl p)).val

def integers (L : IntermediateField ℚ_[p] (PadicAlgCl p)) : Type := intAlg L

section
variable (L : IntermediateField ℚ_[p] (PadicAlgCl p))
instance : CommRing (integers L) := inferInstanceAs (CommRing (intAlg L))
instance : IsDomain (integers L) := inferInstanceAs (IsDomain (intAlg L))
instance : Algebra ℤ_[p] (integers L) := inferInstanceAs (Algebra ℤ_[p] (intAlg L))
instance : Algebra (integers L) (PadicAlgClIntegers₃ p) := (intAlg L).val.toRingHom.toAlgebra
instance : IsScalarTower ℤ_[p] (integers L) (PadicAlgClIntegers₃ p) := .of_algebraMap_eq fun _ => rfl
instance : CoeOut (integers L) (PadicAlgClIntegers₃ p) := ⟨algebraMap _ _⟩
end

def tau (π : PadicAlgClIntegers₃ p) : (PadicAlgClIntegers₃ p)[X] := ∏ᶠ z ∈ MulAction.orbit (inertia p) π, (X - C z)

structure GoodCover (O : Type) [CommRing O] where
  B : Type
  [commRing : CommRing B]
  [algebraX : Algebra (PowerSeries O) B]
  [algebra : Algebra O B]
  [tower : IsScalarTower O (PowerSeries O) B]
  [finite : Module.Finite (PowerSeries O) B]
  [free : Module.Free (PowerSeries O) B]
  [domain : IsDomain B]
  [normal : IsIntegrallyClosed B]
  [loc : IsLocalRing B]

attribute [instance] GoodCover.commRing GoodCover.algebraX GoodCover.algebra GoodCover.tower GoodCover.finite
  GoodCover.free GoodCover.domain GoodCover.normal GoodCover.loc

def GoodCover.x {O : Type} [CommRing O] (Y : GoodCover O) : Y.B := algebraMap (PowerSeries O) Y.B PowerSeries.X

variable (p) in
structure IsSheet {B : Type} [CommRing B] (x : B) (𝔮 : PrimeSpectrum B) : Prop where
  mem : x ∈ 𝔮.asIdeal
  notMem : (p : B) ∉ 𝔮.asIdeal

def GoodCover.mult {O : Type} [CommRing O] (Y : GoodCover O) (𝔮 : PrimeSpectrum Y.B) : ℕ :=
  Module.finrank O (Localization.AtPrime 𝔮.asIdeal ⧸
    Ideal.span {algebraMap Y.B (Localization.AtPrime 𝔮.asIdeal) Y.x})

def HasValue (L : IntermediateField ℚ_[p] (PadicAlgCl p)) {B : Type} [CommRing B] [Algebra (integers L) B]
    (𝔮 : PrimeSpectrum B) (b : B) (z : PadicAlgClIntegers₃ p) : Prop :=
  ∃ a : integers L, (a : PadicAlgClIntegers₃ p) = z ∧ b - algebraMap (integers L) B a ∈ 𝔮.asIdeal

variable (p) in
def IsKummerRoot {B : Type} [CommRing B] (ε₁ : B) (n : ℕ) (u z : B) : Prop :=
  Associated ((ε₁ - 1) * aeval u (cyclotomic (p ^ n) ℤ)) ((p : B) ^ 3 * z)

end DeRhamLocal
