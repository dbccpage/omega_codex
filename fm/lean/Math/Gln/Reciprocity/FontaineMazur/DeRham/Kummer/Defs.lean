import Gln.Reciprocity.FontaineMazur.DeRham.Statement
import Gln.PadicHodgeTheory.PeriodRings.TateCyclotomicCharacter

noncomputable section

open PeriodRingTheory

namespace FontaineMazurTheory.DeRham.Kummer

variable (ℓ : ℕ) [Fact ℓ.Prime]

abbrev PadicAlgClosureIntegers₄ : Type := AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]

variable {ℓ}

def HasWeightsIn {n : Type} [Fintype n] [DecidableEq n] (ρ : GalK ℚ_[ℓ] →* Matrix n n ℤ_[ℓ]) (w : ℕ) :
    Prop :=
  ∃ (M N : Matrix n n (DeRhamPeriodRingPlus₂ ℓ (PadicAlgClosureIntegers₄ ℓ))) (t : DeRhamPeriodRingPlus₂ ℓ (PadicAlgClosureIntegers₄ ℓ)), fil ℓ (PadicAlgClosureIntegers₄ ℓ) 1 = Ideal.span {t} ∧
    M * N = t ^ w • 1 ∧ ∀ g, (ρ g).map (zp ℓ (PadicAlgClosureIntegers₄ ℓ)) * M.map (deRhamPlusAction ℓ (PadicAlgClosureIntegers₄ ℓ) g) = M

structure Family (H : Subgroup (GalK ℚ_[ℓ])) where
  S : Type
  [commRing : CommRing S]
  [algebra : Algebra (PadicAlgClosureIntegers₄ ℓ) S]
  x : S
  small : (ℓ : S) ^ 2 ∣ x
  exists_root : ∀ f : S, ∃ g, g ^ ℓ = f
  dvd_of_forall : ∀ f : S, (∀ s : S →ₐ[PadicAlgClosureIntegers₄ ℓ] PadicAlgClosureIntegers₄ ℓ, (ℓ : PadicAlgClosureIntegers₄ ℓ) ∣ s f) → (ℓ : S) ∣ f
  ι : PadicAlgClosureIntegers₄ ℓ →+* S ⧸ Ideal.span {x}
  ι_fixed : ∀ a : PadicAlgClosureIntegers₄ ℓ, (∀ g ∈ H ⊓ inertia ℤ_[ℓ] ℚ_[ℓ], g • a = a) →
    ι a = Ideal.Quotient.mk _ (algebraMap (PadicAlgClosureIntegers₄ ℓ) S a)

namespace Family

attribute [instance] commRing algebra

variable {H : Subgroup (GalK ℚ_[ℓ])} (F : Family H)

abbrev Point : Type := F.S →ₐ[PadicAlgClosureIntegers₄ ℓ] PadicAlgClosureIntegers₄ ℓ

structure Sheet where
  point : F.Point
  σ : GalK ℚ_[ℓ]
  mem : σ ∈ H ⊓ inertia ℤ_[ℓ] ℚ_[ℓ]
  central : point F.x = 0
  point_eq : ∀ {a : PadicAlgClosureIntegers₄ ℓ} {f : F.S}, F.ι a = Ideal.Quotient.mk _ f → point f = σ • a

def IsKummer (κ : F.Sheet → ℤ_[ℓ]) : Prop :=
  ∀ (n : ℕ) (ζ : PadicAlgClosureIntegers₄ ℓ), ζ ^ ℓ ^ n = 1 →
    ∃ u : F.S, F.x ∣ u ^ ℓ ^ n - 1 ∧ ∀ z : F.Sheet, z.point u = ζ ^ (κ z).appr n

def ConstantsAreKummer : Prop :=
  ∀ k : F.Point → ℤ_[ℓ],
    (∀ n : ℕ, ∃ f : F.S, ∀ s : F.Point, (ℓ : PadicAlgClosureIntegers₄ ℓ) ^ n ∣ s f - algebraMap ℤ_[ℓ] (PadicAlgClosureIntegers₄ ℓ) (k s)) →
    F.IsKummer fun z => k z.point

end Family

end FontaineMazurTheory.DeRham.Kummer
