import Gln.Reciprocity.FontaineMazur.Local.Periods.Invariants

noncomputable section

open PeriodRingTheory Polynomial TensorProduct FontaineMazurTheory.Local.Periods FontaineMazurTheory.Local.Periods.Range

namespace FontaineMazurTheory.Local.Parameters.AtEll

variable (ℓ : ℕ) [Fact ℓ.Prime]

def Bcris : Type := Localization.Away (twoPiI ℓ)

instance : CommRing (Bcris ℓ) := inferInstanceAs (CommRing (Localization.Away (twoPiI ℓ)))
instance : Algebra (Bmax ℓ) (Bcris ℓ) := inferInstanceAs (Algebra (Bmax ℓ) (Localization.Away (twoPiI ℓ)))
instance : IsLocalization.Away (twoPiI ℓ) (Bcris ℓ) := Localization.isLocalization
instance : Algebra ℚ_[ℓ] (Bcris ℓ) := ((algebraMap (Bmax ℓ) (Bcris ℓ)).comp (algebraMap ℚ_[ℓ] (Bmax ℓ))).toAlgebra
instance : IsScalarTower ℚ_[ℓ] (Bmax ℓ) (Bcris ℓ) := .of_algebraMap_eq' rfl

abbrev Bst : Type := (Bcris ℓ)[X]

def incl : (Bmax ℓ)[X] →ₐ[ℚ_[ℓ]] Bst ℓ := mapAlgHom (IsScalarTower.toAlgHom ℚ_[ℓ] (Bmax ℓ) (Bcris ℓ))

theorem incl_C (b : Bmax ℓ) : incl ℓ (C b) = C (algebraMap (Bmax ℓ) (Bcris ℓ) b) := map_C _

theorem isUnit_incl : IsUnit (incl ℓ (C (twoPiI ℓ))) := by
  rw [incl_C]; exact (IsLocalization.Away.algebraMap_isUnit (twoPiI ℓ)).map C

def extend (f : (Bmax ℓ)[X] →ₐ[ℚ_[ℓ]] (Bmax ℓ)[X]) (h : ∃ c : ℚ_[ℓ], c ≠ 0 ∧ f (C (twoPiI ℓ)) = c • C (twoPiI ℓ)) :
    Bst ℓ →ₐ[ℚ_[ℓ]] Bst ℓ :=
  aevalTower (IsLocalization.liftAlgHom (M := .powers (twoPiI ℓ)) (S := Bcris ℓ)
    (f := (incl ℓ).comp (f.comp (CAlgHom (R := ℚ_[ℓ]) (A := Bmax ℓ)))) fun ⟨_, n, e⟩ => by
      obtain ⟨c, ne, h⟩ := h
      subst e
      rw [map_pow]
      refine IsUnit.pow n (?_ : IsUnit (incl ℓ (f (C (twoPiI ℓ)))))
      rw [h, map_smul, Algebra.smul_def]
      exact (ne.isUnit.map _).mul (isUnit_incl ℓ)) (incl ℓ (f X))

theorem polynomialGaloisAction_twoPiI (g : GalK ℚ_[ℓ]) : polynomialGaloisAction (ℓ := ℓ) g (C (twoPiI ℓ)) = chi g • C (twoPiI ℓ) := by
  simpa only [pow_one, mul_one, map_one] using polynomialGaloisAction_twoPiI_pow_mul (ℓ := ℓ) g 1 1

theorem polynomialFrobenius_twoPiI : frX ℓ 1 (C (twoPiI ℓ)) = (ℓ : ℚ_[ℓ]) • C (twoPiI ℓ) := by
  simpa only [pow_one] using polynomialFrobenius_twoPiI_pow (ℓ := ℓ) 1 1

def actSt (g : GalK ℚ_[ℓ]) : Bst ℓ →ₐ[ℚ_[ℓ]] Bst ℓ := extend ℓ (polynomialGaloisAction (ℓ := ℓ) g) ⟨_, chi_ne_zero g, polynomialGaloisAction_twoPiI ℓ g⟩

def frobSt : Bst ℓ →ₐ[ℚ_[ℓ]] Bst ℓ := extend ℓ (frX ℓ 1) ⟨_, NeZero.ne _, polynomialFrobenius_twoPiI ℓ⟩

def derSt : Bst ℓ →ₗ[ℚ_[ℓ]] Bst ℓ := (derivative (R := Bcris ℓ)).restrictScalars ℚ_[ℓ]

def PeriodRing : Type := PadicAlgCl ℓ ⊗[ℚ_[ℓ]] Bst ℓ

instance : CommRing (PeriodRing ℓ) := inferInstanceAs (CommRing (PadicAlgCl ℓ ⊗[ℚ_[ℓ]] Bst ℓ))
instance : Algebra (PadicAlgCl ℓ) (PeriodRing ℓ) := inferInstanceAs (Algebra (PadicAlgCl ℓ) (PadicAlgCl ℓ ⊗[ℚ_[ℓ]] Bst ℓ))

def widen (f : Bst ℓ →ₐ[ℚ_[ℓ]] Bst ℓ) : PeriodRing ℓ →ₐ[PadicAlgCl ℓ] PeriodRing ℓ :=
  Algebra.TensorProduct.map (AlgHom.id (PadicAlgCl ℓ) (PadicAlgCl ℓ)) f

variable {ℓ} in
def act (g : GalK ℚ_[ℓ]) : PeriodRing ℓ →ₐ[PadicAlgCl ℓ] PeriodRing ℓ := widen ℓ (actSt ℓ g)

def frob : PeriodRing ℓ →ₐ[PadicAlgCl ℓ] PeriodRing ℓ := widen ℓ (frobSt ℓ)

def der : PeriodRing ℓ →ₗ[PadicAlgCl ℓ] PeriodRing ℓ := (derSt ℓ).baseChange (PadicAlgCl ℓ)

end FontaineMazurTheory.Local.Parameters.AtEll
