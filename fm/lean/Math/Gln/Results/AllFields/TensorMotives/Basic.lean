import Gln.Results.AllFields.TensorMotives.Steps

set_option autoImplicit false

noncomputable section

open ReciprocityAllWeights.LocalGlobalCompatibility

namespace MainClauses.ArithmeticGeometry.Chow.Tensor

attribute [local instance] Place.prime

attribute [local irreducible] EtaleCohomologyTheory.W pullTotal totalPushPull Family.IsAlgebraic Variety.galois kappa

theorem Words.mk_ext {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] {X : Variety k} {p p' : Family E X X} {m m' : ℤ} {a b a' b'} (e : p = p') (e' : m = m') :
    Motive.mk X p m a b = Motive.mk X p' m' a' b' := by
  subst e e'
  rfl

theorem basic (k : CharactersWithLocalConditions.Fld) (E : Type) [Field E] : Basic k E where
  alg M := M.algebraic
  idem M := M.projector
  alg_app u := u.2.1
  comp_app u := u.2.2
  ext _ _ h := Subtype.ext (funext h)
  hom_app _ _ _ _ := rfl
  mk_π _ _ _ _ _ _ := rfl
  motive_π X v := (rfl : (X.motive E).π v = (.id : X.Coh v →ₗ[PadicAlgCl v.ℓ] X.Coh v))
  twist_π _ _ _ := rfl
  eq_motive M e h := Words.mk_ext (X := M.X) (p := M.p) (a := M.algebraic) (b := M.projector) (funext h) e
  ρ _ _ _ := rfl
  χ v := ⟨(congrArg (·⁻¹) (PureGeometricRepresentations.kappa_one (ℓ := v.ℓ))).trans inv_one, fun g g' => ⟨inv_ne_zero (kappa_ne_zero _),
    (congrArg (·⁻¹) (kappa_mul (g.restrictScalars ℚ) (g'.restrictScalars ℚ))).trans (mul_inv _ _)⟩⟩
  gal X v := ⟨(congrArg (LinearMap.baseChange _) (Category.galois_one X v.ℓ)).trans LinearMap.baseChange_id,
    fun g g' => (congrArg (LinearMap.baseChange _) (Category.galois_mul X v.ℓ g g')).trans (LinearMap.baseChange_comp _ _)⟩

end MainClauses.ArithmeticGeometry.Chow.Tensor
