import Gln.Reciprocity.AllWeights.HomologicalAlgebra.CohomologyWithOperators.Functoriality
import Gln.Reciprocity.AllWeights.RigidGeometry.Normalisation.ProductDecomposition
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.SplitCovers
import Gln.Reciprocity.AllWeights.RigidGeometry.Normalisation.UniversalProperty

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

theorem closed (c : PerfectTestObject p) : Closed p c.A := Adjoint.closed c

variable {R₀ R : Type} [CommRing R₀] [CommRing R] [Algebra ℤ_[p] R₀] [Algebra ℤ_[p] R]

def restrictAlgebraPoints (φ : R₀ →ₐ[ℤ_[p]] R) : (padicAlgebraPoints p R).Hom (padicAlgebraPoints p R₀) where
  f :=
    { app c := TypeCat.ofHom fun y : (ptR (io p) R).obj c =>
        (⟨y.1.comp φ.toRingHom, (RingHom.comp_assoc _ _ _).trans ((congrArg y.1.comp φ.comp_algebraMap).trans y.2)⟩ : (ptR (io p) R₀).obj c)
      naturality _ _ _ := rfl }
  t _ _ _ := rfl

theorem SamePoints.hasTwist_iff {φ : R₀ →ₐ[ℤ_[p]] R} (h : SamePoints p φ.toRingHom) (j : ℤ) (q : ℕ) :
    HasTwist j (PointsCohomology p R₀ q) ↔ HasTwist j (PointsCohomology p R q) :=
  have iso : ∃ e, ∀ n, DeRhamComparison.IsoUp p e (((restrictAlgebraPoints φ).res (cO p n)).H q).f :=
    ⟨0, fun n => isoUp_of_bijective ((restrictAlgebraPoints φ).bijective (Adjoint.bijective_of_same (io p) φ h (restrictAlgebraPoints φ).f fun _ _ => rfl) (cO p n) q)⟩
  ⟨fun t => t.map _ iso, fun t => t.comap _ iso⟩

theorem exists_adjoint [Algebra R₀ R] [IsScalarTower ℤ_[p] R₀ R] [Module.Finite R₀ R] (h : FiniteEtale p R₀ R) :
    ∃ (L : TestObjectOver (io p) R₀ ⥤ TestObjectOver (io p) R) (adj : L ⊣ NatTrans.mapElements (restrictAlgebraPoints (IsScalarTower.toAlgHom ℤ_[p] R₀ R)).f),
      ∀ c : TestObjectOver (io p) R₀, ∃ e : Hull p R c.2.1 ≃+* (L.obj c).1.A,
        (∀ a, e (algebraMap c.1.A _ a) = (adj.unit.app c).1.g a) ∧ ∀ x, e (Hull.r p R c.2.1 x) = (L.obj c).2.1 x :=
  Adjoint.exists_adjoint (io p) h (restrictAlgebraPoints (IsScalarTower.toAlgHom ℤ_[p] R₀ R)).f fun _ _ => rfl

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
