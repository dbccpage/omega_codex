import Gln.AbelianVarieties.EllipticCurves.TorsionPoints

open WeierstrassCurve Polynomial Map
open scoped Classical

namespace FontaineMazurTheory.Elliptic

def HasDegree {κ : Type} [Field κ] {W : WeierstrassCurve κ} (φ : W.toAffine.Point →+ W.toAffine.Point) (d : ℤ) : Prop :=
  ∃ N D : κ[X], N.natDegree = d ∧ D.degree < N.degree ∧ ∀ P ≠ 0, Abscissa (φ P) (N.eval (xc P)) (D.eval (xc P))

end FontaineMazurTheory.Elliptic
