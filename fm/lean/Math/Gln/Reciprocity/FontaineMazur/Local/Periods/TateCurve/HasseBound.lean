import Mathlib
import Gln.Reciprocity.FontaineMazur.EllipticCurves.FiniteField.HasseBound

open Polynomial WeierstrassCurve

namespace FontaineMazurTheory.Local.Periods.Tate

theorem hasse {F : Type} [Field F] [Fintype F] (odd : ringChar F ≠ 2) (W : WeierstrassCurve F) (h : W.Δ ≠ 0) :
    (Fintype.card F + 1 - Nat.card W.toAffine.Point : ℤ) ^ 2 ≤ 4 * Fintype.card F := by
  have : W.IsElliptic := ⟨h.isUnit⟩
  rw [← Nat.card_eq_fintype_card (α := F)]
  exact FontaineMazurTheory.Elliptic.hasse W

end FontaineMazurTheory.Local.Periods.Tate
