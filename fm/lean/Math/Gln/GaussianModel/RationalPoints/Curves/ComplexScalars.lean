import Gln.GaussianModel.RationalPoints.Curves.Main
import Gln.GaussianModel.RationalPoints.Scalars.ComplexScalars

namespace GaussianFoundations.Points
variable (k : Type) [Field k] [Ground k] [CharZero k] {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [Module k L.M] [Scalars k L]
  {Z : Flow} {Θ : Integers.Theta L} (N : Integers.Cover Θ Z)

theorem exists_closed_complex_curve (lie : Z.Lie) : ∃ (C : CurveOf k N) (_ : C.c.Spectral) (_ : Module ℂ C.L'.M) (_ : Scalars ℂ C.L'),
    C.c.Equipped ℂ ∧ C.c.spectrum.Orders N ∧ C.c.C.SolvesCocycles ∧ C.c.C.ExactSwaps ∧ ∀ x : C.L'.M, Complex.I • x = (Ground.i : k) • x := by
  obtain ⟨K, _, φ, _, _, _, _, _, keeps, swaps, same⟩ := exists_complex (k := k) (L := L)
  obtain ⟨C, s, ψ, orders, closed, exact, -, e, const⟩ := exists_closed_curve k N lie φ keeps.keeps (swaps Integers.Large.swaps)
  obtain ⟨_, h, _⟩ := Ext.exists_scalars (k := ℂ) ψ
  refine ⟨C, s, _, h, { mem a := by simpa using const (Neutral.scalar a), swaps := C.swaps }, orders, closed, exact, fun x => ?_⟩
  have : scalar C.L' Complex.I = scalar C.L' (Ground.i : k) := by
    rw [← ψ.map_scalar Complex.I, ← C.φ.map_scalar, e, Ext.comp_apply, φ.map_scalar]; congr 1; ext; simp [same]
  simpa using SetLike.ext_iff.1 this (Sum.elim (fun _ => x) fun _ => Complex.I • x)

end GaussianFoundations.Points
