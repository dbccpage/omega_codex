import Gln.GaussianModel.RationalPoints.Scalars.GaloisCocycle
import Gln.GaussianModel.RationalPoints.Statement.Theorems
import Gln.GaussianModel.Foundations.Integers.ConstantCocycles
import Gln.GaussianModel.Foundations.LargeExtensions.Roots.Main
import Gln.GaussianModel.Foundations.Galois.Main

noncomputable section
namespace GaussianFoundations.Points
open Integers
variable (L : Lin) [World L] [Large L]

instance : IsSepClosed (ScalarField L) := .of_exists_root _ fun p _ i s => by
  have := IsGalois.of_separable_splitting_field (E := p.SplittingField) s
  let _ := borel Gal(p.SplittingField/ScalarField L)
  have : BorelSpace Gal(p.SplittingField/ScalarField L) := ⟨rfl⟩
  obtain ⟨α, e⟩ := (Polynomial.SplittingField.splits p).exists_eval_eq_zero (by simpa using i.degree_pos.ne')
  have := Cocycle.exists_root (ScalarField L) _ L ((Galois.isClosure_self (rich le_rfl)).1 (isClosure_constants L) _) (p := p) (α := α) (by simpa using e)
  rwa [show ScalarField.of _ L = .id _ by ext; simp] at this

theorem exists_ground (h : ∃ x : L.M, 2 • x ≠ 0) : ∃ (k : Type) (_ : Field k) (_ : Ground k) (_ : Module k L.M), Scalars k L ∧ Countable k := by
  obtain ⟨F, _, _, _, _⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra F (ScalarField L)), PerfectField F ∧ Countable F := by
    obtain _ | ⟨p, _, _⟩ := CharP.exists' (ScalarField L)
    exacts [⟨ℚ, _, inferInstance, inferInstance, inferInstance⟩, ⟨ZMod p, _, ZMod.algebra _ p, inferInstance, inferInstance⟩]
  let j := (IsSepClosed.lift : AlgebraicClosure F →ₐ[F] ScalarField L).toRingHom
  let _ := Module.compHom L.M j
  obtain ⟨i, e⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure F) two_pos
  obtain ⟨x, h⟩ := h
  exact ⟨AlgebraicClosure F, _, { toIsAlgClosed := inferInstance, i, i_sq := e, two_ne := fun z => h (by rw [two_smul, ← two_smul (AlgebraicClosure F), z, zero_smul]) }, _, .restrict j fun _ _ => rfl,
    Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max F _).trans (by simp))⟩

theorem scalarsExist : ScalarsExist := fun L _ _ _ h => let ⟨k, _, g, _, s, _⟩ := exists_ground L h; ⟨k, _, g, _, s⟩

end GaussianFoundations.Points
