import Gln.GaussianModel.Foundations.Laurent.Examples.Matrices
import Gln.GaussianModel.Foundations.Laurent.RichFields.UltrapowerClosureEnvelope

noncomputable section
namespace GaussianFoundations.Laurent.Example
open Function Set Polynomial
variable {F F' ι : Type} [OpField F] [OpField F'] [Countable ι] {φ : F →ₒ F'} {p : ℕ}

variable (F p) in
structure Perfect : Prop where
  [perfect : PerfectField (Scalar F)]
  [char : CharP (Scalar F) p]

theorem Perfect.of_integral (i : φ.scalar.IsIntegral) : Perfect F p → Perfect F' p := fun {..} => by
  algebraize [φ.scalar]
  exact { perfect := Algebra.IsAlgebraic.perfectField (K := Scalar F), char := (φ.scalar.charP_iff_charP p).1 ‹_› }

theorem Perfect.closure : Perfect F p → Perfect (AlgClosure F) p := .of_integral (scalar_integral (AlgClosure.galois F).isGalois)

theorem Perfect.op : Perfect F p → Perfect (Op (lin F)) p :=
  .of_integral ((toOp F).scalar.isIntegral_of_surjective fun s => ⟨(ofOp F).scalar s, Subtype.ext (toOp_ofOp _)⟩)

theorem Perfect.ultra (U : Ultrafilter ι) : Perfect F p → Perfect (UltraPower F U) p := fun {..} =>
  { perfect := perfect_of_sequences (UltraPower.mkScalar_surjective U) }

theorem exists_perfect (h : p = 0 ∨ p.Prime) : ∃ (F : Type) (_ : OpField F), Perfect F p := by
  obtain ⟨K, _, _⟩ : ∃ (K : Type) (_ : Field K), CharP K p := by
    obtain rfl | h := h
    exacts [⟨ℚ, inferInstance, inferInstance⟩, have := Fact.mk h; ⟨ZMod p, inferInstance, inferInstance⟩]
  exact ⟨Matrices (AlgebraicClosure K), _, {
    perfect := perfect_of_sequences ofNumbers_surjective
    char := ((ofNumbers.comp (Pi.constRingHom ℕ _)).charP_iff_charP p).1 inferInstance }⟩

end GaussianFoundations.Laurent.Example
