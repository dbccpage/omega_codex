import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.Transfers
import Gln.Reciprocity.AllWeights.AutomorphicForms.AdmissibleFields.ExistenceEquivalence
import Gln.Reciprocity.AllWeights.GaloisRepresentations.ElementaryDefinition.Existence
import Gln.Reciprocity.AllWeights.AutomorphicForms.Transfers.InducedEulerPolynomial

open NumberField IsDedekindDomain Filter

namespace ReciprocityAllWeights.AdmissibleFields₃

theorem isTotallyReal_of_fractions {E : Type} [Field E] [NumberField E] (h : ∀ z : E, ∃ (M : ℕ) (a : ℤ), ((M + 1 : ℕ) : E) * z = a) :
    IsTotallyReal E := ⟨fun v => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun z => by
  obtain ⟨M, a, e⟩ := h z
  have value (f : E →+* ℂ) : ((M + 1 : ℕ) : ℂ) * f z = a := by rw [← map_natCast f, ← map_mul, e, map_intCast]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 M.succ_ne_zero) ((value _).trans (value _).symm)))⟩

theorem lifts_of_exact {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (h : RamanujanSelberg.C1 k K ∧ RamanujanSelberg.BaseChangeExists k K) :
    GeneralLinearForms.AdelicTransferComparison.AlmostEverywhereInductionTransfer k K ∧ GeneralLinearForms.AdelicTransferComparison.UnramifiedBaseChangeTransfer k K := by
  refine ⟨fun f => (h.1 f).imp fun Y hY => ?_, fun f => (h.2 f).imp fun _ p => p.2.2.1⟩
  filter_upwards [ReciprocityAllWeights.Euler.eventually_above (F := k) (K := K) (P := fun _ => True) (.of_forall fun _ => trivial)] with v hv b p
  exact hY.2.2.1 v b fun w hw => ⟨(hv w hw).1, p w hw⟩

theorem existence_of_claim (fields : Fields) (transfers : Transfers) (claim : Claim) (F : Type) [Field F] [NumberField F]
    (admissible : SolubleTowers.Admissible F) : ReciprocityAllWeights.GaloisAwayFromEll.AlgebraicFormsHaveRepresentations F :=
  ofClaim ReciprocityAllWeights.RankinSelbergTransfers.cusps ReciprocityAllWeights.RankinSelbergTransfers.galFrom claim F fun E₀ _ _ _ h =>
    lifts_of_exact (transfers.pair E₀ F (fields.realOrCM E₀ (.inl (isTotallyReal_of_fractions h))) admissible)

end ReciprocityAllWeights.AdmissibleFields₃
