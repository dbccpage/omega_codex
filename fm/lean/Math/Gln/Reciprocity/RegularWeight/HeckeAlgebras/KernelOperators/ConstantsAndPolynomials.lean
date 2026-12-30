import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriKernels.KernelExistence
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriKernels.ClearingDenominators

open NumberField CategoryTheory
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality.InteriorCohomologyKernel.KernelPolynomialConstants
open ChangeOfWeight Classicality Classicality.InteriorCohomologyKernel PhiModuleTheory.LocalFactorProjections PhiModuleTheory.RightInvariantOperatorEquivalence PhiModuleTheory.GroupSplittingDoubleCoset PhiModuleTheory.RepresentativeSumTranslation PhiModuleTheory.GroupAlgebraOperator PhiModuleTheory.LocalSplittingAtPlace PhiModuleTheory.PolynomialHeckeOperator PhiModuleTheory.CentralElementKernel PhiModuleTheory.HeckePowerIntegrality PhiModuleTheory.WeightedKernelStatements

theorem cfT_eq_zero_of_lt {N k : ℕ} (hk : N < k) : cfT N k = 0 := by unfold cfT; rw [if_neg (by omega)]

theorem exists_kernel_polynomial (l : ℕ) [Fact l.Prime] (E : Cf l) (N : ℕ) (ψ : ℕ → Ql l) (lam c c' : Ql l) (qn qm e : ℕ) (hq : qn = qm)
    (h0 : ∀ j ≤ N, ψ j ≠ 0) (hl : lam ≠ 0) (hlam : ∀ j ≤ N, lam * ψ j ∈ OE E) (hc : c ∈ OE E) (hc' : c' ∈ OE E) (x : Option ℕ) :
    ∃ p p' : MvPolynomial (Fin (N + 1)) (OE E),
      PhiModuleTheory.PartialProductPolynomials.hP E N ψ p * MvPolynomial.C (coeffDiscriminantScalar c c' x) * MvPolynomial.map (algebraMap ℚ (Ql l)) (tEl N (qn : ℚ) e x) =
        PhiModuleTheory.PartialProductPolynomials.hP E N ψ p' ∧
      ∀ u : ℕ → Ql l, (∀ j ≤ N, u j ≠ 0) → MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) p ≠ 0 ∧
        MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) p' = MvPolynomial.eval₂ (OE E).subtype (fun k => u k.val) p *
          coeffDiscriminantValue c c' (qm : Ql l) e (fun i : Fin N => ψ (i.val + 1) * u (i.val + 1) / (ψ i.val * u i.val)) x := by
  subst hq
  cases x with
  | some k => exact NearbyCycles.polS_holds l E N ψ lam c k h0 hl hlam hc
  | none =>
    have := NearbyCycles.polD_holds l E N ψ lam (c' ^ 2) (qn : ℚ) e h0 hl hlam (pow_mem hc' _)
      (by rw [Rat.cast_natCast]; exact natCast_mem (OE E) qn)
    rw [Rat.cast_natCast] at this
    exact this

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  [IsLocalRing (PS E 2)] {F : UnitaryHeckeFrame l E L q U} (D : ClassicalWeightData F) {μ : F.Lc.Emb → Fin (2 * Rank.r) → ℤ} (hDk : D.Ok μ)
  (a : (ArithmeticGroupCohomology.Level.triv ℚ (AutomorphicRepresentationsGL.Iw (F.pv F.v₀) (2 * Rank.r))).Act (MvPolynomial (Fin (2 * Rank.r) ⊕ Fin (2 * Rank.r)) ℚ))
include hDk

theorem consts {r : ℕ} (h h' : Fin r → MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)) (e : ℕ) :
    ∃ c c' : Ql l, c ≠ 0 ∧ c' ≠ 0 ∧ c ∈ OE E ∧ c' ∈ OE E ∧ ClearsDenominators D c' h h' ∧
      ∀ x, ∀ u ∈ (coeffDiscriminantHeckeElement (F := F) a e x).coeff.support, ∀ a' b,
        coeffDiscriminantScalar c c' x * ((coeffDiscriminantHeckeElement (F := F) a e x).coeff u : Ql l) * D.LocalWeightRep u a' b ∈ OE E := by
  have hl : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hlO : (l : Ql l) ∈ OE E := natCast_mem (OE E) l
  obtain ⟨A1, hA1⟩ := int_pow D hDk ((Finset.range (2 * Rank.r + 2)).image fun k => coeffDiscriminantHeckeElement (F := F) a e (some k))
  obtain ⟨A2, hA2⟩ := int_pow D hDk (insert (coeffDiscriminantHeckeElement (F := F) a e none) (Finset.univ.image h ∪ Finset.univ.image h'))
  have hcO : (l : Ql l) ^ A1 ∈ OE E := pow_mem hlO _
  have hc'O : (l : Ql l) ^ A2 ∈ OE E := pow_mem hlO _
  refine ⟨(l : Ql l) ^ A1, (l : Ql l) ^ A2, pow_ne_zero _ hl, pow_ne_zero _ hl, hcO, hc'O, ?_, ?_⟩
  · intro i u hu a' b
    have key : ∀ (z : MonoidAlgebra ℚ (LocalGeneralLinearGroup₂ F)), z ∈ insert (coeffDiscriminantHeckeElement (F := F) a e none) (Finset.univ.image h ∪ Finset.univ.image h') →
        (l : Ql l) ^ A2 * (z.coeff u : Ql l) * D.LocalWeightRep u a' b ∈ OE E := fun z hz => by
      by_cases hzu : u ∈ z.coeff.support
      · rw [mul_assoc]; exact hA2 z hz u hzu a' b
      · rw [Finsupp.notMem_support_iff.1 hzu, Rat.cast_zero, mul_zero, zero_mul]; exact zero_mem _
    exact ⟨key _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))),
      key _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))⟩
  · intro x u hu a' b
    cases x with
    | none =>
      have := hA2 _ (Finset.mem_insert_self _ _) u hu a' b
      have e1 : coeffDiscriminantScalar ((l : Ql l) ^ A1) ((l : Ql l) ^ A2) none = (l : Ql l) ^ A2 * (l : Ql l) ^ A2 := pow_two _
      rw [e1, mul_assoc, mul_assoc]
      exact mul_mem hc'O this
    | some k =>
      have e0 : coeffDiscriminantScalar ((l : Ql l) ^ A1) ((l : Ql l) ^ A2) (some k) = (l : Ql l) ^ A1 := rfl
      rw [e0, mul_assoc]
      by_cases hk : k < 2 * Rank.r + 2
      · exact hA1 _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩) u hu a' b
      · have e1 : coeffDiscriminantHeckeElement (F := F) a e (some k) = coeffDiscriminantHeckeElement (F := F) a e (some (2 * Rank.r + 1)) :=
          congrArg a.op ((cfT_eq_zero_of_lt (by omega)).trans (cfT_eq_zero_of_lt (by omega)).symm)
        exact hA1 _ (Finset.mem_image.2 ⟨_, Finset.mem_range.2 (by omega), e1.symm⟩) u hu a' b
end
end Classicality.InteriorCohomologyKernel.KernelPolynomialConstants
