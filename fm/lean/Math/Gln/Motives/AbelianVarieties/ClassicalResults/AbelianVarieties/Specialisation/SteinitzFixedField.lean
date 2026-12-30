import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Specialisation.SteinitzRelative
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Algebra.FreeAlgebra.Cardinality
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open Cardinal

theorem mem_of_forall_fixed {F K : Type} [Field F] [CharZero F] [Field K] [IsAlgClosed K] [Algebra F K] (x : K)
    (h : ∀ c : K ≃+* K, (∀ a, c (algebraMap F K a) = algebraMap F K a) → c x = x) : x ∈ Set.range (algebraMap F K) := by
  by_cases hx : IsAlgebraic F x
  · have := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (K := algebraicClosure F K)
      ⟨x, mem_algebraicClosure_iff.2 hx⟩).2 fun g => by
        obtain ⟨c, hc⟩ := exists_ringAut_extend K g.toRingEquiv
        refine Subtype.ext ((hc ⟨x, _⟩).symm.trans (h c fun a => ?_))
        rw [IsScalarTower.algebraMap_apply F (algebraicClosure F K) K, hc]
        exact congrArg _ (g.commutes a)
    obtain ⟨a, ha⟩ := this
    exact ⟨a, congrArg Subtype.val ha⟩
  · exfalso
    let : Algebra (Polynomial F) K := (Polynomial.aeval x).toRingHom.toAlgebra
    have e (p : Polynomial F) : algebraMap (Polynomial F) K p = Polynomial.aeval x p := rfl
    have : FaithfulSMul (Polynomial F) K :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (transcendental_iff_injective.1 hx)
    obtain ⟨c, hc⟩ := exists_ringAut_extend K (Polynomial.algEquivAevalXAddC (1 : F)).toRingEquiv
    have h1 := h c fun a => by simpa [e] using hc (Polynomial.C a)
    have h2 : c x = x + 1 := by simpa [e] using hc Polynomial.X
    rw [h1] at h2
    simp at h2

theorem stIso : StIso := by
  refine ⟨fun Ω _ _ _ s R _ _ i ev alg hi hev => ?_, fun F _ x h => ?_⟩
  · let := i.toAlgebra
    let := ev.toAlgebra
    have : FaithfulSMul R Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 hi
    have : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2 hev
    have : Nontrivial R := ev.domain_nontrivial
    have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (s : Set Ω)) Ω := ⟨alg⟩
    have h0 : ℵ₀ < #ℂ := by rw [Cardinal.mk_complex]; exact aleph0_lt_continuum
    have hc : #Ω = #ℂ := by
      refine le_antisymm ?_ (mk_le_of_injective (algebraMap ℂ Ω).injective)
      have h1 := Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin ℂ (s : Set Ω)) Ω
      have h2 := Algebra.lift_cardinalMk_adjoin_le ℂ (s : Set Ω)
      simp only [lift_id] at h2
      exact h1.trans (max_le (h2.trans (sup_le (sup_le le_rfl (mk_le_aleph0.trans h0.le)) h0.le)) h0.le)
    obtain ⟨v, hv⟩ := exists_isTranscendenceBasis R Ω
    obtain ⟨w, hw⟩ := exists_isTranscendenceBasis R ℂ
    have e1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hv mk_le_aleph0 (hc ▸ h0)
    have e2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hw mk_le_aleph0 h0
    obtain ⟨e⟩ := Cardinal.eq.1 (e1.symm.trans (hc.trans e2))
    exact exists_ringEquiv_of_bases hv hw e (RingEquiv.refl R)
  · obtain ⟨a, rfl⟩ := mem_of_forall_fixed (F := F) x fun c hc => h c fun a ha => hc ⟨a, ha⟩
    exact a.2

end AbelianMotives.ClassicalResults₂.HalfTwist₂
