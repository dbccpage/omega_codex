import Gln.Reciprocity.FontaineMazur.WeightZeroStatement
import Gln.Reciprocity.FontaineMazur.Traces.Galois.BaseField
import Gln.Reciprocity.FontaineMazur.Traces.Galois.BoundedConductor
import Gln.Reciprocity.FontaineMazur.Traces.Galois.UnipotentFiniteImage
import Gln.ForMathlib.Lattices.LatticeLemmas

noncomputable section

open NumberField

namespace FontaineMazurTheory.Traces.Galois

variable (h : UPlus) (core : ∀ R : Rep, R.BoundedConductor → (∀ g, (R.ρ g).det = 1) →
  ((R.trace · 1) '' {p | R.Good p}).Finite)
include h core

section

variable {Ω : Type} [Field Ω] [CharZero Ω] {ℓ : ℕ} [Fact ℓ.Prime]

theorem fewTraces [IsGalois ℚ Ω] [IsAlgClosed Ω] {first : ℕ} {N : Subgroup Gal(Ω/ℚ)}
    (unramified : UnramifiedFrom first N) (finite : FiniteInertia ℓ N) : HasFinitelyManyTraces ℓ N := by
  intro r ρ hρ le rank det
  have few := core _ (boundedConductor h hρ (unramified.mono le_rfl le) rank (finite.mono le)) det
  exact few.subset (Set.range_subset_iff.2 (trace_mem_of_isClosed hρ few.isClosed
    fun p hp good => ⟨p, ⟨hp, good⟩, by simp [Rep.trace]⟩))

theorem finite_range {K : Type} [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω] {r : ℕ}
    (ρ : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl ℓ)) (hρ : Continuous ρ)
    (ramified : {𝔭 : Ideal (𝓞 K) | ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ σ ∈ 𝔓.inertia Gal(Ω/K), ρ σ ≠ 1}.Finite)
    (inertia : ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → (ℓ : 𝓞 Ω) ∈ 𝔓 → (ρ '' 𝔓.inertia Gal(Ω/K)).Finite) :
    (Set.range ρ).Finite := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : IsAlgClosure ℚ Ω := .ofAlgebraic ℚ K Ω
  obtain ⟨first, unramified⟩ := exists_unramifiedFrom_inducedKernel ρ ramified
  have continuous := Units.continuous_val.comp hρ
  obtain ⟨E, _, mem⟩ := LatticeLemmas.LatticeOfBounded.exists_finite_field ρ continuous
  have ker := ρ.ker_comp_of_injective (Units.coeHom _) Units.val_injective
  have isOpen := (fewTraces h core unramified (finiteInertia_inducedKernel ρ inertia)).isOpen_ker
    (isOpenEmbedding_inclusion Ω K) ((Units.coeHom _).comp ρ) continuous
    (LinearMap.range (E.val.toLinearMap.mapMatrix (m := Fin r) (n := Fin r)))
    (fun σ => ⟨.of fun i j => ⟨_, mem σ i j⟩, rfl⟩) (by rw [ker]; exact Subgroup.normalCore_le _)
  rw [ker] at isOpen
  have := ρ.ker.quotient_finite_of_isOpen isOpen
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ).toEquiv

end

theorem weightZeroImpliesFiniteImage : WeightZeroImpliesFiniteImage :=
  fun _ _ _ _ _ _ => finite_range h core

end FontaineMazurTheory.Traces.Galois
