import Gln.Reciprocity.FontaineMazur.HodgeTateWeights.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.HodgeTate.Local
import Gln.Reciprocity.FontaineMazur.Comparison.HasseWeil.Weights

open Matrix Topology Filter

namespace FontaineMazurTheory

variable {F : Type} [Field F] [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}
  {e : AlgebraicClosure F →+* PadicAlgCl ℓ} {h h' : Multiset ℤ}

local notation "𝕜" => PadicAlgCl ℓ

namespace HasSignedWeights

open Checks.SerreFactorWeights
open Checks.NonnegWeightExamples (completedAction)

theorem count (has : HasSignedWeights ρ e h) (n : ℤ) : Module.finrank ℂ_[ℓ] (Submodule.span ℂ_[ℓ] (weightVectors ρ e n)) = h.count n := by
  obtain ⟨x, a, rfl, near⟩ := has
  change ∀ᶠ g : Gal(𝕜/ℚ_[ℓ]) in 𝓝 1, ∃ σ : Gal(AlgebraicClosure F/F), (∀ y, e (σ y) = g (e y)) ∧ ∀ j,
    (ρ σ).val.map (algebraMap _ ℂ_[ℓ]) *ᵥ (fun i => completedAction g (x j i)) = (cyclo g)⁻¹ ^ a j • x j at near
  have span : Submodule.span ℂ_[ℓ] (weightVectors ρ e n) = Submodule.span ℂ_[ℓ] (Set.range (x ∘ (Subtype.val : {j // n = a j} → Fin r))) := by
    rw [Set.range_comp, Subtype.range_coe_subtype]
    refine le_antisymm (Submodule.span_le.2 fun v mem => x.mem_span_image.2 fun j ne => ?_) (Submodule.span_mono ?_)
    · refine sub_eq_zero.1 (tate_near_one e (Finsupp.mem_support_iff.1 ne) ((near.and mem).mono fun g ⟨⟨σ, comm, eq⟩, fixed⟩ => ?_))
      rw [zpow_sub₀ (cyclo_ne_zero g), div_eq_mul_inv, ← _root_.inv_zpow]
      exact repr_semilinear x _ eq (fixed σ comm) j
    · rintro _ ⟨j, rfl, rfl⟩
      refine near.mono fun g ⟨σ, comm, eq⟩ σ' comm' => ?_
      obtain rfl : σ = σ' := AlgEquiv.ext fun y => e.injective ((comm y).trans (comm' y).symm)
      rw [eq, smul_smul, ← mul_zpow, mul_inv_cancel₀ (cyclo_ne_zero g), _root_.one_zpow, one_smul]
  rw [span, finrank_span_eq_card (x.linearIndependent.comp _ Subtype.val_injective), Multiset.count_map, Fintype.card_subtype]
  rfl

theorem unique (a : HasSignedWeights ρ e h) (b : HasSignedWeights ρ e h') : h = h' := Multiset.ext' fun n => (a.count n).symm.trans (b.count n)

open Checks.DeRhamExamples in
theorem of_twist {k : ℤ} (has : HasSignedWeights (twist ρ k) e h) : HasSignedWeights ρ e (h.map (· + k)) := by
  obtain ⟨x, a, rfl, near⟩ := has
  refine ⟨x, (a · + k), (Multiset.map_map (· + k) a _).symm, near.mono fun g ⟨σ, comm, eq⟩ => ⟨σ, comm, fun j => ?_⟩⟩
  have scalar : (twist ρ k σ).val.map (algebraMap 𝕜 ℂ_[ℓ]) = cyclo g ^ k • (ρ σ).val.map (algebraMap 𝕜 ℂ_[ℓ]) := by
    rw [twist_val, ← algebraMap_smul 𝕜, Matrix.map_smul' _ _ _ (map_mul _), ← IsScalarTower.algebraMap_apply, map_zpow₀, cyclo_eq comm]
  rw [← cyclo] at eq ⊢
  rw [zpow_add₀ (inv_ne_zero (cyclo_ne_zero g)), mul_comm, mul_smul, ← eq j, scalar, smul_mulVec, _root_.inv_zpow,
    inv_smul_smul₀ (zpow_ne_zero k (cyclo_ne_zero g))]

end HasSignedWeights

namespace Weights

open PeriodRingTheory Automorphy.Serre.Tate
open DeRham.Kummer (action decomposition decomposition_apply)
open Traces.Galois (inclusion)
open Character.Euler (extendedTrace)

attribute [local instance] nonarchimedean_gal

theorem hasSignedWeights_of_splits {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {ρ : Gal(Ω/F) →* GL (Fin r) 𝕜} {e : Ω →+* 𝕜} {a : Fin r → ℤ}
    {s : GalK ℚ_[ℓ] → Gal(Ω/F)} (splits : Splits (tateCharacter ℓ) (fun g => (ρ (s g)).val.map (toC ℤ_[ℓ] ℚ_[ℓ])) a)
    (restricts : ∀ᶠ g in 𝓝 1, ∀ y, e (s g y) = g (e y)) : HasSignedWeights ρ e (Finset.univ.val.map a) := by
  obtain ⟨f, eq, act⟩ := exists_toComplex ℓ
  obtain ⟨x, near⟩ := splits.exists_basis f _ act
  refine ⟨x, a, rfl, ?_⟩
  filter_upwards [near, restricts] with g eigen restricts
  rw [Matrix.map_map, show f ∘ toC ℤ_[ℓ] ℚ_[ℓ] = algebraMap 𝕜 ℂ_[ℓ] from funext eq, tateCharacter_apply, eq, ← IsScalarTower.algebraMap_apply,
    map_units_inv, map_inv₀] at eigen
  exact ⟨s g, restricts, eigen⟩

theorem exists_signedWeights {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] [Algebra F Ω] (deRham : IsDeRham ρ)
    (i : Ω ≃ₐ[F] AlgebraicClosure F) (e : Ω →+* 𝕜) :
    ∃ h, HasWeightsAt (extendedTrace (ρ.comp i.autCongr.toMonoidHom)) e h ∧ HasSignedWeights ρ (e.comp i.symm.toRingHom) h := by
  obtain ⟨s, near⟩ : ∃ s : GalK ℚ_[ℓ] → Gal(Ω/F), ∀ᶠ g in 𝓝 1, inclusion Ω F (s g) = decomposition e g :=
    (skolem (P := fun g σ => inclusion Ω F σ = decomposition e g)).1 ((Traces.Galois.eventually_fixes ℚ_[ℓ] (e.comp (algebraMap F Ω))).mono fun g fixes =>
      Traces.Galois.mem_range_inclusion fun x => e.injective ((decomposition_apply e g _).trans (fixes x)))
  have restricts : ∀ᶠ g in 𝓝 1, ∀ y, e.comp i.symm.toRingHom (i.autCongr (s g) y) = g (e.comp i.symm.toRingHom y) := near.mono fun g eq y =>
    (congrArg e ((i.symm_apply_apply _).trans (DFunLike.congr_fun eq (i.symm y)))).trans (decomposition_apply e g _)
  obtain ⟨t, -, E⟩ := exists_hasSection e
  obtain ⟨a, splits⟩ := E.exists_splits (ρ := fun g => (ρ (i.autCongr (s g))).val) (deRham (e.comp i.symm.toRingHom)) fun d mem =>
    restricts.mono fun g eq => mem g _ (action ℓ g).toAlgHom eq (DeRham.Kummer.isLift_action g)
  refine ⟨_, splits.hasTraceWeights.congr (near.mono fun g eq => ?_), hasSignedWeights_of_splits splits restricts⟩
  rw [← eq, Character.Euler.extendedTrace_inclusion]
  exact (AddMonoidHom.map_trace (toC ℤ_[ℓ] ℚ_[ℓ]) _).symm

end Weights

end FontaineMazurTheory
