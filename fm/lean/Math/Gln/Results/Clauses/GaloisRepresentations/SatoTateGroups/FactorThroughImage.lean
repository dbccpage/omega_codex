import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.TensorCharacterSumsFactor

set_option autoImplicit false

noncomputable section

open NumberField MeasureTheory Filter Topology Function Matrix
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld)
open Lift (U)
open Transfer (Grp)

namespace Factor

theorem vanish {D : Datum} {k : Fld} [NumberField k] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] {φ : Grp D k →ₜ* H} {g : RamanujanSelberg.Pl k → image φ}
    (h : Distribution φ g) (f : image φ → ℂ) (hc : Continuous f) (cl : ∀ x y, f (x * y * x⁻¹) = f y) (e : ∀ᶠ v in cofinite, f (g v) = 0) (y) : f y = 0 := by
  have := h.compact
  borelize ↥(image φ)
  let μ : Measure (image φ) := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨by rw [← TopologicalSpace.PositiveCompacts.coe_top]; exact Measure.haarMeasure_self⟩
  have m := h.logarithmic μ (fun x => (‖f x‖ : ℝ)) (Complex.continuous_ofReal.comp hc.norm) fun x y => by rw [cl]
  have z := tendsto_nhds_unique m (mean_zero _ _ (e.mono fun v e => by simp [e]))
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at z
  by_contra n
  exact (hc.norm.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (HasCompactSupport.of_compactSpace _) (fun _ => norm_nonneg _) (norm_ne_zero_iff.2 n)).ne' z

theorem joint {D : Datum} {k : Fld} [NumberField k] (h : Sums D k) (a b : ℕ) {s : ℕ} (m : Option (Fin s) → ℕ) (σ : ∀ o, Rep D k (m o)) (z : RamanujanSelberg.Pl k → Grp D k) (f : ∀ v, IsFrobenius v (z v))
    (e : ∀ᶠ v in cofinite, ∑ i, (σ (some i) (z v)).val.trace = (σ none (z v)).val.trace ^ a * conj (σ none (z v)).val.trace ^ b) :
    ∃ t : ∀ i, image (σ none) →ₜ* U (m (some i)), (∀ i w, t i (toImage (σ none) w) = σ (some i) w) ∧ ∀ y, ∑ i, (t i y).val.trace = y.val.val.trace ^ a * conj y.val.val.trace ^ b := by
  obtain ⟨c, p, -⟩ := h.joint (Option (Fin s)) m σ
  have dist := c z f
  have := dist.compact
  let r (o) : image (family σ) →* U (m o) := (Pi.evalMonoidHom (fun o => U (m o)) o).comp (image (family σ)).subtype
  have hr (o) : Continuous (r o) := (continuous_apply o).comp continuous_subtype_val
  let π : image (family σ) →* image (σ none) := (r none).codRestrict (image (σ none)) fun g => (p none).le ⟨g.val, g.2, rfl⟩
  have o : Surjective π := fun y => by
    obtain ⟨g, hg, e⟩ := (p none).ge y.2
    exact ⟨⟨g, hg⟩, Subtype.ext e⟩
  have e0 (w) : π (toImage (family σ) w) = toImage (σ none) w := Subtype.ext rfl
  have e1 (i w) : r (some i) (toImage (family σ) w) = σ (some i) w := rfl
  obtain ⟨t, ht, hs⟩ := core (a := a) (b := b) π (fun i => r (some i)) ((hr none).subtype_mk _) (fun _ => hr _) o _ (vanish dist) (e.mono fun v e => by
    simp only [e0, e1]
    exact e)
  exact ⟨t, fun i w => (congrArg (t i) (e0 w).symm).trans ((ht i _).trans (e1 i w)), hs⟩

end Factor

theorem s_factor : St_factor := fun D k _ h n a b s d ρ τ z f e => by
  obtain ⟨m, rfl, rfl⟩ : ∃ m : Option (Fin s) → ℕ, n = m none ∧ d = fun i => m (some i) := ⟨fun o => o.elim n d, rfl, rfl⟩
  obtain ⟨σ, rfl, rfl⟩ : ∃ σ : ∀ o, Rep D k (m o), ρ = σ none ∧ τ = fun i => σ (some i) := ⟨fun o => Option.rec (motive := fun o => Rep D k (m o)) ρ τ o, rfl, rfl⟩
  exact Factor.joint h.sums a b m σ z f e

end MainClauses.ArithmeticGeometry.Name
