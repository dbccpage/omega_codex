import Gln.Reciprocity.FontaineMazur.Automorphy.Weights.TensorProduct
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Traces
import Gln.Reciprocity.FontaineMazur.Automorphy.Weights.ExteriorPowers
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.DeRhamCoefficients

set_option synthInstance.maxHeartbeats 200000

open Filter Topology

namespace FontaineMazurTheory.Weights

open Character Character.Euler Traces.Galois Local.Hodge Automorphy.CMFields Automorphy.Serre.Tate

theorem hasTraceWeights_sums {G C : Type} [Group G] [TopologicalSpace G] [Field C] [MulSemiringAction G C] {χ : G →* C} {τ τ' : G → C} {h h'}
    (a : HasTraceWeights χ τ h) (a' : HasTraceWeights χ τ' h') : HasTraceWeights χ (fun g => τ g * τ' g) (sums h h') := by
  obtain ⟨ι, _, n, b, c, near, total⟩ := a
  obtain ⟨κ, _, n', b', c', near', total'⟩ := a'
  refine ⟨ι × κ, inferInstance, fun i => n i.1 + n' i.2, fun i => b i.1 * b' i.2, fun i => c i.1 * c' i.2, ?_, fun f => ?_⟩
  · filter_upwards [near, near'] with g e e'
    rw [← e, ← e', Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [zpow_add₀ ((Group.isUnit g).map χ).ne_zero, smul_mul']
    ring
  · rw [sums, Multiset.map_bind, Multiset.sum_bind, ← total, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Multiset.map_map, ← total', Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by dsimp only [Function.comp_apply]; ring

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ w w' : ℕ} [Fact ℓ.Prime] {H T : Subgroup Gal(Ω/ℚ)}
  {τ τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ} {W W' : (Ω →+* PadicAlgCl ℓ) → Multiset ℤ}

structure IsGeometricTrace (H : Subgroup Gal(Ω/ℚ)) (w : ℕ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) (W : (Ω →+* PadicAlgCl ℓ) → Multiset ℤ) : Prop where
  arith : Arith H w τ
  deRham : HasDeRhamTranslates τ
  weights : ∀ e, HasWeightsAt τ e (W e)

theorem exists_finite_values (h : Arith H w τ) : ∃ V : Submodule ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] V ∧ ∀ g, τ g ∈ V := by
  obtain ⟨bad, h⟩ := h
  obtain ⟨E, finite, mem⟩ := h.rational
  obtain ⟨s, span⟩ := (Submodule.fg_iff_finiteDimensional E.toSubalgebra.toSubmodule).2 finite
  refine ⟨.span ℚ_[ℓ] s, inferInstance, (dense_goodFrobenius Ω bad).induction (fun φ ⟨p, good⟩ => ?_)
    ((Submodule.closed_of_finiteDimensional _).preimage h.continuous)⟩
  exact Submodule.span_subset_span ℚ ℚ_[ℓ] _ (span.ge (pow_one φ ▸ mem good 1))

namespace IsGeometricTrace

theorem conjugate [H.Normal] (h : IsGeometricTrace H w τ W) (γ : Gal(Ω/ℚ)) :
    IsGeometricTrace H w (conjugateBy γ τ) fun e => W (e.comp γ.toRingHom) :=
  ⟨arith_conjugateBy h.arith γ, fun a b => by simpa only [conjugateBy, mul_assoc] using h.deRham (γ⁻¹ * a) (b * γ),
    fun _ => hasWeightsAt_comp.1 (h.weights _)⟩

variable [IsAlgClosed Ω]

theorem mul (h : IsGeometricTrace H w τ W) (h' : IsGeometricTrace H w' τ' W') :
    IsGeometricTrace H (w + w') (τ * τ') fun e => sums (W e) (W' e) := by
  obtain ⟨V, _, mem⟩ := exists_finite_values h'.arith
  exact ⟨h.arith.mul h'.arith, fun a b => mul_mem_of_finite (h.deRham a b) (h'.deRham a b) V fun _ => mem _,
    fun e => (hasTraceWeights_sums (h.weights e) (h'.weights e)).congr (.of_forall fun _ => (map_mul ..).symm)⟩

theorem res (h : IsGeometricTrace H w τ W) (le : T ≤ H) (isOpen : IsOpen (T : Set Gal(Ω/ℚ))) : IsGeometricTrace T w (Character.res T τ) W := by
  classical
  obtain ⟨V, _, mem⟩ := exists_finite_values h.arith
  have := T.quotient_finite_of_isOpen isOpen
  have := Fintype.ofFinite (Gal(Ω/ℚ) ⧸ T)
  refine ⟨h.arith.res le isOpen, fun a b => ?_, fun e => (h.weights e).congr ?_⟩
  · have indicator := Local.Parameters.AtEll.mem_deRhamAlgClosure (Local.Parameters.AtEll.isAdmissible_perm ℓ isOpen (a⁻¹ : Gal(Ω/ℚ)) b)
    convert mul_mem_of_finite indicator (h.deRham a b) V fun _ => mem _ using 2 with g
    have iff : g • (b : Gal(Ω/ℚ) ⧸ T) = (a⁻¹ : Gal(Ω/ℚ)) ↔ a * g * b ∈ T := eq_comm.trans (QuotientGroup.eq.trans (by rw [inv_inv, mul_assoc]; rfl))
    simp only [Pi.mul_apply, Local.Parameters.AtEll.perm_apply, Matrix.of_apply, iff, Character.res, Set.indicator_apply, SetLike.mem_coe, boole_mul]
  · filter_upwards [(DeRham.Kummer.continuous_decomposition e).tendsto' 1 1 (map_one _) (isOpen.mem_nhds T.one_mem)] with g near
    exact congrArg _ (res_of_mem near).symm

theorem comp_eq (h : IsGeometricTrace H w τ W) {γ : Gal(Ω/ℚ)} (mem : γ ∈ H) (e : Ω →+* PadicAlgCl ℓ) : W (e.comp γ.toRingHom) = W e :=
  (hasWeightsAt_comp.1 (h.weights _)).unique (by simpa only [h.arith.isTrace.conj γ mem] using h.weights e)

end IsGeometricTrace

end FontaineMazurTheory.Weights
