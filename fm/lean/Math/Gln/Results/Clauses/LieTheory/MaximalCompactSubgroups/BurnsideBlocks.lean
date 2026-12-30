import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Defs

set_option autoImplicit false

noncomputable section

open Matrix

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

namespace Blocks

section Abstract

variable {R V : Type} [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V] [FiniteDimensional ℂ V]

theorem burnside [IsSimpleModule R V] (f : V →ₗ[ℂ] V) : ∃ r : R, ∀ v, f v = r • v := by
  let f' : Module.End (Module.End R V) V :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun g v => by
        obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed (A := R) (V := V) ℂ).2 g
        simp }
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℂ) (M := V)
  obtain ⟨r, hr⟩ := jacobson_density f' s
  refine ⟨r, fun v => ?_⟩
  induction hs.ge (trivial : v ∈ ⊤) using Submodule.span_induction with
  | mem m hm => exact hr m hm
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add, smul_add, h₁, h₂]
  | smul g _ _ h => rw [map_smul, h, smul_comm]

variable (R V) in
theorem parts [IsSemisimpleModule R V] : ∃ (N : ℕ) (d : Fin N → ℕ) (p : ∀ i, V →ₗ[ℂ] (Fin (d i + 1) → ℂ))
    (j : ∀ i, (Fin (d i + 1) → ℂ) →ₗ[ℂ] V), (∀ i w, p i (j i w) = w) ∧ (∀ i k, i ≠ k → ∀ w, p i (j k w) = 0) ∧
    (∀ v, ∑ i, j i (p i v) = v) ∧ (∀ i (r : R) v, j i (p i (r • v)) = r • j i (p i v)) ∧
    ∀ i (f : (Fin (d i + 1) → ℂ) →ₗ[ℂ] (Fin (d i + 1) → ℂ)), ∃ r : R, ∀ w, f w = p i (r • j i w) := by
  have : Module.Finite R V := Module.Finite.of_restrictScalars_finite ℂ R V
  obtain ⟨N, X, e₀, hX⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R V
  let e : V ≃ₗ[R] ∀ i, X i := e₀.trans DFinsupp.linearEquivFunOnFintype
  have fin i : FiniteDimensional ℂ (X i) := .of_injective ((X i).subtype.restrictScalars ℂ) Subtype.val_injective
  have hd i : ∃ d : ℕ, Nonempty (X i ≃ₗ[ℂ] (Fin (d + 1) → ℂ)) := by
    have := IsSimpleModule.nontrivial R (X i)
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℂ) (M := X i)).ne'
    exact ⟨d, ⟨(Module.finBasisOfFinrankEq ℂ (X i) hd).equivFun⟩⟩
  choose d hφ using hd
  let φ i := (hφ i).some
  let P i : V →ₗ[R] X i := LinearMap.proj i ∘ₗ e.toLinearMap
  let I i : X i →ₗ[R] V := e.symm.toLinearMap ∘ₗ LinearMap.single R (fun i => X i) i
  have h1 i w : P i (I i w) = w := by simp [P, I]
  refine ⟨N, d, fun i => (φ i).toLinearMap ∘ₗ (P i).restrictScalars ℂ, fun i => (I i).restrictScalars ℂ ∘ₗ (φ i).symm.toLinearMap,
    fun i w => ?_, fun i k h w => ?_, fun v => ?_, fun i r v => ?_, fun i f => ?_⟩
  · simp [h1]
  · simp [P, I, Pi.single_eq_of_ne h]
  · apply e.injective
    simp [P, I, Finset.univ_sum_single]
  · simp
  · obtain ⟨r, hr⟩ := burnside (R := R) ((φ i).symm.toLinearMap ∘ₗ f ∘ₗ (φ i).toLinearMap)
    refine ⟨r, fun w => ?_⟩
    have h := hr ((φ i).symm w)
    change f w = φ i (P i (r • I i ((φ i).symm w)))
    rw [map_smul, h1, ← h]
    simp

end Abstract

variable {n : Type} [Fintype n] [DecidableEq n] {S : Set (Matrix n n ℂ)}

theorem exists_alg (h1 : 1 ∈ S) (hm : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S) :
    ∃ B : Subalgebra ℂ (Matrix n n ℂ), ∀ x, x ∈ B ↔ x ∈ Submodule.span ℂ S := by
  refine ⟨(Submodule.span ℂ S).toSubalgebra (Submodule.subset_span h1) fun x y hx hy => ?_, fun _ => Iff.rfl⟩
  have h := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact hm a ha b hb

theorem exists_sub {B : Subalgebra ℂ (Matrix n n ℂ)} (hB : ∀ x, x ∈ B ↔ x ∈ Submodule.span ℂ S) {U : Submodule ℂ (n → ℂ)}
    (h : Stable S U) : ∃ W : Submodule B (n → ℂ), W.restrictScalars ℂ = U := by
  have key x (hx : x ∈ Submodule.span ℂ S) v (hv : v ∈ U) : x *ᵥ v ∈ U := by
    induction hx using Submodule.span_induction with
    | mem m hm => exact h m hm v hv
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [add_mulVec]; exact U.add_mem h₁ h₂
    | smul g _ _ h => rw [smul_mulVec]; exact U.smul_mem g h
  exact ⟨{ U.toAddSubmonoid with smul_mem' := fun r v hv => key r.1 ((hB _).1 r.2) v hv }, rfl⟩

theorem semisimple_iff {B : Subalgebra ℂ (Matrix n n ℂ)} (hB : ∀ x, x ∈ B ↔ x ∈ Submodule.span ℂ S) :
    IsSemisimple S ↔ IsSemisimpleModule B (n → ℂ) := by
  have st (W : Submodule B (n → ℂ)) : Stable S (W.restrictScalars ℂ) := fun x hx v hv =>
    W.smul_mem ⟨x, (hB x).2 (Submodule.subset_span hx)⟩ hv
  constructor
  · intro h
    refine (isSemisimpleModule_iff _ _).2 ⟨fun W => ?_⟩
    obtain ⟨U, hc, hU⟩ := h _ (st W)
    obtain ⟨W', rfl⟩ := exists_sub hB hU
    exact ⟨W', (Submodule.isCompl_restrictScalars_iff ..).1 hc⟩
  · intro h U hU
    obtain ⟨W, rfl⟩ := exists_sub hB hU
    obtain ⟨W', hc⟩ := exists_isCompl W
    exact ⟨_, (Submodule.isCompl_restrictScalars_iff ..).2 hc, st W'⟩

end Blocks

open Blocks in
theorem st_blocks : St_Blocks := by
  intro A m _ _ _ S ss
  obtain ⟨B, hB⟩ := exists_alg (S := Set.range S) ⟨1, map_one S⟩ (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a * b, map_mul S a b⟩)
  have := (semisimple_iff hB).1 ss
  obtain ⟨N, d, p, j, h1, h2, h3, h4, h5⟩ := parts B (m → ℂ)
  refine ⟨Fin N, inferInstance, d, fun i => LinearMap.toMatrix' (p i), fun i => LinearMap.toMatrix' (j i),
    fun i => ?_, fun i k h => ?_, ?_, fun i x hx => ?_, fun i => ?_⟩
  · refine ext_iff_mulVec.2 fun v => ?_
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, h1, one_mulVec]
  · refine ext_iff_mulVec.2 fun v => ?_
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, h2 i k h, zero_mulVec]
  · refine ext_iff_mulVec.2 fun v => ?_
    simp only [sum_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, h3, one_mulVec]
  · refine ext_iff_mulVec.2 fun v => ?_
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    exact h4 i ⟨x, (hB x).2 (Submodule.subset_span hx)⟩ v
  · refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨⟨r, hr⟩, h⟩ := h5 i (toLin' y)
    have hy : y = LinearMap.toMatrix' (p i) * r * LinearMap.toMatrix' (j i) := by
      refine ext_iff_mulVec.2 fun v => ?_
      simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
      exact h v
    rw [hy]
    have hr' := (hB r).1 hr
    clear hy h hr
    induction hr' using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [Matrix.mul_add, Matrix.add_mul]; exact Submodule.add_mem _ h₁ h₂
    | smul g _ _ h => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ g h

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
