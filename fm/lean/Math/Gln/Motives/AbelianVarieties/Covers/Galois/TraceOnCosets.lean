import Mathlib

noncomputable section
namespace Cover.Galois
open Polynomial
variable {K n Γ : Type} [Field K] [CharZero K] [Fintype n] [DecidableEq n] [Group Γ]

theorem idempotent_eq_zero {A : Matrix n n K} (h : IsIdempotentElem A) (t : A.trace = 0) : A = 0 := by
  have i : IsIdempotentElem A.toLin' := by rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h.eq]
  have := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero i (by rwa [Matrix.trace_toLin'_eq])
  simpa using this

theorem isNilpotent_of_traces {A : Matrix n n K} (h : ∀ k, (A ^ (k + 1)).trace = 0) : IsNilpotent A := by
  obtain ⟨g, e, nd⟩ := A.charpoly.exists_eq_pow_rootMultiplicity_mul_and_not_dvd A.charpoly_monic.ne_zero 0
  generalize rootMultiplicity 0 A.charpoly = k at e
  rw [C_0, sub_zero] at e nd
  obtain ⟨a, b, ab⟩ := ((irreducible_X.coprime_iff_not_dvd).2 nd).pow_left (m := k + 1)
  have z (q : K[X]) : aeval A (q * (X ^ k * g)) = 0 := by rw [map_mul, ← e, A.aeval_self_charpoly, mul_zero]
  have tr (q : K[X]) : (aeval A (q * X)).trace = 0 := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [add_mul, map_add, Matrix.trace_add, hp, hq, add_zero]
    | monomial j c => rw [monomial_mul_X, aeval_monomial, ← Algebra.smul_def, Matrix.trace_smul, h, smul_zero]
  have fix (q : K[X]) : aeval A (q * X ^ k) * aeval A (a * X ^ (k + 1)) = aeval A (q * X ^ k) := by
    rw [← map_mul, ← sub_eq_zero, ← map_sub, ← z (-q * b)]
    congr 1
    linear_combination q * X ^ k * ab
  have idem : IsIdempotentElem (aeval A (a * X ^ (k + 1))) := by
    have := fix (a * X)
    rw [show a * X * X ^ k = a * X ^ (k + 1) by ring] at this
    generalize aeval A (a * X ^ (k + 1)) = E at this
    exact this
  have : aeval A (a * X ^ (k + 1)) = 0 := idempotent_eq_zero idem (by rw [pow_succ, ← mul_assoc, tr])
  exact ⟨k, by simpa only [this, mul_zero, one_mul, aeval_X_pow] using (fix 1).symm⟩

open Classical in
theorem coset_mem_span (ρ : Γ →* Matrix n n K) (N : Subgroup Γ) [N.Normal] [Finite (Γ ⧸ N)] {x : Matrix n n K}
    (hx : ∀ g ∈ N, Commute (ρ g) x) (q : Γ ⧸ N) :
    (fun σ : Γ => if (σ : Γ ⧸ N) = q then (x * ρ σ).trace else 0) ∈ Submodule.span K
      (Set.range fun g σ : Γ => if ((g * σ : Γ) : Γ ⧸ N) = 1 then (ρ (g * σ)).trace else 0) := by
  let B (q : Γ ⧸ N) := Submodule.span K (ρ '' {g : Γ | (g : Γ ⧸ N) = q})
  have mem {g : Γ} {q} (h : (g : Γ ⧸ N) = q) : ρ g ∈ B q := Submodule.subset_span ⟨g, h, rfl⟩
  have mul (a b) : B a * B b ≤ B (a * b) := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨g, rfl, rfl⟩, _, ⟨h, rfl, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨g * h, rfl, map_mul ..⟩
  have pow {y} (hy : y ∈ B q) (k : ℕ) : y ^ k ∈ B (q ^ k) := by
    induction k with
    | zero => simpa using mem (g := 1) rfl
    | succ k ih => rw [pow_succ, pow_succ]; exact mul _ _ (Submodule.mul_mem_mul ih hy)
  have move {x} (hx : ∀ g ∈ N, Commute (ρ g) x) (g : Γ) {y} (hy : y ∈ B g) : y * x = ρ g * x * ρ g⁻¹ * y := by
    refine LinearMap.eqOn_span (f := .mulRight K x) (g := .mulLeft K (ρ g * x * ρ g⁻¹)) ?_ hy
    rintro _ ⟨h, e, rfl⟩
    change ρ h * x = ρ g * x * ρ g⁻¹ * ρ h
    rw [mul_assoc, ← map_mul, mul_assoc, ← (hx _ (QuotientGroup.eq.1 e.symm)).eq, ← mul_assoc, ← map_mul,
      mul_inv_cancel_left]
  have conj (g : Γ) : ∀ h ∈ N, Commute (ρ h) (ρ g * x * ρ g⁻¹) := fun h hh => by
    have := move hx g (mem (g := h * g) (by simpa using hh))
    rw [Commute, SemiconjBy, ← mul_assoc, ← mul_assoc, ← map_mul, this, mul_assoc _ (ρ (h * g)), ← map_mul,
      mul_inv_cancel_right]
  let T (z : Matrix n n K) : B q →ₗ[K] K := Matrix.traceLinearMap n K K ∘ₗ .mulLeft K z ∘ₗ (B q).subtype
  have key : T x ∈ Submodule.span K (Set.range fun g : {g : Γ // (g : Γ ⧸ N) = q⁻¹} => T (ρ g)) := by
    refine FiniteDimensional.mem_span_of_iInf_ker_le_ker fun ⟨y, hy⟩ h => ?_
    have tr {z} (hz : z ∈ B q⁻¹) : (z * y).trace = 0 :=
      LinearMap.eqOn_span (f := Matrix.traceLinearMap n K K ∘ₗ .mulRight K y) (g := 0)
        (by rintro _ ⟨g, e, rfl⟩; exact (Submodule.mem_iInf _).1 h ⟨g, e⟩) hz
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 (orderOf_pos q)
    have one : q ^ (m + 1) = 1 := hm ▸ pow_orderOf_eq_one q
    have nil : IsNilpotent (y ^ (m + 1)) := isNilpotent_of_traces fun k => by
      rw [← pow_mul, Nat.mul_succ, ← add_assoc, pow_succ]
      refine tr (eq_inv_of_mul_eq_one_left (a := q ^ ((m + 1) * k + m)) (b := q) ?_ ▸ pow hy _)
      rw [← pow_succ, add_assoc, pow_add, pow_mul, one, one_pow, one_mul]
    have (k : ℕ) : ∃ z, (∀ g ∈ N, Commute (ρ g) z) ∧ (x * y) ^ k = z * y ^ k := by
      induction k with
      | zero => exact ⟨1, by simp⟩
      | succ k ih =>
        obtain ⟨z, c, e⟩ := ih
        obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (q ^ k)
        refine ⟨z * (ρ g * x * ρ g⁻¹), fun h hh => (c h hh).mul_right (conj g h hh), ?_⟩
        rw [pow_succ, e, mul_assoc, ← mul_assoc _ x, move hx g (hg ▸ pow hy k)]
        simp only [pow_succ, mul_assoc]
    obtain ⟨z, c, e⟩ := this (m + 1)
    have cm : Commute z (y ^ (m + 1)) := by
      simpa [commute_iff_eq] using (move c 1 (y := y ^ (m + 1)) (by simpa [one] using pow hy (m + 1))).symm
    exact (Matrix.isNilpotent_trace_of_isNilpotent (IsNilpotent.of_pow (e ▸ cm.isNilpotent_mul_left nil))).eq_zero
  let E : (B q →ₗ[K] K) →ₗ[K] Γ → K := .pi fun σ =>
    if h : (σ : Γ ⧸ N) = q then LinearMap.applyₗ (⟨ρ σ, mem h⟩ : B q) else 0
  have hE (z) : E (T z) = fun σ : Γ => if (σ : Γ ⧸ N) = q then (z * ρ σ).trace else 0 := by
    ext σ
    simp only [E, LinearMap.pi_apply]
    split_ifs <;> rfl
  rw [← hE, ← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_ key
  rintro _ ⟨g, rfl⟩
  refine Submodule.subset_span ⟨g, ?_⟩
  simp only [hE, QuotientGroup.mk_mul, g.2, inv_mul_eq_one, map_mul, eq_comm (a := q)]

end Cover.Galois
