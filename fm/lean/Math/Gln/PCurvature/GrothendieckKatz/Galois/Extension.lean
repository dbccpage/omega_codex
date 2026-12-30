import Gln.PCurvature.GrothendieckKatz.Galois.Pluecker

noncomputable section

open Module Polynomial
open scoped Matrix Kronecker

namespace GrothendieckKatz

namespace Extension

variable {k L M : Type} [Field k] [Field L] [Algebra k L] [Field M] [Algebra k M] [Algebra L M]
  {n : ℕ} {A : Derivation k L L → Matrix (Fin n) (Fin n) L} {N : Matrix (Fin n) (Fin n) L}
  {c c' : Construction} {y : c.Index n → M} {z : c'.Index n → M}

def lieApply (c : Construction) (N : Matrix (Fin n) (Fin n) L) (y : c.Index n → M) :
    c.Index n → M :=
  c.lieAct (N.map (algebraMap L M)) *ᵥ y

theorem lieApply_smul (b : M) : lieApply c N (b • y) = b • lieApply c N y :=
  Matrix.mulVec_smul _ _ _

theorem lieApply_unit (u : Unit → M) : lieApply .unit N u = 0 :=
  Matrix.zero_mulVec u

theorem lieApply_dual_self (u : Fin n → M) :
    lieApply (.dual .self) N u = -(u ᵥ* N.map (algebraMap L M)) := by
  rw [← Matrix.mulVec_transpose, ← Matrix.neg_mulVec]
  rfl

theorem lieApply_sum :
    lieApply (c.sum c') N (Sum.elim y z) = Sum.elim (lieApply c N y) (lieApply c' N z) := by
  refine (Matrix.fromBlocks_mulVec (c.lieAct (N.map (algebraMap L M))) 0 0
    (c'.lieAct (N.map (algebraMap L M))) (Sum.elim y z)).trans ?_
  simp [lieApply]

theorem kronecker_mulVec {ι κ : Type} [Fintype ι] [Fintype κ] (P : Matrix ι ι M) (Q : Matrix κ κ M)
    (u : ι → M) (v : κ → M) :
    (P ⊗ₖ Q) *ᵥ (fun t => u t.1 * v t.2) = fun t => (P *ᵥ u) t.1 * (Q *ᵥ v) t.2 := by
  ext t
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

theorem lieApply_tensor (i : c.Index n) (j : c'.Index n) :
    lieApply (c.tensor c') N (fun t => y t.1 * z t.2) (i, j) =
      lieApply c N y i * z j + y i * lieApply c' N z j := by
  have h (P : Matrix (c.Index n) (c.Index n) M) (Q : Matrix (c'.Index n) (c'.Index n) M) :
      ((P ⊗ₖ 1 + 1 ⊗ₖ Q) *ᵥ fun t => y t.1 * z t.2) (i, j) =
        (P *ᵥ y) i * z j + y i * (Q *ᵥ z) j := by
    simp only [Matrix.add_mulVec, kronecker_mulVec, Matrix.one_mulVec, Pi.add_apply]
  exact h _ _

theorem lieAct_mulVec_comp (τ : Dual L M) : c.lieAct N *ᵥ (τ ∘ y) = τ ∘ lieApply c N y := by
  ext i
  simp [lieApply, c.lieAct_map, Matrix.mulVec, dotProduct, ← Algebra.smul_def]

def HasHorizontalSpan (A : Derivation k L L → Matrix (Fin n) (Fin n) L) (c : Construction)
    (y : c.Index n → M) : Prop :=
  ∀ (D : Derivation k L L) (D' : Derivation k M M), Extends D D' →
    ∃ a : M, ∀ i, D' (y i) + lieApply c (A D) y i = a * y i

theorem HasHorizontalSpan.smul (hy : HasHorizontalSpan A c y) {b : M} (hb : b ≠ 0) :
    HasHorizontalSpan A c (b • y) := by
  intro D D' hD
  obtain ⟨a, ha⟩ := hy D D' hD
  refine ⟨a + D' b * b⁻¹, fun i => ?_⟩
  simp only [lieApply_smul, Pi.smul_apply, smul_eq_mul, Derivation.leibniz]
  linear_combination b * ha i - D' b * y i * inv_mul_cancel₀ hb

theorem HasHorizontalSpan.tensor (hy : HasHorizontalSpan A c y) (hz : HasHorizontalSpan A c' z) :
    HasHorizontalSpan A (c.tensor c') fun t => y t.1 * z t.2 := by
  intro D D' hD
  obtain ⟨a, ha⟩ := hy D D' hD
  obtain ⟨b, hb⟩ := hz D D' hD
  refine ⟨a + b, fun ⟨i, j⟩ => ?_⟩
  rw [lieApply_tensor]
  simp only [Derivation.leibniz, smul_eq_mul]
  linear_combination z j * ha i + y i * hb j

theorem HasHorizontalSpan.exists_power (hy : HasHorizontalSpan A c y) {j : c.Index n} (hj : y j = 1)
    (N : Matrix (Fin n) (Fin n) L) (i : c.Index n) (m : ℕ) :
    ∃ (c' : Construction) (z : c'.Index n → M) (a : M), HasHorizontalSpan A c' z ∧
      ∀ r ≤ m, ∃ t, z t = y i ^ r ∧ lieApply c' N z t =
        a * y i ^ r + r * y i ^ (r - 1) * (lieApply c N y i - lieApply c N y j * y i) := by
  induction m with
  | zero =>
    refine ⟨.unit, 1, 0, fun D D' _ => ⟨0, by simp [lieApply_unit]⟩, fun r hr => ⟨(), ?_⟩⟩
    simp [Nat.le_zero.1 hr, lieApply_unit]
  | succ m ih =>
    obtain ⟨c', z, a, hz, h⟩ := ih
    refine ⟨_, _, a + lieApply c N y j, hz.tensor hy, ?_⟩
    rintro (_ | r) hr
    · obtain ⟨t, ht, hNt⟩ := h 0 m.zero_le
      refine ⟨(t, j), by simp [ht, hj], ?_⟩
      rw [lieApply_tensor, ht, hNt, hj]
      simp
    · obtain ⟨t, ht, hNt⟩ := h r (by omega)
      refine ⟨(t, i), by simp [ht, pow_succ], ?_⟩
      rw [lieApply_tensor, ht, hNt]
      cases r <;> push_cast <;> ring

theorem exists_derivative {D : Derivation k L L} {D' : Derivation k M M} (hD : Extends D D')
    (τ : Dual L M) : ∃ σ : Dual L M, ∀ x, σ x = D (τ x) - τ (D' x) := by
  refine ⟨⟨⟨fun x => D (τ x) - τ (D' x), fun x x' => ?_⟩, fun b x => ?_⟩, fun _ => rfl⟩
  · simp only [map_add]
    ring
  · have h : D' (b • x) = b • D' x + D b • x := by
      rw [Algebra.smul_def b, D'.leibniz, hD b, Algebra.smul_def b, Algebra.smul_def (D b)]
      exact congrArg _ (mul_comm _ _)
    simp only [h, map_add, τ.map_smul, smul_eq_mul, D.leibniz, RingHom.id_apply]
    ring

theorem dual_aeval {σ τ : Dual L M} {x a δ : M} {Q : L[X]}
    (h : ∀ r ≤ Q.natDegree, σ (x ^ r) = τ (a * x ^ r + r * x ^ (r - 1) * δ)) :
    σ (aeval x Q) = τ (a * aeval x Q + aeval x (derivative Q) * δ) := by
  have hQ : aeval x (derivative Q) =
      ∑ r ∈ Finset.range (Q.natDegree + 1), Q.coeff r • ((r : M) * x ^ (r - 1)) := by
    rw [derivative_apply, sum_over_range _ (by simp)]
    simp [Algebra.smul_def, mul_assoc]
  rw [hQ, aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, map_smul, map_smul,
    h r (Finset.mem_range_succ_iff.1 hr)]

variable [CharZero k] [IsScalarTower k L M] [Algebra.IsAlgebraic L M]

theorem HasHorizontalSpan.exists_dual (hy : HasHorizontalSpan A c y) (hN : N ∈ galoisLie A)
    (τ : Dual L M) : ∃ σ : Dual L M, σ ∘ y = τ ∘ lieApply c N y := by
  rw [← lieAct_mulVec_comp]
  refine hN c (LinearMap.range (LinearMap.pi fun i => Dual.eval L M (y i))) ?_ (τ ∘ y) ⟨τ, rfl⟩
  rintro D _ ⟨ρ, rfl⟩
  obtain ⟨D', hD⟩ := exists_extension_field M D
  obtain ⟨a, ha⟩ := hy D D' hD
  obtain ⟨σ, hσ⟩ := exists_derivative hD ρ
  refine ⟨σ + ρ ∘ₗ LinearMap.mulLeft L a, funext fun i => ?_⟩
  change σ (y i) + ρ (a * y i) = D (ρ (y i)) + (c.lieAct (A D) *ᵥ (ρ ∘ y)) i
  rw [lieAct_mulVec_comp, hσ, ← ha, map_add, Function.comp_apply]
  ring

theorem HasHorizontalSpan.lieApply_eq (hy : HasHorizontalSpan A c y) (hN : N ∈ galoisLie A)
    {j : c.Index n} (hj : y j = 1) (i : c.Index n) : lieApply c N y i = lieApply c N y j * y i := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨Q, hQ, hQ'⟩ :=
    exists_simple_root (algebraMap L M).injective (Algebra.IsAlgebraic.isAlgebraic (y i))
  obtain ⟨c', z, a, hz, h⟩ := hy.exists_power hj N i Q.natDegree
  rw [← sub_eq_zero, ← mul_eq_zero_iff_left hQ', ← forall_dual_apply_eq_zero_iff L]
  intro τ
  obtain ⟨σ, hσ⟩ := hz.exists_dual hN τ
  have hστ : σ (aeval (y i) Q) = τ (a * aeval (y i) Q +
      aeval (y i) (derivative Q) * (lieApply c N y i - lieApply c N y j * y i)) := by
    refine dual_aeval fun r hr => ?_
    obtain ⟨t, ht, hNt⟩ := h r hr
    rw [← hNt, ← ht]
    exact congrFun hσ t
  rwa [hQ, map_zero, mul_zero, zero_add, eq_comm] at hστ

theorem HasHorizontalSpan.exists_eigenvalue (hy : HasHorizontalSpan A c y) (hN : N ∈ galoisLie A)
    (h0 : y ≠ 0) : ∃ a : M, lieApply c N y = a • y := by
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := Function.ne_iff.1 h0
  refine ⟨(y j)⁻¹ * lieApply c N y j, funext fun i => mul_left_cancel₀ (inv_ne_zero hj) ?_⟩
  have h := (hy.smul (inv_ne_zero hj)).lieApply_eq hN (j := j) (inv_mul_cancel₀ hj) i
  simp only [lieApply_smul, Pi.smul_apply, smul_eq_mul] at h ⊢
  linear_combination h

theorem lieApply_eq_zero (hN : N ∈ galoisLie A)
    (hy : ∀ (D : Derivation k L L) (D' : Derivation k M M), Extends D D' →
      ∀ i, D' (y i) + lieApply c (A D) y i = 0) : lieApply c N y = 0 := by
  have h : HasHorizontalSpan A (.sum .unit c) (Sum.elim 1 y) := by
    refine fun D D' hD => ⟨0, ?_⟩
    rw [lieApply_sum (c := .unit), lieApply_unit]
    simp [hy D D' hD]
  ext i
  have hi := h.lieApply_eq hN (j := .inl ()) rfl (.inr i)
  rw [lieApply_sum (c := .unit), lieApply_unit] at hi
  exact hi.trans (zero_mul _)

end Extension

variable {k L M : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [Field M] [Algebra k M]
  [Algebra L M] [IsScalarTower k L M] [Algebra.IsAlgebraic L M] {n : ℕ}
  {A : Derivation k L L → Matrix (Fin n) (Fin n) L} {N : Matrix (Fin n) (Fin n) L}

theorem galoisLie_stabilises (hN : N ∈ galoisLie A) (c : Construction)
    (W : Submodule M (c.Index n → M))
    (hW : ∀ (D : Derivation k L L) (D' : Derivation k M M), Extends D D' →
      ∀ w ∈ W, D' ∘ w + c.lieAct ((A D).map (algebraMap L M)) *ᵥ w ∈ W) :
    ∀ w ∈ W, c.lieAct (N.map (algebraMap L M)) *ᵥ w ∈ W := by
  obtain ⟨c', y, h0, hline, hstab⟩ := c.exists_line k W
  have hy : Extension.HasHorizontalSpan A c' y := fun D D' hD =>
    (hline D' _ (hW D D' hD)).imp fun _ h => congrFun h
  exact (hstab _).2 (hy.exists_eigenvalue hN h0)

theorem IsFundamental.eq_zero_of_mem_galoisLie {Z : Matrix (Fin n) (Fin n) M}
    (hZ : IsFundamental A Z) (hN : N ∈ galoisLie A) : N = 0 := by
  have hrow (i : Fin n) : Z i ᵥ* N.map (algebraMap L M) = 0 := by
    rw [← neg_eq_zero, ← Extension.lieApply_dual_self]
    refine Extension.lieApply_eq_zero hN fun D D' hD j => ?_
    rw [Extension.lieApply_dual_self, Pi.neg_apply, add_neg_eq_zero]
    exact congrFun₂ (hZ.2 D D' hD) i j
  have h : N.map (algebraMap L M) = 0 :=
    ((Matrix.isUnit_iff_isUnit_det Z).2 hZ.1).mul_right_eq_zero.1 (funext hrow)
  ext i j
  exact (map_eq_zero (algebraMap L M)).1 (congrFun₂ h i j)

end GrothendieckKatz
