import Gln.GaussianModel.Ramanujan.Laminations.Symbols.InvertibleDenominator
import Gln.GaussianModel.Ramanujan.Laminations.Symbols.FreeEmbedding

namespace RamanujanBound.Symbols

open TensorProduct Variety Covering

theorem shift_ratio {k Λ Γ : Type} [Field k] {X : Variety k} [Group Γ] {C : X.Covering Γ} [Ring Λ] [Algebra k Λ] (f : Λ →ₐ[k] Λ) {γ : Γ} {z : X.A}
    {D N E E' c : C.Germs (X.A ⊗[k] Λ)} (right : D * N = z • 1) (left : N * D = z • 1) (h : C.shift γ D = change C f.toLinearMap D * c)
    (h' : C.shift γ E' = change C f.toLinearMap E * c) : C.shift γ (E' * z • N) = change C f.toLinearMap (E * z • N) := by
  have (R : Type) [Ring R] [Algebra X.A R] (D N N' E c : R) (a : D * c * N' = z • 1) (b : N * D = z • 1) : E * c * z • N' = E * z • N := by
    have e := congrArg (N * ·) a
    simp only [← mul_assoc, b, smul_mul_assoc, one_mul, mul_smul_comm, mul_one] at e
    rw [mul_assoc, mul_smul_comm, e]
  rw [shift_mul, change_mul, h', map_smul, map_smul]
  refine this (C.Germs (X.A ⊗[k] Λ)) (change C f.toLinearMap D) _ _ _ _ ?_ ?_
  · rw [← h]; exact congrArg (C.shift γ) right
  · exact (change_mul f N D).symm.trans (by rw [left, map_smul, change_one]; try rfl)

variable {k Λ Γ R : Type} [Field k] {X : Variety k} [Group Γ] {C : X.Covering Γ} [Ring Λ] [Algebra k Λ] [Ring R] {p : ℕ} [Fact p.Prime]
  [CharP k p] [IsAlgClosed k] [X.Projective] [X.Integral] [C.Small] (B : X.PBasis p X.dim) (r : Twist k Λ p) {a : X.Form} (smooth : X.SmoothAlong C.I)

omit [IsAlgClosed k] [X.Projective] [X.Integral] [C.Small] in
theorem Column.exists_row {ρ : Γ → Λ} {g} (U : Column C ρ g)
    (H : ∀ v : Spot C → Fin U.n → Λ, (∀ q, ∃ w : Fin U.n → Λ, ∑ i, w i * v q i = 1) → ∃ w : Fin U.n → Λ, ∀ q, IsUnit (∑ i, w i * v q i)) :
    ∃ u : C.Germs (X.A ⊗[k] Λ), u ∈ C.formal (X.const Λ) g ∧ (∀ γ, C.shift γ u = u * constant C (ρ γ⁻¹)) ∧ UnitValues g u := by
  choose x hx nx v w one val using U.value
  obtain ⟨row, unit⟩ := H v fun q => ⟨_, one q⟩
  exact ⟨∑ i, change C (.mulLeft k (row i)) (U.u i), sum_mem fun i _ => change_mem _ (U.u_mem i),
    fun γ => by simp only [← constant_mul, map_sum, shift_mul, shift_constant, U.u_shift, Finset.sum_mul, mul_assoc],
    fun q => ⟨_, hx q, nx q, _, unit q, sum_value (fun i => .mulLeft k (row i)) (val q)⟩⟩

include smooth

theorem exists_frame (ρ : Γ →* Λ) (fix : ∀ γ e, r.root e (ρ γ) = ρ γ) {u : C.Germs (X.A ⊗[k] Λ)} (mem : u ∈ C.formal (X.const Λ) a.deg)
    (shift : ∀ γ, C.shift γ u = u * constant C (ρ γ⁻¹)) (unit : UnitValues a.deg u) : ∃ φ ψ : C.Germs (X.A ⊗[k] Lim Λ (Idx p X.dim)),
      φ ∈ C.formal (X.const _) (3 • (pole B a).deg) ∧ ψ ∈ C.formal (X.const _) (pole B a).deg ∧
        (∀ γ, C.shift γ φ = constant C (Lim.const _ (ρ γ)) * φ) ∧ (∀ γ, C.shift γ ψ = ψ * constant C (Lim.const _ (ρ γ⁻¹))) ∧
          φ * ψ = C.toGerms (((pole B a).val ^ 4) ⊗ₜ 1) ∧ ψ * φ = C.toGerms (((pole B a).val ^ 4) ⊗ₜ 1) := by
  obtain ⟨N, hN, right, left⟩ := exists_inverse B r mem smooth unit
  have s γ : C.shift γ (dilate B r a u) = dilate B r a u * constant C (Lim.const _ (ρ γ⁻¹)) := by
    rw [shift_dilate B r mem, shift, dilate_mul_constant B r mem (fix _)]
  refine ⟨(pole B a).val ^ 2 • N, _, smul_mem_formal (X.pow_mem (pole B a).mem 2) hN (by module), dilate_mem B r mem, fun γ => ?_, s, ?_, ?_⟩
  · have e := congrArg (fun φ => constant C (Lim.const (Idx p X.dim) (ρ γ)) * (N * C.shift γ φ)) right
    simp only [shift_mul, s, ← mul_assoc N, left, map_smul, show C.shift γ (1 : C.Germs (X.A ⊗[k] Lim Λ (Idx p X.dim))) = 1 from rfl] at e
    simpa only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, map_smul] using e
  · rw [smul_mul_assoc, left, toGerms_tmul, map_one, smul_smul, ← pow_add]
  · rw [mul_smul_comm, right, toGerms_tmul, map_one, smul_smul, ← pow_add]

set_option maxHeartbeats 600000 in
theorem exists_symbol (τ : R →+ C.Germs (X.A ⊗[k] Λ)) (mem : ∀ x, τ x ∈ C.formal (X.const Λ) a.deg) (unit : UnitValues a.deg (τ 1))
    (conj : Γ → R → R) (one : ∀ γ, conj γ 1 = 1) (move : Γ → Λ →ₐ[k] Λ) (c : Γ → Λ) (fix : ∀ γ e, r.root e (c γ) = c γ)
    (comm : ∀ γ e x, r.root e (move γ x) = move γ (r.root e x))
    (shift : ∀ γ x, C.shift γ (τ (conj γ x)) = change C (move γ).toLinearMap (τ x) * constant C (c γ)) :
    ∃ σ : R →+ C.Germs (X.A ⊗[k] Lim Λ (Idx p X.dim)), (∀ x, σ x ∈ C.formal (X.const _) (4 • (pole B a).deg)) ∧
      (∀ γ x, C.shift γ (σ (conj γ x)) = change C (Lim.mapₐ _ (move γ)).toLinearMap (σ x)) ∧
        ∀ x m, (∀ e, r.root e m = m) → τ x = constant C m * τ 1 → σ x = (pole B a).val ^ 4 • constant C (Lim.const _ m) := by
  obtain ⟨N, hN, right, left⟩ := exists_inverse B r (mem 1) smooth unit
  refine ⟨.ofMapSub (fun x => dilate B r a (τ x) * (pole B a).val ^ 2 • N) fun x y => by rw [map_sub, dilate_sub B r (mem x) (mem y), sub_mul],
    fun x => mul_mem_formal (dilate_mem B r (mem x)) (smul_mem_formal (X.pow_mem (pole B a).mem 2) hN rfl) (by module), fun γ x => ?_, fun x m f e => ?_⟩
  · have s x : C.shift γ (dilate B r a (τ (conj γ x))) =
        change C (Lim.mapₐ _ (move γ)).toLinearMap (dilate B r a (τ x)) * constant C (Lim.const _ (c γ)) := by
      rw [shift_dilate B r (mem _), shift, dilate_mul_constant B r (change_mem _ (mem x)) (fix γ),
        dilate_change B r (mem x) (l := (move γ).toLinearMap) (l' := (Lim.mapₐ _ (move γ)).toLinearMap) (comm γ) fun _ => rfl]
    have s₁ := s 1
    rw [one] at s₁
    rw [AddMonoidHom.coe_of_map_sub]
    exact shift_ratio _ right left s₁ (s x)
  · rw [AddMonoidHom.coe_of_map_sub, e, dilate_constant_mul B r (mem 1) f, mul_smul_comm, mul_assoc, right, mul_smul_comm, mul_one, smul_smul, ← pow_add]

set_option maxHeartbeats 400000 in
theorem Column.exists_symbol [Algebra k R] {ρ : Γ →* R} (U : Column C ρ a.deg) (α : ℕ → R →ₗ[k] Λ) (move : Γ → Λ →ₐ[k] Λ) (c : Γ → Λ)
    (fix : ∀ γ e, r.root e (c γ) = c γ) (comm : ∀ γ e x, r.root e (move γ x) = move γ (r.root e x))
    (unit : ∀ {n} (φ ψ : Fin n → R), ∑ i, ψ i * φ i = 1 → IsUnit (∑ i : Fin n, α i (φ i))) (H : ∀ i x γ, α i (x * ρ γ⁻¹) = move γ (α i x) * c γ) :
    ∃ σ : R →+ C.Germs (X.A ⊗[k] Lim Λ (Idx p X.dim)), (∀ x, σ x ∈ C.formal (X.const _) (4 • (pole B a).deg)) ∧
      (∀ γ x, C.shift γ (σ (ρ γ * x * ρ γ⁻¹)) = change C (Lim.mapₐ _ (move γ)).toLinearMap (σ x)) ∧
        ∀ x m, (∀ e, r.root e m = m) → (∀ i y, α i (y * x) = m * α i y) → σ x = (pole B a).val ^ 4 • constant C (Lim.const _ m) := by
  obtain ⟨τ, e⟩ : ∃ τ : R →+ C.Germs (X.A ⊗[k] Λ), ∀ x, τ x = ∑ i : Fin U.n, change C (α i) (U.u i * constant C x) :=
    ⟨.mk' (fun x => ∑ i : Fin U.n, change C (α i) (U.u i * constant C x)) fun x y => by simp only [map_add, mul_add, Finset.sum_add_distrib], fun _ => rfl⟩
  have nat x y (l : Λ →ₗ[k] Λ) (h : ∀ i z, α i (z * x) = l (α i (z * y))) : τ x = change C l (τ y) := by
    simp only [e, map_sum, mul_constant, change_change]
    exact Finset.sum_congr rfl fun i _ => congrArg (change C · (U.u i)) (LinearMap.ext (h i))
  obtain ⟨σ, mem, shift, col⟩ := Symbols.exists_symbol B r (a := a) smooth τ
    (fun x => by rw [e]; exact sum_mem fun i _ => change_mem _ (mul_mem_formal (U.u_mem i) (constant_mem x) (add_zero _)))
    (fun q => let ⟨x, hx, nx, v, w, one, val⟩ := U.value q
      ⟨x, hx, nx, _, unit v w one, by simpa only [e, map_one, mul_one] using sum_value (α ·) val⟩)
    (fun γ x => ρ γ * x * ρ γ⁻¹) (by simp [← map_mul]) move c fix comm fun γ x => by
      rw [mul_constant, change_change, ← nat (x * ρ γ⁻¹) x _ (by simp [← mul_assoc, H]), e, e, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [shift_change, shift_mul, U.u_shift, shift_constant, mul_assoc, ← map_mul, ← mul_assoc (ρ _), ← mul_assoc (ρ _), ← map_mul, inv_mul_cancel,
        map_one, one_mul]
  exact ⟨σ, mem, shift, fun x m f h => col x m f (by rw [constant_mul]; exact nat _ _ _ (by simp [h]))⟩

end RamanujanBound.Symbols
