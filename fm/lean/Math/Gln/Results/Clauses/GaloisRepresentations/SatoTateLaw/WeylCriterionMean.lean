import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Defs

set_option autoImplicit false

noncomputable section

open Matrix MeasureTheory

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.WeylCriterionMean

variable {K n m : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (μ : Measure K) [IsProbabilityMeasure μ]

omit [Group K] [IsTopologicalGroup K] in
theorem intg {f : K → ℂ} (hf : Continuous f) : Integrable f μ :=
  (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩).integrable μ

def matrixIntegral (F : K → Matrix n n ℂ) : Matrix n n ℂ := Matrix.of fun i j => ∫ g, F g i j ∂μ

theorem lin_eq (L : Matrix n n ℂ →ₗ[ℂ] ℂ) (A : Matrix n n ℂ) : L A = ∑ i, ∑ j, A i j * L (single i j 1) := by
  conv_lhs => rw [matrix_eq_sum_single A]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]

omit [Group K] [IsTopologicalGroup K] in
theorem map_matrixIntegral (L : Matrix n n ℂ →ₗ[ℂ] ℂ) {F : K → Matrix n n ℂ} (hF : Continuous F) : L (matrixIntegral μ F) = ∫ g, L (F g) ∂μ := by
  have h : ∀ i j, Integrable (fun g => F g i j * L (single i j 1)) μ := fun i j =>
    intg μ ((hF.matrix_elem i j).mul continuous_const)
  have e : (fun g => L (F g)) = fun g => ∑ i, ∑ j, F g i j * L (single i j 1) := funext fun g => lin_eq L _
  rw [lin_eq, e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const]
  rfl

omit [Group K] [IsTopologicalGroup K] in
theorem mul_matrixIntegral_mul (A B : Matrix n n ℂ) {F : K → Matrix n n ℂ} (hF : Continuous F) : A * matrixIntegral μ F * B = matrixIntegral μ fun g => A * F g * B := by
  ext i j
  exact map_matrixIntegral μ ((entryLinearMap ℂ ℂ i j).comp ((LinearMap.mulRight ℂ B).comp (LinearMap.mulLeft ℂ A))) hF

omit [Fintype n] [DecidableEq n] [IsProbabilityMeasure μ] [CompactSpace K] in
theorem mi_mul_left_eq [μ.IsMulLeftInvariant] (F : K → Matrix n n ℂ) (h : K) : (matrixIntegral μ fun g => F (h * g)) = matrixIntegral μ F := by
  ext i j
  exact integral_mul_left_eq_self (fun g => F g i j) h

theorem schur [μ.IsMulLeftInvariant] [Nonempty n] (T : K →* Matrix n n ℂ) (hT : Continuous T)
    (full : Submodule.span ℂ (Set.range T) = ⊤) (k : K) :
    (matrixIntegral μ fun g => T (g * k * g⁻¹)) = ((T k).trace / Fintype.card n) • (1 : Matrix n n ℂ) := by
  have hF : Continuous fun g => T (g * k * g⁻¹) := hT.comp (by fun_prop)
  set A := matrixIntegral μ fun g => T (g * k * g⁻¹) with hA
  have h1 : ∀ h, T h * A * T h⁻¹ = A := fun h => by
    rw [hA, mul_matrixIntegral_mul μ _ _ hF, ← mi_mul_left_eq μ (fun g => T (g * k * g⁻¹)) h]
    congr 1
    funext g
    rw [← map_mul, ← map_mul]
    congr 1
    group
  have h2 : ∀ B, Commute B A := fun B => by
    have hB : B ∈ Submodule.span ℂ (Set.range T) := full ▸ Submodule.mem_top
    induction hB using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      have : T h * A * T h⁻¹ * T h = A * T h := by rw [h1]
      rwa [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
    | zero => exact Commute.zero_left _
    | add x y _ _ hx hy => exact hx.add_left hy
    | smul c x _ hx => exact hx.smul_left c
  obtain ⟨c, hc⟩ : A ∈ Set.range (Matrix.scalar n) := mem_range_scalar_iff_commute_single'.2 fun i j => h2 _
  have h3 : A.trace = (T k).trace := by
    have e : ∀ g, (T (g * k * g⁻¹)).trace = (T k).trace := fun g => by
      rw [map_mul, trace_mul_comm, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
    have := map_matrixIntegral μ (traceLinearMap n ℂ ℂ) hF
    simp only [traceLinearMap_apply, e, integral_const, probReal_univ, one_smul] at this
    exact this
  have hn : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← h3, ← hc]
  simp [Matrix.scalar_apply, hn, smul_one_eq_diagonal]

theorem integral_zero [μ.IsMulLeftInvariant] (T : K →* Matrix n n ℂ) (hT : Continuous T)
    (full : Submodule.span ℂ (Set.range T) = ⊤) (k : K) (hk : (T k).trace ≠ 1) : ∫ g, (T g).trace ∂μ = 0 := by
  have h0 := map_matrixIntegral μ (traceLinearMap n ℂ ℂ) hT
  simp only [traceLinearMap_apply] at h0
  rw [← h0]
  set e := matrixIntegral μ T with he
  have h1 : ∀ h, T h * e = e := fun h => by
    have := mul_matrixIntegral_mul μ (T h) 1 hT
    simp only [mul_one, ← map_mul] at this
    rw [he, this, mi_mul_left_eq μ T h]
  have h2 : ∀ B, ∃ c : ℂ, B * e = c • e := fun B => by
    have hB : B ∈ Submodule.span ℂ (Set.range T) := full ▸ Submodule.mem_top
    induction hB using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      exact ⟨1, by rw [h1, one_smul]⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      exact ⟨c + d, by rw [add_mul, hc, hd, add_smul]⟩
    | smul a x _ hx =>
      obtain ⟨c, hc⟩ := hx
      exact ⟨a * c, by rw [smul_mul_assoc, hc, mul_smul]⟩
  suffices e = 0 by rw [this, trace_zero]
  ext i j
  by_contra hij
  rw [Matrix.zero_apply] at hij
  have h3 : ∀ i', i' = i := fun i' => by
    by_contra hne
    obtain ⟨c, hc⟩ := h2 (single i' i 1)
    have a1 := congrFun (congrFun hc i') j
    have a2 := congrFun (congrFun hc i) j
    rw [single_mul_apply_same, one_mul, Matrix.smul_apply, smul_eq_mul] at a1
    rw [single_mul_apply_of_ne (h := Ne.symm hne), Matrix.smul_apply, smul_eq_mul] at a2
    rcases mul_eq_zero.1 a2.symm with h | h
    · exact hij (by rw [a1, h, zero_mul])
    · exact hij h
  haveI : Unique n := ⟨⟨i⟩, h3⟩
  have a := congrFun (congrFun (h1 k) i) j
  rw [Matrix.mul_apply, Fintype.sum_subsingleton _ i] at a
  apply hk
  rw [Matrix.trace, Fintype.sum_subsingleton _ i, Matrix.diag_apply]
  exact mul_right_cancel₀ hij (a.trans (one_mul _).symm)

def nat (f : K → ℂ) (k : K) : ℂ := ∫ g, f (g * k * g⁻¹) ∂μ

structure IsMean (M : (K → ℂ) → ℂ → Prop) : Prop where
  const (c : ℂ) : M (fun _ => c) c
  add {a b : K → ℂ} {s t : ℂ} : M a s → M b t → M (fun k => a k + b k) (s + t)
  const_mul {a : K → ℂ} {s : ℂ} (c : ℂ) : M a s → M (fun k => c * a k) (c * s)
  near {a : K → ℂ} {s : ℂ} : (∀ ε > 0, ∃ b t, M b t ∧ ‖s - t‖ ≤ ε ∧ ∀ k, ‖a k - b k‖ ≤ ε) → M a s

variable {M : (K → ℂ) → ℂ → Prop}

def fine (hM : IsMean M) : Submodule ℂ (K → ℂ) where
  carrier := {f | Continuous f ∧ Continuous (nat μ f) ∧ M (nat μ f) (∫ k, nat μ f k ∂μ)}
  zero_mem' := by
    have e : nat μ (0 : K → ℂ) = fun _ => 0 := funext fun k => by simp [nat]
    refine ⟨continuous_zero, ?_, ?_⟩ <;> rw [e]
    · exact continuous_const
    · simpa using hM.const 0
  add_mem' := by
    rintro a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    have e : nat μ (a + b) = fun k => nat μ a k + nat μ b k := funext fun k =>
      integral_add (intg μ (a1.comp (by fun_prop))) (intg μ (b1.comp (by fun_prop)))
    refine ⟨a1.add b1, ?_, ?_⟩ <;> rw [e]
    · exact a2.add b2
    · rw [integral_add (intg μ a2) (intg μ b2)]
      exact hM.add a3 b3
  smul_mem' := by
    rintro c a ⟨a1, a2, a3⟩
    have e : nat μ (c • a) = fun k => c * nat μ a k := funext fun k => integral_const_mul c _
    refine ⟨a1.const_smul c, ?_, ?_⟩ <;> rw [e]
    · exact continuous_const.mul a2
    · rw [integral_const_mul]
      exact hM.const_mul c a3

theorem fine_irr [μ.IsMulLeftInvariant] [Nonempty n] (hM : IsMean M) (T : K →* Matrix n n ℂ) (hT : Continuous T)
    (full : Submodule.span ℂ (Set.range T) = ⊤) (h : (∃ k, (T k).trace ≠ 1) → M (fun k => (T k).trace) 0) (i j : n) :
    (fun k => T k i j) ∈ fine μ hM := by
  have e : nat μ (fun k => T k i j) = fun k => ((1 : Matrix n n ℂ) i j / Fintype.card n) * (T k).trace := funext fun k => by
    have := congrFun (congrFun (schur μ T hT full k) i) j
    rw [Matrix.smul_apply, smul_eq_mul] at this
    exact this.trans (by ring)
  refine ⟨hT.matrix_elem i j, ?_, ?_⟩ <;> rw [e]
  · exact continuous_const.mul hT.matrix_trace
  · rw [integral_const_mul]
    refine hM.const_mul _ ?_
    by_cases hk : ∃ k, (T k).trace ≠ 1
    · obtain ⟨k, hk'⟩ := hk
      rw [integral_zero μ T hT full k hk']
      exact h ⟨k, hk'⟩
    · have hk' : ∀ k, (T k).trace = 1 := fun k => not_not.1 fun h' => hk ⟨k, h'⟩
      simpa [hk'] using hM.const 1

theorem fine_blocks [μ.IsMulLeftInvariant] (hM : IsMean M) (S : K →* Matrix m m ℂ) (hS : Continuous S)
    {ι : Type} [Fintype ι] {d : ι → ℕ} (Q : ∀ i, Matrix (Fin (d i + 1)) m ℂ) (J : ∀ i, Matrix m (Fin (d i + 1)) ℂ)
    (hB : IsBlocks (Set.range S) Q J) (h : ∀ i, (∃ k, (Q i * S k * J i).trace ≠ 1) → M (fun k => (Q i * S k * J i).trace) 0) (a b : m) :
    (fun k => S k a b) ∈ fine μ hM := by
  have c1 : ∀ i k, J i * (Q i * S k * J i) = S k * J i := fun i k => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hB.comm i _ ⟨k, rfl⟩, Matrix.mul_assoc, Matrix.mul_assoc, hB.same, Matrix.mul_one]
  let T : ∀ i, K →* Matrix (Fin (d i + 1)) (Fin (d i + 1)) ℂ := fun i =>
    { toFun := fun k => Q i * S k * J i
      map_one' := by rw [map_one, Matrix.mul_one, hB.same]
      map_mul' := fun k k' => by
        rw [Matrix.mul_assoc (Q i * S k) (J i), c1, map_mul]
        simp only [Matrix.mul_assoc] }
  have hT : ∀ i p q, (fun k => (Q i * S k * J i) p q) ∈ fine μ hM := fun i =>
    fine_irr μ hM (T i) ((continuous_const.matrix_mul hS).matrix_mul continuous_const)
      (by rw [← hB.full i, ← Set.range_comp]; rfl) (h i)
  have e : ∀ k, S k = ∑ i, J i * (Q i * S k * J i) * Q i := fun k => by
    simp only [c1]
    simp only [Matrix.mul_assoc]
    rw [← Finset.mul_sum, hB.total, mul_one]
  have e' : (fun k => S k a b) = ∑ i, ∑ q, ∑ p, (J i a p * Q i q b) • fun k => (Q i * S k * J i) p q := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [e k, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    generalize Q i * S k * J i = X
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [e']
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun q _ => Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hT i p q)

omit [Group K] [IsTopologicalGroup K] in
theorem integral_near {a b : K → ℂ} (ha : Continuous a) (hb : Continuous b) {ε : ℝ} (h : ∀ k, ‖a k - b k‖ ≤ ε) :
    ‖∫ k, a k ∂μ - ∫ k, b k ∂μ‖ ≤ ε := by
  rw [← integral_sub (intg μ ha) (intg μ hb)]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall h)

theorem criterion [μ.IsMulLeftInvariant] (hZ : St_Zar) (hT : St_Tens) (hC : St_Compact) (hM : IsMean M) (j : K →* GL m ℂ)
    (hj : Continuous j) (inj : Function.Injective j)
    (h : ∀ a b : ℕ, ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (Q : ∀ i, Matrix (Fin (d i + 1)) _ ℂ) (J : ∀ i, Matrix _ (Fin (d i + 1)) ℂ),
      IsBlocks (Set.range fun k => tens a b (j k)) Q J ∧ ∀ i, (∃ k, (Q i * tens a b (j k) * J i).trace ≠ 1) →
        M (fun k => (Q i * tens a b (j k) * J i).trace) 0)
    (f : K → ℂ) (hf : Continuous f) (cl : ∀ g k, f (g * k * g⁻¹) = f k) : M f (∫ k, f k ∂μ) := by
  have h1 : ∀ p ∈ regularFunctionsGL m, (fun k => p (j k)) ∈ fine μ hM := fun p hp => by
    have hp' := hT.span p hp
    clear hp
    induction hp' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, b, s, t, rfl⟩ := hx
      obtain ⟨ι, _, d, Q, J, hB, hm⟩ := h a b
      exact fine_blocks μ hM ⟨⟨fun k => tens a b (j k), by rw [map_one, hT.one]⟩, fun k k' => (congrArg _ (map_mul j k k')).trans (hT.mul a b _ _)⟩
        (continuous_matrix fun u v => (hZ.continuous _ (hT.mem a b u v)).comp hj) Q J hB hm s t
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul c x _ hx => exact Submodule.smul_mem _ c hx
  refine hM.near fun ε hε => ?_
  obtain ⟨p, hp, near⟩ := hC.dense j f hj inj hf ε hε
  obtain ⟨p1, p2, p3⟩ := h1 p hp
  have h2 : ∀ k, ‖f k - nat μ (fun k => p (j k)) k‖ ≤ ε := fun k => by
    have := integral_near μ (a := fun g => f (g * k * g⁻¹)) (b := fun g => p (j (g * k * g⁻¹))) (hf.comp (by fun_prop))
      (p1.comp (by fun_prop)) fun g => near _
    simp only [cl, integral_const, probReal_univ, one_smul] at this
    exact this
  exact ⟨_, _, p3, integral_near μ hf p2 h2, h2⟩

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.WeylCriterionMean
