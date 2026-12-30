import Mathlib
import Gln.PadicHodgeTheory.DeRham.TateSen.SuccessiveApproximation

noncomputable section

namespace DeRhamLocal

section
variable {d A : Type} [Fintype d] [DecidableEq d] [NormedCommRing A] [IsUltrametricDist A]

scoped instance matNormedRing : NormedRing (Matrix d d A) :=
  { Matrix.normedAddCommGroup, Matrix.instRing with
    norm_mul_le := fun M N => by
      letI := Matrix.seminormedAddCommGroup (m := d) (n := d) (α := A)
      have h0 : 0 ≤ ‖M‖ * ‖N‖ := mul_nonneg (norm_nonneg M) (norm_nonneg N)
      refine (Matrix.norm_le_iff h0).mpr fun i j => ?_
      rw [Matrix.mul_apply]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun l _ => ?_
      exact (norm_mul_le _ _).trans (mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm M)
        (Matrix.norm_entry_le_entrywise_sup_norm N) (norm_nonneg _) (norm_nonneg M)) }

scoped instance matUltra : IsUltrametricDist (Matrix d d A) :=
  inferInstanceAs (IsUltrametricDist (d → d → A))
scoped instance matComplete [CompleteSpace A] : CompleteSpace (Matrix d d A) :=
  inferInstanceAs (CompleteSpace (d → d → A))
scoped instance matNormedAlgebra {k : Type} [NormedField k] [NormedAlgebra k A] : NormedAlgebra k (Matrix d d A) :=
  { Matrix.instAlgebra with norm_smul_le := fun r M => norm_smul_le (β := d → d → A) r M }

theorem mat_norm_le_iff {M : Matrix d d A} {c : ℝ} (h : 0 ≤ c) : ‖M‖ ≤ c ↔ ∀ i j, ‖M i j‖ ≤ c :=
  Matrix.norm_le_iff h
theorem mat_norm_entry_le (M : Matrix d d A) (i j : d) : ‖M i j‖ ≤ ‖M‖ :=
  Matrix.norm_entry_le_entrywise_sup_norm M
theorem mat_norm_one_le [NormOneClass A] : ‖(1 : Matrix d d A)‖ ≤ 1 := by
  refine (mat_norm_le_iff zero_le_one).mpr fun i j => ?_
  rw [Matrix.one_apply]
  split_ifs <;> simp
end

structure TateSen {A : Type} [NormedRing A] (T T₀ : Subring A) (γ : A →+* A) (R : A → A) (c : ℝ) : Prop where
  one_le : 1 ≤ c
  closed : IsClosed (T : Set A)
  le : T₀ ≤ T
  norm_map : ∀ x, ‖γ x‖ = ‖x‖
  map_mem : ∀ x ∈ T, γ x ∈ T
  proj_mem : ∀ x ∈ T, R x ∈ T₀
  proj_id : ∀ a ∈ T₀, R a = a
  proj_add : ∀ x ∈ T, ∀ y ∈ T, R (x + y) = R x + R y
  proj_mul : ∀ a ∈ T₀, ∀ x ∈ T, R (a * x) = a * R x ∧ R (x * a) = R x * a
  proj_map : ∀ x ∈ T, R (γ x) = γ (R x)
  norm_proj : ∀ x ∈ T, ‖R x‖ ≤ c * ‖x‖
  lower : ∀ x ∈ T, R x = 0 → ‖x‖ ≤ c * ‖γ x - x‖

def Solvable {A : Type} [NormedRing A] (T : Subring A) (γ : A →+* A) (R : A → A) : Prop :=
  ∀ x ∈ T, R x = 0 → ∃ y ∈ T, R y = 0 ∧ γ y - y = x

section
variable {A : Type} [NormedRing A] [IsUltrametricDist A] {T T₀ : Subring A} {γ : A →+* A} {R : A → A} {c : ℝ}

omit [IsUltrametricDist A] in
theorem MatAux.proj_sub (h : TateSen T T₀ γ R c) {x y : A} (hx : x ∈ T) (hy : y ∈ T) :
    R (x - y) = R x - R y := by
  have := h.proj_add _ (sub_mem hx hy) _ hy
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

omit [IsUltrametricDist A] in
theorem MatAux.proj_sum (h : TateSen T T₀ γ R c) {ι : Type} (s : Finset ι) {f : ι → A} (hf : ∀ i, f i ∈ T) :
    R (∑ i ∈ s, f i) = ∑ i ∈ s, R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.proj_id 0 (zero_mem _)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h.proj_add _ (hf a) _ (sum_mem fun i _ => hf i), ih]

omit [IsUltrametricDist A] in
theorem MatAux.isClosed_ball (h : TateSen T T₀ γ R c) :
    IsClosed {V : A | V ∈ T ∧ R V = 0 ∧ ‖V‖ ≤ 1 / 2} := by
  have c0 : 0 ≤ c := zero_le_one.trans h.one_le
  have l : LipschitzOnWith ⟨c, c0⟩ R (T : Set A) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm, ← MatAux.proj_sub h hx hy]
    exact h.norm_proj _ (sub_mem hx hy)
  have k := l.continuousOn.preimage_isClosed_of_isClosed h.closed (isClosed_singleton (x := (0 : A)))
  have k' : IsClosed {V : A | ‖V‖ ≤ 1 / 2} := isClosed_le continuous_norm continuous_const
  have e : {V : A | V ∈ T ∧ R V = 0 ∧ ‖V‖ ≤ 1 / 2}
      = ((T : Set A) ∩ R ⁻¹' {0}) ∩ {V : A | ‖V‖ ≤ 1 / 2} := by
    ext V
    exact and_assoc.symm
  rw [e]
  exact k.inter k'

theorem MatAux.exists_solution [CompleteSpace A] (h : TateSen T T₀ γ R c) (solve : Solvable T γ R)
    {N : A} (hN : N ∈ T) (near : c * (c * ‖N‖) ≤ 1 / 2) :
    ∃ V ∈ T, ‖V‖ ≤ 1 / 2 ∧ γ V - V = R (N + γ V * N) - (N + γ V * N) + R (N + γ V * N) * V := by
  have c0 : 0 ≤ c := zero_le_one.trans h.one_le
  have up : ∀ r : ℝ, 0 ≤ r → r ≤ c * r := fun r hr => le_mul_of_one_le_left hr h.one_le
  have small : ∀ (x V : A), ‖V‖ ≤ 1 / 2 → ‖x * V‖ ≤ ‖x‖ := fun x V hV =>
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (by linarith))
  let S : Set A := {V : A | V ∈ T ∧ R V = 0 ∧ ‖V‖ ≤ 1 / 2}
  haveI : CompleteSpace S := (MatAux.isClosed_ball h).completeSpace_coe
  haveI : Nonempty S := ⟨⟨0, zero_mem _, h.proj_id 0 (zero_mem _), by simp⟩⟩
  let G : A → A := fun V => N + γ V * N
  have GT : ∀ V ∈ T, G V ∈ T := fun V hV => add_mem hN (mul_mem (h.map_mem V hV) hN)
  have RT : ∀ V ∈ T, R (G V) ∈ T := fun V hV => h.le (h.proj_mem _ (GT V hV))
  have Gn : ∀ V ∈ S, ‖G V‖ ≤ ‖N‖ := fun V hV => by
    refine MatAux.add_le le_rfl ((norm_mul_le _ _).trans ?_)
    rw [h.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hV.2.2])
  have Rn : ∀ V ∈ S, ‖R (G V)‖ ≤ c * ‖N‖ := fun V hV =>
    (h.norm_proj _ (GT V hV.1)).trans (mul_le_mul_of_nonneg_left (Gn V hV) c0)
  have ex : ∀ V : S, ∃ Y : S, γ Y - Y = R (G V) - G V + R (G V) * V := by
    rintro ⟨V, hV⟩
    have g := GT V hV.1
    have r := RT V hV.1
    obtain ⟨Y, hY, h0, e⟩ := solve (R (G V) - G V + R (G V) * V) (add_mem (sub_mem r g) (mul_mem r hV.1)) (by
      rw [h.proj_add _ (sub_mem r g) _ (mul_mem r hV.1), MatAux.proj_sub h r g,
        h.proj_id _ (h.proj_mem _ g), (h.proj_mul _ (h.proj_mem _ g) _ hV.1).1, hV.2.1]
      simp)
    refine ⟨⟨Y, hY, h0, (h.lower Y hY h0).trans (le_trans (mul_le_mul_of_nonneg_left ?_ c0) near)⟩, e⟩
    rw [e]
    exact MatAux.add_le (MatAux.sub_le (Rn V hV) ((Gn V hV).trans (up _ (norm_nonneg _))))
      ((small _ _ hV.2.2).trans (Rn V hV))
  choose f hf using ex
  have con : ContractingWith (1 / 2) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun V V' => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have z : R ((f V : A) - f V') = 0 := by
      rw [MatAux.proj_sub h (f V).2.1 (f V').2.1, (f V).2.2.1, (f V').2.2.1, sub_zero]
    have e : γ ((f V : A) - f V') - ((f V : A) - f V')
        = R (G V - G V') - (G V - G V') + (R (G V - G V') * V + R (G V') * ((V : A) - V')) := by
      rw [map_sub, sub_sub_sub_comm, hf, hf, MatAux.proj_sub h (GT _ V.2.1) (GT _ V'.2.1)]
      noncomm_ring
    have d1 : ‖G V - G V'‖ ≤ ‖N‖ * ‖(V : A) - V'‖ := by
      have : G V - G V' = γ ((V : A) - V') * N := by
        simp only [G, map_sub]
        noncomm_ring
      rw [this, mul_comm ‖N‖, ← h.norm_map ((V : A) - V')]
      exact norm_mul_le _ _
    have d2 : ‖R (G V - G V')‖ ≤ c * (‖N‖ * ‖(V : A) - V'‖) :=
      (h.norm_proj _ (sub_mem (GT _ V.2.1) (GT _ V'.2.1))).trans (mul_le_mul_of_nonneg_left d1 c0)
    have d3 : ‖R (G V') * ((V : A) - V')‖ ≤ c * (‖N‖ * ‖(V : A) - V'‖) := by
      rw [← mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (Rn _ V'.2) (norm_nonneg _))
    have d4 := MatAux.add_le (MatAux.sub_le d2 (d1.trans (up _ (by positivity))))
      (MatAux.add_le ((small _ _ V.2.2.2).trans d2) d3)
    rw [← e] at d4
    refine (h.lower _ (sub_mem (f V).2.1 (f V').2.1) z).trans ((mul_le_mul_of_nonneg_left d4 c0).trans ?_)
    have := mul_le_mul_of_nonneg_right near (norm_nonneg ((V : A) - V'))
    push_cast
    linarith
  have fx : f (con.fixedPoint f) = con.fixedPoint f := con.fixedPoint_isFixedPt
  have e := hf (con.fixedPoint f)
  rw [fx] at e
  exact ⟨_, (con.fixedPoint f).2.1, (con.fixedPoint f).2.2.2, e⟩

theorem TateSen.mem_of_eq (h : TateSen T T₀ γ R c) {B V₁ V₂ : A} (hB : B ∈ T) (m₁ : V₁ ∈ T₀) (m₂ : V₂ ∈ T₀)
    (n₁ : c * ‖V₁ - 1‖ < 1) (n₂ : c * ‖V₂ - 1‖ < 1) (e : γ B * V₁ = V₂ * B) : B ∈ T₀ := by
  have c0 : 0 ≤ c := zero_le_one.trans h.one_le
  have r := h.proj_mem B hB
  have e' : γ (R B) * V₁ = V₂ * R B := by
    rw [← h.proj_map B hB, ← (h.proj_mul _ m₁ _ (h.map_mem B hB)).2, e, (h.proj_mul _ m₂ _ hB).1]
  have z : R (B - R B) = 0 := by rw [MatAux.proj_sub h hB (h.le r), h.proj_id _ r, sub_self]
  have l := h.lower _ (sub_mem hB (h.le r)) z
  have e2 : γ (B - R B) * V₁ = V₂ * (B - R B) := by rw [map_sub, sub_mul, mul_sub, e, e']
  generalize hD : B - R B = D at l e2
  have e3 : γ D - D = (V₂ - 1) * D - γ D * (V₁ - 1) := by
    rw [sub_mul, mul_sub, e2]
    noncomm_ring
  have n : ‖γ D - D‖ ≤ max ‖V₁ - 1‖ ‖V₂ - 1‖ * ‖D‖ := by
    rw [e3]
    refine MatAux.sub_le ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    · rw [h.norm_map, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have m : c * max ‖V₁ - 1‖ ‖V₂ - 1‖ < 1 := by
    rw [mul_max_of_nonneg _ _ c0]
    exact max_lt n₁ n₂
  have l2 := l.trans (mul_le_mul_of_nonneg_left n c0)
  have D0 : ‖D‖ ≤ 0 := by
    by_contra hh
    have := mul_lt_mul_of_pos_right m (not_le.mp hh)
    linarith
  rw [norm_le_zero_iff.mp D0, sub_eq_zero] at hD
  rw [hD]
  exact r

theorem TateSen.exists_descent [CompleteSpace A] (h : TateSen T T₀ γ R c) (solve : Solvable T γ R)
    (one : ‖(1 : A)‖ ≤ 1) {U : A} (hU : U ∈ T) (near : c ^ 4 * ‖U - 1‖ ≤ 1 / 2) :
    ∃ M ∈ T, ∃ M' ∈ T, M * M' = 1 ∧ M' * M = 1 ∧ γ M * U * M' ∈ T₀ ∧ c * ‖γ M * U * M' - 1‖ < 1 := by
  have _ := one
  have c0 : 0 ≤ c := zero_le_one.trans h.one_le
  have hN : U - 1 ∈ T := sub_mem hU (one_mem _)
  have near' : c * (c * ‖U - 1‖) ≤ 1 / 2 := by
    refine le_trans ?_ near
    rw [← mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le (by norm_num)) (norm_nonneg _)
  obtain ⟨V, hV, nV, e⟩ := MatAux.exists_solution h solve hN near'
  have hG : U - 1 + γ V * (U - 1) ∈ T := add_mem hN (mul_mem (h.map_mem V hV) hN)
  have nG : ‖U - 1 + γ V * (U - 1)‖ ≤ ‖U - 1‖ := by
    refine MatAux.add_le le_rfl ((norm_mul_le _ _).trans ?_)
    rw [h.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have m := h.proj_mem _ hG
  have n := (h.norm_proj _ hG).trans (mul_le_mul_of_nonneg_left nG c0)
  generalize R (U - 1 + γ V * (U - 1)) = W at e m n
  have lt : ‖-V‖ < 1 := by rw [norm_neg]; linarith
  have i1 := mul_neg_geom_series (-V) lt
  have i2 := geom_series_mul_neg (-V) lt
  rw [sub_neg_eq_add] at i1 i2
  have k : γ (1 + V) * U = (1 + W) * (1 + V) := by
    have : γ (1 + V) * U - (1 + W) * (1 + V)
        = γ V - V - (W - (U - 1 + γ V * (U - 1)) + W * V) := by
      rw [map_add, map_one]
      noncomm_ring
    rwa [← e, sub_self, sub_eq_zero] at this
  have k' : γ (1 + V) * U * ∑' i : ℕ, (-V) ^ i = 1 + W := by rw [k, mul_assoc, i1, mul_one]
  refine ⟨1 + V, add_mem (one_mem _) hV, ∑' i : ℕ, (-V) ^ i,
    tsum_mem h.closed fun i => pow_mem (neg_mem hV) i, i1, i2, ?_, ?_⟩
  · rw [k']
    exact add_mem (one_mem _) m
  · rw [k', add_sub_cancel_left]
    linarith [mul_le_mul_of_nonneg_left n c0]
end

section
variable {d A : Type} [Fintype d] [DecidableEq d] [NormedCommRing A] [IsUltrametricDist A]
  {T T₀ : Subring A} {γ : A →+* A} {R : A → A} {c : ℝ}
theorem TateSen.matrix (h : TateSen T T₀ γ R c) :
    TateSen (A := Matrix d d A) T.matrix T₀.matrix γ.mapMatrix (·.map R) c where
  one_le := h.one_le
  closed := by
    have e : ((T.matrix : Subring (Matrix d d A)) : Set (Matrix d d A))
        = ⋂ i, ⋂ j, (fun M : Matrix d d A => M i j) ⁻¹' (T : Set A) := by
      ext M
      simp only [Set.mem_iInter]
      rfl
    rw [e]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      h.closed.preimage ((continuous_apply j).comp (continuous_apply i))
  le := fun _ hM i j => h.le (hM i j)
  norm_map := fun M => by
    apply le_antisymm
    · exact (mat_norm_le_iff (norm_nonneg _)).mpr fun i j =>
        (h.norm_map (M i j)).le.trans (mat_norm_entry_le M i j)
    · exact (mat_norm_le_iff (norm_nonneg _)).mpr fun i j =>
        (h.norm_map (M i j)).ge.trans (mat_norm_entry_le (γ.mapMatrix M) i j)
  map_mem := fun _ hM i j => h.map_mem _ (hM i j)
  proj_mem := fun _ hM i j => h.proj_mem _ (hM i j)
  proj_id := fun _ hM => Matrix.ext fun i j => h.proj_id _ (hM i j)
  proj_add := fun _ hM _ hN => Matrix.ext fun i j => h.proj_add _ (hM i j) _ (hN i j)
  proj_mul := fun M hM N hN => by
    have hM' : ∀ i j, M i j ∈ T₀ := hM
    have hN' : ∀ i j, N i j ∈ T := hN
    constructor
    · ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply]
      rw [MatAux.proj_sum h _ fun l => mul_mem (h.le (hM' i l)) (hN' l j)]
      exact Finset.sum_congr rfl fun l _ => (h.proj_mul _ (hM' i l) _ (hN' l j)).1
    · ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply]
      rw [MatAux.proj_sum h _ fun l => mul_mem (hN' i l) (h.le (hM' l j))]
      exact Finset.sum_congr rfl fun l _ => (h.proj_mul _ (hM' l j) _ (hN' i l)).2
  proj_map := fun _ hM => Matrix.ext fun i j => h.proj_map _ (hM i j)
  norm_proj := fun M hM => by
    have c0 : 0 ≤ c := zero_le_one.trans h.one_le
    exact (mat_norm_le_iff (mul_nonneg c0 (norm_nonneg _))).mpr fun i j =>
      (h.norm_proj _ (hM i j)).trans (mul_le_mul_of_nonneg_left (mat_norm_entry_le M i j) c0)
  lower := fun M hM z => by
    have c0 : 0 ≤ c := zero_le_one.trans h.one_le
    exact (mat_norm_le_iff (mul_nonneg c0 (norm_nonneg _))).mpr fun i j =>
      (h.lower _ (hM i j) (congrFun (congrFun z i) j)).trans
        (mul_le_mul_of_nonneg_left (mat_norm_entry_le (γ.mapMatrix M - M) i j) c0)
theorem Solvable.matrix (h : Solvable T γ R) : Solvable (A := Matrix d d A) T.matrix γ.mapMatrix (·.map R) := by
  intro M hM z
  choose y h1 h2 h3 using fun i j => h (M i j) (hM i j) (congrFun (congrFun z i) j)
  exact ⟨Matrix.of y, h1, Matrix.ext h2, Matrix.ext h3⟩
end

theorem exists_fixed_near {H W : Type} [Group H] [NormedAddCommGroup W] [IsUltrametricDist W] [CompleteSpace W]
    [DistribMulAction H W] (iso : ∀ (h : H) (w : W), ‖h • w‖ ≤ ‖w‖) {c : ℝ} (one : 1 ≤ c)
    (trace : ∀ (w : W) (η : ℝ), 0 < η → ∃ (J : Subgroup H) (_ : J.FiniteIndex) (m : W →+ W),
      (∀ u ∈ J, ‖u • w - w‖ ≤ η) ∧ (∀ x, ‖m x‖ ≤ c * ‖x‖) ∧ (∀ u ∈ J, ∀ x, u • m x = m (u • x)) ∧
      ∀ x, ∑ᶠ h : H ⧸ J, h.out • m (h.out⁻¹ • x) = x)
    {w : W} {δ : ℝ} (pos : 0 < δ) (near : ∀ h : H, ‖h • w - w‖ ≤ δ) :
    ∃ w', (∀ h : H, h • w' = w') ∧ ‖w' - w‖ ≤ c * δ :=
  MatAux.limit iso one (MatAux.step iso one trace) pos near

end DeRhamLocal
