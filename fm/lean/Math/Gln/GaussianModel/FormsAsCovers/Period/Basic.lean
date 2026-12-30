import Gln.GaussianModel.FormsAsCovers.Period.Defs
import Gln.GaussianModel.FormsAsCovers.Correspondence.Recurrences.LipschitzFunctionals

namespace FormsAsCovers.Period

open GaussianFoundations FormsAsCovers.Close MeasureTheory Filter Topology

variable {Z : Flow} {φ ψ f g : Z → ℝ} {r s c : ℝ}

@[simp] theorem move_one : move 1 ψ = ψ := by ext; simp [move]

theorem integral_move (θ : Z) : ∫ σ, move θ ψ σ * f σ = ∫ σ, ψ σ * f (θ * σ) := by
  rw [← integral_mul_left_eq_self _ θ]; simp [move]

namespace Profile

protected theorem zero : Profile (0 : Z → ℝ) := ⟨fun _ => le_rfl, continuous_const, .zero⟩

theorem posPart (c : Continuous f) (k : HasCompactSupport f) : Profile f⁺ :=
  ⟨fun _ => le_max_right _ _, c.max continuous_const, k.comp_left (g := fun x => max x 0) (by simp)⟩

variable (h : Profile ψ)
include h

protected theorem add (k : Profile φ) : Profile (ψ + φ) := ⟨fun σ => add_nonneg (h.1 σ) (k.1 σ), h.2.add k.2, h.3.add k.3⟩

protected theorem mul (c : Continuous f) (p : ∀ σ, 0 ≤ f σ) : Profile (f * ψ) := ⟨fun σ => mul_nonneg (p σ) (h.1 σ), c.mul h.2, h.3.mul_left⟩

protected theorem smul (p : 0 ≤ c) : Profile (c • ψ) := h.mul continuous_const fun _ => p

protected theorem move (θ : Z) : Profile (move θ ψ) := ⟨fun _ => h.1 _, h.2.comp (by fun_prop), h.3.comp_homeomorph (.mulLeft θ⁻¹)⟩

protected theorem integrable : Integrable ψ := h.2.integrable_of_hasCompactSupport h.3

theorem integrable_mul (c : Continuous f) : Integrable fun σ => ψ σ * f σ := (h.2.mul c).integrable_of_hasCompactSupport h.3.mul_right

theorem exists_lipschitzCompactSupport {ε : ℝ} (e : 0 < ε) : ∃ φ ∈ lipschitzCompactSupport Z, ∀ σ, 0 ≤ φ σ ∧ φ σ ≤ ψ σ ∧ ψ σ - ε ≤ φ σ := by
  obtain ⟨δ, d, u⟩ := Metric.uniformContinuous_iff.1 (h.3.uniformContinuous_of_continuous h.2) ε e
  obtain ⟨b, l⟩ := h.2.bounded_above_of_compact_support h.3
  have b0 : 0 ≤ b := (norm_nonneg _).trans (l 1)
  have n (σ y) : 0 ≤ ψ y + b / δ * dist σ y := add_nonneg (h.1 y) (by positivity)
  have le (σ) := ciInf_le (f := fun y => ψ y + b / δ * dist σ y) ⟨0, Set.forall_mem_range.2 (n σ)⟩
  have up (σ) : ⨅ y, ψ y + b / δ * dist σ y ≤ ψ σ := by simpa using le σ σ
  refine ⟨fun σ => ⨅ y, ψ y + b / δ * dist σ y, ⟨⟨_, .of_le_add_mul' (b / δ) fun σ τ => ?_⟩,
    h.3.mono fun σ z o => z (((up σ).trans_eq o).antisymm (le_ciInf (n σ)))⟩, fun σ => ⟨le_ciInf (n σ), up σ, le_ciInf fun y => ?_⟩⟩
  · refine sub_le_iff_le_add.1 (le_ciInf fun y => ?_)
    grw [le σ y, dist_triangle σ τ y]; linarith
  obtain k | k := lt_or_ge (dist σ y) δ
  · have : 0 ≤ b / δ * dist σ y := by positivity
    linarith [(abs_lt.1 (u k)).2]
  · grw [← k, div_mul_cancel₀ _ d.ne']; linarith [h.1 y, le_of_abs_le (l σ)]

end Profile

theorem eq_zero_of_profiles (c : Continuous f) (h : ∀ ψ, Profile ψ → ∫ σ, ψ σ * f σ = 0) (σ) : f σ = 0 := by
  refine abs_nonpos_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε e => ?_)
  obtain ⟨φ, m, p, s, o⟩ := lipschitzCompactSupport.exists_bump (c.continuousAt (x := σ) (Metric.closedBall_mem_nhds _ e))
  simpa [h φ ⟨p, lipschitzCompactSupport.continuous m, m.2⟩] using lipschitzCompactSupport.abs_mean_sub_le m p o c (a := f σ) fun _ k => s k

namespace Window

protected theorem zero : Window r s (0 : Z → ℝ) := ⟨.zero, by simp⟩

variable (h : Window r s ψ)
include h

protected theorem add (k : Window r s φ) : Window r s (ψ + φ) :=
  ⟨h.1.add k.1, fun {σ} n => if z : ψ σ = 0 then k.near (by simpa [z] using n) else h.near z⟩

protected theorem mul (c : Continuous f) (p : ∀ σ, 0 ≤ f σ) : Window r s (f * ψ) := ⟨h.1.mul c p, fun n => h.near (right_ne_zero_of_mul n)⟩

protected theorem move (θ : Z) : Window r (s + Z.pos θ) (move θ ψ) :=
  ⟨h.1.move θ, fun n => by convert h.near n using 2; simp; ring⟩

end Window

variable (Z) in
theorem exists_partition (p : 0 < r) : ∃ ρ : ℝ → Z → ℝ, (∀ s, Continuous (ρ s) ∧ (∀ σ, 0 ≤ ρ s σ) ∧ ∀ σ, ρ s σ ≤ 1) ∧
    (∀ s ψ, Profile ψ → Window r s (ρ s * ψ)) ∧
    ∀ K, IsCompact K → ∃ I : Finset ℝ, ∀ ψ : Z → ℝ, ψ.support ⊆ K → (∀ s ∉ I, ρ s * ψ = 0) ∧ ∑ s ∈ I, ρ s * ψ = ψ := by
  obtain ⟨ρ, sub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun s : ℝ => {σ : Z | |Z.pos σ - s| < r})
    (fun s => isOpen_lt (by fun_prop) continuous_const) fun σ _ => Set.mem_iUnion.2 ⟨Z.pos σ, by simpa⟩
  refine ⟨(ρ ·), fun s => ⟨(ρ s).2, ρ.nonneg s, ρ.le_one s⟩,
    fun s ψ h => ⟨h.mul (ρ s).2 (ρ.nonneg s), fun n => sub s (subset_closure (left_ne_zero_of_mul n))⟩, fun K k => ?_⟩
  have f := ρ.locallyFinite.finite_nonempty_inter_compact k
  refine ⟨f.toFinset, fun ψ l => ⟨fun s n => funext fun σ => by_contra fun z =>
    n (f.mem_toFinset.2 ⟨σ, left_ne_zero_of_mul z, l (right_ne_zero_of_mul z)⟩), funext fun σ => ?_⟩⟩
  by_cases z : ψ σ = 0
  · simp [z]
  simp only [Finset.sum_apply, Pi.mul_apply, ← Finset.sum_mul]
  rw [← finsum_eq_sum_of_support_subset _ fun s n => f.mem_toFinset.2 ⟨σ, n, l z⟩, ρ.sum_eq_one trivial, one_mul]

theorem Profile.induction (p : 0 < r) {Q : (Z → ℝ) → Prop} (add : ∀ φ ψ, Profile φ → Profile ψ → Q φ → Q ψ → Q (φ + ψ))
    (window : ∀ s ψ, Window r s ψ → Q ψ) (h : Profile ψ) : Q ψ := by
  obtain ⟨ρ, -, w, k⟩ := exists_partition Z p
  obtain ⟨I, k⟩ := k _ h.3
  rw [← (k ψ subset_closure).2]
  exact (Finset.sum_induction _ (fun φ => Profile φ ∧ Q φ) (fun _ _ a b => ⟨a.1.add b.1, add _ _ a.1 b.1 a.2 b.2⟩) ⟨.zero, window 0 _ .zero⟩
    fun s _ => ⟨(w s ψ h).1, window _ _ (w s ψ h)⟩).2

end FormsAsCovers.Period
