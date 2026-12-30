import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.SumsAndDistance

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Angles
open Filter Real Set Triangles Topology

variable {C : Type*} [Triangles C] {σ ρ : Angles C} {a b : ℝ}

private theorem le_of_small {x y : ℝ} (K : ℝ) (h : ∀ ε ∈ Ioc 0 1, x ≤ y + K * ε) : x ≤ y :=
  ge_of_tendsto (x := 𝓝[>] 0) ((Continuous.tendsto' (f := fun ε => y + K * ε) (by fun_prop) 0 y (by simp)).mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioc_mem_nhdsGT one_pos) h)

theorem HasCuts.le (H : σ.HasCuts) (m : Moves σ ρ (-π) π) (e : ∀ E, σ.Z E = ρ.Z E) : σ ≤ ρ := by
  obtain ⟨M, pM, hM⟩ := m.mass_le
  refine ⟨e, fun θ E => le_of_small (8 * M * σ.mass E) fun s i => ?_⟩
  have p := i.1
  obtain ⟨N, _, hN⟩ := m s p
  refine le_of_small (2 + 8 * s * M + 2 * N / s) fun ε j => ?_
  obtain ⟨A, Q, c⟩ := H.exists_isCut E θ j.1
  have hA := ρ.abs_χ_sub_le_add A (t := θ + π) i le_rfl
  have hQ := ρ.abs_χ_le_add Q (t := θ - π) (θ := θ - π - s) i (by linarith)
  grw [(hN θ _ A).2 le_rfl, c.above_le, hM] at hA
  grw [(hN θ _ Q).1 (by linarith), c.below_le, hM] at hQ
  have : σ.lin θ A = ρ.lin θ A := by rw [lin, lin, e]
  linear_combination σ.χ_le c.tri θ + le_of_abs_le (c.left le_rfl) + le_of_abs_le (c.right le_rfl) + this + ρ.lin_le c.tri θ + hA + hQ +
    8 * s * M * c.mass_add + 4 * s * M * σ.mass_nonneg Q

theorem HasCuts.eq (H : σ.HasCuts) (K : ρ.HasCuts) (m : Moves σ ρ (-π) π) (e : ∀ E, σ.Z E = ρ.Z E) : σ = ρ :=
  have := pi_pos
  (H.le m e).antisymm (K.le (Moves.of_le (H.le m e)).mono fun E => (e E).symm)

theorem exists_mass_le_tails (σ : Angles C) {s : ℝ} (p : 0 < s) : ∃ M > 0, ∀ θ E, σ.mass E ≤ M * (σ.above θ E + σ.below (θ + s) E) := by
  obtain ⟨M, q, h⟩ := exists_mass_add_le (w := (π - s) / 2) (by linarith)
  refine ⟨M, q, fun θ E => ?_⟩
  have := h σ (θ - (π - s) / 2) (Triangles.rotate.2 (tri_zero (shift E)))
  rw [mass_zero, mass_shift, below_shift, sub_add_cancel, show θ - (π - s) / 2 - (π - s) / 2 + π = θ + s by ring] at this
  linarith [σ.mass_nonneg E]

theorem HasCuts.moves_of_mass (H : σ.HasCuts) (m : Moves σ ρ a b) {a' b' K L : ℝ} (l : -π < a + a') (u : b + b' < π) (p : 0 < K) (q : 0 < L)
    (hl : ∀ θ E, σ.mass E ≤ K * σ.above (θ + a') E + L * ρ.below θ E) (hu : ∀ θ E, σ.mass E ≤ K * σ.below (θ + b') E + L * ρ.above θ E) :
    Moves ρ σ a' b' := by
  refine .of_bound (M := 2 * L) (by positivity) (fun θ E => ?_) fun θ E => ?_
  · obtain ⟨N, _, hN⟩ := m (a + a' + π) (by linarith)
    refine le_of_small (1 + 2 * K + 2 * L * N) fun ε j => ?_
    obtain ⟨A, Q, c⟩ := H.exists_isCut E (θ + a') j.1
    have := hl θ A
    grw [c.above_le, ρ.below_le c.tri.prev, below_unshift, (hN (θ + a') _ Q).1 (by linarith), c.below_le] at this
    linarith [σ.below_le c.tri (θ + a'), σ.below_le_mass (θ + a') A, c.below_le]
  · obtain ⟨N, _, hN⟩ := m (π - b - b') (by linarith)
    refine le_of_small (1 + 2 * K + 2 * L * N) fun ε j => ?_
    obtain ⟨A, Q, c⟩ := H.exists_isCut E (θ + b') j.1
    have := hu θ Q
    grw [c.below_le, ρ.above_le c.tri.next, above_shift, (hN (θ + b') _ A).2 (by linarith), c.above_le] at this
    linarith [σ.above_le c.tri (θ + b'), σ.above_le_mass (θ + b') Q, c.above_le]

theorem Moves.of_forall_pos {r : ℝ} (p : 0 < r) (H : ∀ s ∈ Ioo 0 r, Moves σ ρ (a - s) (b + s)) : Moves σ ρ a b := fun e q => by
  obtain ⟨s, p, l⟩ := exists_between (lt_min p q)
  rw [lt_min_iff] at l
  obtain ⟨M, p, H⟩ := H s ⟨p, l.1⟩ _ (sub_pos.2 l.2)
  exact ⟨M, p, fun θ t E => ⟨fun _ => (H θ t E).1 (by linarith), fun _ => (H θ t E).2 (by linarith)⟩⟩

theorem Moves.symm (m : Moves σ ρ a b) (H : σ.HasCuts) (l : b - a < π) {M : ℝ} (u : ∀ E, σ.mass E ≤ M * ρ.mass E) : Moves ρ σ (-b) (-a) := by
  obtain ⟨M, _, u⟩ : ∃ M > 0, ∀ E, σ.mass E ≤ M * ρ.mass E :=
    ⟨max M 1, by positivity, fun E => (u E).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (ρ.mass_nonneg E))⟩
  refine .of_forall_pos (sub_pos.2 l) fun s ⟨p, _⟩ => ?_
  obtain ⟨N, _, hN⟩ := m _ (half_pos p)
  obtain ⟨K, _, hK⟩ := ρ.exists_mass_le_tails (half_pos p)
  refine H.moves_of_mass m (K := M * K * N) (L := M * K) (by linarith) (by linarith) (by positivity) (by positivity) (fun θ E => ?_) fun θ E => ?_
  · grw [u, hK (θ - s / 2), sub_add_cancel, (hN (θ + (-b - s)) _ E).2 (by linarith)]; linarith
  · grw [u, hK θ, (hN (θ + (-a + s)) _ E).1 (by linarith)]; linarith

theorem HasCuts.moves (H : σ.HasCuts) {β η δ : ℝ} (m : Moves σ ρ (-β) β) (n : Moves ρ σ (-β) β) (i : η ∈ Ioo 0 (π / 2)) (l : β + η < π)
    (u : δ < sin η) (e : ∀ E, ‖σ.Z E - ρ.Z E‖ ≤ δ * σ.mass E) : Moves ρ σ (-η) η := by
  obtain ⟨_, _⟩ := i
  obtain ⟨d, _, u⟩ : ∃ d > 0, δ + 2 * d < sin η := ⟨(sin η - δ) / 3, by linarith, by linarith⟩
  obtain ⟨M, _, hM⟩ := m.mass_le
  obtain ⟨N, _, hN⟩ := m (π - β - η) (by linarith)
  obtain ⟨N', _, hN'⟩ := n (π - β - η) (by linarith)
  obtain ⟨K, _, hK⟩ := exists_mul_mass_le (w := π / 2 - η) ⟨by linarith, by linarith⟩ (u.trans_eq (cos_pi_div_two_sub η).symm)
  obtain ⟨s, p, q, r⟩ : ∃ s > 0, s ≤ 1 ∧ s * (12 * M) ≤ d :=
    ⟨min 1 (d / (12 * M)), by positivity, min_le_left .., (le_div_iff₀ (by positivity)).1 (min_le_right ..)⟩
  have key (θ E) : σ.mass E ≤ (K * (σ.above (θ - η) E + σ.below (θ - π + η) E) + ρ.lin θ E - d * σ.mass E) / d := by
    have := hK σ (θ - π / 2) E
    rw [sub_add_cancel, sub_add_sub_cancel, show θ - π / 2 - (π / 2 - η) = θ - π + η by ring] at this
    rw [le_div_iff₀ ‹_›]
    linarith [le_of_abs_le (σ.abs_lin_sub_le θ E ρ), e E]
  have neg (θ E) : ρ.lin θ E ≤ d * σ.mass E + (ρ.below θ E + ρ.above (θ + π) E) / s := by
    linear_combination ρ.h_nonneg θ E + h.eq_1 ρ θ E + le_of_abs_le (ρ.abs_χ_le_add E (t := θ) (θ := θ) ⟨p, q⟩ (by linarith)) +
      le_of_abs_le (ρ.abs_χ_sub_le_add E (t := θ + π) (θ := θ + π) ⟨p, q⟩ (by linarith)) + ρ.lin_add_pi θ E + 12 * s * hM E +
      mul_le_mul_of_nonneg_right r (σ.mass_nonneg E)
  refine H.moves_of_mass m (K := (K + N / s) / d) (L := (K * N' + 1 / s) / d) (by linarith) l (by positivity) (by positivity)
    (fun θ E => (key θ E).trans ?_) fun θ E => (key (θ + π) E).trans ?_
  · grw [neg, (hN (θ - η) _ E).2 (by linarith), (hN' θ _ E).1 (by linarith), ← sub_eq_add_neg]
    exact le_of_eq (by ring)
  · grw [lin_add_pi, ← lin_sub_pi, neg, sub_add_cancel, add_sub_cancel_right, (hN (θ + η) _ E).1 (by linarith), (hN' θ _ E).2 (by linarith)]
    exact le_of_eq (by ring)

end SteinbergRankThree.Picard.Slices.Angles
