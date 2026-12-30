import Gln.Reciprocity.FontaineMazur.Boxes.RandomWalk.Generator
import Gln.Reciprocity.FontaineMazur.Boxes.RandomWalk.SmallJumps

noncomputable section

open Finset Real Filter Topology FontaineMazurTheory.Traces CatZeroCone
open scoped BigOperators

namespace FontaineMazurTheory.Boxes.Walk

variable {Γ : Type} [Group Γ] {Ω J : Type} [Finite Ω] [Nonempty Ω] [Fintype J] {W : FrobeniusSetting Γ} {A r n ε : ℝ}
  {ω : ℝ → ℝ}

theorem eventually_div_le (c : ℝ) (pos : 0 < ε) : ∀ᶠ T : ℝ in atTop, c / T ≤ ε :=
  (tendsto_const_nhds.div_atTop tendsto_id).eventually (eventually_le_nhds pos)

theorem exists_radius (hω : Tendsto ω (𝓝 0) (𝓝 0)) (pos : 0 < ε) : ∃ ρ > 0, ∀ s, 0 ≤ s → s ≤ ρ → ω s ≤ ε := by
  obtain ⟨ρ, hρ, h⟩ := (nhds_basis_Icc_pos (0 : ℝ)).eventually_iff.1 (hω.eventually (eventually_le_nhds pos))
  exact ⟨ρ, hρ, fun s h₁ h₂ => h ⟨by linarith, by linarith⟩⟩

structure IsWalk (S : W.Stage) (x : (J → ℂ) → Γ → S.Point Ω) (D : ℕ → ℝ → J → ℂ) (ω : ℝ → ℝ)
    (A r a n θ : ℝ) : Prop where
  norm_le : ∀ e g, ‖x e g‖ ≤ A
  dist_le : ∀ e e' g, dist (x e g) (x e' g) ≤ ω ‖e - e'‖
  jump_le : ∀ p, ∀ u ∈ Set.Ico 0 1, ‖D p u‖ ≤ r
  jump_sub_le : ∀ p, ∀ u ∈ Set.Ico 0 1, ∀ u' ∈ Set.Ico 0 1, ‖D p u - D p u'‖ ≤ r * |u - u'|
  jump_eq_zero : ∀ p : ℕ, p.Prime → p ∉ window n (exp a) → ∀ u ∈ Set.Ico 0 1, D p u = 0
  symmetry : ∀ y ∈ Set.Icc (a - 1) (a + n), ∀ (γ : Γ) (j : ℝ), ∃ σ : Equiv.Perm Ω, ∀ p ∈ window 1 (exp y),
    ∀ (v : S.Place p) e,
      dist (x (e + j • D p (log p - y)) (γ⁻¹ * S.frob v)) (S.relabel σ (x e (γ⁻¹ * S.frob v))) ≤ θ

theorem norm_sq_le_add_sum (S : FrobModel Γ) {x : (J → ℂ) → Γ → S.Point Ω} {m : ℕ} [NeZero m] {θ ρ b y : ℝ}
    (bound : ∀ e g, ‖x e g‖ ≤ A) (hθ : 0 ≤ θ) (hρ : 0 < ρ)
    (near : ∀ e e' g, ‖e - e'‖ ≤ ρ → dist (x e g) (x e' g) ≤ θ) (hb : 0 < b)
    (cells : ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) →
      ∑ p ∈ window 1 (exp y), log p / p * f (cellOf m (log p - y)) ≤ 2 / m * ∑ i, f i)
    (γ : Γ) (c c' : Fin m → J → ℂ) : ‖S.centre (fun u => x (c (cellOf m u))) b (exp y) γ‖ ^ 2 ≤
      ‖S.centre (fun u => x (c' (cellOf m u))) b (exp y) γ‖ ^ 2 + 16 * A * θ +
        32 * A ^ 2 / ρ ^ 2 / m * ∑ i, ‖c' i - c i‖ ^ 2 := by
  have hA := (EuclideanCone.norm_nonneg _).trans (bound 0 1)
  have hm : (0 : ℝ) < m := mod_cast NeZero.pos m
  have le (e e' g) : dist (x e g) (x e' g) ≤ θ + 2 * A / ρ ^ 2 * ‖e' - e‖ ^ 2 := by
    rw [norm_sub_rev]
    rcases le_total ‖e - e'‖ ρ with h | h
    · exact le_add_of_le_of_nonneg (near e e' g h) (by positivity)
    · grw [← h, div_mul_cancel₀ _ (by positivity), cone_dist_le_two_mul (bound e g) (bound e' g)]
      linarith
  have sum := cells (fun i => θ + 2 * A / ρ ^ 2 * ‖c' i - c i‖ ^ 2) fun i => by positivity
  rw [← S.integral_of_primes] at sum
  refine (norm_sq_le_of_data (S.isBarycentre_centre_exp (fun u => x (c (cellOf m u))) hb y γ)
    (S.isBarycentre_centre_exp (fun u => x (c' (cellOf m u))) hb y γ) (fun _ _ => bound _ _)
    ((S.integral_mono fun p _ v => le _ _ _).trans sum)).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_fin, nsmul_eq_mul, add_assoc]
  congr 1
  field_simp
  ring

variable (W J) in
theorem exists_walk (hA : 0 ≤ A) (hr : 0 ≤ r) (hn : 0 ≤ n) (hω : Tendsto ω (𝓝 0) (𝓝 0)) (pos : 0 < ε) :
    ∃ (m : ℕ) (_ : NeZero m) (θ Λ₀ y₀ : ℝ), 0 < θ ∧ ∀ {S : W.Stage}, S.HasVariation →
      ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] {x : (J → ℂ) → Γ → S.Point Ω} {D a Λ}, IsWalk S x D ω A r a n θ →
      (∀ c : Fin m → J → ℂ, IsMarking S.toPoints S.level Λ Λ fun u => x (c (cellOf m u))) → Λ₀ ≤ Λ →
      Λ ^ W.exponent ≤ exp (a - 1) → ∀ {b y : ℝ}, 0 < b → y₀ ≤ y → a - 1 ≤ y → ∀ {F : ℝ → J → ℂ},
      (∀ u ∈ Set.Ico 0 1, F u = ∑ p ∈ window n (exp a), (log p / p) • D p u) → ∀ γ,
      ‖S.centre (fun _ => x 0) b (exp y) γ‖ ^ 2 ≤ ‖S.centre (fun u => x (F u)) b (exp y) γ‖ ^ 2 + ε := by
  classical
  have fifth : 0 < ε / 5 := by positivity
  obtain ⟨θ₁, hθ₁, e₁⟩ := exists_pos_mul_lt fifth (48 * A)
  obtain ⟨ρ₁, hρ₁, near₁⟩ := exists_radius hω hθ₁
  obtain ⟨T, hT, e₂⟩ := ((eventually_ge_atTop 1).and
    (eventually_div_le (32 * A ^ 2 / ρ₁ ^ 2 * (4 * (n + 1)) * Fintype.card J * r ^ 2) fifth)).exists
  obtain ⟨θ, hθ, e₃⟩ := exists_pos_mul_lt fifth (T * (n + 1) * (64 * A))
  obtain ⟨ρ, hρ, near⟩ := exists_radius hω hθ
  obtain ⟨m, hm, m₁, m₂, e₄⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop 0).and
    ((eventually_div_le (1 + r) hρ).and ((eventually_div_le (4 * (n + 1) * (1 + r)) hρ₁).and
    (eventually_div_le (T * (n + 1) * (64 * A ^ 2)) fifth))))).exists
  have ne : NeZero m := ⟨by exact_mod_cast hm.ne'⟩
  obtain ⟨net₀, inside, finite, covers⟩ := (isCompact_closedBall (0 : J → ℂ) r).finite_cover_balls
    (e := 1 / m) (by positivity)
  obtain ⟨net, mem_net⟩ : ∃ net : Finset (J → ℂ), ∀ e ∈ net₀, (-T⁻¹) • e ∈ net :=
    ⟨finite.toFinset.image _, fun e he => mem_image_of_mem _ (finite.mem_toFinset.2 he)⟩
  obtain ⟨Λ₀, e₅⟩ := eventually_atTop.1 (eventually_div_le (T * (n + 1) * (m * (2 * #net + 192 * A + 8))) fifth)
  obtain ⟨y₀, cells⟩ := eventually_atTop.1 (eventually_sum_cells_le m)
  refine ⟨m, ne, θ, Λ₀, y₀, hθ, ?_⟩
  intro S variation Ω _ _ x D a Λ h marking hΛ far b y hb hy hy' F hF γ
  have Λ_pos : 0 < Λ := two_pos.trans_le (marking 0).two_le
  have corner (i : Fin m) : ((i : ℕ) : ℝ) / m ∈ Set.Ico 0 1 := ⟨by positivity, (div_lt_one hm).2 (mod_cast i.2)⟩
  choose ζ mem close using fun p i => Set.mem_iUnion₂.1 (covers (mem_closedBall_zero_iff.2 (h.jump_le p _ (corner i))))
  have rounded (p) {u} (hu : u ∈ Set.Ico 0 1) : ‖ζ p (cellOf m u) - D p u‖ ≤ (1 + r) / m := by
    have cell := mem_cellOf (m := m) hu
    have : |((cellOf m u : ℕ) : ℝ) / m - u| ≤ 1 / m := abs_le.2 ⟨by linarith, by linarith⟩
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (mem_ball_iff_norm'.1 (close p _)).le
      ((h.jump_sub_le p _ (corner _) u hu).trans (mul_le_mul_of_nonneg_left this hr))).trans_eq (by ring))
  have norm_T : ‖-T⁻¹‖ = T⁻¹ := by rw [norm_neg, norm_of_nonneg (by positivity)]
  have generator := variation.sum_jumps_le (ξ := fun p i => (-T⁻¹) • ζ p i) (θ := θ + θ) h.norm_le marking
    (fun p i => mem_net _ (mem p i)) hn far (by positivity)
    (fun y hy γ => (h.symmetry y hy γ (-T⁻¹)).imp fun σ hσ p hp v e => by
      refine (dist_triangle _ _ _).trans (add_le_add ((h.dist_le _ _ _).trans (near _ (norm_nonneg _) ?_)) (hσ p hp v e))
      rw [add_sub_add_left_eq_sub]
      split_ifs with inside
      · rw [← smul_sub, norm_smul, norm_T]
        exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hT)).trans
          ((rounded p (log_sub_mem_Ico hp)).trans m₁)
      · simp [h.jump_eq_zero p (mem_window.1 hp).1 inside _ (log_sub_mem_Ico hp), hρ.le])
    hb (far.trans (exp_le_exp.2 hy')) γ
  have near' (e e' g) (le : ‖e - e'‖ ≤ ρ₁) := (h.dist_le e e' g).trans (near₁ _ (norm_nonneg _) le)
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ p ∈ window n (exp a), (log p / p) • ζ p := ⟨_, rfl⟩
  have walk := le_of_drift_cells (V := fun c => ‖S.centre (fun u => x (c (cellOf m u))) b (exp y) γ‖ ^ 2)
    (ξ := fun p => (-T⁻¹) • ζ p) (r := T⁻¹ * r) (s := window n (exp a)) (fun p _ => Primes.weight_nonneg p)
    (K := 32 * A ^ 2 / ρ₁ ^ 2 / m) (by positivity)
    (fun p i => by rw [Pi.smul_apply, norm_smul, norm_T]; gcongr; exact mem_closedBall_zero_iff.1 (inside (mem p i)))
    (norm_sq_le_add_sum S.toFrobModel h.norm_le hθ₁.le hρ₁ near' hb (cells y hy) γ) generator (T := T)
    (by positivity) c
  have back : c + T • ∑ p ∈ window n (exp a), (log p / p) • (-T⁻¹) • ζ p = 0 := by
    rw [sum_congr rfl fun (p : ℕ) _ => smul_comm (log p / p) (-T⁻¹) (ζ p), ← smul_sum, ← hc, smul_smul, mul_neg,
      mul_inv_cancel₀ (by positivity), neg_one_smul, add_neg_cancel]
  have total : ∑ p ∈ window n (exp a), log p / p ≤ 4 * (n + 1) := weight_window_exp_le hn a
  have last := norm_sq_le_of_data (S.isBarycentre_centre_exp (fun u => x (c (cellOf m u))) hb y γ)
    (S.isBarycentre_centre_exp (fun u => x (F u)) hb y γ) (fun _ _ => h.norm_le _ _)
    (integral_window_le hθ₁.le fun q hq v => near' _ _ _ (by
      rw [hF _ (log_sub_mem_Ico hq), hc, Finset.sum_apply, ← sum_sub_distrib]
      refine (norm_sum_le_of_le _ (n := fun p : ℕ => log p / p * ((1 + r) / m)) fun p _ => ?_).trans ?_
      · rw [Pi.smul_apply, ← smul_sub, norm_smul, norm_of_nonneg (Primes.weight_nonneg p)]
        exact mul_le_mul_of_nonneg_left (rounded p (log_sub_mem_Ico hq)) (Primes.weight_nonneg p)
      · grw [← sum_mul, total, ← mul_div_assoc, m₂]))
  have errors : T * ((n + 1) * (32 * A * (θ + θ) + 64 * A ^ 2 / m + m * (2 * #net + 192 * A + 8) / Λ) +
      32 * A ^ 2 / ρ₁ ^ 2 / m * ((∑ p ∈ window n (exp a), log p / p) * (m * (Fintype.card J * (T⁻¹ * r) ^ 2)))) ≤
      ε / 5 + ε / 5 + (ε / 5 + ε / 5) := by
    grw [total]
    exact le_trans (le_of_eq (by field_simp; ring)) (add_le_add (add_le_add e₂ e₃.le) (add_le_add e₄ (e₅ Λ hΛ)))
  simp only [back, Pi.zero_apply, Fintype.card_fin] at walk
  linarith only [walk, last, errors, e₁]

end FontaineMazurTheory.Boxes.Walk
