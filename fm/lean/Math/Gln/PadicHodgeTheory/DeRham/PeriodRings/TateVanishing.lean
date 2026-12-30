import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.CocycleExpansion
import Gln.PadicHodgeTheory.DeRham.PeriodRings.InvariantsLift

noncomputable section

namespace DeRhamLocal.ControlsAux

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem thetaI_eq_zero {b : ExtendedRobbaInterval p} : thetaI p b = 0 ↔ tI p ∣ b := by
  rw [thetaI_eq_zero_iff, associated_period_omega.dvd_iff_dvd_left]

theorem cyclotomicCharSubOne_of_mem_ker {g : PadicAbsoluteGaloisGroup₃ p} (h : g ∈ (chi p).ker) : cyclotomicCharSubOne g = 0 := by
  rw [cyclotomicCharSubOne, MonoidHom.mem_ker.1 h]
  simp

theorem norm_chi (g : PadicAbsoluteGaloisGroup₃ p) : ‖1 + cyclotomicCharSubOne g‖ = 1 := by
  rw [cyclotomicCharSubOne, add_sub_cancel, ← PadicInt.norm_def]
  exact PadicInt.isUnit_iff.1 (chi p g).isUnit

theorem chi_ne (g : PadicAbsoluteGaloisGroup₃ p) : 1 + cyclotomicCharSubOne g ≠ 0 := norm_pos_iff.1 (by rw [norm_chi]; exact one_pos)

theorem period_mem_level (n : ℕ) : tI p ∈ Lam p (n + 1) := by
  refine ⟨res_period_mem_cyclotomicLayerField (n + 1), ?_⟩
  change frob p (lg (epsF p)) ∈ CyclotomicLayerField₂ p (n + 1)
  rw [frob_logTeichmuller tiltNorm_epsFlat_sub_one_le]
  exact mul_mem (natCast_mem _ p) (res_period_mem_cyclotomicLayerField n)

theorem mem_of_period_mul_mem {z : ExtendedRobbaInterval p} (h : tI p * z ∈ LamInf p) : z ∈ LamInf p := by
  obtain ⟨c, -, -, hc⟩ := exists_period_bound (p := p)
  refine mem_LamInf_iff.2 fun g hg => ?_
  have e := mem_LamInf_iff.1 h g hg
  rw [smul_mul', smul_period, cyclotomicCharSubOne_of_mem_ker hg, add_zero, one_smul, ← sub_eq_zero, ← mul_sub] at e
  have := hc (g • z - z)
  rw [e, norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

theorem norm_zpow_sub_one {y : ℚ_[p]} (h : ‖y‖ = 1) (n : ℤ) : ‖y ^ n - 1‖ ≤ ‖y - 1‖ := by
  have ne : y ≠ 0 := norm_pos_iff.1 (by rw [h]; exact one_pos)
  have step : ∀ m : ℤ, ‖y ^ (m + 1) - y ^ m‖ = ‖y - 1‖ := fun m => by
    rw [zpow_add_one₀ ne, ← mul_sub_one, norm_mul, norm_zpow, h, one_zpow, one_mul]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [← sub_add_sub_cancel _ (y ^ (m : ℤ))]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (step m).le ih)
  | pred m ih =>
    rw [← sub_add_sub_cancel _ (y ^ (-(m : ℤ)))]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
    have := step (-m - 1)
    rw [sub_add_cancel, norm_sub_rev] at this
    exact this.le

theorem exists_le_norm_zpow_sub_one {n : ℤ} (h : n ≠ 0) :
    ∃ a > 0, ∃ δ > 0, ∀ X : ℚ_[p], X ≠ 0 → ‖X‖ ≤ δ → a * ‖X‖ ≤ ‖(1 + X) ^ n - 1‖ := by
  have d := (hasDerivAt_zpow n (1 : ℚ_[p]) (.inl one_ne_zero)).tendsto_slope_zero.norm
  have pos : 0 < ‖(n : ℚ_[p])‖ := norm_pos_iff.2 (Int.cast_ne_zero.2 h)
  simp only [one_zpow, mul_one] at d
  have ev := d.eventually (lt_mem_nhds (half_lt_self pos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ev
  obtain ⟨δ, δpos, hδ⟩ := ev
  refine ⟨_, half_pos pos, δ / 2, half_pos δpos, fun X ne le => ?_⟩
  have := hδ (y := X) (by rw [dist_zero_right]; linarith) ne
  rw [norm_smul, norm_inv, lt_inv_mul_iff₀' (norm_pos_iff.2 ne)] at this
  exact this.le

theorem exists_lipschitz_smul_cyclotomicLayerField (n : ℕ) : ∃ C ≥ 0, ∃ δ > 0, ∀ g : PadicAbsoluteGaloisGroup₃ p, ‖cyclotomicCharSubOne g‖ ≤ δ → ∀ a ∈ CyclotomicLayerField₂ p (n + 1),
    ‖g • a - a‖ ≤ C * ‖cyclotomicCharSubOne g‖ * ‖a‖ := by
  obtain ⟨c, C, δ, -, one, pos, lt, bound, sum, -⟩ := exists_taylor (p := p) n
  have C0 : 0 ≤ C := zero_le_one.trans one
  refine ⟨C, C0, δ, pos, fun g hg a ha => ?_⟩
  have zero : c 0 a = a := by
    have e : cyclotomicCharSubOne (1 : PadicAbsoluteGaloisGroup₃ p) = 0 := cyclotomicCharSubOne_of_mem_ker (one_mem _)
    have s := sum 1 (by rw [e, norm_zero]; exact pos.le) a ha
    have := (hasSum_single (f := fun i => cyclotomicCharSubOne (1 : PadicAbsoluteGaloisGroup₃ p) ^ i • c i a) 0 (fun i hi => by
      rw [e, zero_pow hi, zero_smul])).unique s
    simpa using this
  have s := (hasSum_nat_add_iff' 1).2 (sum g hg a ha)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_smul, zero] at s
  rw [← s.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun i => ?_
  have le : C * ‖cyclotomicCharSubOne g‖ ≤ 1 := (mul_le_mul_of_nonneg_left hg C0).trans lt.le
  calc ‖cyclotomicCharSubOne g ^ (i + 1) • c (i + 1) a‖ ≤ ‖cyclotomicCharSubOne g‖ ^ (i + 1) * (C ^ (i + 1) * ‖a‖) := by
        rw [norm_smul, norm_pow]
        exact mul_le_mul_of_nonneg_left (bound _ a ha) (by positivity)
    _ = (C * ‖cyclotomicCharSubOne g‖) ^ i * (C * ‖cyclotomicCharSubOne g‖ * ‖a‖) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) le)

theorem exists_lipschitz_Lam (n : ℕ) : ∃ C ≥ 0, ∃ δ > 0, ∀ g : PadicAbsoluteGaloisGroup₃ p, ‖cyclotomicCharSubOne g‖ ≤ δ → ∀ a ∈ Lam p (n + 1),
    ‖g • a - a‖ ≤ C * ‖cyclotomicCharSubOne g‖ * ‖a‖ := by
  obtain ⟨C₁, h₁, δ₁, p₁, l₁⟩ := exists_lipschitz_smul_cyclotomicLayerField (p := p) (n + 1)
  obtain ⟨C₂, h₂, δ₂, p₂, l₂⟩ := exists_lipschitz_smul_cyclotomicLayerField (p := p) n
  refine ⟨max C₁ C₂, le_max_of_le_left h₁, min δ₁ δ₂, lt_min p₁ p₂, fun g hg a ha => ?_⟩
  rw [norm_robbaInterval_eq_max, map_sub, map_sub, smul_eq_robbaIntervalMap, res_robbaIntervalMap, frob_robbaIntervalMap, norm_robbaInterval_eq_max a]
  refine max_le ((l₁ g (hg.trans (min_le_left _ _)) _ ha.1).trans ?_)
    ((l₂ g (hg.trans (min_le_right _ _)) _ ha.2).trans ?_)
  · gcongr
    exacts [le_max_left _ _, le_max_left _ _]
  · gcongr
    exacts [le_max_right _ _, le_max_right _ _]

theorem exists_near_smooth {b : ExtendedRobbaInterval p} (h : b ∈ LamInf p) {η : ℝ} (pos : 0 < η) : ∃ x ∈ LamInf p, ‖b - x‖ ≤ η ∧
    ∃ δ > 0, ∀ g : PadicAbsoluteGaloisGroup₃ p, ‖cyclotomicCharSubOne g‖ ≤ δ → galoisPadicComplex g (thetaI p x) = thetaI p x := by
  obtain ⟨x, hx, near⟩ := Metric.mem_closure_iff.1 h η pos
  refine ⟨x, Subalgebra.le_topologicalClosure _ hx, by rw [← dist_eq_norm]; exact near.le, ?_⟩
  clear near
  have E : ∀ (n : ℕ) (g : PadicAbsoluteGaloisGroup₃ p), ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ n → galoisPadicComplex g (thetaI p (CyclotomicTeichmullerInterval p n)) = thetaI p (CyclotomicTeichmullerInterval p n) := by
    intro n g hg
    rw [CyclotomicTeichmullerInterval, thetaInterval_toInterval, theta_teichmuller, epsF, sharp_root_flat, galoisPadicComplex_toPadicComplex, (smul_eps_eq_iff g n).2 hg]
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨n, rfl⟩
    · refine ⟨_, pow_pos (q_pos (p := p)) 2, fun g hg => ?_⟩
      have e := congrArg (thetaI p) (Ring.inverse_mul_cancel _ (isUnit_cyclotomicTeichmullerInterval_sub_one (p := p) 0))
      rw [map_mul, map_one, map_sub, map_one] at e
      rw [eq_inv_of_mul_eq_one_left e, map_inv₀, map_sub, map_one, E _ g hg]
    · exact ⟨_, pow_pos q_pos n, E n⟩
  | algebraMap r => exact ⟨1, one_pos, fun g _ => by rw [AlgHom.commutes, galoisPadicComplex_algebraMap]⟩
  | add x y _ _ hx hy =>
    obtain ⟨δ₁, p₁, l₁⟩ := hx
    obtain ⟨δ₂, p₂, l₂⟩ := hy
    refine ⟨min δ₁ δ₂, lt_min p₁ p₂, fun g hg => ?_⟩
    rw [map_add, map_add, l₁ g (hg.trans (min_le_left _ _)), l₂ g (hg.trans (min_le_right _ _))]
  | mul x y _ _ hx hy =>
    obtain ⟨δ₁, p₁, l₁⟩ := hx
    obtain ⟨δ₂, p₂, l₂⟩ := hy
    refine ⟨min δ₁ δ₂, lt_min p₁ p₂, fun g hg => ?_⟩
    rw [map_mul, map_mul, l₁ g (hg.trans (min_le_left _ _)), l₂ g (hg.trans (min_le_right _ _))]

theorem exists_pow_small {γ : PadicAbsoluteGaloisGroup₃ p} {k : ℕ} (two : 2 ≤ k) (hγ : ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k) {δ : ℝ} (pos : 0 < δ) :
    ∃ m : ℕ, cyclotomicCharSubOne (γ ^ m) ≠ 0 ∧ ‖cyclotomicCharSubOne (γ ^ m)‖ ≤ δ := by
  have qpos := q_pos (p := p)
  have qle : 𝐪 ≤ 1 := q_le.trans (by norm_num)
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one pos (q_le.trans_lt (by norm_num) : 𝐪 < 1)
  obtain ⟨σ, -, k', le, hσ⟩ := exists_norm_cyclotomicCharSubOne_eq_pow (p := p) univ_mem (max k k₀)
  have kpos := pow_pos qpos k'
  obtain ⟨m, hm⟩ := exists_pow_near two hγ (σ := σ)
    (hσ.trans_le (pow_le_pow_of_le_one qpos.le qle ((le_max_left _ _).trans le))) (half_pos kpos)
  have small : 𝐪 ^ k' ≤ δ := (pow_le_pow_of_le_one qpos.le qle ((le_max_right _ _).trans le)).trans hk₀.le
  refine ⟨m, fun e => ?_, ?_⟩
  · rw [e, zero_sub, norm_neg, hσ] at hm
    linarith
  · rw [← sub_add_cancel (cyclotomicCharSubOne (γ ^ m)) (cyclotomicCharSubOne σ)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by linarith) (hσ.trans_le small))

section
variable {N : ℕ} {γ : PadicAbsoluteGaloisGroup₃ p} {R : ExtendedRobbaInterval p → ExtendedRobbaInterval p} {C : ℝ}
  (h : TateSen (LamInf p).toSubring (Lam p (N + 1)).toSubring (MulSemiringAction.toRingHom _ _ γ) R C)
include h

theorem proj_smul (r : ℚ_[p]) {x : ExtendedRobbaInterval p} (hx : x ∈ LamInf p) : R (r • x) = r • R x := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact (h.proj_mul _ ((Lam p (N + 1)).algebraMap_mem r) x hx).1

theorem proj_sub {x y : ExtendedRobbaInterval p} (hx : x ∈ LamInf p) (hy : y ∈ LamInf p) : R (x - y) = R x - R y := by
  rw [eq_sub_iff_add_eq, ← h.proj_add _ (sub_mem hx hy) y hy, sub_add_cancel]

theorem proj_period_mul {x : ExtendedRobbaInterval p} (hx : x ∈ LamInf p) : R (tI p * x) = tI p * R x := (h.proj_mul _ (period_mem_level N) x hx).1

theorem theta_proj {x : ExtendedRobbaInterval p} (hx : x ∈ LamInf p) (e : thetaI p x = 0) : thetaI p (R x) = 0 := by
  obtain ⟨z, rfl⟩ := thetaI_eq_zero.1 e
  rw [proj_period_mul h (mem_of_period_mul_mem hx)]
  exact thetaI_eq_zero.2 (dvd_mul_right _ _)

theorem proj_pow (m : ℕ) {x : ExtendedRobbaInterval p} (hx : x ∈ LamInf p) : γ ^ m • x ∈ LamInf p ∧ R (γ ^ m • x) = γ ^ m • R x := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ', mul_smul, mul_smul, ← ih.2]
    exact ⟨h.map_mem _ ih.1, h.proj_map _ ih.1⟩

theorem theta_eq_zero_of_eigen (solve : Solvable (LamInf p).toSubring (MulSemiringAction.toRingHom _ _ γ) R)
    {l : ℚ_[p]} (near : ‖l - 1‖ ≤ ‖cyclotomicCharSubOne γ‖) (small : C * ‖cyclotomicCharSubOne γ‖ ≤ 1 / 2) {u z : ExtendedRobbaInterval p} (hu : u ∈ LamInf p)
    (hz : z ∈ LamInf p) (Ru : R u = 0) (Rz : R z = 0) (e : γ • u - l • u = tI p * z) : thetaI p u = 0 := by
  have C0 : 0 ≤ C := zero_le_one.trans h.one_le
  have key : ∀ (m : ℕ) (u z : ExtendedRobbaInterval p), u ∈ LamInf p → z ∈ LamInf p → R u = 0 → R z = 0 → γ • u - l • u = tI p * z →
      ‖thetaI p u‖ ≤ 2 * C * ‖tI p‖ * ‖z‖ * (1 / 2) ^ m := by
    intro m
    induction m with
    | zero =>
      intro u z hu hz Ru Rz e
      have low : ‖u‖ ≤ C * ‖γ • u - u‖ := h.lower u hu Ru
      have e' : γ • u - u = tI p * z + (l - 1) • u := by rw [← e, sub_smul, one_smul]; ring
      have n₁ : ‖γ • u - u‖ ≤ ‖tI p‖ * ‖z‖ + ‖cyclotomicCharSubOne γ‖ * ‖u‖ := by
        rw [e']
        refine (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) ?_)
        rw [norm_smul]
        gcongr
      have n₂ := mul_le_mul_of_nonneg_left n₁ C0
      have n₃ := mul_le_mul_of_nonneg_right small (norm_nonneg u)
      have := norm_thetaI_le u
      linarith
    | succ m ih =>
      intro u z hu hz Ru Rz e
      obtain ⟨y, hy, Ry, ey⟩ := solve ((1 + cyclotomicCharSubOne γ)⁻¹ • z) ((LamInf p).smul_mem hz _)
        (by rw [proj_smul h _ hz, Rz, smul_zero])
      have ey' : γ • y = y + (1 + cyclotomicCharSubOne γ)⁻¹ • z := eq_add_of_sub_eq' ey
      have low := h.lower y hy Ry
      rw [ey, norm_smul, norm_inv, norm_chi, inv_one, one_mul] at low
      have ht : tI p ∈ LamInf p := h.le (period_mem_level N)
      have := ih (u - tI p * y) ((l - (1 + cyclotomicCharSubOne γ)) • y) (sub_mem hu (mul_mem ht hy)) ((LamInf p).smul_mem hy _)
        (by rw [proj_sub h hu (mul_mem ht hy), proj_period_mul h hy, Ru, Ry, mul_zero, sub_zero])
        (by rw [proj_smul h _ hy, Ry, smul_zero]) (by
          rw [smul_sub, smul_mul', smul_period, ey', smul_mul_assoc, ← mul_smul_comm, smul_add,
            smul_inv_smul₀ (chi_ne γ), mul_add, ← e, sub_smul l, smul_sub, mul_sub, mul_smul_comm l]
          ring)
      rw [map_sub, thetaI_eq_zero.2 (dvd_mul_right _ _), sub_zero] at this
      have n₁ : ‖l - (1 + cyclotomicCharSubOne γ)‖ ≤ ‖cyclotomicCharSubOne γ‖ := by
        rw [← sub_sub, sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le near (norm_neg _).le)
      have n₂ : ‖(l - (1 + cyclotomicCharSubOne γ)) • y‖ ≤ 1 / 2 * ‖z‖ := by
        rw [norm_smul]
        calc _ ≤ ‖cyclotomicCharSubOne γ‖ * (C * ‖z‖) := by gcongr
          _ = C * ‖cyclotomicCharSubOne γ‖ * ‖z‖ := by ring
          _ ≤ _ := by gcongr
      calc _ ≤ _ := this
        _ ≤ 2 * C * ‖tI p‖ * (1 / 2 * ‖z‖) * (1 / 2) ^ m := by gcongr
        _ = _ := by ring
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul
    (2 * C * ‖tI p‖ * ‖z‖)
  rw [mul_zero] at lim
  exact norm_le_zero_iff.1 (ge_of_tendsto' lim fun m => key m u z hu hz Ru Rz e)

end

theorem eq_zero_of_eigen {n : ℤ} (ne : n ≠ 0) {c : ℂ_[p]} (eig : ∀ g, galoisPadicComplex g c = (1 + cyclotomicCharSubOne g) ^ n • c) : c = 0 := by
  have qpos := q_pos (p := p)
  have ppos : (0 : ℝ) < p := inv_pos.1 qpos
  obtain ⟨b, hb, rfl⟩ := exists_lift (c := c) fun g hg => by rw [eig, cyclotomicCharSubOne_of_mem_ker hg]; simp
  obtain ⟨γ, -, k, four, hγ⟩ := exists_norm_cyclotomicCharSubOne_eq_pow (p := p) univ_mem 4
  obtain ⟨R, h, solve⟩ := exists_tateSen_robbaInterval hγ (by omega) le_rfl
  have Rb : R b ∈ Lam p (k + 2 + 1) := h.proj_mem b hb
  have e₀ : thetaI p (R b) = thetaI p b := by
    obtain ⟨z, ez⟩ : tI p ∣ γ • b - (1 + cyclotomicCharSubOne γ) ^ n • b :=
      thetaI_eq_zero.1 (by rw [map_sub, thetaI_smul, map_smul, eig, sub_self])
    have γb : γ • b ∈ LamInf p := h.map_mem b hb
    have hz : z ∈ LamInf p := mem_of_period_mul_mem (ez ▸ sub_mem γb ((LamInf p).smul_mem hb _))
    have Rz : R z ∈ Lam p (k + 2 + 1) := h.proj_mem z hz
    have ez' := congrArg R ez
    have Rγ : R (γ • b) = γ • R b := h.proj_map b hb
    rw [proj_sub h γb ((LamInf p).smul_mem hb _), proj_smul h _ hb, proj_period_mul h hz, Rγ] at ez'
    have := theta_eq_zero_of_eigen h solve (l := (1 + cyclotomicCharSubOne γ) ^ n)
      (by simpa using norm_zpow_sub_one (norm_chi γ) n) (by
        rw [hγ]
        calc (p : ℝ) ^ 3 * 𝐪 ^ k ≤ (p : ℝ) ^ 3 * 𝐪 ^ 4 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one qpos.le (q_le.trans (by norm_num)) four) (by positivity)
          _ = 𝐪 := by field_simp
          _ ≤ _ := q_le)
      (u := b - R b) (z := z - R z) (sub_mem hb (h.le Rb)) (sub_mem hz (h.le Rz))
      (by rw [proj_sub h hb (h.le Rb), h.proj_id _ Rb, sub_self])
      (by rw [proj_sub h hz (h.le Rz), h.proj_id _ Rz, sub_self])
      (by rw [mul_sub, ← ez, ← ez', smul_sub, smul_sub]; ring)
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  obtain ⟨a, apos, δ₁, p₁, low⟩ := exists_le_norm_zpow_sub_one (p := p) ne
  obtain ⟨C, C0, δ₂, p₂, lip⟩ := exists_lipschitz_Lam (p := p) (k + 2)
  have key : ∀ η > 0, a * ‖thetaI p b‖ ≤ C * p ^ 3 * η := by
    intro η pos
    obtain ⟨x, hx, near, δ₃, p₃, fix⟩ := exists_near_smooth hb pos
    obtain ⟨m, mne, hm⟩ := exists_pow_small (by omega) hγ (lt_min p₁ (lt_min p₂ p₃))
    simp only [le_min_iff] at hm
    have e₁ := theta_proj h (sub_mem (proj_pow h m hx).1 hx) (by rw [map_sub, thetaI_smul, fix _ hm.2.2, sub_self])
    rw [proj_sub h (proj_pow h m hx).1 hx, (proj_pow h m hx).2] at e₁
    have e₂ : thetaI p (γ ^ m • R (b - x) - R (b - x)) = ((1 + cyclotomicCharSubOne (γ ^ m)) ^ n - 1) • thetaI p b := by
      rw [proj_sub h hb hx, smul_sub, sub_sub_sub_comm, map_sub, e₁, sub_zero, map_sub, thetaI_smul, e₀, eig,
        sub_smul, one_smul]
    have n₁ := (norm_thetaI_le _).trans (lip _ hm.2.1 _ (h.proj_mem _ (sub_mem hb hx)))
    have n₂ : ‖R (b - x)‖ ≤ p ^ 3 * ‖b - x‖ := h.norm_proj _ (sub_mem hb hx)
    rw [e₂, norm_smul] at n₁
    refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 mne)
    calc _ = a * ‖cyclotomicCharSubOne (γ ^ m)‖ * ‖thetaI p b‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (low _ mne hm.1) (norm_nonneg _)
      _ ≤ _ := n₁
      _ ≤ C * ‖cyclotomicCharSubOne (γ ^ m)‖ * (p ^ 3 * η) := by
        gcongr
        exact n₂.trans (by gcongr)
      _ = _ := by ring
  have : a * ‖thetaI p b‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε pos => ?_
    have D : 0 < C * p ^ 3 + 1 := by positivity
    refine (key (ε / (C * p ^ 3 + 1)) (by positivity)).trans ?_
    rw [zero_add, ← mul_div_assoc, div_le_iff₀ D]
    nlinarith
  exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this apos)

end DeRhamLocal.ControlsAux
