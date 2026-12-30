import Mathlib

open Filter Topology
open scoped InnerProductSpace

namespace FontaineMazurTheory.Automorphy.Spectral

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem exists_common_eigenvector {ι : Type*} (T : ι → E →L[ℂ] E) (comm : ∀ i j x, T i (T j x) = T j (T i x))
    (W : Submodule ℂ E) [fin : FiniteDimensional ℂ W] (ne : W ≠ ⊥) (inv : ∀ i, ∀ x ∈ W, T i x ∈ W) :
    ∃ x ∈ W, x ≠ 0 ∧ ∀ i, ∃ c : ℂ, T i x = c • x := by
  induction h : Module.finrank ℂ W using Nat.strong_induction_on generalizing W with
  | _ d ih =>
  by_cases all : ∀ i, ∃ c : ℂ, ∀ x ∈ W, T i x = c • x
  · obtain ⟨x, hx, x0⟩ := W.ne_bot_iff.1 ne
    exact ⟨x, hx, x0, fun i => (all i).imp fun _ h => h x hx⟩
  push Not at all
  obtain ⟨i, hi⟩ := all
  have := Submodule.nontrivial_iff_ne_bot.2 ne
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((T i).toLinearMap.restrict (inv i))
  obtain ⟨y, hy⟩ := hc.exists_hasEigenvector
  let W' := W ⊓ Module.End.eigenspace (T i).toLinearMap c
  have mem {x} : x ∈ W' ↔ x ∈ W ∧ T i x = c • x := and_congr_right' Module.End.mem_eigenspace_iff
  have lt : W' < W := inf_le_left.lt_of_not_ge fun le =>
    let ⟨x, hx, h⟩ := hi c
    h (mem.1 (le hx)).2
  obtain ⟨x, hx, r⟩ := ih _ (h ▸ Submodule.finrank_lt_finrank_of_lt lt) W'
    (W'.ne_bot_iff.2 ⟨y, mem.2 ⟨y.2, congrArg Subtype.val hy.apply_eq_smul⟩, by simpa using hy.2⟩)
    (fun j x hx => mem.2 ⟨inv j x hx.1, by rw [comm, (mem.1 hx).2, map_smul]⟩) rfl
  exact ⟨x, hx.1, r⟩

theorem norm_le_of_powers {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (J : E → H)
    (hJ : ∀ x, ‖J x‖ ≤ ‖x‖) {A : E →L[ℂ] E} (symm : ∀ x y, ⟪J (A x), J y⟫_ℂ = ⟪J x, J (A y)⟫_ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ᶠ n in atTop, ‖A ^ n‖ ≤ ρ ^ n) {x : E} (hx : ‖x‖ ≤ 1) : ‖J (A x)‖ ≤ ρ := by
  have pow (n : ℕ) : ∀ x y, ⟪J ((A ^ n) x), J y⟫_ℂ = ⟪J x, J ((A ^ n) y)⟫_ℂ := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro x y
      nth_rw 1 [pow_succ, pow_succ']
      exact (ih (A x) y).trans (symm ..)
  have le (j : ℕ) : ‖J (A x)‖ ^ 2 ^ j ≤ ‖J ((A ^ 2 ^ j) x)‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_mul, mul_two, pow_add A]
      refine (pow_le_pow_left₀ (by positivity) ih 2).trans ?_
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), pow]
      exact (re_inner_le_norm ..).trans (mul_le_of_le_one_left (norm_nonneg _) ((hJ x).trans hx))
  obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))).eventually h).exists
  exact le_of_pow_le_pow_left₀ (by positivity) hρ ((le j).trans ((hJ _).trans (((A ^ 2 ^ j).unit_le_opNorm x hx).trans hj)))

variable [CompleteSpace E] [FiniteDimensional ℂ V]

theorem exists_le_norm_of_injective {T : E →L[ℂ] E} {P : E →L[ℂ] V} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x, δ * ‖x‖ ≤ ‖T x‖ + ‖P x‖) (inj : ∀ x, T x = 0 → x = 0) : ∃ c > 0, ∀ x, c * ‖x‖ ≤ ‖T x‖ := by
  by_contra! no
  have unit (n : ℕ) : ∃ x, ‖x‖ = 1 ∧ ‖T x‖ ≤ 1 / (n + 1) := by
    obtain ⟨x, hx⟩ := no (1 / (n + 1)) (by positivity)
    have pos : 0 < ‖x‖ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hx) (by positivity)
    refine ⟨(‖x‖ : ℂ)⁻¹ • x, by simp [norm_smul, pos.ne'], ?_⟩
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀' pos]
    exact hx.le
  choose x one small using unit
  have lim := squeeze_zero_norm small tendsto_one_div_add_atTop_nhds_zero_nat
  have := FiniteDimensional.proper ℂ V
  obtain ⟨v, -, φ, mono, hv⟩ := (isCompact_closedBall (0 : V) ‖P‖).tendsto_subseq (x := fun n => P (x n))
    fun n => mem_closedBall_zero_iff.2 (P.unit_le_opNorm _ (one n).le)
  have anti := (T.prod P).antilipschitz_of_bound (K := (2 / δ).toNNReal) fun y => by
    rw [Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, le_div_iff₀' hδ]
    have h1 : ‖T y‖ ≤ ‖T.prod P y‖ := le_max_left ..
    have h2 : ‖P y‖ ≤ ‖T.prod P y‖ := le_max_right ..
    linarith [h y]
  obtain ⟨y, hy, eq⟩ := ((anti.isClosedEmbedding (T.prod P).uniformContinuous).isClosedMap _
    (Metric.isClosed_sphere (x := 0) (ε := 1))).mem_of_tendsto ((lim.comp mono.tendsto_atTop).prodMk_nhds hv)
    (.of_forall fun n => ⟨x (φ n), by simp [one], rfl⟩)
  simp [inj y (congrArg Prod.fst eq)] at hy

theorem exists_approximate_eigenvalue {A : E →L[ℂ] E} {ρ : ℝ} (hρ : 0 < ρ) (h : ¬∀ᶠ n in atTop, ‖A ^ n‖ ≤ ρ ^ n) :
    ∃ z : ℂ, ρ ≤ ‖z‖ ∧ ¬∃ c > 0, ∀ x, c * ‖x‖ ≤ ‖z • x - A x‖ := by
  have : Nontrivial (E →L[ℂ] E) := not_subsingleton_iff_nontrivial.1 fun _ => h <| .of_forall fun n => by
    rw [Subsingleton.elim (A ^ n) 0, norm_zero]; positivity
  obtain ⟨z, hz, max⟩ := (spectrum.isCompact (𝕜 := ℂ) A).exists_isMaxOn (spectrum.nonempty A) continuous_norm.continuousOn
  have ge : ρ ≤ ‖z‖ := not_lt.1 fun lt => h <| by
    have rad := spectrum.spectralRadius_lt_of_forall_lt A (r := ρ.toNNReal) fun w hw =>
      Real.lt_toNNReal_iff_coe_lt.2 (lt_of_le_of_lt (max hw) lt)
    filter_upwards [(spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A).eventually_le_const rad,
      eventually_gt_atTop 0] with n hn pos
    have := (ENNReal.ofReal_le_ofReal_iff hρ.le).1 hn
    rwa [one_div, Real.rpow_inv_le_iff_of_pos (norm_nonneg _) hρ.le (by positivity), Real.rpow_natCast] at this
  refine ⟨z, ge, fun ⟨c, hc, low⟩ => hz ?_⟩
  have pos := hρ.trans_le ge
  obtain ⟨w, far, dist⟩ : ∃ w : ℂ, ‖z‖ < ‖w‖ ∧ ‖z - w‖ = c / 3 := by
    refine ⟨(1 + c / 3 / ‖z‖) • z, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact lt_mul_of_one_lt_left pos (lt_add_of_pos_right _ (by positivity))
    · rw [add_smul, one_smul, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ pos.ne']
  obtain ⟨U, hU⟩ : IsUnit (algebraMap ℂ _ w - A) := spectrum.notMem_iff.1 fun hw => far.not_ge (max hw)
  have bound : ‖(U⁻¹).val‖ ≤ 2 / c := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
    have e : U.val ((U⁻¹).val x) = x := congrArg (· x) U.mul_inv
    generalize (U⁻¹).val x = y at e
    have := (low y).trans (norm_sub_le_norm_sub_add_norm_sub (z • y) (w • y) (A y))
    rw [← sub_smul, norm_smul, dist, show w • y - A y = x by rw [← e, hU]; rfl] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith [norm_nonneg x]
  refine (U.ofNearby (algebraMap ℂ _ z - A) ?_).isUnit
  rw [hU, sub_sub_sub_cancel_right, ← map_sub, norm_algebraMap, dist]
  refine lt_of_lt_of_le ?_ (inv_anti₀ (U⁻¹).norm_pos bound)
  have : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  rw [inv_div]; nlinarith

theorem eventually_norm_pow_le {ι : Type*} {A : E →L[ℂ] E} (P : E →L[ℂ] V) {ε ρ : ℝ} (hρ : 0 < ρ) (lt : ε < ρ)
    (small : ∀ x, ‖A x‖ ≤ ε * ‖x‖ + ‖P x‖) (T : ι → E →L[ℂ] E) (comm : ∀ i j x, T i (T j x) = T j (T i x))
    (commA : ∀ i x, A (T i x) = T i (A x))
    (none : ∀ (z : ℂ) x, ρ ≤ ‖z‖ → A x = z • x → (∀ i, ∃ c : ℂ, T i x = c • x) → x = 0) :
    ∀ᶠ n in atTop, ‖A ^ n‖ ≤ ρ ^ n := by
  by_contra h
  obtain ⟨z, ge, approx⟩ := exists_approximate_eigenvalue hρ h
  have low (x) : (ρ - ε) * ‖x‖ ≤ ‖z • x - A x‖ + ‖P x‖ := by
    have := norm_sub_norm_le (z • x) (A x)
    rw [norm_smul] at this
    nlinarith [small x, norm_nonneg x]
  let W := Module.End.eigenspace A.toLinearMap z
  have mem {x} : x ∈ W ↔ A x = z • x := Module.End.mem_eigenspace_iff
  have : FiniteDimensional ℂ W := .of_injective (P.toLinearMap ∘ₗ W.subtype) <|
    (injective_iff_map_eq_zero _).2 fun x (hx : P x = 0) => by
      have := low x
      rw [mem.1 x.2, hx, sub_self, norm_zero, norm_zero, add_zero] at this
      exact Subtype.ext (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this (sub_pos.2 lt)))
  obtain ⟨x, hx, x0, eigen⟩ := exists_common_eigenvector T comm W
    (fun bot => approx <| exists_le_norm_of_injective (T := z • 1 - A) (sub_pos.2 lt) low fun x hx =>
      W.eq_bot_iff.1 bot x (mem.2 (sub_eq_zero.1 hx).symm))
    fun i x hx => mem.2 (by rw [commA, mem.1 hx, map_smul])
  exact x0 (none z x ge (mem.1 hx) eigen)

end FontaineMazurTheory.Automorphy.Spectral
