import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Construction
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Existence
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Mass.ConvolutionBound

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Topology Finset Surf

theorem nonempty_ballThicknessData_pow {n x M : ℕ} [NeZero n] {β : Type} [Fintype β] {m : Fin n → ℝ} {ρ v η τ : ℝ} (r0 : 1 / 2 ≤ ρ) (r1 : ρ < 1) (v2 : 1 / 2 ≤ v) (v1 : v ≤ 1)
    (t0 : 0 < τ) (t1 : τ ≤ 1 / 2) (sq : τ ^ 2 = ρ ^ n) (x0 : 1 ≤ x) (big : 4 ≤ x * ((1 - ρ) * (ρ / 2) ^ n)) (few : n * (2 * (Fintype.card β + 1)) ≤ x)
    (gain : 4 * n * τ * (Fintype.card β + 1) ≤ (1 - ρ) * η) (lo : ∀ j, (x ^ n : ℝ)⁻¹ ≤ m j) (hi : ∀ j, m j ≤ x ^ n) (le : (x ^ n) ^ 7 ≤ M) :
    Nonempty (BallThicknessData β m ρ v (x : ℝ)⁻¹ η ((x ^ n) ^ 7) M) := by
  have ρ0 : 0 < ρ := by linarith
  have ρ1 : 0 < 1 - ρ := by linarith
  have v0 : 0 < v := by linarith
  have x1 : (1 : ℝ) ≤ x := mod_cast x0
  have xn : (x : ℝ) ≤ x ^ n := le_self_pow₀ x1 (NeZero.ne n)
  have (j : Fin n) : ∃ r ∈ Set.Ioc 0 (x : ℝ)⁻¹, 1 ≤ (x : ℝ)⁻¹ * (M * r) ∧
      m j = (1 - ρ) * ρ ^ j.1 * v ^ (j.1 + 1) / (2 * (Fintype.card β + 1) * ((x ^ n) ^ 3 : ℕ)) / r ^ (2 * j.1 + 2) := by
    have m0 : 0 < m j := lt_of_lt_of_le (by positivity) (lo j)
    obtain ⟨r, e, p⟩ : ∃ r : ℝ, r ^ (2 * j.1 + 2) = (1 - ρ) * ρ ^ j.1 * v ^ (j.1 + 1) / (2 * (Fintype.card β + 1) * (x ^ n) ^ 3) / m j ∧ 0 < r :=
      ⟨_, Real.rpow_inv_natCast_pow (by positivity) (by simp), by positivity⟩
    have l : r ≤ (x : ℝ)⁻¹ := le_of_pow_le_pow_left₀ (n := 2 * j + 2) (by simp) (by positivity) <| calc
      _ ≤ 1 * 1 ^ j.1 * 1 ^ (j.1 + 1) / (1 * (x ^ n) ^ 3) / (x ^ n : ℝ)⁻¹ := by
        rw [e]; gcongr; exacts [by linarith, by norm_cast; omega, lo j]
      _ = (x : ℝ)⁻¹ ^ (n * 2) := by simp only [pow_mul, inv_pow, one_pow]; field_simp
      _ ≤ _ := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ x1) (by omega)
    have : ((x ^ n) ^ 6 : ℝ)⁻¹ ≤ r := calc
      _ = 1 / (x ^ n * x ^ n * (x ^ n) ^ 4 : ℝ) := by ring
      _ ≤ x * ((1 - ρ) * (ρ / 2) ^ n) / (x * x * (x ^ n) ^ 4) := by gcongr; linarith
      _ = (1 - ρ) * ρ ^ n * (1 / 2) ^ n / (x * (x ^ n) ^ 3) / x ^ n := by simp only [_root_.div_pow, one_pow]; field_simp
      _ ≤ r ^ (2 * j.1 + 2) := by
        rw [e]; gcongr _ * ?_ * ?_ / (?_ * _) / ?_
        exacts [pow_le_pow_of_le_one ρ0.le r1.le j.2.le, le_trans (by gcongr) (pow_le_pow_of_le_one v0.le v1 j.2),
          mod_cast (Nat.le_mul_of_pos_left _ (NeZero.pos n)).trans few, hi j]
      _ ≤ r := pow_le_of_le_one p.le (l.trans (inv_le_one_of_one_le₀ x1)) (by simp)
    refine ⟨r, ⟨p, l⟩, ?_, by rw [e]; push_cast; field_simp⟩
    calc _ = (x ^ n : ℝ)⁻¹ * ((x ^ n) ^ 7 * ((x ^ n) ^ 6 : ℝ)⁻¹) := by field_simp
      _ ≤ _ := by gcongr; exact mod_cast le
  choose r thin thick mass using this
  refine nonempty_parameterData r0 r1 v0 t0 t1 sq (by positivity) (lt_of_lt_of_le (by positivity) le) ?_ thin thick ?_ mass gain
  · calc _ = n * (2 * (Fintype.card β + 1)) * (x ^ n) ^ 3 := by ring
      _ ≤ x ^ (n * 4) * (x ^ n) ^ 3 := by gcongr; exact few.trans (Nat.le_self_pow (by simp [NeZero.ne n]) _)
      _ = _ := by ring
  rw [mul_inv_le_iff₀ (by positivity), mul_comm, ← one_mul (ρ ^ n)]; exact big.trans (by gcongr <;> linarith)

theorem eventually_lt_two_pow (c : ℝ) (k : ℕ) : ∀ᶠ n : ℕ in atTop, c * (n + 1) ^ k < 2 ^ n := by
  have := ((tendsto_pow_const_div_const_pow_of_one_lt k one_lt_two).comp (tendsto_add_atTop_nat 1)).const_mul (2 * c)
  filter_upwards [this.eventually_lt_const (u := 1) (by simp)] with n h
  simp only [Function.comp, pow_succ] at h; push_cast at h; field_simp at h; exact h

theorem mass_moderate {K : Ground} {A : Multi} {O : Origin K} {B : Ball} {n c : ℕ} [NeZero n] {u : ℕ → ℕ} {x : ℝ} (h : O.Small B) (low : ∀ j, K.Hom (A.ground j))
    (pos : ∀ i, 0 < u i) (top : Tendsto u (hyperfilter ℕ) atTop) (w : ∀ B', O.Small B' → B'.members = B.members → B'.radius ^ c ≤ O.weight B') (x1 : 1 ≤ x)
    (lo : (B.radius ^ c)⁻¹ * (n + 1) ^ c ≤ x) (hi : O.degree B ^ 2 ≤ x) (j : Fin n) :
    Origins.mass ⟨fun j => O.map (low j)⟩ u (Iic j) B ∈ Set.Icc (x ^ n)⁻¹ (x ^ n) := by
  have k : Origins.Small ⟨fun j => O.map (low j)⟩ B := fun _ => h.map _
  have l : #(Iic j) ≤ n := by simp
  have := B.pos
  refine ⟨le_trans (by rw [prod_const, inv_pow]; gcongr) ((prod_le_prod₀ (f := fun _ => x⁻¹) (fun _ _ => by positivity) fun i _ => ?_).trans
    (k.prod_le_mass nonempty_Iic pos top)), (k.mass_mem nonempty_Iic pos top).2.trans ?_⟩
  · have s : O.Small (rung B #(Iic j) 0) := h.mono ⟨le_rfl, mul_le_of_le_one_right B.pos.le (div_le_one_of_le₀ (by gcongr; simp) (by positivity))⟩
    refine le_trans ?_ ((w _ s rfl).trans (s.proper.weight_map (low i)).ge)
    calc _ ≤ ((B.radius ^ c)⁻¹ * (n + 1) ^ c)⁻¹ := by gcongr
      _ = (B.radius * (((0 : ℕ) + 1) / (n + 1))) ^ c := by simp [mul_pow, mul_comm]
      _ ≤ _ := by rw [rung_radius]; gcongr
  simp only [Origin.degree_map, prod_const]; exact le_trans (by gcongr) (pow_le_pow_right₀ x1 l)

set_option maxHeartbeats 400000 in
instance : Towers := by
  refine ⟨fun {K F} O e D ne nef nef' => ?_⟩
  have d0 : 0 < ‖D‖ ^ 2 := by positivity
  have d1 : ‖D‖ ^ 2 ≤ 1 / 2 * (1 / 2) := nef.norm_snd_sq_le
  have vol : dot (1, D) (1, D) / 2 = 1 - ‖D‖ ^ 2 := by simp [dot_self]
  obtain ⟨ρ, ⟨r0, gap⟩, ρ0, ρ1⟩ : ∃ ρ : ℝ, (7 / 8 < ρ ^ 6 ∧ dot (1, D) (1, D) / 2 * (8 - 7 * ρ ^ 6) < 1) ∧ ρ ∈ Set.Ioo 0 1 :=
    ((eventually_nhdsWithin_of_eventually_nhds <| .and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by norm_num))
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by linarith))).and (Ioo_mem_nhdsLT one_pos)).exists
  have r1 : ρ ^ 6 < 1 := pow_lt_one₀ ρ0.le ρ1 (by simp)
  have r2 := sub_pos.2 r1
  obtain ⟨δ, δ0, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 <|
    show ∀ᶠ a in 𝓝 ((1, D) : F.S.SystemClass₂), 1 / 2 < dot a a / 2 ∧ dot a a / 2 * (8 - 7 * ρ ^ 6) < 1 ∧ ‖a‖ < 2 from
    .and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by linarith)) <| .and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) gap)
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [Prod.norm_def]; nlinarith))
  refine ⟨ρ, ⟨ρ0, ρ1⟩, fun ε ε0 => ⟨5, ?_⟩⟩
  obtain ⟨B, small, C, sections⟩ := (O.eventually_small.and (exists_sections O e nef nef' (lt_min ε0 δ0))).exists
  obtain ⟨c, weight⟩ := O.exists_le_weight B.members
  obtain ⟨X, hX⟩ := exists_nat_ge (2 / (ρ ^ 6 / 2))
  filter_upwards [eventually_gt_atTop 0, eventually_lt_two_pow (80 / (1 - ρ ^ 6)) 0, eventually_lt_two_pow 4 1, eventually_lt_two_pow (B.radius ^ c)⁻¹ c,
    eventually_lt_two_pow (O.degree B ^ 2) 0, eventually_lt_two_pow (128 * O.degree B) 1, eventually_lt_two_pow (2 * C) 0, eventually_lt_two_pow (X ^ (7 * C)) 0,
    (tendsto_self_mul_const_pow_of_lt_one ρ0.le ρ1).eventually_le_const (u := (1 - ρ ^ 6) / 8) (by positivity)]
    with n n0 h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ β _ card A₀ A base low high comm
  simp only [pow_zero, pow_one, mul_one] at h₁ h₂ h₄ h₅ h₆ h₇
  have := NeZero.of_pos n0
  obtain ⟨x, hx⟩ : ∃ x, x = X ^ n := ⟨_, rfl⟩
  have big {s : ℝ} (l : ρ ^ 6 / 2 ≤ s) : 2 ^ n ≤ x * s ^ n := by
    rw [hx, Nat.cast_pow, ← mul_pow]; gcongr; exact ((div_le_iff₀ (by positivity)).1 hX).trans (by gcongr)
  have x2 : (2 ^ n : ℝ) ≤ x := by simpa using big (s := 1) (by linarith)
  have x1 : (1 : ℝ) ≤ x := (one_le_pow₀ one_le_two).trans x2
  have x0 : 1 ≤ x := mod_cast x1
  have xP : (x : ℝ) ≤ ((x ^ n) ^ 7 : ℕ) := by rw [← pow_mul]; exact mod_cast Nat.le_self_pow (by omega) x
  obtain ⟨u, lam, k, k2, pos, top, nefl, dist, sec⟩ := sections n ((x ^ n) ^ 7) <|
    le_trans (by gcongr; rify; linarith) (Nat.le_self_pow (n := 7) (by simp) (x ^ n))
  obtain ⟨v2, gap, norm⟩ := near (mem_closedBall_iff_norm.2 (dist.trans (min_le_right ..)))
  refine ⟨lam, nefl, dist.trans (min_le_left ..), ?_⟩
  let Os : Origins A₀ := ⟨fun j => O.map (low j)⟩
  have fits : BallThicknessData.Fits u B (fun j : Fin n => Os.mass u (Iic j) B) (O.degree B) Os := ⟨fun j => small.map _, fun _ => rfl, fun j => (O.degree_map B _).le⟩
  have mass := mass_moderate small low pos top weight x1 (h₃.le.trans x2) (h₄.le.trans x2)
  have ρn := pow_le_one₀ (n := n) ρ0.le ρ1.le
  have ρp := pow_pos ρ0 n
  replace card : Fintype.card β + 1 ≤ 2 / ρ ^ n := by rw [inv_pow] at card; field_simp at card ⊢; linarith
  rw [div_lt_iff₀ r2] at h₁
  obtain ⟨p⟩ := nonempty_ballThicknessData_pow (x := x) (M := ((x ^ n) ^ 7) ^ k) (β := β) (m := fun j : Fin n => Os.mass u (Iic j) B) (η := ρ ^ n) (τ := (ρ ^ n) ^ 3)
    (by linarith) r1 v2.le (by nlinarith only [gap, v2, r1]) (by positivity)
    ((pow_le_of_le_one ρp.le ρn (by simp)).trans (by nlinarith only [h₈, r0, ρp, show (1 : ℝ) ≤ n from mod_cast n0])) (by ring) x0 (by nlinarith only [big le_rfl, h₁, r2])
    (by rify; grw [card]; field_simp; linarith [big (s := ρ) (by linarith [pow_le_of_le_one (n := 6) ρ0.le ρ1.le (by simp)])])
    (by grw [card]; field_simp; linarith)
    (fun j => (mass j).1) (fun j => (mass j).2) (Nat.le_self_pow (by omega) _)
  refine p.tower pos top v2.le r0.le r1 ?_ fits (fun j => by simpa [Prod.norm_def] using norm.le) gap.le
    ⟨fun j => (high j).change.nef nefl, fun _ => by linarith, fun j => ((high j).change.dot_cl ..).trans (by ring)⟩ (by positivity) (sec base low high comm) ?_ ?_ ?_ ?_
  · field_simp; linarith only [big (s := ρ ^ 6) (by linarith only [r0]), O.degree_nonneg B, h₅]
  · field_simp; linarith
  · grw [← xP, ← big (by nlinarith only [v2, r0])]; nlinarith only [h₁, r0, r2]
  · grw [← xP]; field_simp; exact (one_le_pow₀ one_le_two).trans (big (by linarith [pow_le_of_le_one (n := 6) ρ0.le ρ1.le (by simp)]))
  calc _ = (X ^ (7 * C) : ℝ) ^ n ^ 4 := by rw [hx]; push_cast; ring
    _ ≤ (2 ^ n) ^ n ^ 4 := by gcongr
    _ = _ := by ring

end RankTwoForms.Hybrid
