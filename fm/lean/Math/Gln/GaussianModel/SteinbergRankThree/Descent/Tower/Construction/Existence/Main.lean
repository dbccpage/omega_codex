import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.TowerOfBalls
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Sections.Existence

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Topology Finset Surf

theorem mass_moderate₃ {K : Ground} {A : Multi} {O : Origin₃ K} {B : Ball} {n c : ℕ} [NeZero n] {u : ℕ → ℕ} {x : ℝ} (h : O.Small B) (low : ∀ j, K.Hom (A.ground j))
    (pos : ∀ i, 0 < u i) (top : Tendsto u (hyperfilter ℕ) atTop) (w : ∀ B', O.Small B' → B'.members = B.members → B'.radius ^ c ≤ O.weight B') (x1 : 1 ≤ x)
    (lo : (B.radius ^ c)⁻¹ * (n + 1) ^ c ≤ x) (hi : O.degree B ^ 2 ≤ x) (j : Fin n) :
    Origins₃.mass ⟨fun j => O.map (low j)⟩ u (Iic j) B ∈ Set.Icc (x ^ n)⁻¹ (x ^ n) := by
  have k : Origins₃.Small ⟨fun j => O.map (low j)⟩ B := fun _ => h.map _
  have l : #(Iic j) ≤ n := by simp
  have := B.pos
  refine ⟨le_trans (by rw [prod_const, inv_pow]; gcongr) ((prod_le_prod₀ (f := fun _ => x⁻¹) (fun _ _ => by positivity) fun i _ => ?_).trans
    (k.prod_le_mass nonempty_Iic pos top)), (k.mass_mem nonempty_Iic pos top).2.trans ?_⟩
  · have s : O.Small (rung B #(Iic j) 0) := h.mono ⟨le_rfl, mul_le_of_le_one_right B.pos.le (div_le_one_of_le₀ (by gcongr; simp) (by positivity))⟩
    refine le_trans ?_ ((w _ s rfl).trans (s.proper.weight_map (low i)).ge)
    calc _ ≤ ((B.radius ^ c)⁻¹ * (n + 1) ^ c)⁻¹ := by gcongr
      _ = (B.radius * (((0 : ℕ) + 1) / (n + 1))) ^ c := by simp [mul_pow, mul_comm]
      _ ≤ _ := by rw [rung_radius]; gcongr
  simp only [Origin₃.degree_map, prod_const]; exact le_trans (by gcongr) (pow_le_pow_right₀ x1 l)

set_option maxHeartbeats 400000 in
theorem _root_.RankTwoForms.Origin₃.hasTowers {K : Ground} (O : Origin₃ K) : SteinbergRankThree.Descent.HasTowers K := by
  intro F e D ne nef nef'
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
  obtain ⟨B, small, C, sections⟩ := (O.eventually_small.and (exists_sections₃ O e nef nef' (lt_min ε0 δ0))).exists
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
  let Os : Origins₃ A₀ := ⟨fun j => O.map (low j)⟩
  have fits : BallThicknessData.Fits₃ u B (fun j : Fin n => Os.mass u (Iic j) B) (O.degree B) Os := ⟨fun j => small.map _, fun _ => rfl, fun j => (O.degree_map B _).le⟩
  have mass := mass_moderate₃ small low pos top weight x1 (h₃.le.trans x2) (h₄.le.trans x2)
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
  refine p.tower₃ pos top v2.le r0.le r1 ?_ fits (fun j => by simpa [Prod.norm_def] using norm.le) gap.le
    ⟨fun j => (high j).change.nef nefl, fun _ => by linarith, fun j => ((high j).change.dot_cl ..).trans (by ring)⟩ (by positivity) (sec base low high comm) ?_ ?_ ?_ ?_
  · field_simp; linarith only [big (s := ρ ^ 6) (by linarith only [r0]), O.degree_nonneg B, h₅]
  · field_simp; linarith
  · grw [← xP, ← big (by nlinarith only [v2, r0])]; nlinarith only [h₁, r0, r2]
  · grw [← xP]; field_simp; exact (one_le_pow₀ one_le_two).trans (big (by linarith [pow_le_of_le_one (n := 6) ρ0.le ρ1.le (by simp)]))
  calc _ = (X ^ (7 * C) : ℝ) ^ n ^ 4 := by rw [hx]; push_cast; ring
    _ ≤ (2 ^ n) ^ n ^ 4 := by gcongr
    _ = _ := by ring

end RankTwoForms.Hybrid
