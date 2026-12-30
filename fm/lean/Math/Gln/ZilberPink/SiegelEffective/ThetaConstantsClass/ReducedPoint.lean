import Gln.ZilberPink.SiegelEffective.IntermediateStatements
import Gln.ZilberPink.SiegelEffective.ThetaConstantsClass.ContractionInverse
import Gln.ZilberPink.SiegelEffective.ThetaConstantsClass.SeparableRelations

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelEffective.PfaffianBoxChart
open SiegelZilberPink Finset Matrix Complex Metric KhovanskiiBound.A
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace UpperTriangleIndex sym upperTriangleCoords)
open SiegelZilberPink.N (IsJacobiReduced)
open scoped ContDiff
variable {g : ℕ}

theorem nn_big (g : ℕ) : 4 * ((g + 1 : ℝ) ^ (g + 1) * 4 ^ g) ^ 2 ≤ nn g ∧ (7 * g + 1 : ℝ) ^ g ≤ nn g ∧
    4 * ((g + 1 : ℝ) * 4 ^ g) ≤ nn g ∧ (16 : ℝ) ≤ nn g := by
  have h1 : 4 * ((g + 1) * 4 ^ g) ≤ nn g := le_trans (Nat.mul_le_mul_left 4 ((Nat.mul_le_mul_right _
    (Nat.le_self_pow (Nat.succ_ne_zero g) _)).trans (Nat.le_self_pow two_ne_zero _))) (nums g).1
  have h2 : 2 ^ 4 ≤ nn g := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h3 : _ ≤ nn g := (nums g).1
  have h4 : _ ≤ nn g := (nums g).2
  exact ⟨by exact_mod_cast h3, by exact_mod_cast h4, by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem sym_le (v : SymmetricCoordinateSpace g) {i j : Fin g} (h : i ≤ j) : sym v i j = v ⟨(i, j), h⟩ := dif_pos h

theorem sym_comm (v : SymmetricCoordinateSpace g) (i j : Fin g) : sym v i j = sym v j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [sym_le v h.le]; symm; exact dif_neg h.not_ge
  · rfl
  · rw [sym_le v h.le]; exact dif_neg h.not_ge

theorem sym_ent (i j : Fin g) : ∃ p, ∀ v : SymmetricCoordinateSpace g, sym v i j = v p :=
  (le_total i j).elim (fun h => ⟨_, fun v => sym_le v h⟩) fun h => ⟨_, fun v => (sym_comm v i j).trans (sym_le v h)⟩

theorem re_boxPoint (t : Cx g → ℝ) (p : UpperTriangleIndex g) : (sg t p).re = xx p t := by simp [sg]
theorem im_boxPoint (t : Cx g → ℝ) (p : UpperTriangleIndex g) : (sg t p).im = yc p.1.1 p.1.2 t := by simp [sg]

theorem sg_eq_of_re_of_im {t : Cx g → ℝ} {u : SymmetricCoordinateSpace g} (h1 : ∀ p, xx p t = (u p).re) (h2 : ∀ i j, i ≤ j → yc i j t = yy u i j) : sg t = u :=
  funext fun p => Complex.ext ((re_boxPoint t p).trans (h1 p)) ((im_boxPoint t p).trans ((h2 _ _ p.2).trans (congrArg im (sym_le u p.2))))

theorem abs_yy_sub_yc_le {t : Cx g → ℝ} {v : SymmetricCoordinateSpace g} {ρ : ℝ} (h : v ∈ closedBall (sg t) ρ) (i j : Fin g) : |yy v i j - yc i j t| ≤ ρ := by
  wlog l : i ≤ j generalizing i j
  · have := this j i (le_of_not_ge l)
    rwa [yy, sym_comm, yc, jacobiMatrix_symm] at this
  rw [yy, sym_le v l, ← im_boxPoint t ⟨(i, j), l⟩, ← sub_im]
  exact (abs_im_le_norm _).trans ((norm_le_pi_norm (v - sg t) _).trans (mem_closedBall_iff_norm.1 h))

theorem mem_Rd_of_mem_closedBall_sg {t : Cx g → ℝ} {v : SymmetricCoordinateSpace g} (h : v ∈ closedBall (sg t) (1 / (nn g : ℝ) ^ 3)) :
    v ∈ SiegelReducedSet g ∧ ∀ i, dd i t ≤ 2 * yy v i i := by
  obtain ⟨a, b, c, d⟩ := near (Y := yy v) (uni t) (one_le_pow₀ (by norm_num)) (growth_bound t) (nn_big g).1 (abs_yy_sub_yc_le h)
  refine ⟨⟨b, c, d, fun p => ?_⟩, a⟩
  have h1 := (abs_re_le_norm _).trans ((norm_le_pi_norm (v - sg t) p).trans (mem_closedBall_iff_norm.1 h))
  have h2 : 1 / (nn g : ℝ) ^ 3 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith [(nn_big g).2.2.2])) (by positivity)
  rw [Pi.sub_apply, sub_re, re_boxPoint] at h1
  linarith [abs_sub_abs_le_abs_sub (v p).re (xx p t), show |xx p t| < 1 from th_lt _]

theorem nw_le_of_norm_le {v Δ : SymmetricCoordinateSpace g} {a : ℝ} (a0 : 0 ≤ a) (h : ∀ p : UpperTriangleIndex g, ‖Δ p‖ ≤ a * min (yy v p.1.1 p.1.1) (yy v p.1.2 p.1.2) ^ 2) :
    nw v Δ ≤ (nn g : ℝ) ^ 2 / 2 * a := by
  refine (sum_le_card_nsmul _ _ a fun p _ => div_le_of_le_mul₀ (sq_nonneg _) a0 (h p)).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (card_tri g)).trans ?_) a0
  have h1 := (nn_big g).2.2.1
  have h2 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have h3 : (0 : ℝ) ≤ g := g.cast_nonneg
  have h4 : 4 * (g : ℝ) ≤ nn g := by nlinarith
  push_cast
  nlinarith

theorem nw_div_pow_four_le_half_of_norm_le {v Δ : SymmetricCoordinateSpace g} (hv : v ∈ SiegelReducedSet g) {a : ℝ} (a0 : 0 ≤ a) (h : ∀ p, ‖Δ p‖ ≤ a) : 1 / (nn g : ℝ) ^ 4 * nw v Δ ≤ 1 / 2 * a := by
  have N0 : (0 : ℝ) < nn g := by linarith [(nn_big g).2.2.2]
  refine (mul_le_mul_of_nonneg_left (nw_le_of_norm_le (a := a * (nn g : ℝ) ^ 2) (by positivity) fun p => (h p).trans ?_)
    (by positivity)).trans_eq (by field_simp)
  rw [mul_assoc, ← mul_pow, mul_min_of_nonneg _ _ N0.le]
  exact le_mul_of_one_le_right a0 (one_le_pow₀ (le_min (hv.1 _).le (hv.1 _).le))

theorem contDiff_analytic_sg (p : UpperTriangleIndex g) : ContDiff ℝ ω fun t => sg t p :=
  contDiff_analytic_of_re_im (by simp only [re_boxPoint]; exact contDiff_of_mem_W_pow (chain4 g).2 (pow_layerTwo_le_pow_layerFour (th_mem (.inl p))))
    (by simp only [im_boxPoint]; exact contDiff_of_mem_W_pow (chain4 g).2 (sub (List.subset_append_right _ (L3 g)) (yc_mem_W_pow_three p.1.1 p.1.2)))

theorem loc {ψ : SymmetricCoordinateSpace g → SymmetricCoordinateSpace g} {δ : UpperTriangleIndex g → SymmetricCoordinateSpace g → SymmetricCoordinateSpace g} (hs : ∀ p, Tm (fun _ => 1 / (nn g : ℝ) ^ 4) fun v => ψ v p)
    (hd : ∀ k, ∀ v ∈ SiegelReducedSet g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1) :
    ∃ T : (Cx g → ℝ) → SymmetricCoordinateSpace g, ContDiff ℝ ω T ∧ (∀ t, T t ∈ SiegelReducedSet g ∧ T t + ψ (T t) = sg t) ∧
      (∀ p, IsJacobiReduced p → ∃ t, sym (T t) = p) ∧
      (∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => sg t k) t ξ • δ k (T t)) ∧
      ∀ t ξ Λ, 0 ≤ Λ → (∀ p, |fderiv ℝ (xx p) t ξ| ≤ Λ) → (∀ i j, |fderiv ℝ (nu i j) t ξ| ≤ Λ) →
        (∀ k : Fin g, |fderiv ℝ (ee (k + 1)) t ξ| ≤ Λ) → nw (T t) (fderiv ℝ T t ξ) ≤ (nn g : ℝ) ^ 7 * Λ := by
  obtain ⟨-, n2, n3, n4⟩ := nn_big g
  have N0 : (0 : ℝ) < nn g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have g0 : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ nn g := by nlinarith
  have gN : 3 * (g : ℝ) + 1 ≤ nn g := by nlinarith
  have e0 : 0 < 1 / (nn g : ℝ) ^ 4 := by positivity
  have e1 : 1 / (nn g : ℝ) ^ 3 = nn g * (1 / (nn g : ℝ) ^ 4) := by field_simp
  have e2 : (nn g : ℝ) ^ 2 * ((nn g : ℝ) ^ 2 * (1 / (nn g : ℝ) ^ 4)) = 1 := by field_simp
  have an : ∀ v ∈ SiegelReducedSet g, AnalyticAt ℂ ψ v := fun v hv => AnalyticAt.pi fun p => (hs p v hv).1
  have dp : ∀ v ∈ SiegelReducedSet g, ∀ Δ p, ‖fderiv ℂ ψ v Δ p‖ ≤ 1 / (nn g : ℝ) ^ 4 * nw v Δ := fun v hv Δ p => by
    rw [show fderiv ℂ ψ v = _ from fderiv_pi fun p => (hs p v hv).1.differentiableAt]
    exact (hs p v hv).2.2 Δ
  have hf : ∀ v ∈ SiegelReducedSet g, ∀ Δ, ‖fderiv ℂ ψ v Δ‖ ≤ 1 / 2 * ‖Δ‖ := fun v hv Δ => (pi_norm_le_iff_of_nonneg (by positivity)).2
    fun p => (dp v hv Δ p).trans (nw_div_pow_four_le_half_of_norm_le hv (norm_nonneg _) (norm_le_pi_norm Δ))
  have sm : ∀ v ∈ SiegelReducedSet g, ‖ψ v‖ ≤ 1 / (nn g : ℝ) ^ 4 := fun v hv => (pi_norm_le_iff_of_nonneg e0.le).2 fun p => (hs p v hv).2.1
  obtain ⟨τ, hτ⟩ := inv (R := SiegelReducedSet g) (ψ := ψ) (ρ := 1 / (nn g : ℝ) ^ 3) (by positivity) fun v hv =>
    ⟨an v hv, (sm v hv).trans (by rw [e1]; nlinarith), hf v hv⟩
  replace hτ := fun t => hτ (sg t) fun v hv => (mem_Rd_of_mem_closedBall_sg hv).1
  have sa : ContDiff ℝ ω (sg (g := g)) := contDiff_pi.2 contDiff_analytic_sg
  have Ta := contDiff_comp_of_analyticAt (fun t => (hτ t).1) sa
  have TR := fun t => mem_Rd_of_mem_closedBall_sg (hτ t).2.1
  have key : ∀ t ξ, fderiv ℝ (fun t => τ (sg t)) t ξ + fderiv ℂ ψ (τ (sg t)) (fderiv ℝ (fun t => τ (sg t)) t ξ) =
      fun k => fderiv ℝ (fun t => sg t k) t ξ := fun t ξ => by
    have d := Ta.differentiable (by simp) t
    have c := fd_chain (T := fun t => τ (sg t)) (an _ (TR t).1).differentiableAt d ξ
    rw [← c.2, ← ContinuousLinearMap.add_apply, ← fderiv_fun_add d c.1, funext fun t => (hτ t).2.2.1,
      show fderiv ℝ (fun t => sg t) t = _ from fderiv_pi fun p => (contDiff_analytic_sg p).differentiable (by simp) t]
    rfl
  refine ⟨_, Ta, fun t => ⟨(TR t).1, (hτ t).2.2.1⟩, ?_, fun t ξ => inj_half (hf _ (TR t).1) ?_, fun t ξ Λ Λ0 h1 h2 h3 => ?_⟩
  · rintro p ⟨⟨s1, -⟩, s2, ν, d, a1, a2, a3, a4, a5, a6, a7⟩
    have sp : sym (upperTriangleCoords p) = p := Matrix.ext fun i j => (le_total i j).elim (fun h => sym_le _ h) fun h =>
      (sym_comm _ i j).trans ((sym_le _ h).trans (s1.apply i j))
    have u : Uni ν := ⟨a1, a2, fun i j => by
      rcases lt_trichotomy i j with h | rfl | h
      exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
    have y0 : ∀ i j, yy (upperTriangleCoords p) i j = jy ν d i j := fun i j => by
      rw [yy, sp, ← transpose_mul_diagonal_mul_eq_jy, ← a7]; rfl
    have l0 := ld_eq_of_eq_jacobiMatrix u a4 fun i j _ => y0 i j
    obtain ⟨t0, b1, b2, b3⟩ := chart_surj (Y := yy (upperTriangleCoords p)) (η := 0) (fun q => (upperTriangleCoords p q).re)
      (fun q => (s2 _ _).trans_lt (by norm_num)) a1 a3 a4 a5 a6 (fun i => by linarith [a4 i]) fun i j h => by simp [l0 i j h]
    have e := sg_eq_of_re_of_im b1 b3
    have vR : upperTriangleCoords p ∈ SiegelReducedSet g := (mem_Rd_of_mem_closedBall_sg (t := t0) (by rw [e]; exact mem_closedBall_self (by positivity))).1
    have nb : upperTriangleCoords p + ψ (upperTriangleCoords p) ∈ closedBall (sg t0) (1 / (nn g : ℝ) ^ 4) := by
      rw [e, mem_closedBall, dist_self_add_left]; exact sm _ vR
    have dl : ∀ i, 8 * (nn g * (1 / (nn g : ℝ) ^ 4)) ≤ d i := fun i => by
      have := (growth_bound t0).one i
      simp only [b2, l0 i i le_rfl, a1, mul_one] at this
      refine le_of_mul_le_mul_left ?_ N0
      have k : 0 < (nn g : ℝ) ^ 2 * (1 / (nn g : ℝ) ^ 4) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right cN (a4 i).le, mul_le_mul_of_nonneg_right (show 2 ≤ (nn g : ℝ) ^ 2 by nlinarith) k.le]
    have η := mul_le_mul_of_nonneg_right n2 e0.le
    obtain ⟨t, c1, -, c3⟩ := chart_surj (Y := yy (upperTriangleCoords p + ψ (upperTriangleCoords p))) (fun q => ((upperTriangleCoords p + ψ (upperTriangleCoords p)) q).re) (fun q => by
        have k1 := (abs_re_le_norm _).trans ((norm_le_pi_norm _ q).trans (sm _ vR))
        have k2 : 1 / (nn g : ℝ) ^ 4 < 1 / 2 := one_div_lt_one_div_of_lt two_pos
          (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
        rw [Pi.add_apply, add_re]
        exact (abs_add_le _ _).trans_lt (by linarith [show |(upperTriangleCoords p q).re| ≤ 1 / 2 from s2 _ _])) a1 a3 a4 a5 a6 dl
      fun i j h => (pert u dl (by positivity) e0.le (fun i j h => by rw [← y0, ← b3 i j h]; exact abs_yy_sub_yc_le nb i j)
        (η.trans (by linarith [mul_pos N0 e0])) i j h).trans η
    exact ⟨t, (congrArg sym ((hτ t).2.2.2 _ vR (sg_eq_of_re_of_im c1 c3).symm)).trans sp⟩
  · rw [key, map_sum, ← sum_add_distrib]
    simp only [map_smul, ← smul_add, hd _ _ (TR t).1]
    exact pi_eq_sum_univ' _
  · have k := key t ξ
    have w0 : ∀ Δ, 0 ≤ nw (τ (sg t)) Δ := fun Δ => sum_nonneg fun _ _ => by positivity
    generalize fderiv ℝ (fun t => τ (sg t)) t ξ = Δ at k ⊢
    have k1 := nw_div_pow_four_le_half_of_norm_le (TR t).1 (mul_nonneg e0.le (w0 Δ)) (dp _ (TR t).1 Δ)
    have k2 : nw (τ (sg t)) Δ ≤ nw (τ (sg t)) (Δ + fderiv ℂ ψ (τ (sg t)) Δ) + nw (τ (sg t)) (fderiv ℂ ψ (τ (sg t)) Δ) := by
      simp only [nw, ← sum_add_distrib, ← add_div]
      exact sum_le_sum fun p _ => div_le_div_of_nonneg_right (norm_le_add_norm_add _ _) (sq_nonneg _)
    have k3 := nw_le_of_norm_le (v := τ (sg t)) (Δ := fun k => fderiv ℝ (fun t => sg t k) t ξ) (a := (nn g : ℝ) ^ 5 * Λ)
      (by positivity) fun p => by
        have df : ∀ {f : KhovanskiiBound.Fn (Cx g)} {D}, f ∈ KhovanskiiBound.W (L4 g) ^ D → DifferentiableAt ℝ f t := fun h =>
          ((contDiff_of_mem_W_pow (chain4 g).2 h).differentiable (by simp)) t
        refine (norm_fderiv_add_mul_I_le (x := xx p) (df (pow_layerTwo_le_pow_layerFour (th_mem (.inl p)))) (df (sub (List.subset_append_right _ (L3 g))
          (yc_mem_W_pow_three p.1.1 p.1.2)))).trans ((add_le_add (h1 p) (abs_fderiv_imaginaryEntry_le h2 h3 _ _)).trans ?_)
        have g1 := (growth_bound t).one p.1.1
        have m : 4 ^ g * dd p.1.1 t ≤ (nn g : ℝ) ^ 2 * min (yy (τ (sg t)) p.1.1 p.1.1) (yy (τ (sg t)) p.1.2 p.1.2) := by
          have : ∀ j, p.1.1 ≤ j → 4 ^ g * dd p.1.1 t ≤ (nn g : ℝ) ^ 2 * yy (τ (sg t)) j j := fun j hj => by
            have q1 := mul_le_mul_of_nonneg_left ((growth_bound t).le _ j hj) (zero_le_one.trans c1)
            have q2 := mul_le_mul_of_nonneg_left ((TR t).2 j) (sq_nonneg (nn g : ℝ))
            have q3 := mul_le_mul_of_nonneg_right (show 2 * ((4 : ℝ) ^ g * 4 ^ g) ≤ (nn g : ℝ) ^ 2 by nlinarith) ((growth_bound t).pos j).le
            linarith
          rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
          exact le_min (this _ le_rfl) (this _ p.2)
        generalize 4 ^ g * dd p.1.1 t = A at g1 m ⊢
        generalize min (yy (τ (sg t)) p.1.1 p.1.1) (yy (τ (sg t)) p.1.2 p.1.2) = y at m ⊢
        have q1 := mul_le_mul_of_nonneg_right (one_le_pow₀ g1 (n := 2)) Λ0
        have q2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans g1) m 2) Λ0
        have q3 := mul_le_mul gN q2 (by positivity) N0.le
        linarith
    rw [k] at k2
    rw [mul_left_comm] at k1
    linarith [le_of_mul_le_mul_left k1 e0]

end SiegelEffective.PfaffianBoxChart
