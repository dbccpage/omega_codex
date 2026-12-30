import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Reduction
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.CommutationWithReduction
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Fibre

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {M N : K.Mod ι} {θ θ' t : ℝ}

@[simp] theorem rkMod_inf_ball (θ : ℝ) (M : K.Mod ι) : rkMod θ (M ⊓ ball 0) = rkMod θ M := by simp [rkMod]
@[simp] theorem rkMod_move (θ g) (M : K.Mod ι) : rkMod θ (move g M) = rkMod θ M := by rw [rkMod, rkMod, ← len_move g (M ⊓ _)]; simp [-len_move]
theorem rkMod_nonneg (M : K.Mod ι) (h : 0 ≤ θ := by positivity) : 0 ≤ rkMod θ M := div_nonneg (len_nonneg ..) h
theorem rkMod_sub (X : K.Sub ι) (h : 0 < θ := by positivity) : rkMod θ (sub X) = rk X := by rw [← rk_fibMod _]; simp
theorem rkMod_lat (X : K.Sub ι) (h : 0 < θ := by positivity) : rkMod θ (lat X) = rk X := by rw [← rk_fibMod _]; simp

theorem rkMod_mono (l : θ ≤ θ') (m : M ≤ N) (h : 0 < θ := by positivity) : rkMod θ M ≤ rkMod θ' N :=
  le_trans (by unfold rkMod; gcongr <;> within) (len_div_mono (Y := N ⊓ ball 0) inf_le_right h l)

@[gcongr] theorem rkMod_le_rkMod (h : 0 < θ) (l : θ ≤ θ') (m : M ≤ N) : rkMod θ M ≤ rkMod θ' N := rkMod_mono l m

theorem mul_rkMod (M : K.Mod ι) (h : 0 < θ := by positivity) : θ * rkMod θ M = ∫ t in 0..θ, rk (lead t M) := by
  rw [rkMod, mul_div_cancel₀ _ h.ne', len_inf_ball_eq_integral M h.le]

theorem rkMod_eq_integral (M : K.Mod ι) (h : 0 < θ := by positivity) : rkMod θ M = ∫ t in 0..1, rk (lead (t * θ) M) := by
  rw [intervalIntegral.integral_comp_mul_right (fun t => rk (lead t M)) h.ne']; simp [← mul_rkMod M h, h.ne']

theorem rk_fib_le_rkMod (M : K.Mod ι) (h : 0 < θ := by positivity) : rk (fib M) ≤ rkMod θ M :=
  (le_div_iff₀' h).2 (by simpa using mul_rk_lead_le M h.le)

theorem rkMod_le_rk_lead (M : K.Mod ι) (h : 0 < θ := by positivity) : rkMod θ M ≤ rk (lead θ M) :=
  (div_le_iff₀' h).2 (by simpa using le_mul_rk_lead M h.le)

theorem rkMod_le_rk_span (M : K.Mod ι) (h : 0 < θ := by positivity) : rkMod θ M ≤ rk (span M) := (rkMod_le_rk_lead M).trans (rk_lead_le ..)

theorem mul_rkMod_sub (M : K.Mod ι) (l : θ ≤ θ') (h : 0 < θ := by positivity) : θ' * rkMod θ' M - θ * rkMod θ M = len (M ⊓ ball θ) (ball θ') := by
  rw [mul_rkMod M h, mul_rkMod M (h.trans_le l), len_inf_ball_eq_integral M l,
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_rk_lead ..) (intervalIntegrable_rk_lead ..)]

theorem mul_rk_lead_le_rkMod (M : K.Mod ι) (l : t ≤ θ) (h : 0 < t := by positivity) : (θ - t) * rk (lead t M) ≤ θ * rkMod θ M := by
  linarith [mul_rkMod_sub M l, mul_rk_lead_le M l, mul_nonneg h.le (rkMod_nonneg M h.le)]

theorem mul_sub_rkMod_le (M : K.Mod ι) (l : θ ≤ θ') (h : 0 < θ := by positivity) : θ * (rk (span M) - rkMod θ M) ≤ θ' * (rk (span M) - rkMod θ' M) := by
  nlinarith [mul_rkMod_sub M l, le_mul_rk_lead M l, rk_lead_le θ' M]

theorem tendsto_rkMod_zero (M : K.Mod ι) : Tendsto (rkMod · M) (𝓝[>] 0) (𝓝 (rk (fib M))) := fib_inf_ball M ▸ tendsto_len_div inf_le_right

theorem tendsto_rkMod_atTop (M : K.Mod ι) : Tendsto (rkMod · M) atTop (𝓝 (rk (span M))) := by
  simpa [rkMod] using tendsto_len_div_atTop (M ⊓ ball 0)

theorem continuousAt_rkMod (M : K.Mod ι) (h : 0 < θ := by positivity) : ContinuousAt (rkMod · M) θ :=
  (continuousOn_univ.1 ((convexOn_len_ball (M ⊓ ball 0)).continuousOn isOpen_univ)).continuousAt.div continuousAt_id h.ne'

theorem fib_eq_of_rkMod (l : rk (span M) ≤ rkMod θ M) (h : 0 < θ := by positivity) : fib M = red (span M) := by
  refine eq_of_le_of_rk_le (fib_le_red_span M) (ge_of_tendsto (tendsto_rkMod_zero M) ?_)
  filter_upwards [Ioo_mem_nhdsGT h] with s m
  rw [red.rk_eq]; nlinarith [mul_sub_rkMod_le M m.2.le m.1, m.1]

variable (f : Mat ι κ) (W X Y Z : K.Sub ι)

@[simp] theorem fib_lat_map : fib ((lat X).map f) = (red X).map f := by rw [fib_map f (by simp), fib_lat]

theorem mul_test (h : 0 < θ := by positivity) : θ * test θ f X = len ((lat X).map f) (ball θ) := mul_div_cancel₀ _ h.ne'
theorem test_nonneg (h : 0 ≤ θ := by positivity) : 0 ≤ test θ f X := div_nonneg (len_nonneg ..) h
theorem test_le_rk_map (h : 0 < θ := by positivity) : test θ f X ≤ rk (X.map f) := by simpa [test_eq_rkMod] using rkMod_le_rk_span ((lat X).map f) h
theorem test_le_rk (h : 0 < θ := by positivity) : test θ f X ≤ rk X := (test_le_rk_map f X).trans (rk_map_le ..)
theorem rk_map_red_le_test (h : 0 < θ := by positivity) : rk ((red X).map f) ≤ test θ f X := by simpa [test_eq_rkMod] using rk_fib_le_rkMod ((lat X).map f) h
@[simp] theorem test_perm (θ g) : test θ f (perm g X) = test θ f X := by simpa [test_eq_rkMod, -rkMod_move] using rkMod_move θ g ((lat X).map f)

theorem test_eq_integral (h : 0 < θ := by positivity) : test θ f X = ∫ t in 0..1, rk (lead (t * θ) ((lat X).map f)) := by
  rw [test_eq_rkMod, rkMod_eq_integral _]

@[gcongr] theorem test_le_test {X Y : K.Sub ι} (h : 0 < θ) (l : θ ≤ θ') (m : X ≤ Y) : test θ f X ≤ test θ' f Y := by simp only [test_eq_rkMod]; gcongr
theorem test_mono (l : θ ≤ θ') (h : 0 < θ := by positivity) : test θ f X ≤ test θ' f X := by gcongr

theorem mul_sub_test_le (l : θ ≤ θ') (h : 0 < θ := by positivity) : θ * (rk (X.map f) - test θ f X) ≤ θ' * (rk (X.map f) - test θ' f X) := by
  simpa [test_eq_rkMod] using mul_sub_rkMod_le ((lat X).map f) l

theorem tendsto_test_zero : Tendsto (test · f X) (𝓝[>] 0) (𝓝 (rk ((red X).map f))) := by simpa [test_eq_rkMod] using tendsto_rkMod_zero ((lat X).map f)
theorem tendsto_test_atTop : Tendsto (test · f X) atTop (𝓝 (rk (X.map f))) := by simpa [test_eq_rkMod] using tendsto_rkMod_atTop ((lat X).map f)
theorem continuousAt_test (h : 0 < θ := by positivity) : ContinuousAt (test · f X) θ := by simpa only [test_eq_rkMod] using continuousAt_rkMod _ h

variable {f X} in
theorem red_map_of_test (l : rk (X.map f) ≤ test θ f X) (h : 0 < θ := by positivity) : red (X.map f) = (red X).map f := by
  simpa using (fib_eq_of_rkMod (M := (lat X).map f) (by simpa [test_eq_rkMod] using l) h).symm

theorem testLoss_redMod (h : 0 < θ := by positivity) : (redMod θ).testLoss f X = rk (X.map f) - test θ f X := by rw [test_eq_rk .., Spec.testLoss]

theorem mul_excMod (h : 0 < θ := by positivity) : θ * excMod θ X Y = len (lat X) (sub Y ⊔ ball θ) := mul_div_cancel₀ _ h.ne'

theorem excMod_eq_test (h : 0 < θ := by positivity) : excMod θ X Y = test θ (.fst + .snd) (X.prod Y) - rk Y := by
  rw [test_eq_rk .., excMod_eq_excess .., Lax.map_prod, ← Lin.Sub.sup_eq_map, exc, Spec.rk_eq]

theorem excMod_nonneg (h : 0 ≤ θ := by positivity) : 0 ≤ excMod θ X Y := div_nonneg (len_nonneg ..) h
theorem excMod_of_le {X Y : K.Sub ι} (l : X ≤ Y) : excMod θ X Y = 0 := by rw [excMod, len_of_le (le_sup_of_le_left (by simpa)), zero_div]
@[simp] theorem excMod_self : excMod θ X X = 0 := excMod_of_le le_rfl
@[simp] theorem excMod_perm (θ g) : excMod θ (perm g X) (perm g Y) = excMod θ X Y := by rw [excMod, excMod, ← len_move g (lat X)]; simp [-len_move]
theorem reducedExcess_le_excess (h : 0 < θ := by positivity) : excMod θ X Y ≤ exc X Y := (excMod_eq_excess X Y).trans_le ((redMod θ).toSpec.excess_spec_le X Y)
theorem excMod_le_rk (h : 0 < θ := by positivity) : excMod θ X Y ≤ rk X := (reducedExcess_le_excess X Y).trans (excess_le_rk₂ ..)
theorem excMod_bot (h : 0 < θ := by positivity) : excMod θ X ⊥ = rk X := by simp [excMod_eq_excess _ _ h]

theorem red_le_excMod (h : 0 < θ := by positivity) : exc (red X) (red Y) ≤ excMod θ X Y := by
  simpa [excMod_eq_test _ _ h, exc, ← Lin.Sub.sup_eq_map] using rk_map_red_le_test (.fst + .snd) (X.prod Y) h

theorem excMod_swap (h : 0 < θ := by positivity) : excMod θ Y X = excMod θ X Y + rk Y - rk X := by
  simpa [excMod_eq_excess _ _ h] using excess_swap₂ (redMod θ X) (redMod θ Y)

theorem excMod_triangle (h : 0 < θ := by positivity) : excMod θ X Z ≤ excMod θ X Y + excMod θ Y Z := by
  simp only [excMod_eq_excess _ _ h]; exact excess_triangle₄ ..

theorem excMod_eq_zero {X Y : K.Sub ι} (h : 0 < θ := by positivity) : excMod θ X Y = 0 ↔ lat X ≤ sub Y ⊔ ball θ := by
  rw [excMod_eq_excess .., excess_eq_zero₂, redMod_le_redMod_iff]

theorem excMod_mono (l : θ ≤ θ') (h : 0 < θ := by positivity) : excMod θ X Y ≤ excMod θ' X Y := by
  rw [excMod_eq_test X Y h, excMod_eq_test X Y (h.trans_le l)]; gcongr

@[gcongr] theorem excMod_le_excMod {W X Y Z : K.Sub ι} (h : 0 < θ) (l : θ ≤ θ') (a : W ≤ Y) (b : Z ≤ X) : excMod θ W X ≤ excMod θ' Y Z :=
  le_trans (by unfold excMod; gcongr <;> within) (excMod_mono Y Z l)

theorem mul_sub_excMod_le (l : θ ≤ θ') (h : 0 < θ := by positivity) : θ * (exc X Y - excMod θ X Y) ≤ θ' * (exc X Y - excMod θ' X Y) := by
  simpa [excMod_eq_test X Y h, excMod_eq_test X Y (h.trans_le l), exc, ← Lin.Sub.sup_eq_map] using mul_sub_test_le (.fst + .snd) (X.prod Y) l

theorem tendsto_excMod_zero : Tendsto (excMod · X Y) (𝓝[>] 0) (𝓝 (exc (red X) (red Y))) :=
  .congr' (eventually_nhdsWithin_of_forall fun _ h => (excMod_eq_test X Y h).symm)
    (by simpa [exc, ← Lin.Sub.sup_eq_map] using (tendsto_test_zero (.fst + .snd) (X.prod Y)).sub_const (rk Y))

theorem tendsto_excMod_atTop : Tendsto (excMod · X Y) atTop (𝓝 (exc X Y)) :=
  .congr' ((eventually_gt_atTop 0).mono fun _ h => (excMod_eq_test X Y h).symm)
    (by simpa [exc, ← Lin.Sub.sup_eq_map] using (tendsto_test_atTop (.fst + .snd) (X.prod Y)).sub_const (rk Y))

theorem excMod_map_le (h : 0 < θ := by positivity) : excMod θ (X.map f) (Y.map f) ≤ excMod θ X Y + (rk (X.map f) - test θ f X) := by
  rw [← testLoss_redMod f X, ← Spec.dist_map_eq_testLoss, excMod_eq_excess .., excMod_eq_excess .., add_comm]
  exact (excess_triangle₄ _ ((redMod θ X).map f) _).trans (add_le_add (excess_le_dist₂ ..) ((excess_mono₃ le_rfl (Lax.map_le ..)).trans (excess_map_le₃ ..)))

theorem excMod_sup_le (h : 0 < θ := by positivity) : excMod θ (X ⊔ Y) Z ≤ excMod θ X Z + excMod θ Y Z + (exc X Y - excMod θ X Y) := by
  simp only [excMod_eq_excess _ _ h]; rw [← (redMod θ).toSpec.dist_sup, add_comm]
  exact (excess_triangle₄ ..).trans (add_le_add (excess_le_dist₂ ..) (excess_sup_le₂ ..))

theorem excMod_inf_le (h : 0 < θ := by positivity) : excMod θ X (Y ⊓ Z) ≤ excMod θ X Y + excMod θ X Z + (exc Y Z - excMod θ Y Z) := by
  simp only [excMod_eq_excess _ _ h]; rw [← (redMod θ).toSpec.dist_inf, dist_comm]
  exact (excess_triangle₄ ..).trans (add_le_add (excess_inf_le₂ ..) (excess_le_dist₂ ..))

theorem distMod_comm : distMod θ X Y = distMod θ Y X := add_comm ..
@[simp] theorem distMod_self : distMod θ X X = 0 := by simp [distMod]
@[simp] theorem distMod_perm (θ g) : distMod θ (perm g X) (perm g Y) = distMod θ X Y := by simp [distMod]
theorem distMod_nonneg (h : 0 ≤ θ := by positivity) : 0 ≤ distMod θ X Y := add_nonneg (excMod_nonneg X Y) (excMod_nonneg Y X)
theorem excMod_le_distMod (h : 0 ≤ θ := by positivity) : excMod θ X Y ≤ distMod θ X Y := le_add_of_nonneg_right (excMod_nonneg Y X)
theorem distMod_le_dist (h : 0 < θ := by positivity) : distMod θ X Y ≤ dist X Y := add_le_add (reducedExcess_le_excess X Y) (reducedExcess_le_excess Y X)

theorem dist_red_le_distMod (h : 0 < θ := by positivity) : dist (red X) (red Y) ≤ distMod θ X Y :=
  add_le_add (red_le_excMod X Y) (red_le_excMod Y X)

theorem distMod_eq_two_excMod (h : 0 < θ := by positivity) : distMod θ X Y = 2 * excMod θ X Y + rk Y - rk X := by rw [distMod, excMod_swap X Y]; ring

theorem distMod_triangle (h : 0 < θ := by positivity) : distMod θ X Z ≤ distMod θ X Y + distMod θ Y Z := by
  simp only [distMod_eq_dist _ _ h]; exact dist_triangle ..

theorem distMod_mono (l : θ ≤ θ') (h : 0 < θ := by positivity) : distMod θ X Y ≤ distMod θ' X Y := by unfold distMod; gcongr
@[gcongr] theorem distMod_le_distMod (h : 0 < θ) (l : θ ≤ θ') : distMod θ X Y ≤ distMod θ' X Y := distMod_mono X Y l

theorem tendsto_distMod_zero : Tendsto (distMod · X Y) (𝓝[>] 0) (𝓝 (dist (red X) (red Y))) := (tendsto_excMod_zero X Y).add (tendsto_excMod_zero Y X)
theorem tendsto_distMod_atTop : Tendsto (distMod · X Y) atTop (𝓝 (dist X Y)) := (tendsto_excMod_atTop X Y).add (tendsto_excMod_atTop Y X)

theorem abs_rk_sub_le_distMod (h : 0 < θ := by positivity) : |rk X - rk Y| ≤ distMod θ X Y := by
  simpa [distMod_eq_dist _ _ h] using abs_rk_sub_le (redMod θ X) (redMod θ Y)

theorem test_le_add_excMod (h : 0 < θ := by positivity) : test θ f X ≤ test θ f Y + excMod θ X Y := by
  rw [test_eq_rk .., test_eq_rk .., excMod_eq_excess ..]; grw [← excess_map_le₃ f]; exact rk_le_rk_add_excess ..

theorem test_le_add_excess (h : 0 < θ := by positivity) : test θ f X ≤ test θ f Y + exc X Y := by grw [test_le_add_excMod f X Y, reducedExcess_le_excess X Y]

theorem abs_test_sub_le (h : 0 < θ := by positivity) : |test θ f X - test θ f Y| ≤ distMod θ X Y := by
  rw [test_eq_rk .., test_eq_rk .., distMod_eq_dist ..]; exact (abs_rk_sub_le ..).trans (dist_map_le ..)

theorem lipschitz_test (h : 0 < θ := by positivity) : LipschitzWith 1 (test (K := K) θ f) :=
  .mk_one fun X Y => (abs_test_sub_le f X Y).trans (distMod_le_dist X Y)

theorem excMod_le_add (h : 0 < θ := by positivity) : excMod θ W X ≤ excMod θ Y Z + (exc W Y + exc Z X) := by
  linarith [excMod_triangle W Y X h, excMod_triangle Y Z X h, reducedExcess_le_excess W Y h, reducedExcess_le_excess Z X h]

variable {T : Type*} [TopologicalSpace T] {X Y : T → K.Sub ι}

@[fun_prop] theorem continuous_test (h : 0 < θ) (x : Continuous X) : Continuous fun t => test θ f (X t) := (lipschitz_test f h).continuous.comp x

@[fun_prop] theorem continuous_excMod (h : 0 < θ) (x : Continuous X) (y : Continuous Y) : Continuous fun t => excMod θ (X t) (Y t) := by
  simp only [excMod_eq_excess _ _ h]; exact continuous_excess₃ ((redMod θ).toSpec.continuous.comp x) ((redMod θ).toSpec.continuous.comp y)

@[fun_prop] theorem continuous_distMod (h : 0 < θ) (x : Continuous X) (y : Continuous Y) : Continuous fun t => distMod θ (X t) (Y t) :=
  (continuous_excMod h x y).add (continuous_excMod h y x)

end RankTwoForms.ValuedField
