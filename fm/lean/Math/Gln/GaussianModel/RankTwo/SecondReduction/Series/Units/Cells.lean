import Gln.GaussianModel.RankTwo.Square.Crossings.Main
import Gln.GaussianModel.RankTwo.Square.Kernels.Factor

noncomputable section
namespace RankTwoForms.Integers.Cells
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Places GaussianFoundations.Graphs Filter Topology MeasureTheory Set Square
open Real (exp log)

def cell (u : Posn) (ℓ a : ℝ) : Posn → ℝ := fun σ => exp (-σ.1) * strip u ℓ a σ

variable {u : Posn} {ℓ a b θ : ℝ} {σ : Posn}

theorem profile_cell (n : 0 ≤ a) : Profile (cell u ℓ a) := (profile_strip n).mul (by fun_prop) fun _ => Real.exp_nonneg _

theorem cell_eq_smul : cell u ℓ a = a • cell u ℓ 1 := by ext; simp [cell, strip_apply, mul_comm]

theorem mass_cell (a) : mass (cell u ℓ a) = a * mass (cell u ℓ 1) := by rw [cell_eq_smul, mass_smul]

@[simp] theorem cell_zero : cell u ℓ 0 = 0 := by rw [cell_eq_smul, zero_smul]

@[gcongr] theorem cell_mono (l : a ≤ b) : cell u ℓ a ≤ cell u ℓ b := fun σ => mul_le_mul_of_nonneg_left (strip_mono l σ) (Real.exp_nonneg _)

theorem mem_of_cell (h : cell u ℓ a σ ≠ 0) : σ ∈ boxAt u ℓ := mem_boxAt_of_strip (right_ne_zero_of_mul h)

theorem cell_le_strip (n : 0 ≤ a) : cell u ℓ a ≤ strip u ℓ (exp (-u.1) * a) := fun σ => by
  simp only [cell, strip_apply]; split_ifs with h
  · gcongr; exact h.1.le
  · simp

theorem strip_le_cell (n : 0 ≤ a) : strip u ℓ (exp (-(u.1 + sideOf ℓ)) * a) ≤ cell u ℓ a := fun σ => by
  simp only [cell, strip_apply]; split_ifs with h
  · gcongr; exact h.2.1.le
  · simp

theorem mass_cell_pos (p : 0 < ℓ) : 0 < mass (cell u ℓ 1) :=
  lt_of_lt_of_le (by rw [mass_strip p.le]; positivity) (mass_mono (by profile) (profile_cell zero_le_one) (strip_le_cell zero_le_one))

theorem cell_inf_shift {t : Posn} (n : 0 ≤ a) (n' : 0 ≤ b) (l : sideOf ℓ ≤ t.1) : cell u ℓ a ⊓ shift t (cell u ℓ b) = 0 := by
  ext σ
  by_cases h : cell u ℓ a σ = 0
  · simpa [h] using! (profile_cell n').1 _
  have : cell u ℓ b (σ - t) = 0 := by_contra fun k => by linarith [(mem_of_cell h).1.2, (mem_of_cell k).1.1, Prod.fst_sub σ t]
  simpa [shift_apply, this] using (profile_cell n).1 _

theorem exp_mul_cell_mul : exp σ.1 * cell u ℓ a σ * cell u ℓ b σ = a * cell u ℓ b σ := by
  simp only [cell, strip_apply, Real.exp_neg]; split_ifs <;> field_simp; ring

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {p : RayPrime} {v : L.Place} {ψ φ : Posn → ℝ}

theorem half_lt_log (p : RayPrime) : 1 / 2 < log p := by linarith [Real.log_two_gt_d9, Real.log_le_log two_pos (show (2 : ℝ) ≤ p from mod_cast p.2.two_le)]

theorem mul_eq_zero_of_ne_one {n : ℤ} (l : sideOf ℓ ≤ 1 / 8) (s : ∀ σ, ψ σ ≠ 0 → σ ∈ boxAt u ℓ) (t : ∀ σ, φ σ ≠ 0 → σ ∈ boxAt u ℓ) (z : n ≠ 1) (σ) :
    ψ σ * shift p.frob φ (σ + n • p.frob) = 0 := by
  by_contra h
  have a := (s _ (left_ne_zero_of_mul h)).1; have b := (t _ (right_ne_zero_of_mul h)).1; have := half_lt_log p
  simp only [mem_Ioo, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, p.frob_fst] at a b; rw [zsmul_eq_mul] at b
  obtain k | k : (n : ℝ) ≤ 0 ∨ 2 ≤ (n : ℝ) := by norm_cast; omega
  all_goals nlinarith

variable {w : ℝ} (o : Q.OnOrbit p v w) (l : sideOf ℓ ≤ 1 / 8) (n : 0 ≤ a) (n' : 0 ≤ b) (big : 2 * (a + b) < θ)
include o l n n' big

theorem crossTail_cell : Q.curve.crossTail (cell u ℓ a ∘ posFlow.out) (shift p.frob (cell u ℓ b) ∘ posFlow.out) v (θ * w) = 0 := by
  have le {a} (n : 0 ≤ a) (t) : shift t (cell u ℓ a) ∘ posFlow.out ≤ disc posFlow (exp (-u.1) * a) (1 / 8) (u.1 + t.1) := fun z => (cell_le_strip n _).trans (by
    have : 0 ≤ exp (-u.1) * a := by positivity
    rw [strip_apply, disc, intervalSlab_apply, posFlow.pos_eq, Prod.fst_sub]; grind)
  have k := o.crossTail_disc (η := exp (-u.1) * a) (h := exp (-u.1) * b) (δ := 1 / 8) (x := exp (-u.1) * θ) (t := u.1) (by positivity) (by positivity) (by norm_num) (by
    have : exp (1 / 8) ≤ 2 := (Real.le_log_iff_exp_le two_pos).1 (by linarith [Real.log_two_gt_d9])
    grw [this, ← mul_add, mul_left_comm]; gcongr)
  rw [show w * (exp (-u.1) * θ * exp u.1) = θ * w by rw [Real.exp_neg]; field_simp] at k
  have x := (profile_cell (u := u) (ℓ := ℓ) n).raw; have y := ((profile_cell (u := u) (ℓ := ℓ) n').shift p.frob).raw
  exact ((crossTail_mono x y (isProfile_band (by positivity)) (isProfile_band (by positivity)) (by simpa using le n 0) (le n' _)).trans k.le).antisymm
    (crossTail_nonneg x y)

theorem le_crossTo (q : Profile ψ) (r : Profile φ) (c : Continuous ψ) (c' : Continuous φ) (s : ψ ≤ cell u ℓ a) (t : φ ≤ cell u ℓ b) :
    w * ∫ σ : Posn, exp σ.1 * ψ σ * φ σ ≤ crossTo Q.curve (shift p.frob (cell u ℓ b) ∘ posFlow.out) (cell u ℓ a ∘ posFlow.out) v (θ * w) := by
  have x := (profile_cell (u := u) (ℓ := ℓ) n).raw; have y := ((profile_cell (u := u) (ℓ := ℓ) n').shift p.frob).raw
  have r' := (r.shift p.frob).raw
  have mono {a} := crossTail_mono (c := Q.curve) (v := v) (a := a) q.raw r' x y (fun _ => s _) fun _ => t _
  have s' σ (h : ψ σ ≠ 0) := mem_of_cell (((q.1 σ).lt_of_ne' h).trans_le (s σ)).ne'
  have t' σ (h : φ σ ≠ 0) := mem_of_cell (((r.1 σ).lt_of_ne' h).trans_le (t σ)).ne'
  have d : tsupport (shift p.frob φ) ⊆ (tsupport ψ)ᶜ := fun σ h k => by
    have : u.1 + log p ≤ σ.1 := closure_minimal (t := Prod.fst ⁻¹' Ici _) (fun σ h => le_sub_iff_add_le.1 (t' _ h).1.1.le) (isClosed_Ici.preimage continuous_fst) h
    have : σ.1 ≤ u.1 + sideOf ℓ := closure_minimal (t := Prod.fst ⁻¹' Iic (u.1 + sideOf ℓ)) (fun σ h => (s' _ h).1.2.le) (isClosed_Iic.preimage continuous_fst) k
    linarith [half_lt_log p]
  have e := o.len (B := ψ ∘ posFlow.out) (C := shift p.frob φ ∘ posFlow.out) ⟨c, q.raw.3, q.raw.1, subset_univ _⟩ ⟨c'.comp (posFlow.continuous_out.sub continuous_const), r'.3, r'.1, d⟩
  rw [crossLen_eq q.raw r' ((mono.trans (crossTail_cell o l n n' big).le).antisymm (crossTail_nonneg q.raw r')),
    integral_congr_ae (g := (level posFlow (log p)).indicator fun _ => ∫ σ : Posn, exp σ.1 * ψ σ * φ σ), integral_indicator_const _ (measurableSet_level _), o.level_one] at e
  · rw [crossTo, crossTail_comm y x]
    exact e.ge.trans (integral_mono (antitone_crossTail q.raw r').intervalIntegrable.1 (antitone_crossTail x y).intervalIntegrable.1 fun _ => mono)
  filter_upwards [o.ae_zsmul] with z ⟨k, _, e⟩
  refine (posFlow.integral_out fun σ => exp σ.1 * ψ σ * shift p.frob φ (σ + posFlow.out z)).trans ?_
  obtain rfl | h := eq_or_ne k 1
  · simp [e, shift_apply]
  · simp [e, mul_assoc, mul_eq_zero_of_ne_one l s' t' h, indicator, (log_prime_pos p).ne', h, -Real.log_eq_zero]

theorem crossTo_cell : crossTo Q.curve (shift p.frob (cell u ℓ b) ∘ posFlow.out) (cell u ℓ a ∘ posFlow.out) v (θ * w) = w * (a * mass (cell u ℓ b)) := by
  have x := profile_cell (u := u) (ℓ := ℓ) n; have y := profile_cell (u := u) (ℓ := ℓ) n'
  refine le_antisymm ((o.crossTo_le x (y.shift _) ?_ (cell_inf_shift n n' (by linarith [half_lt_log p, p.frob_fst])) (mul_nonneg (by linarith) o.unit_pos.le)).trans_eq ?_) ?_
  · exact (openProfile_iff.1 (((openProfile_strip n').mul (by fun_prop) fun σ => Real.exp_pos (-σ.1)).shift _)).2.2.1
  · rw [tsum_eq_single 1 fun k h => by
      simp [cross, mul_assoc, mul_eq_zero_of_ne_one (ψ := cell u ℓ a) (φ := cell u ℓ b) l (fun _ => mem_of_cell) (fun _ => mem_of_cell) h]]
    simp [cross, shift_apply, (log_prime_pos p).le, exp_mul_cell_mul, integral_const_mul, mass]
  have cube := boxAt_eq_ball (ξ := u) (ℓ := ℓ) (.inl (by linarith))
  let χ (k : ℕ) (σ : Posn) := max 0 (min 1 (k * (sideOf ℓ / 2 - dist σ (u + (sideOf ℓ / 2, 0)))))
  have out k σ (h : σ ∉ boxAt u ℓ) : χ k σ = 0 := max_eq_left (min_le_of_right_le (mul_nonpos_of_nonneg_of_nonpos k.cast_nonneg (by simpa [cube] using h)))
  let f (a k) (σ : Posn) := exp (-σ.1) * (χ k σ * a)
  have le {a} (n : 0 ≤ a) k : f a k ≤ cell u ℓ a := fun σ => mul_le_mul_of_nonneg_left (by
    classical rw [strip, indicator_apply]; split_ifs with h; exacts [mul_le_of_le_one_left n (by simp [χ]), by simp [out k σ h]]) (Real.exp_nonneg _)
  have co a k : Continuous (f a k) := by fun_prop
  have pr {a} (n : 0 ≤ a) k : Profile (f a k) := (profile_cell n).of_le (co a k).aestronglyMeasurable (fun _ => by simp only [f, χ, Pi.zero_apply]; positivity) (le n k)
  refine le_of_tendsto' (x := atTop) (.const_mul w ?_) fun k => le_crossTo o l n n' big (pr n k) (pr n' k) (co ..) (co ..) (le n k) (le n' k)
  rw [mass, ← integral_const_mul]
  refine tendsto_integral_of_dominated_convergence _ (fun k => by fun_prop) (y.2.const_mul a) (fun k => .of_forall fun σ => ?_) (.of_forall fun σ => ?_)
  · have := (pr n k).1 σ; have := (pr n' k).1 σ; have := x.1 σ
    rw [Real.norm_of_nonneg (by positivity), ← exp_mul_cell_mul]; gcongr _ * ?_ * ?_; exacts [le n k σ, le n' k σ]
  by_cases h : σ ∈ boxAt u ℓ
  · refine tendsto_const_nhds.congr' (((tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 (Metric.mem_ball.1 (cube ▸ h)))).eventually_ge_atTop 1).mono fun k e => ?_)
    rw [← exp_mul_cell_mul]; simp [f, χ, e, cell, strip, h]
  · simp [f, out _ σ h, cell, strip, h]

theorem excTo_cell (F : Q.Factor) (m : (a + b) * mass (cell u ℓ 1) ≤ F.width) :
    F.width * excessUpToDepth (F.K (cell u ℓ a)) (F.K (shift p.frob (cell u ℓ b))) v (θ * w) = w * (θ - a) * b * mass (cell u ℓ 1) := by
  have := F.excTo_K_T .zero (profile_cell (u := u) (ℓ := ℓ) n) ((profile_cell (u := u) (ℓ := ℓ) n').shift p.frob)
    (by rw [mass_shift, mass_cell a, mass_cell b, mass_zero]; linarith) le_rfl (a := θ * w) (mul_nonneg (by linarith) o.unit_pos.le) v
  simp only [zero_add, F.T_width, inf_top_eq, crossTo_cell o l n n' big, mass_shift, mass_cell b] at this
  linarith

end RankTwoForms.Integers.Cells
