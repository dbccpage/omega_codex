import Gln.GaussianModel.SteinbergForms.Descent.Angles.PencilInterlacing

noncomputable section

namespace SteinbergForms.Descent.Angle
open SteinbergRankThree.Picard.Slices Angles Filter Topology Real Finset Form

namespace Stretch

theorem tendsto_angle (θ : ℝ) : Tendsto (fun t : ℝ => angle (t * Complex.I) θ) (𝓝[>] 0) (𝓝 (if cos θ = 0 then θ else π * round (θ / π))) := by
  split <;> rename_i z
  · refine tendsto_nhdsWithin_congr (fun t (p : 0 < t) => left_eq_add.2 (Complex.arg_eq_zero_iff.2 ?_)) tendsto_const_nhds
    simp [ratio, z, Complex.exp_re, Complex.exp_im, -Complex.ofReal_sin, mul_assoc, p, mul_self_nonneg]
  have l := abs_sub_round (θ / π)
  generalize round (θ / π) = n at *
  obtain ⟨ψ, rfl⟩ : ∃ ψ, θ = ψ + n * π := ⟨_, (sub_add_cancel ..).symm⟩
  rw [show (ψ + n * π) / π - n = ψ / π by field, abs_div, abs_of_pos pi_pos, div_le_iff₀ pi_pos, abs_le] at l
  obtain ⟨_, _⟩ := l
  have := pi_pos
  have c : 0 < cos ψ := (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩).lt_of_ne' fun e => z (by simp [cos_add_int_mul_pi, e])
  have e : (ratio ((0 : ℝ) * Complex.I) ψ).arg = -ψ := by
    rw [← Complex.arg_mul_cos_add_sin_mul_I c (θ := -ψ) ⟨by linarith, by linarith⟩, Complex.cos_add_sin_I]; simp [ratio]
  have := ((Complex.continuousAt_arg (.inl (by simp [ratio, Complex.exp_re, -Complex.ofReal_cos, c]))).comp' (f := fun t : ℝ => ratio (t * Complex.I) ψ) (x := 0)
    (by unfold ratio; fun_prop)).tendsto.const_add (ψ + n * π)
  simp only [angle, (periodic _).int_mul n ψ]
  rw [e] at this
  convert this.mono_left nhdsWithin_le_nhds using 2; ring

end Stretch

universe u
variable {I : Type} [DecidableEq I] {C : Type u} [Triangles C] {U V : Form I} {t z : ℝ}

theorem stretch_quarter (U : Form I) (p : 0 < t) : (U + const (π / 2 * Complex.I)).stretch ((t⁻¹ : ℝ) * Complex.I) =
    U.stretch (t * Complex.I) + const (Real.log t⁻¹ + π / 2 * Complex.I) := by
  have e (θ) : Stretch.ratio ((t⁻¹ : ℝ) * Complex.I) (θ + π / 2) = (t⁻¹ : ℝ) * Stretch.ratio (t * Complex.I) θ := by
    have := Complex.ofReal_ne_zero.2 p.ne'
    rw [Stretch.ratio, Stretch.ratio, cos_add_pi_div_two, sin_add_pi_div_two]
    push_cast [neg_mul, add_mul _ _ Complex.I, Complex.exp_neg, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    field_simp; linear_combination -t * Complex.sin θ * Complex.I_sq
  refine Form.ext rfl (funext fun S => ?_)
  show _ + _ + (Stretch.ratio _ (U.log S + π / 2 * Complex.I).im).log = _ + (Stretch.ratio _ _).log + (_ + _)
  rw [show (U.log S + π / 2 * Complex.I).im = (U.log S).im + π / 2 by simp, e, Complex.log_ofReal_mul (by positivity) (Stretch.ratio_ne _ (by simpa)), const_log]
  ring

variable [Fintype I] (K : Conditions I C)

theorem tendsto_real {u v : Weight I} (s : u.IsStable) (s' : v.IsStable) (J E) :
    Tendsto (fun t : ℝ => (K.σ ((u.stretch (t * Complex.I)).mul v J)).mass E) (𝓝[>] 0) (𝓝 ((K.σ (u.real.mul v J)).mass E)) := by
  let w : Weight I := fun S => ((u S).1 * |cos (u S).2|, if cos (u S).2 = 0 then (u S).2 else π * round ((u S).2 / π))
  have st : ∀ᶠ t : ℝ in 𝓝[>] 0, ((u.stretch (t * Complex.I)).mul v J).IsStable := eventually_nhdsWithin_of_forall fun t p => (s.stretch (by simpa using p)).mul J s'
  have T : Tendsto (fun t : ℝ => (u.stretch (t * Complex.I)).mul v J) (𝓝[>] 0) (𝓝 (w.mul v J)) := tendsto_pi_nhds.2 fun S =>
    .prodMk_nhds (.mul_const _ (.const_mul _ ((Continuous.tendsto' (by fun_prop) _ _ (by simp [Complex.norm_exp, -Complex.ofReal_cos])).mono_left
      nhdsWithin_le_nhds))) ((Stretch.tendsto_angle _).add_const _)
  rw [← Same.σ_eq K (fun S => by simp +contextual [w, Weight.mul, Weight.real]) (stable_limit st T)]
  exact tendsto_mass K st T E

theorem Form.IsBlockProduct.cuts (H : V.IsBlockProduct) (S) : (K.at V S).HasCuts := (H.good K S).cuts

theorem Form.IsBlockProduct.mass_le (H : V.IsBlockProduct) : ∃ M > 0, ∀ (C : Type u) [Triangles C] (K : Conditions I C) (U : Form I) (ν : ℂ), U.IsBlockProduct → 0 < ν.im →
    Disjoint U.coins V.coins → ∀ S E, (K.at (U.stretch ν) S).mass E ≤ M * (K.at (U.stretch ν + V) S).mass E :=
  H.mass_le_of_good.imp fun _ ⟨p, l⟩ => ⟨p, fun _ _ K _ _ h q => l ((h.good K).stretch q)⟩

theorem Form.IsBlockProduct.conservative (H : V.IsBlockProduct) : ∃ M > 0, ∀ (C : Type u) [Triangles C] (K : Conditions I C) (S E),
    (K.σ (.single S)).mass E ≤ M * (K.at V S).mass E :=
  H.mass_le_of_good.imp fun _ ⟨p, l⟩ => ⟨p, fun _ _ K => by simpa [Conditions.at] using l (good_zero K)⟩

theorem Form.IsBlockProduct.total_le (H : V.IsBlockProduct) : ∃ M > 0, ∀ (C : Type u) [Triangles C] (K : Conditions I C) (S E),
    total K (V.on S) E ≤ M * (K.at V S).mass E := by
  obtain ⟨M, _, l⟩ := H.conservative.{u}
  refine ⟨(∑ T, exp (V.log T).re) * M, by positivity, fun C _ K S E => ?_⟩
  have := (K.at V S).mass_nonneg E
  rw [mul_assoc, sum_mul]
  refine sum_le_sum fun T _ => ?_
  dsimp only [on]; split
  · grw [l, at_congr K (Angle.sdiff_eq_iff.1 ‹_›)]
  · rw [zero_mul]; positivity

theorem pencil_stretch (H : U.IsBlockProduct) (h : V.IsBlockProduct) (d : Disjoint U.coins V.coins) (S) : ∃ a b, Pencil (fun ν => K.at (U.stretch ν + V) S) a b := by
  refine exists_pencil (fun _ p => ((H.good K).stretch p).add h d) (fun _ => rfl)
    (fun T ν p => (continuousAt_const.add (.clog (f := (Stretch.ratio · _)) (by unfold Stretch.ratio; fun_prop) (Stretch.slit _ p))).add continuousAt_const) (fun T => ?_) S
  let c := (U.log T).exp * (V.log T).exp * Complex.exp (-(U.log T).im * Complex.I)
  refine ⟨c * cos (U.log T).im, c * sin (U.log T).im, fun ν p => ?_⟩
  rw [add_log, stretch_log, ← Stretch.ratio, Complex.exp_add, Complex.exp_add, Complex.exp_log (Stretch.ratio_ne _ p), Stretch.ratio]; ring

variable {S : Finset I} {E : C}

theorem at_stretch (d : Disjoint U.coins V.coins) (e : Disjoint S U.coins) (p : 0 < t) :
    K.σ ((U.weight.stretch (t * Complex.I)).mul (V.on S) U.coins) = K.at (U.stretch (t * Complex.I) + V) S := by
  rw [Conditions.at, on_add S (by exact d), weight_stretch _ (by simpa), stretch_coins, e.sdiff_eq_left]

theorem mass_real_le (H : U.IsBlockProduct) (h : V.IsBlockProduct) (d : Disjoint U.coins V.coins) (e : Disjoint S U.coins) (p : 0 < t) (E) :
    (K.σ (U.weight.real.mul (V.on S) U.coins)).mass E ≤ (K.at (U.stretch (t * Complex.I) + V) S).mass E := by
  obtain ⟨_, _, P⟩ := pencil_stretch K H h d S
  refine le_of_tendsto (tendsto_real K H.stable (stable_on h.stable S) _ E) ?_
  filter_upwards [Ioc_mem_nhdsGT p] with r m using at_stretch K d e m.1 ▸ P.mass_mono m.1 m.2 E

structure Steady (U V : Form I) (S : Finset I) (E : C) (z : ℝ) : Prop where
  left : U.IsBlockProduct
  right : V.IsBlockProduct
  disjoint : Disjoint U.coins V.coins
  corner : Disjoint S U.coins
  charge : ∀ t > (0 : ℝ), ((K.σ ((U.weight.stretch (t * Complex.I)).mul (V.on S) U.coins)).Z E).re = z

variable {K}

theorem Steady.le_mass (H : Steady K U V S E z) : z ≤ (K.at (U + V) S).mass E := by
  grw [← H.charge 1 one_pos, at_stretch K H.disjoint H.corner one_pos, Complex.re_le_norm, norm_Z_le_mass]; simp

theorem Steady.mass_stretch_le (H : Steady K U V S E z) (p : 0 < t) :
    (K.σ ((U.weight.stretch (t * Complex.I)).mul (V.on S) U.coins)).mass E - z ≤ max 1 (t ^ 2) * ((K.at (U + V) S).mass E - z) := by
  obtain ⟨a, b, P⟩ := pencil_stretch K H.left H.right H.disjoint S
  have := sub_nonneg.2 H.le_mass
  rw [at_stretch K H.disjoint H.corner p]
  obtain l | l := le_total t 1
  · grw [← le_max_left]; simpa using P.mass_mono p l E
  have e (t : ℝ) (p : 0 < t) : (a E).re - t * (b E).im = z := by
    rw [← H.charge t p, at_stretch K H.disjoint H.corner p, P.Z_eq (by simpa)]; simp [sub_eq_add_neg]
  grw [← le_max_right, show z = (a E).re by linarith [e 1 one_pos, e 2 two_pos]]
  simpa using P.mass_sub_le norm_one l E

theorem Steady.mass_real_le (H : Steady K U V S E z) : (K.σ (U.weight.real.mul (V.on S) U.coins)).mass E ≤ (K.at (U + V) S).mass E := by
  simpa using Angle.mass_real_le K H.left H.right H.disjoint H.corner one_pos E

theorem Form.IsBlockProduct.mass_corner_le (H : V.IsBlockProduct) : ∃ M > 0, ∀ (C : Type u) [Triangles C] (K : Conditions I C) (U S E z), Steady K U V S E z → ∀ t ≥ 1,
    (K.σ ((U.weight.turn 1 (π / 2)).real.mul (.single S) U.coins)).mass E ≤ M * (z / t + t * ((K.at (U + V) S).mass E - z)) := by
  refine H.mass_le.{u}.imp fun M ⟨pM, l⟩ => ⟨pM, fun C _ K U S E z H t o => ?_⟩
  have p : 0 < t := by positivity
  have q : 0 < (t * Complex.I).im := by simpa
  have x := mass_real_le K (V := 0) (S := S) (H.left.add (.const (π / 2 * Complex.I)) (by simp)) (.const 0) (by simp) (by simpa using H.corner) (inv_pos.2 p) E
  rw [add_zero, stretch_quarter U p, at_add_const K ((H.left.good K).stretch q).stable] at x
  simp [weight_add_const, exp_neg, exp_log p] at x
  have y := H.mass_stretch_le p
  rw [at_stretch K H.disjoint H.corner p, max_eq_right (one_le_pow₀ o), sub_le_iff_le_add] at y
  grw [x, l C K U _ H.left q H.disjoint, y]
  exact le_of_eq (by field)

end SteinbergForms.Descent.Angle
